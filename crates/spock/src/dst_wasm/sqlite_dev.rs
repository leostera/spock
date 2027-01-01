//! Deterministic Virtual SQLite3 Device (`/dev/spock_sqlite`) for WASI guests.
//!
//! Lets ANY unmodified WASI interpreter (`ruby.wasm`, `python.wasm`, `php.wasm`, etc.)
//! run real SQLite 3 (full SQL, ActiveRecord migrations, indexes, foreign keys,
//! transactions, constraint checks, custom SQL UDFs, and sub-millisecond `:memory:`
//! snapshot/restore) with ZERO native C-extension compilation and 100% per-seed
//! deterministic isolation!
//!
//! Security & determinism hardening:
//! - `SQLITE_LIMIT_ATTACHED = 0`, `PRAGMA temp_store = MEMORY`, `SQLITE_DBCONFIG_DEFENSIVE`,
//!   `load_extension` disabled, and a strict authorizer denying `ATTACH`, `DETACH`,
//!   `VACUUM INTO`, virtual tables, file-touching functions, and non-allowlisted `PRAGMA`s.
//! - Deterministic `progress_handler` aborting queries after `MAX_SQLITE_VM_STEPS` VM ops,
//!   plus SQLite length/depth/compound limits and connection/row/blob/response caps.
//! - Deterministic PRNG-backed `random()` / `randomblob(N)` and virtual-clock-backed
//!   `date`/`time`/`datetime`/`julianday`/`unixepoch`/`strftime` overrides for `'now'`.

use std::{
    collections::BTreeMap,
    ffi::{CStr, c_char, c_int, c_void},
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};

use rusqlite::{
    Connection, ErrorCode, backup::Backup, config::DbConfig, ffi, functions::FunctionFlags,
    params_from_iter, types::Value as SqlVal, types::ValueRef,
};
use serde::Deserialize;
use serde_json::{Value as JsonVal, json};

use super::{SplitMix64, VIRTUAL_EPOCH_NS};

pub const SQLITE_DEV_PATH: &str = "/dev/spock_sqlite";
pub const SQLITE_DEV_FD: i32 = 1_000_000;

pub const MAX_SQLITE_CONNS: usize = 64;
pub const MAX_SQLITE_UDFS: usize = 64;
pub const MAX_SQLITE_ROWS: usize = 100_000;
pub const MAX_SQLITE_VM_STEPS: u64 = 1_000_000;
const PROGRESS_STEP_INTERVAL: c_int = 1_000;

pub const SQLITE_LIMIT_LENGTH_BYTES: c_int = 4 * 1024 * 1024;
pub const SQLITE_LIMIT_SQL_LENGTH_BYTES: c_int = 256 * 1024;
pub const SQLITE_LIMIT_EXPR_DEPTH_MAX: c_int = 128;
pub const SQLITE_LIMIT_COMPOUND_SELECT_MAX: c_int = 64;

pub const MAX_SQLITE_BLOB_BYTES: usize = 1024 * 1024;
pub const MAX_SQLITE_RESP_BYTES: usize = 8 * 1024 * 1024;
pub const MAX_SQLITE_WRITE_BUF: usize = 2 * 1024 * 1024;
pub const MAX_SQLITE_RESP_BUF: usize = 16 * 1024 * 1024;

struct ProgressState {
    steps: AtomicU64,
    limit: u64,
}

type SharedHelper = Arc<Mutex<Option<HelperConn>>>;

struct HelperConn {
    conn: Connection,
    _progress: Arc<ProgressState>,
}

impl HelperConn {
    fn open(
        seed: u64,
        conn_id: u32,
        wall_ns: Arc<AtomicU64>,
        progress: Arc<ProgressState>,
        dt_helper: Option<SharedHelper>,
    ) -> rusqlite::Result<Self> {
        let conn = open_hardened_conn(seed, conn_id, wall_ns, &progress, dt_helper)?;
        Ok(Self { conn, _progress: progress })
    }
}

impl Drop for HelperConn {
    fn drop(&mut self) {
        // Uninstall callbacks before `_progress` or `conn` are dropped.
        unsafe {
            let db = self.conn.handle();
            ffi::sqlite3_progress_handler(db, 0, None, std::ptr::null_mut());
            ffi::sqlite3_set_authorizer(db, None, std::ptr::null_mut());
        }
    }
}

fn open_hardened_conn(
    seed: u64,
    conn_id: u32,
    wall_ns: Arc<AtomicU64>,
    progress: &Arc<ProgressState>,
    dt_helper: Option<SharedHelper>,
) -> rusqlite::Result<Connection> {
    let conn = Connection::open_in_memory()?;
    harden_connection_base(&conn)?;
    register_default_functions(&conn, seed, conn_id, wall_ns, progress, dt_helper)?;
    // Install strict authorizer AFTER setting PRAGMA temp_store = MEMORY.
    install_authorizer(&conn)?;
    let ptr = Arc::as_ptr(progress) as *mut c_void;
    unsafe {
        ffi::sqlite3_progress_handler(
            conn.handle(),
            PROGRESS_STEP_INTERVAL,
            Some(spock_sqlite_progress),
            ptr,
        );
    }
    Ok(conn)
}

struct ManagedConn {
    conn: Connection,
    udf_helper: SharedHelper,
    dt_helper: SharedHelper,
    progress: Arc<ProgressState>,
    seed: u64,
    conn_id: u32,
    wall_ns: Arc<AtomicU64>,
}

impl ManagedConn {
    fn open_hardened(
        seed: u64,
        conn_id: u32,
        wall_ns: Arc<AtomicU64>,
        step_limit: u64,
    ) -> rusqlite::Result<Self> {
        let progress = Arc::new(ProgressState { steps: AtomicU64::new(0), limit: step_limit });
        let dt_helper: SharedHelper = Arc::new(Mutex::new(None));
        let udf_helper: SharedHelper = Arc::new(Mutex::new(None));
        let conn =
            open_hardened_conn(seed, conn_id, wall_ns.clone(), &progress, Some(dt_helper.clone()))?;
        Ok(Self { conn, udf_helper, dt_helper, progress, seed, conn_id, wall_ns })
    }

    fn reset_progress(&self) {
        self.progress.steps.store(0, Ordering::Relaxed);
    }

    /// Register a guest-defined deterministic scalar SQLite UDF backed by a pure SQL expression
    /// evaluated on this connection's single shared, hardened helper `:memory:` connection
    /// (parameters bound as `?1..?N`), sharing the parent's `ProgressState` without resetting it.
    fn register_sql_udf(&self, name: &str, argc: i32, expr_sql: &str) -> rusqlite::Result<()> {
        let helper = self.udf_helper.clone();
        let dt_helper = self.dt_helper.clone();
        let progress = self.progress.clone();
        let seed = self.seed ^ 0x5544_4600;
        let conn_id = self.conn_id;
        let wall_ns = self.wall_ns.clone();
        let sql = expr_sql.to_owned();
        self.conn.create_scalar_function(
            name,
            argc,
            FunctionFlags::SQLITE_UTF8 | FunctionFlags::SQLITE_DETERMINISTIC,
            move |ctx| {
                let n = ctx.len();
                let mut vals = Vec::with_capacity(n);
                for i in 0..n {
                    vals.push(valref_to_owned(ctx.get_raw(i)));
                }
                let mut guard = helper.lock().expect("udf helper lock");
                if guard.is_none() {
                    *guard = Some(HelperConn::open(
                        seed,
                        conn_id,
                        wall_ns.clone(),
                        progress.clone(),
                        Some(dt_helper.clone()),
                    )?);
                }
                let hconn = &guard.as_ref().expect("udf helper initialized").conn;
                // Never reset `progress` inside nested UDF callbacks: VM steps accumulate
                // against the parent top-level `exec`/`exec_batch` budget.
                let mut stmt = hconn.prepare_cached(&sql)?;
                let out: SqlVal =
                    stmt.query_row(params_from_iter(vals.iter()), |row| row.get(0))?;
                Ok(out)
            },
        )
    }
}

impl Drop for ManagedConn {
    fn drop(&mut self) {
        // Uninstall callbacks before `progress` or `conn` are dropped.
        unsafe {
            let db = self.conn.handle();
            ffi::sqlite3_progress_handler(db, 0, None, std::ptr::null_mut());
            ffi::sqlite3_set_authorizer(db, None, std::ptr::null_mut());
        }
    }
}

#[derive(Clone)]
struct UdfDef {
    name: String,
    argc: i32,
    expr_sql: String,
}

pub struct SqliteDev {
    seed: u64,
    wall_ns: Arc<AtomicU64>,
    conns: BTreeMap<u32, ManagedConn>,
    udfs: BTreeMap<u32, Vec<UdfDef>>,
    /// Host-owned post-boot snapshots (used by `WarmRunner`; never modified or deleted by guest ops).
    boot_snapshots: BTreeMap<u32, Connection>,
    boot_udfs: BTreeMap<u32, Vec<UdfDef>>,
    boot_next_id: u32,
    /// Guest-owned snapshots (used by `"op": "snapshot"` / `"op": "restore"`).
    snapshots: BTreeMap<u32, Connection>,
    snap_udfs: BTreeMap<u32, Vec<UdfDef>>,
    snap_next_id: u32,
    next_id: u32,
    write_buf: Vec<u8>,
    resp_buf: Vec<u8>,
    resp_pos: usize,
}

impl Default for SqliteDev {
    fn default() -> Self {
        Self::new()
    }
}

impl SqliteDev {
    pub fn new() -> Self {
        Self::new_seeded(0)
    }

    pub fn new_seeded(seed: u64) -> Self {
        Self {
            seed,
            wall_ns: Arc::new(AtomicU64::new(VIRTUAL_EPOCH_NS.saturating_add(1_000_000_000))),
            conns: BTreeMap::new(),
            udfs: BTreeMap::new(),
            boot_snapshots: BTreeMap::new(),
            boot_udfs: BTreeMap::new(),
            boot_next_id: 1,
            snapshots: BTreeMap::new(),
            snap_udfs: BTreeMap::new(),
            snap_next_id: 1,
            next_id: 1,
            write_buf: Vec::new(),
            resp_buf: Vec::new(),
            resp_pos: 0,
        }
    }

    pub fn set_wall_ns(&self, ns: u64) {
        self.wall_ns.store(ns, Ordering::Relaxed);
    }

    pub fn reseed(&mut self, seed: u64) {
        self.seed = seed;
    }

    #[cfg(test)]
    pub(crate) fn udf_helper_ptr(&self, db_id: u32) -> Option<usize> {
        let managed = self.conns.get(&db_id)?;
        let guard = managed.udf_helper.lock().expect("udf helper lock");
        guard.as_ref().map(|h| (&h.conn as *const Connection) as usize)
    }

    /// Snapshot every open `:memory:` DB into host-owned `boot_snapshots` (called once post-boot).
    pub fn snapshot_all(&mut self) {
        self.boot_snapshots.clear();
        for (&id, managed) in &self.conns {
            if let Ok(mut snap) = Connection::open_in_memory() {
                let ok = Backup::new(&managed.conn, &mut snap)
                    .and_then(|b| b.run_to_completion(1024, Duration::ZERO, None))
                    .is_ok();
                if ok {
                    self.boot_snapshots.insert(id, snap);
                }
            }
        }
        self.boot_udfs = self.udfs.clone();
        self.boot_next_id = self.next_id;
    }

    /// Restore every DB cleanly from host-owned `boot_snapshots` by creating fresh hardened
    /// in-memory connections (resetting `conns`, `next_id`, guest `snapshots`, UDFs, open
    /// transactions, TEMP tables, PRAGMAs, and I/O buffers).
    pub fn restore_all(&mut self) {
        self.conns.clear();
        self.udfs.clear();
        self.snapshots.clear();
        self.snap_udfs.clear();
        self.snap_next_id = 1;
        self.next_id = self.boot_next_id;

        for (&id, snap) in &self.boot_snapshots {
            if let Ok(mut fresh) =
                ManagedConn::open_hardened(self.seed, id, self.wall_ns.clone(), MAX_SQLITE_VM_STEPS)
            {
                let ok = Backup::new(snap, &mut fresh.conn)
                    .and_then(|b| b.run_to_completion(1024, Duration::ZERO, None))
                    .is_ok();
                if ok {
                    if let Some(defs) = self.boot_udfs.get(&id) {
                        for def in defs {
                            let _ = fresh.register_sql_udf(&def.name, def.argc, &def.expr_sql);
                        }
                        self.udfs.insert(id, defs.clone());
                    }
                    self.conns.insert(id, fresh);
                }
            }
        }

        self.write_buf.clear();
        self.resp_buf.clear();
        self.resp_pos = 0;
    }

    fn snapshot_guest(&mut self) {
        self.snapshots.clear();
        for (&id, managed) in &self.conns {
            if let Ok(mut snap) = Connection::open_in_memory() {
                let ok = Backup::new(&managed.conn, &mut snap)
                    .and_then(|b| b.run_to_completion(1024, Duration::ZERO, None))
                    .is_ok();
                if ok {
                    self.snapshots.insert(id, snap);
                }
            }
        }
        self.snap_udfs = self.udfs.clone();
        self.snap_next_id = self.next_id;
    }

    fn restore_guest(&mut self) {
        self.conns.clear();
        self.udfs.clear();
        self.next_id = self.snap_next_id;

        for (&id, snap) in &self.snapshots {
            if let Ok(mut fresh) =
                ManagedConn::open_hardened(self.seed, id, self.wall_ns.clone(), MAX_SQLITE_VM_STEPS)
            {
                let ok = Backup::new(snap, &mut fresh.conn)
                    .and_then(|b| b.run_to_completion(1024, Duration::ZERO, None))
                    .is_ok();
                if ok {
                    if let Some(defs) = self.snap_udfs.get(&id) {
                        for def in defs {
                            let _ = fresh.register_sql_udf(&def.name, def.argc, &def.expr_sql);
                        }
                        self.udfs.insert(id, defs.clone());
                    }
                    self.conns.insert(id, fresh);
                }
            }
        }
    }

    fn push_resp(&mut self, bytes: &[u8]) {
        if self.resp_pos >= self.resp_buf.len() {
            self.resp_buf.clear();
            self.resp_pos = 0;
        }
        let unread = self.resp_buf.len().saturating_sub(self.resp_pos);
        if unread.saturating_add(bytes.len()) <= MAX_SQLITE_RESP_BUF {
            self.resp_buf.extend_from_slice(bytes);
        }
    }

    pub fn write(&mut self, bytes: &[u8]) -> usize {
        if self.write_buf.len().saturating_add(bytes.len()) > MAX_SQLITE_WRITE_BUF {
            self.write_buf.clear();
            self.push_resp(
                b"{\"ok\":false,\"code\":1,\"error\":\"sqlite request exceeds buffer limit\"}\n",
            );
            return bytes.len();
        }
        self.write_buf.extend_from_slice(bytes);
        while let Some(nl) = self.write_buf.iter().position(|&b| b == b'\n') {
            let line = self.write_buf[..nl].to_vec();
            self.write_buf.drain(..=nl);
            if line.iter().all(|b| b.is_ascii_whitespace()) {
                continue;
            }
            let resp = self.dispatch(&line);
            let mut encoded = serde_json::to_vec(&resp).unwrap_or_else(|_| b"{}".to_vec());
            if encoded.len() > MAX_SQLITE_RESP_BYTES {
                encoded = serde_json::to_vec(&json!({
                    "ok": false,
                    "code": 18,
                    "error": format!("sqlite response exceeds {MAX_SQLITE_RESP_BYTES}-byte limit"),
                }))
                .unwrap_or_else(|_| b"{\"ok\":false}".to_vec());
            }
            encoded.push(b'\n');
            self.push_resp(&encoded);
        }
        bytes.len()
    }

    pub fn read(&mut self, out: &mut [u8]) -> usize {
        if self.resp_pos >= self.resp_buf.len() {
            return 0;
        }
        let avail = self.resp_buf.len() - self.resp_pos;
        let take = avail.min(out.len());
        out[..take].copy_from_slice(&self.resp_buf[self.resp_pos..self.resp_pos + take]);
        self.resp_pos += take;
        if self.resp_pos >= self.resp_buf.len() {
            self.resp_buf.clear();
            self.resp_pos = 0;
        }
        take
    }

    fn dispatch(&mut self, line: &[u8]) -> JsonVal {
        let req: Req = match serde_json::from_slice(line) {
            Ok(r) => r,
            Err(e) => return json!({ "ok": false, "code": 1, "error": format!("bad json: {e}") }),
        };
        match req.op.as_str() {
            "version" => json!({
                "ok": true,
                "version": rusqlite::version(),
                "version_number": rusqlite::version_number(),
            }),
            "open" => {
                if self.conns.len() >= MAX_SQLITE_CONNS {
                    return json!({
                        "ok": false,
                        "code": 1,
                        "error": format!("too many open sqlite connections (max {MAX_SQLITE_CONNS})"),
                    });
                }
                let id = self.next_id;
                match ManagedConn::open_hardened(
                    self.seed,
                    id,
                    self.wall_ns.clone(),
                    MAX_SQLITE_VM_STEPS,
                ) {
                    Ok(managed) => {
                        self.next_id = self.next_id.saturating_add(1);
                        self.conns.insert(id, managed);
                        json!({ "ok": true, "db": id })
                    }
                    Err(e) => err_json(&e),
                }
            }
            "close" => {
                if let Some(id) = req.db {
                    self.conns.remove(&id);
                    self.udfs.remove(&id);
                    // Never delete `boot_snapshots` on guest close so WarmRunner restores cleanly.
                }
                json!({ "ok": true })
            }
            "create_sql_function" => {
                let Some(id) = req.db else {
                    return json!({ "ok": false, "code": 1, "error": "missing db id" });
                };
                let Some(managed) = self.conns.get(&id) else {
                    return json!({ "ok": false, "code": 21, "error": "closed db" });
                };
                let total_udfs: usize = self.udfs.values().map(Vec::len).sum();
                if total_udfs >= MAX_SQLITE_UDFS {
                    return json!({
                        "ok": false,
                        "code": 1,
                        "error": format!("too many sqlite UDFs (max {MAX_SQLITE_UDFS})"),
                    });
                }
                let Some(name) = req.name.as_deref() else {
                    return json!({ "ok": false, "code": 1, "error": "missing fn name" });
                };
                let Some(expr_sql) = req.sql.as_deref() else {
                    return json!({ "ok": false, "code": 1, "error": "missing fn sql" });
                };
                if expr_sql.len() > SQLITE_LIMIT_SQL_LENGTH_BYTES as usize {
                    return json!({ "ok": false, "code": 18, "error": "udf sql too long" });
                }
                let argc = req.argc.unwrap_or(-1);
                match managed.register_sql_udf(name, argc, expr_sql) {
                    Ok(()) => {
                        self.udfs.entry(id).or_default().push(UdfDef {
                            name: name.to_owned(),
                            argc,
                            expr_sql: expr_sql.to_owned(),
                        });
                        json!({ "ok": true })
                    }
                    Err(e) => err_json(&e),
                }
            }
            "snapshot" => {
                self.snapshot_guest();
                json!({ "ok": true })
            }
            "restore" => {
                self.restore_guest();
                json!({ "ok": true })
            }
            "exec" => {
                let Some(id) = req.db else {
                    return json!({ "ok": false, "code": 1, "error": "missing db id" });
                };
                let Some(managed) = self.conns.get(&id) else {
                    return json!({ "ok": false, "code": 21, "error": "closed db" });
                };
                let sql = req.sql.as_deref().unwrap_or("");
                managed.reset_progress();
                exec_sql(&managed.conn, sql, &req.params)
            }
            "exec_batch" => {
                let Some(id) = req.db else {
                    return json!({ "ok": false, "code": 1, "error": "missing db id" });
                };
                let Some(managed) = self.conns.get(&id) else {
                    return json!({ "ok": false, "code": 21, "error": "closed db" });
                };
                let sql = req.sql.as_deref().unwrap_or("");
                if sql.len() > SQLITE_LIMIT_SQL_LENGTH_BYTES as usize {
                    return json!({
                        "ok": false,
                        "code": 18,
                        "error": format!("sql exceeds {SQLITE_LIMIT_SQL_LENGTH_BYTES}-byte limit"),
                    });
                }
                managed.reset_progress();
                match managed.conn.execute_batch(sql) {
                    Ok(()) => json!({
                        "ok": true,
                        "changes": managed.conn.changes(),
                        "total_changes": managed.conn.total_changes(),
                        "last_insert_row_id": managed.conn.last_insert_rowid(),
                        "in_transaction": !managed.conn.is_autocommit(),
                    }),
                    Err(e) => err_json(&e),
                }
            }
            "in_transaction" => {
                let Some(id) = req.db else {
                    return json!({ "ok": false, "code": 1, "error": "missing db id" });
                };
                let Some(managed) = self.conns.get(&id) else {
                    return json!({ "ok": false, "code": 21, "error": "closed db" });
                };
                json!({ "ok": true, "in_transaction": !managed.conn.is_autocommit() })
            }
            other => json!({ "ok": false, "code": 1, "error": format!("unknown op: {other}") }),
        }
    }
}

fn harden_connection_base(conn: &Connection) -> rusqlite::Result<()> {
    // Keep all temp storage strictly in RAM (never create host temp files).
    conn.execute_batch("PRAGMA temp_store = MEMORY;")?;

    // Defensive DBConfig flags: disable schema tampering, attach file creation/writing, and extensions.
    let _ = conn.set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true);
    let _ = conn.set_db_config(DbConfig::SQLITE_DBCONFIG_TRUSTED_SCHEMA, false);
    let _ = conn.set_db_config(DbConfig::SQLITE_DBCONFIG_ENABLE_ATTACH_CREATE, false);
    let _ = conn.set_db_config(DbConfig::SQLITE_DBCONFIG_ENABLE_ATTACH_WRITE, false);
    let _ = conn.set_db_config(DbConfig::SQLITE_DBCONFIG_ENABLE_QPSG, true);

    unsafe {
        let db = conn.handle();
        let mut ignored: c_int = 0;
        let _ = ffi::sqlite3_db_config(
            db,
            ffi::SQLITE_DBCONFIG_ENABLE_LOAD_EXTENSION,
            0 as c_int,
            &mut ignored as *mut c_int,
        );
        ffi::sqlite3_limit(db, ffi::SQLITE_LIMIT_ATTACHED, 0);
        ffi::sqlite3_limit(db, ffi::SQLITE_LIMIT_LENGTH, SQLITE_LIMIT_LENGTH_BYTES);
        ffi::sqlite3_limit(db, ffi::SQLITE_LIMIT_SQL_LENGTH, SQLITE_LIMIT_SQL_LENGTH_BYTES);
        ffi::sqlite3_limit(db, ffi::SQLITE_LIMIT_EXPR_DEPTH, SQLITE_LIMIT_EXPR_DEPTH_MAX);
        ffi::sqlite3_limit(db, ffi::SQLITE_LIMIT_COMPOUND_SELECT, SQLITE_LIMIT_COMPOUND_SELECT_MAX);
    }
    Ok(())
}

fn install_authorizer(conn: &Connection) -> rusqlite::Result<()> {
    let rc = unsafe {
        ffi::sqlite3_set_authorizer(
            conn.handle(),
            Some(spock_sqlite_authorizer),
            std::ptr::null_mut(),
        )
    };
    if rc == ffi::SQLITE_OK {
        Ok(())
    } else {
        Err(rusqlite::Error::SqliteFailure(ffi::Error::new(rc), None))
    }
}

unsafe fn cstr_opt<'a>(ptr: *const c_char) -> Option<&'a str> {
    if ptr.is_null() { None } else { unsafe { CStr::from_ptr(ptr) }.to_str().ok() }
}

unsafe extern "C" fn spock_sqlite_authorizer(
    _p_arg: *mut c_void,
    action: c_int,
    arg1: *const c_char,
    arg2: *const c_char,
    _db_name: *const c_char,
    _trigger: *const c_char,
) -> c_int {
    match action {
        // Deny all file-attaching, detaching, and virtual table operations (also blocks VACUUM INTO).
        ffi::SQLITE_ATTACH
        | ffi::SQLITE_DETACH
        | ffi::SQLITE_CREATE_VTABLE
        | ffi::SQLITE_DROP_VTABLE => ffi::SQLITE_DENY,

        ffi::SQLITE_PRAGMA => {
            let Some(name) = (unsafe { cstr_opt(arg1) }) else {
                return ffi::SQLITE_DENY;
            };
            let val = unsafe { cstr_opt(arg2) };
            let name_lc = name.to_ascii_lowercase();
            match name_lc.as_str() {
                // Safe schema/metadata introspection pragmas.
                "table_info" | "table_xinfo" | "index_list" | "index_info" | "index_xinfo"
                | "foreign_key_list" | "foreign_key_check" | "collation_list" | "encoding" => {
                    ffi::SQLITE_OK
                }

                // Read-only introspection pragmas (deny mutation).
                "page_size" | "page_count" | "integrity_check" | "quick_check" => {
                    if val.is_none() {
                        ffi::SQLITE_OK
                    } else {
                        ffi::SQLITE_DENY
                    }
                }

                // Safe in-memory behavioral pragmas.
                "foreign_keys"
                | "defer_foreign_keys"
                | "ignore_check_constraints"
                | "recursive_triggers"
                | "user_version"
                | "application_id"
                | "case_sensitive_like"
                | "reverse_unordered_selects"
                | "query_only"
                | "busy_timeout" => ffi::SQLITE_OK,

                // Only allow reading `temp_store` or explicitly keeping it in MEMORY (2).
                "temp_store" => match val {
                    None => ffi::SQLITE_OK,
                    Some(v) if v.eq_ignore_ascii_case("memory") || v == "2" => ffi::SQLITE_OK,
                    Some(_) => ffi::SQLITE_DENY,
                },

                _ => ffi::SQLITE_DENY,
            }
        }

        ffi::SQLITE_FUNCTION => {
            if let Some(fn_name) = unsafe { cstr_opt(arg2) } {
                let lc = fn_name.to_ascii_lowercase();
                if matches!(
                    lc.as_str(),
                    "load_extension"
                        | "fts3_tokenizer"
                        | "edit"
                        | "readfile"
                        | "writefile"
                        | "sqlar_compress"
                        | "sqlar_uncompress"
                ) {
                    return ffi::SQLITE_DENY;
                }
            }
            ffi::SQLITE_OK
        }

        _ => ffi::SQLITE_OK,
    }
}

unsafe extern "C" fn spock_sqlite_progress(p_arg: *mut c_void) -> c_int {
    if p_arg.is_null() {
        return 0;
    }
    let state = unsafe { &*(p_arg as *const ProgressState) };
    let prev = state.steps.fetch_add(PROGRESS_STEP_INTERVAL as u64, Ordering::Relaxed);
    if prev.saturating_add(PROGRESS_STEP_INTERVAL as u64) >= state.limit { 1 } else { 0 }
}

fn valref_to_owned(v: ValueRef<'_>) -> SqlVal {
    match v {
        ValueRef::Null => SqlVal::Null,
        ValueRef::Integer(i) => SqlVal::Integer(i),
        ValueRef::Real(f) => SqlVal::Real(f),
        ValueRef::Text(b) => SqlVal::Text(String::from_utf8_lossy(b).into_owned()),
        ValueRef::Blob(b) => SqlVal::Blob(b.to_vec()),
    }
}

/// Format virtual wall-clock nanoseconds as deterministic UTC `YYYY-MM-DD HH:MM:SS[.mmm]`.
pub(crate) fn format_utc_datetime(wall_ns: u64) -> String {
    let total_secs = wall_ns / 1_000_000_000;
    let millis = (wall_ns % 1_000_000_000) / 1_000_000;
    let days = (total_secs / 86_400) as i64;
    let rem = total_secs % 86_400;
    let hour = rem / 3600;
    let min = (rem % 3600) / 60;
    let sec = rem % 60;

    // Howard Hinnant civil-from-days algorithm (UTC, zero OS calls).
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = y + i64::from(m <= 2);

    if millis == 0 {
        format!("{y:04}-{m:02}-{d:02} {hour:02}:{min:02}:{sec:02}")
    } else {
        format!("{y:04}-{m:02}-{d:02} {hour:02}:{min:02}:{sec:02}.{millis:03}")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum NowKind {
    Now,
    Subsec,
}

fn cstr_bytes(v: &SqlVal) -> Option<&[u8]> {
    let raw = match v {
        SqlVal::Text(s) => s.as_bytes(),
        SqlVal::Blob(b) => b.as_slice(),
        _ => return None,
    };
    Some(raw.split(|&c| c == 0).next().unwrap_or(&[]))
}

fn trim_c_ascii_ws(bytes: &[u8]) -> &[u8] {
    let is_ws = |b: &u8| matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c);
    let start = bytes.iter().position(|b| !is_ws(b)).unwrap_or(bytes.len());
    let end = bytes.iter().rposition(|b| !is_ws(b)).map_or(start, |i| i + 1);
    &bytes[start..end]
}

fn classify_now_arg(v: &SqlVal) -> Option<NowKind> {
    let b = trim_c_ascii_ws(cstr_bytes(v)?);
    if b.eq_ignore_ascii_case(b"now") {
        Some(NowKind::Now)
    } else if b.eq_ignore_ascii_case(b"subsec") || b.eq_ignore_ascii_case(b"subsecond") {
        Some(NowKind::Subsec)
    } else {
        None
    }
}

fn is_host_tz_modifier(v: &SqlVal) -> bool {
    cstr_bytes(v).is_some_and(|raw| {
        let b = trim_c_ascii_ws(raw);
        b.eq_ignore_ascii_case(b"localtime") || b.eq_ignore_ascii_case(b"utc")
    })
}

/// Normalize any `Blob` or NUL-containing `Text` datetime argument into a NUL-free `Text`
/// truncated at the first `0u8`, so Rust validation and SQLite's C `sqlite3_value_text` parser
/// always observe identical strings.
fn normalize_datetime_arg(v: SqlVal) -> SqlVal {
    match v {
        SqlVal::Text(s) => match s.as_bytes().iter().position(|&b| b == 0) {
            Some(nul) => SqlVal::Text(s[..nul].to_owned()),
            None => SqlVal::Text(s),
        },
        SqlVal::Blob(b) => {
            let prefix = b.split(|&c| c == 0).next().unwrap_or(&[]);
            SqlVal::Text(String::from_utf8_lossy(prefix).into_owned())
        }
        other => other,
    }
}

#[allow(clippy::too_many_arguments)]
fn register_datetime_override(
    conn: &Connection,
    fn_name: &'static str,
    time_arg_idx: usize,
    wall_ns: Arc<AtomicU64>,
    helper_cell: SharedHelper,
    progress: Arc<ProgressState>,
    seed: u64,
    conn_id: u32,
) -> rusqlite::Result<()> {
    let flags = FunctionFlags::SQLITE_UTF8 | FunctionFlags::SQLITE_INNOCUOUS;
    conn.create_scalar_function(fn_name, -1, flags, move |ctx| {
        let mut args: Vec<SqlVal> = (0..ctx.len())
            .map(|i| normalize_datetime_arg(valref_to_owned(ctx.get_raw(i))))
            .collect();
        if args.iter().skip(time_arg_idx + 1).any(is_host_tz_modifier) {
            return Err(rusqlite::Error::UserFunctionError(
                "localtime/utc timezone modifiers are disallowed in deterministic sandbox".into(),
            ));
        }
        let now_str = format_utc_datetime(wall_ns.load(Ordering::Relaxed));
        if args.len() == time_arg_idx {
            args.push(SqlVal::Text(now_str));
        } else if let Some(time_arg) = args.get(time_arg_idx) {
            match classify_now_arg(time_arg) {
                Some(NowKind::Now) => {
                    args[time_arg_idx] = SqlVal::Text(now_str);
                }
                Some(NowKind::Subsec) => {
                    args[time_arg_idx] = SqlVal::Text(now_str);
                    args.insert(time_arg_idx + 1, SqlVal::Text("subsec".into()));
                }
                None => {}
            }
        }
        let placeholders = (1..=args.len()).map(|i| format!("?{i}")).collect::<Vec<_>>().join(", ");
        let sql = format!("SELECT {fn_name}({placeholders})");
        let mut guard = helper_cell.lock().expect("datetime helper lock");
        if guard.is_none() {
            *guard = Some(HelperConn::open(
                seed ^ 0x4441_5445,
                conn_id,
                wall_ns.clone(),
                progress.clone(),
                None,
            )?);
        }
        let hconn = &guard.as_ref().expect("datetime helper initialized").conn;
        // Never reset `progress` inside nested datetime callbacks.
        let mut stmt = hconn.prepare_cached(&sql)?;
        let out: SqlVal = stmt.query_row(params_from_iter(args.iter()), |row| row.get(0))?;
        Ok(out)
    })
}

fn register_timediff_override(
    conn: &Connection,
    wall_ns: Arc<AtomicU64>,
    helper_cell: SharedHelper,
    progress: Arc<ProgressState>,
    seed: u64,
    conn_id: u32,
) -> rusqlite::Result<()> {
    let flags = FunctionFlags::SQLITE_UTF8 | FunctionFlags::SQLITE_INNOCUOUS;
    conn.create_scalar_function("timediff", 2, flags, move |ctx| {
        let mut args: Vec<SqlVal> = (0..ctx.len())
            .map(|i| normalize_datetime_arg(valref_to_owned(ctx.get_raw(i))))
            .collect();
        let now_str = format_utc_datetime(wall_ns.load(Ordering::Relaxed));
        if let Some(a0) = args.get_mut(0)
            && classify_now_arg(a0).is_some()
        {
            *a0 = SqlVal::Text(now_str.clone());
        }
        if let Some(a1) = args.get_mut(1)
            && classify_now_arg(a1).is_some()
        {
            *a1 = SqlVal::Text(now_str);
        }
        let mut guard = helper_cell.lock().expect("datetime helper lock");
        if guard.is_none() {
            *guard = Some(HelperConn::open(
                seed ^ 0x4441_5445,
                conn_id,
                wall_ns.clone(),
                progress.clone(),
                None,
            )?);
        }
        let hconn = &guard.as_ref().expect("datetime helper initialized").conn;
        // Never reset `progress` inside nested datetime callbacks.
        let mut stmt = hconn.prepare_cached("SELECT timediff(?1, ?2)")?;
        let out: SqlVal = stmt.query_row(params_from_iter(args.iter()), |row| row.get(0))?;
        Ok(out)
    })
}

/// Register standard deterministic SQLite helper functions (`if`, `log10`, `sqrt`),
/// deterministic PRNG overrides (`random`, `randomblob`), and virtual-clock datetime overrides.
fn register_default_functions(
    conn: &Connection,
    seed: u64,
    conn_id: u32,
    wall_ns: Arc<AtomicU64>,
    progress: &Arc<ProgressState>,
    dt_helper: Option<SharedHelper>,
) -> rusqlite::Result<()> {
    let flags = FunctionFlags::SQLITE_UTF8 | FunctionFlags::SQLITE_DETERMINISTIC;
    conn.create_scalar_function("if", 3, flags, |ctx| {
        let cond = ctx.get_raw(0);
        let truthy = match cond {
            ValueRef::Integer(i) => i != 0,
            ValueRef::Real(f) => f != 0.0,
            ValueRef::Text(s) => !s.is_empty() && s != b"0",
            _ => false,
        };
        let chosen = if truthy { ctx.get_raw(1) } else { ctx.get_raw(2) };
        Ok(valref_to_owned(chosen))
    })?;
    conn.create_scalar_function("log10", 1, flags, |ctx| {
        let x: f64 = ctx.get(0)?;
        Ok(x.log10())
    })?;
    conn.create_scalar_function("sqrt", 1, flags, |ctx| {
        let x: f64 = ctx.get(0)?;
        Ok(x.sqrt())
    })?;

    // Deterministic per-connection PRNG overrides for `random()` and `randomblob(N)`.
    let rng_seed = seed ^ (u64::from(conn_id).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let rng = Arc::new(Mutex::new(SplitMix64::new(rng_seed)));
    {
        let rng = rng.clone();
        conn.create_scalar_function("random", 0, FunctionFlags::SQLITE_UTF8, move |_| {
            let mut g = rng.lock().expect("sqlite rng lock");
            Ok(g.next_u64() as i64)
        })?;
    }
    {
        let rng = rng.clone();
        conn.create_scalar_function("randomblob", 1, FunctionFlags::SQLITE_UTF8, move |ctx| {
            let req_len: i64 = ctx.get(0)?;
            let n = if req_len < 1 { 1usize } else { req_len as usize };
            if n > MAX_SQLITE_BLOB_BYTES {
                return Err(rusqlite::Error::UserFunctionError(
                    format!("randomblob size {n} exceeds {MAX_SQLITE_BLOB_BYTES}-byte limit")
                        .into(),
                ));
            }
            let mut buf = vec![0u8; n];
            let mut g = rng.lock().expect("sqlite rng lock");
            g.fill_bytes(&mut buf);
            Ok(SqlVal::Blob(buf))
        })?;
    }

    if let Some(helper_cell) = dt_helper {
        let dt_flags = FunctionFlags::SQLITE_UTF8 | FunctionFlags::SQLITE_INNOCUOUS;
        {
            let w = wall_ns.clone();
            conn.create_scalar_function("current_timestamp", 0, dt_flags, move |_| {
                let dt = format_utc_datetime(w.load(Ordering::Relaxed));
                Ok(dt.split('.').next().unwrap_or(&dt).to_owned())
            })?;
        }
        {
            let w = wall_ns.clone();
            conn.create_scalar_function("current_date", 0, dt_flags, move |_| {
                let dt = format_utc_datetime(w.load(Ordering::Relaxed));
                let base = dt.split('.').next().unwrap_or(&dt);
                Ok(base.split_once(' ').map(|(d, _)| d).unwrap_or(base).to_owned())
            })?;
        }
        {
            let w = wall_ns.clone();
            conn.create_scalar_function("current_time", 0, dt_flags, move |_| {
                let dt = format_utc_datetime(w.load(Ordering::Relaxed));
                let base = dt.split('.').next().unwrap_or(&dt);
                Ok(base.split_once(' ').map(|(_, t)| t).unwrap_or(base).to_owned())
            })?;
        }
        register_timediff_override(
            conn,
            wall_ns.clone(),
            helper_cell.clone(),
            progress.clone(),
            seed,
            conn_id,
        )?;
        for (name, idx) in [
            ("date", 0usize),
            ("time", 0),
            ("datetime", 0),
            ("julianday", 0),
            ("unixepoch", 0),
            ("strftime", 1),
        ] {
            register_datetime_override(
                conn,
                name,
                idx,
                wall_ns.clone(),
                helper_cell.clone(),
                progress.clone(),
                seed,
                conn_id,
            )?;
        }
    }

    Ok(())
}

#[derive(Deserialize)]
struct Req {
    op: String,
    #[serde(default)]
    db: Option<u32>,
    #[serde(default)]
    sql: Option<String>,
    #[serde(default)]
    name: Option<String>,
    #[serde(default)]
    argc: Option<i32>,
    #[serde(default)]
    params: Vec<JsonVal>,
}

fn json_to_sql(v: &JsonVal) -> Result<SqlVal, String> {
    match v {
        JsonVal::Null => Ok(SqlVal::Null),
        JsonVal::Bool(b) => Ok(SqlVal::Integer(if *b { 1 } else { 0 })),
        JsonVal::Number(n) => {
            if let Some(i) = n.as_i64() {
                Ok(SqlVal::Integer(i))
            } else if let Some(u) = n.as_u64() {
                Ok(SqlVal::Integer(u as i64))
            } else {
                Ok(SqlVal::Real(n.as_f64().unwrap_or(0.0)))
            }
        }
        JsonVal::String(s) => {
            if s.len() > SQLITE_LIMIT_LENGTH_BYTES as usize {
                return Err(format!("string param exceeds {SQLITE_LIMIT_LENGTH_BYTES}-byte limit"));
            }
            Ok(SqlVal::Text(s.clone()))
        }
        JsonVal::Object(map) => {
            if let Some(JsonVal::Array(arr)) = map.get("__blob") {
                if arr.len() > MAX_SQLITE_BLOB_BYTES {
                    return Err(format!("blob param exceeds {MAX_SQLITE_BLOB_BYTES}-byte limit"));
                }
                let bytes: Vec<u8> =
                    arr.iter().filter_map(|x| x.as_u64().map(|n| n as u8)).collect();
                Ok(SqlVal::Blob(bytes))
            } else {
                Ok(SqlVal::Text(v.to_string()))
            }
        }
        JsonVal::Array(_) => Ok(SqlVal::Text(v.to_string())),
    }
}

fn sql_to_json(v: ValueRef<'_>) -> Result<(JsonVal, usize), String> {
    match v {
        ValueRef::Null => Ok((JsonVal::Null, 4)),
        ValueRef::Integer(i) => Ok((json!(i), 20)),
        ValueRef::Real(f) => Ok((json!(f), 24)),
        ValueRef::Text(bytes) => {
            if bytes.len() > MAX_SQLITE_RESP_BYTES {
                return Err(format!("text value exceeds {MAX_SQLITE_RESP_BYTES}-byte limit"));
            }
            let s = String::from_utf8_lossy(bytes).into_owned();
            let est = s.len().saturating_add(2);
            Ok((JsonVal::String(s), est))
        }
        ValueRef::Blob(bytes) => {
            if bytes.len() > MAX_SQLITE_BLOB_BYTES {
                return Err(format!("blob value exceeds {MAX_SQLITE_BLOB_BYTES}-byte limit"));
            }
            let est = bytes.len().saturating_mul(4).saturating_add(16);
            Ok((json!({ "__blob": bytes.iter().map(|&b| u64::from(b)).collect::<Vec<_>>() }), est))
        }
    }
}

fn err_json(e: &rusqlite::Error) -> JsonVal {
    let (code, extended) = match e {
        rusqlite::Error::SqliteFailure(ffi, _) => {
            let primary = match ffi.code {
                ErrorCode::ConstraintViolation => 19,
                ErrorCode::DatabaseBusy => 5,
                ErrorCode::DatabaseLocked => 6,
                ErrorCode::ReadOnly => 8,
                ErrorCode::OperationInterrupted => 9,
                ErrorCode::SchemaChanged => 17,
                ErrorCode::TooBig => 18,
                ErrorCode::TypeMismatch => 20,
                ErrorCode::AuthorizationForStatementDenied => 23,
                _ => 1,
            };
            (primary, ffi.extended_code)
        }
        _ => (1, 1),
    };
    json!({
        "ok": false,
        "code": code,
        "extended_code": extended,
        "error": e.to_string(),
    })
}

fn exec_sql(conn: &Connection, sql: &str, params: &[JsonVal]) -> JsonVal {
    let trimmed = sql.trim();
    if trimmed.is_empty() {
        return json!({
            "ok": true,
            "columns": [],
            "types": [],
            "rows": [],
            "changes": conn.changes(),
            "total_changes": conn.total_changes(),
            "last_insert_row_id": conn.last_insert_rowid(),
            "in_transaction": !conn.is_autocommit(),
        });
    }
    if trimmed.len() > SQLITE_LIMIT_SQL_LENGTH_BYTES as usize {
        return json!({
            "ok": false,
            "code": 18,
            "error": format!("sql exceeds {SQLITE_LIMIT_SQL_LENGTH_BYTES}-byte limit"),
        });
    }

    let mut sql_params = Vec::with_capacity(params.len());
    for p in params {
        match json_to_sql(p) {
            Ok(v) => sql_params.push(v),
            Err(msg) => return json!({ "ok": false, "code": 18, "error": msg }),
        }
    }

    let mut stmt = match conn.prepare(trimmed) {
        Ok(s) => s,
        Err(e) => return err_json(&e),
    };

    let col_count = stmt.column_count();
    let columns: Vec<String> =
        (0..col_count).map(|i| stmt.column_name(i).unwrap_or("").to_owned()).collect();
    let types: Vec<Option<String>> = vec![None; col_count];

    if col_count == 0 {
        match stmt.execute(params_from_iter(sql_params.iter())) {
            Ok(changed) => json!({
                "ok": true,
                "columns": [],
                "types": [],
                "rows": [],
                "changes": changed,
                "total_changes": conn.total_changes(),
                "last_insert_row_id": conn.last_insert_rowid(),
                "in_transaction": !conn.is_autocommit(),
            }),
            Err(e) => err_json(&e),
        }
    } else {
        let mut rows_out = Vec::new();
        let mut approx_bytes: usize = 0;
        match stmt.query(params_from_iter(sql_params.iter())) {
            Ok(mut rows) => loop {
                match rows.next() {
                    Ok(Some(row)) => {
                        if rows_out.len() >= MAX_SQLITE_ROWS {
                            return json!({
                                "ok": false,
                                "code": 18,
                                "error": format!("query exceeded maximum row limit ({MAX_SQLITE_ROWS})"),
                            });
                        }
                        let mut r = Vec::with_capacity(col_count);
                        for i in 0..col_count {
                            let val_ref = match row.get_ref(i) {
                                Ok(v) => v,
                                Err(e) => return err_json(&e),
                            };
                            match sql_to_json(val_ref) {
                                Ok((val, est)) => {
                                    approx_bytes = approx_bytes.saturating_add(est);
                                    if approx_bytes > MAX_SQLITE_RESP_BYTES {
                                        return json!({
                                            "ok": false,
                                            "code": 18,
                                            "error": format!("query response exceeded {MAX_SQLITE_RESP_BYTES}-byte limit"),
                                        });
                                    }
                                    r.push(val);
                                }
                                Err(msg) => {
                                    return json!({ "ok": false, "code": 18, "error": msg });
                                }
                            }
                        }
                        rows_out.push(r);
                    }
                    Ok(None) => break,
                    Err(e) => return err_json(&e),
                }
            },
            Err(e) => return err_json(&e),
        }
        json!({
            "ok": true,
            "columns": columns,
            "types": types,
            "rows": rows_out,
            "changes": conn.changes(),
            "total_changes": conn.total_changes(),
            "last_insert_row_id": conn.last_insert_rowid(),
            "in_transaction": !conn.is_autocommit(),
        })
    }
}
