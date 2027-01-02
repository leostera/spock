//! SMT-LIB2 solver driver: built-in pure-Rust CDCL(T) solver (`native`, default) plus optional
//! external solver subprocesses (`z3` or `cvc5`) for differential checking.

use std::{
    io::{BufRead, BufReader, Read, Write},
    process::{Child, ChildStderr, ChildStdin, ChildStdout, Command, Stdio},
    sync::{
        Arc, Condvar, Mutex, OnceLock,
        atomic::{AtomicBool, AtomicU64, Ordering},
    },
    time::{Duration, Instant},
};

use serde::{Deserialize, Serialize};

use crate::native::NativeSession;
use crate::sexp::{self, Sexp};

/// Which SMT-LIB2 solver backend to invoke.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Solver {
    /// Built-in pure-Rust proof-producing CDCL(T) solver (zero external binaries).
    #[default]
    Native,
    Z3,
    Cvc5,
}

impl Solver {
    /// Default solver for `ProveOptions` / `SymbolicOptions`.
    /// Uses `Solver::Native` by default; honors `SPOCK_SMT_SOLVER=native|z3|cvc5` when set.
    #[must_use]
    pub fn default_from_env() -> Self {
        match std::env::var("SPOCK_SMT_SOLVER").ok().as_deref() {
            Some("z3") => Solver::Z3,
            Some("cvc5") => Solver::Cvc5,
            _ => Solver::Native,
        }
    }

    /// Size a proof within its lane's budget (zero delegates to Rayon's default).
    /// A CLI suite always applies this policy, including with an explicit ceiling.
    /// Library callers can set a nonzero `ProveOptions::workers` directly.
    pub fn default_proof_workers(self, program: &spock_ir::Program, budget: usize) -> usize {
        // #92. Native floating-point proofs build large bit-level circuits
        // per solver session. Reuse a warm session instead of duplicating it
        // across cores and competing for the per-obligation time budget.
        if self == Solver::Native
            && program.tys.iter().any(|ty| matches!(ty, spock_ir::Type::Float(_)))
        {
            1
        } else {
            budget
        }
    }

    pub fn binary(self) -> &'static str {
        match self {
            Solver::Z3 => "z3",
            Solver::Cvc5 => "cvc5",
            Solver::Native => "native",
        }
    }

    pub fn install_hint(self) -> &'static str {
        match self {
            Solver::Z3 => "install Z3 (e.g. `brew install z3` or `apt install z3`)",
            Solver::Cvc5 => "install cvc5 (e.g. `brew install cvc5`)",
            Solver::Native => "built-in pure-Rust solver (no external install required)",
        }
    }
}

/// Result of a `(check-sat)` query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckSat {
    Sat,
    Unsat,
    Unknown(String),
}

// Process lifecycle: signal cleanup (`SIGTERM`/`SIGINT`) and hard timeout watchdog.

#[cfg(unix)]
mod unix_proc {
    use std::sync::{
        Once,
        atomic::{AtomicI32, Ordering},
    };

    const MAX_LIVE_SOLVERS: usize = 64;
    const SIGINT: i32 = 2;
    const SIGKILL: i32 = 9;
    const SIGTERM: i32 = 15;
    const SIG_DFL: usize = 0;
    const SIG_IGN: usize = 1;

    static ACTIVE_PIDS: [AtomicI32; MAX_LIVE_SOLVERS] =
        [const { AtomicI32::new(0) }; MAX_LIVE_SOLVERS];
    static HANDLERS_INSTALLED: Once = Once::new();

    unsafe extern "C" {
        fn kill(pid: i32, sig: i32) -> i32;
        fn raise(sig: i32) -> i32;
        fn signal(sig: i32, handler: usize) -> usize;
    }

    extern "C" fn handle_termination_signal(sig: i32) {
        // Async-signal-safe: only atomic loads and POSIX `kill` / `signal` / `raise`.
        for slot in &ACTIVE_PIDS {
            let pid = slot.load(Ordering::Relaxed);
            if pid > 0 {
                // SAFETY: `pid` is a live child solver registered in `ACTIVE_PIDS`.
                unsafe {
                    kill(pid, SIGKILL);
                }
            }
        }
        // SAFETY: Restore default handler and re-deliver `sig` so the parent sees the exact signal.
        unsafe {
            signal(sig, SIG_DFL);
            raise(sig);
        }
    }

    pub fn install_signal_handlers() {
        HANDLERS_INSTALLED.call_once(|| {
            let handler = handle_termination_signal as *const () as usize;
            for sig in [SIGTERM, SIGINT] {
                // SAFETY: `handle_termination_signal` is an `extern "C"` async-signal-safe fn.
                unsafe {
                    let prev = signal(sig, handler);
                    if prev == SIG_IGN {
                        signal(sig, SIG_IGN);
                    }
                }
            }
        });
    }

    pub fn register_pid(pid: u32) -> Option<usize> {
        let Ok(pid_i32) = i32::try_from(pid) else {
            return None;
        };
        if pid_i32 <= 0 {
            return None;
        }
        for (i, slot) in ACTIVE_PIDS.iter().enumerate() {
            if slot.compare_exchange(0, pid_i32, Ordering::SeqCst, Ordering::Relaxed).is_ok() {
                return Some(i);
            }
        }
        None
    }

    pub fn unregister_pid(slot: Option<usize>) {
        if let Some(i) = slot {
            ACTIVE_PIDS[i].store(0, Ordering::SeqCst);
        }
    }

    pub fn kill_pid(pid: u32) {
        if let Ok(pid_i32) = i32::try_from(pid)
            && pid_i32 > 0
        {
            // SAFETY: Sends `SIGKILL` to a solver child owned by this process.
            unsafe {
                kill(pid_i32, SIGKILL);
            }
        }
    }
}

struct WatchdogEntry {
    id: u64,
    deadline: Instant,
    // Read only where the watchdog can kill the solver process (`unix_proc`).
    #[cfg_attr(not(unix), allow(dead_code))]
    pid: u32,
    timed_out: Arc<AtomicBool>,
    cancel: Option<crate::abort::CancelToken>,
}

struct Watchdog {
    state: Mutex<Vec<WatchdogEntry>>,
    cvar: Condvar,
    next_id: AtomicU64,
}

impl Watchdog {
    fn global() -> &'static Arc<Watchdog> {
        static WATCHDOG: OnceLock<Arc<Watchdog>> = OnceLock::new();
        WATCHDOG.get_or_init(|| {
            let wd = Arc::new(Watchdog {
                state: Mutex::new(Vec::new()),
                cvar: Condvar::new(),
                next_id: AtomicU64::new(1),
            });
            let bg = Arc::clone(&wd);
            let _ = std::thread::Builder::new().name("spock-smt-watchdog".to_owned()).spawn(
                move || {
                    let mut entries = bg.state.lock().unwrap_or_else(|e| e.into_inner());
                    loop {
                        let now = Instant::now();
                        let mut next_deadline: Option<Instant> = None;
                        let mut watches_cancel = false;
                        let mut i = 0;
                        while i < entries.len() {
                            let cancelled = entries[i]
                                .cancel
                                .as_ref()
                                .is_some_and(crate::abort::CancelToken::is_cancelled);
                            watches_cancel |= entries[i].cancel.is_some();
                            if cancelled || entries[i].deadline <= now {
                                let expired = entries.swap_remove(i);
                                expired.timed_out.store(true, Ordering::SeqCst);
                                #[cfg(unix)]
                                unix_proc::kill_pid(expired.pid);
                            } else {
                                next_deadline = Some(match next_deadline {
                                    Some(prev) => prev.min(entries[i].deadline),
                                    None => entries[i].deadline,
                                });
                                i += 1;
                            }
                        }
                        // A cancellation token has no deadline to wait for: poll it.
                        const CANCEL_POLL: Duration = Duration::from_millis(20);
                        let wake = match (next_deadline, watches_cancel) {
                            (None, false) => None,
                            (Some(dl), false) => Some(dl.saturating_duration_since(Instant::now())),
                            (Some(dl), true) => {
                                let until = dl.saturating_duration_since(Instant::now());
                                Some(until.min(CANCEL_POLL))
                            }
                            (None, true) => Some(CANCEL_POLL),
                        };
                        entries = match wake {
                            None => bg.cvar.wait(entries).unwrap_or_else(|e| e.into_inner()),
                            Some(wait_for) => bg
                                .cvar
                                .wait_timeout(entries, wait_for)
                                .unwrap_or_else(|e| e.into_inner())
                                .0,
                        };
                    }
                },
            );
            wd
        })
    }

    fn arm(
        &self,
        deadline: Instant,
        pid: u32,
        timed_out: Arc<AtomicBool>,
        cancel: Option<crate::abort::CancelToken>,
    ) -> WatchdogGuard {
        let id = self.next_id.fetch_add(1, Ordering::Relaxed);
        {
            let mut entries = self.state.lock().unwrap_or_else(|e| e.into_inner());
            entries.push(WatchdogEntry { id, deadline, pid, timed_out, cancel });
        }
        self.cvar.notify_one();
        WatchdogGuard { id }
    }

    fn disarm(&self, id: u64) {
        let mut entries = self.state.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(pos) = entries.iter().position(|e| e.id == id) {
            entries.swap_remove(pos);
        }
    }
}

struct WatchdogGuard {
    id: u64,
}

impl Drop for WatchdogGuard {
    fn drop(&mut self) {
        Watchdog::global().disarm(self.id);
    }
}

/// Grace period beyond Z3/cvc5's internal `:timeout` / `--tlimit-per` before the watchdog
/// forcefully kills a solver process that ignores soft timeouts.
const HARD_TIMEOUT_GRACE: Duration = Duration::from_millis(500);

/// Minimum extra seconds added to Z3's process-wide `-T:<secs>` hard cap above the per-query
/// timeout. The cap is `max(timeout * 4, timeout + 10s)` so respawns stay rare while every query
/// still receives its full `--timeout` budget before `reset()` proactively respawns Z3.
const Z3_PROCESS_TIMEOUT_MIN_GRACE_SECS: u64 = 10;
const Z3_PROCESS_TIMEOUT_MULTIPLIER: u64 = 4;

/// Upper bound on per-query timeouts so Z3's `u32` millisecond `:timeout` parameter and
/// `Instant::checked_add` never overflow on huge `--timeout` values.
const MAX_SOLVER_TIMEOUT: Duration = Duration::from_millis(u32::MAX as u64);

/// A live SMT-LIB2 solver session (either built-in pure-Rust `Native` or external `Z3`/`Cvc5`).
///
/// Queries are isolated via `(reset)` rather than `(push 1)`/`(pop 1)` so Z3 stays in
/// non-incremental mode (full preprocessing tactics and immune to Z3 5.4.1's incremental
/// `(push 1)` soundness bug on datatype + array + quantifier formulas).
pub struct Session {
    solver: Solver,
    backend: SessionBackend,
}

enum SessionBackend {
    Native(Box<NativeSession>),
    External(Box<ExternalSession>),
}

struct ExternalSession {
    solver: Solver,
    timeout: Duration,
    timeout_ms: u128,
    child: Child,
    pid_slot: Option<usize>,
    spawned_at: Instant,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    stderr: Option<ChildStderr>,
    transcript: Option<String>,
    dirty: bool,
    /// Whole-proof deadline (issue #123): the watchdog fires at whichever of the per-query
    /// timeout or this deadline comes first.
    deadline: Option<Instant>,
    /// Whole-proof cancellation handle (issue #123), polled by the watchdog.
    cancel: Option<crate::abort::CancelToken>,
}

impl Session {
    /// Returns the underlying solver backend (`Z3`, `Cvc5`, or `Native`).
    pub(crate) fn solver(&self) -> Solver {
        self.solver
    }

    /// Starts `solver` in SMT-LIB2 mode with a per-query timeout (`Duration::ZERO` = no limit).
    pub fn start(solver: Solver, timeout: Duration, record: bool) -> Result<Self, String> {
        match solver {
            Solver::Native => Ok(Session {
                solver,
                backend: SessionBackend::Native(Box::new(NativeSession::start(timeout, record))),
            }),
            Solver::Z3 | Solver::Cvc5 => Ok(Session {
                solver,
                backend: SessionBackend::External(Box::new(ExternalSession::start(
                    solver, timeout, record,
                )?)),
            }),
        }
    }

    pub fn reset(&mut self) -> Result<(), String> {
        match &mut self.backend {
            SessionBackend::Native(n) => {
                n.reset();
                Ok(())
            }
            SessionBackend::External(e) => e.reset(),
        }
    }

    /// Sets the whole-proof deadline polled during solver queries.
    pub(crate) fn set_deadline(&mut self, deadline: Option<Instant>) {
        match &mut self.backend {
            SessionBackend::Native(n) => {
                #[cfg(not(target_arch = "wasm32"))]
                n.set_deadline(deadline);
                #[cfg(target_arch = "wasm32")]
                {
                    let _ = n;
                    let _ = deadline;
                }
            }
            SessionBackend::External(e) => e.deadline = deadline,
        }
    }

    /// Sets the whole-proof cancellation token polled during solver queries.
    pub(crate) fn set_cancel(&mut self, cancel: Option<crate::abort::CancelToken>) {
        match &mut self.backend {
            SessionBackend::Native(n) => n.set_cancel(cancel),
            SessionBackend::External(e) => e.cancel = cancel,
        }
    }

    /// Applies the whole-proof deadline and cancellation token from `abort` to this session.
    pub(crate) fn set_abort(&mut self, abort: &crate::abort::AbortState) {
        self.set_deadline(abort.deadline());
        self.set_cancel(abort.cancel().cloned());
    }

    pub fn send(&mut self, commands: &str) -> Result<(), String> {
        match &mut self.backend {
            SessionBackend::Native(n) => n.send(commands),
            SessionBackend::External(e) => e.send(commands),
        }
    }

    pub fn check_sat(&mut self) -> Result<CheckSat, String> {
        match &mut self.backend {
            SessionBackend::Native(n) => n.check_sat(),
            SessionBackend::External(e) => e.check_sat(),
        }
    }

    pub fn get_values(&mut self, exprs: &[String]) -> Result<Vec<Sexp>, String> {
        match &mut self.backend {
            SessionBackend::Native(n) => n.get_values(exprs),
            SessionBackend::External(e) => e.get_values(exprs),
        }
    }

    pub fn transcript(&self) -> Option<&str> {
        match &self.backend {
            SessionBackend::Native(n) => n.transcript(),
            SessionBackend::External(e) => e.transcript(),
        }
    }
}

impl ExternalSession {
    /// Spawns `solver` in SMT-LIB2 mode with a per-query timeout (`Duration::ZERO` = no limit).
    fn start(solver: Solver, timeout: Duration, record: bool) -> Result<Self, String> {
        #[cfg(unix)]
        unix_proc::install_signal_handlers();
        let timeout = timeout.min(MAX_SOLVER_TIMEOUT);
        let ms = if timeout.is_zero() { 0 } else { timeout.as_millis().max(1) };
        let (child, pid_slot, stdin, stdout, stderr) = Self::spawn_child(solver, timeout, ms)?;
        let mut session = ExternalSession {
            solver,
            timeout,
            timeout_ms: ms,
            child,
            pid_slot,
            spawned_at: Instant::now(),
            stdin,
            stdout,
            stderr,
            transcript: record.then(String::new),
            dirty: false,
            deadline: None,
            cancel: None,
        };
        session.configure_options()?;
        Ok(session)
    }

    fn z3_hard_secs(timeout: Duration) -> u64 {
        let ceil_secs =
            timeout.as_secs().saturating_add(u64::from(timeout.subsec_nanos() > 0)).max(1);
        let mul = ceil_secs.saturating_mul(Z3_PROCESS_TIMEOUT_MULTIPLIER);
        let plus = ceil_secs.saturating_add(Z3_PROCESS_TIMEOUT_MIN_GRACE_SECS);
        mul.max(plus).min(u64::from(u32::MAX))
    }

    #[allow(clippy::type_complexity)]
    fn spawn_child(
        solver: Solver,
        timeout: Duration,
        ms: u128,
    ) -> Result<
        (Child, Option<usize>, ChildStdin, BufReader<ChildStdout>, Option<ChildStderr>),
        String,
    > {
        let mut cmd = Command::new(solver.binary());
        match solver {
            Solver::Z3 => {
                if !timeout.is_zero() {
                    let hard_secs = Self::z3_hard_secs(timeout);
                    cmd.arg(format!("-T:{hard_secs}"));
                }
                cmd.args(["-in", "-smt2"]);
            }
            Solver::Cvc5 => {
                cmd.args(["--lang", "smt2", "--arrays-exp", "--fp-exp", "--pre-skolem-quant=on"]);
                if !timeout.is_zero() {
                    cmd.arg(format!("--tlimit-per={ms}"));
                }
            }
            Solver::Native => unreachable!("Native solver runs in-process"),
        }
        cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = cmd.spawn().map_err(|err| {
            if err.kind() == std::io::ErrorKind::NotFound {
                format!("`{}` not found on PATH; {}", solver.binary(), solver.install_hint())
            } else {
                format!("failed to start `{}`: {err}", solver.binary())
            }
        })?;
        #[cfg(unix)]
        let pid_slot = unix_proc::register_pid(child.id());
        #[cfg(not(unix))]
        let pid_slot = None;
        let stdin = child.stdin.take().ok_or("solver stdin unavailable")?;
        let stdout = BufReader::new(child.stdout.take().ok_or("solver stdout unavailable")?);
        let stderr = child.stderr.take();
        Ok((child, pid_slot, stdin, stdout, stderr))
    }

    fn drain_stderr_after_exit(&mut self) -> String {
        let _ = self.child.wait();
        let Some(mut err_pipe) = self.stderr.take() else {
            return String::new();
        };
        let mut raw = String::new();
        let _ = err_pipe.read_to_string(&mut raw);
        let trimmed = raw.trim();
        if let Ok((sexp, _)) = sexp::parse_one(trimmed)
            && let Sexp::List(items) = &sexp
            && items.first().and_then(Sexp::as_atom) == Some("error")
            && let Some(msg) = items.get(1).and_then(Sexp::as_atom)
        {
            return msg.to_owned();
        }
        trimmed.to_owned()
    }

    fn is_cvc5_unsupported_error(msg: &str) -> bool {
        let lower = msg.to_ascii_lowercase();
        lower.contains("array theory solver does not yet support")
            || lower.contains("arrays cannot be indexed by array types")
            || lower.contains("does not yet support")
            || lower.contains("not yet supported")
            || lower.contains("unsupported")
    }

    fn kill_and_reap(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        #[cfg(unix)]
        unix_proc::unregister_pid(self.pid_slot.take());
    }

    fn respawn(&mut self) -> Result<(), String> {
        self.kill_and_reap();
        let (child, pid_slot, stdin, stdout, stderr) =
            Self::spawn_child(self.solver, self.timeout, self.timeout_ms)?;
        self.child = child;
        self.pid_slot = pid_slot;
        self.spawned_at = Instant::now();
        self.stdin = stdin;
        self.stdout = stdout;
        self.stderr = stderr;
        self.dirty = false;
        self.configure_options()
    }

    fn configure_options(&mut self) -> Result<(), String> {
        self.send("(set-option :produce-models true)\n")?;
        if self.solver == Solver::Z3 {
            if !self.timeout.is_zero() {
                let ms = self.timeout_ms;
                self.send(&format!("(set-option :timeout {ms})\n"))?;
            }
            self.send("(set-option :model.compact true)\n")?;
        }
        Ok(())
    }

    /// Resets the warm solver process back to a clean non-incremental state (no `(push)`/`(pop)`),
    /// re-applying timeout and model options. Proactively respawns Z3 whenever the remaining `-T`
    /// process budget could be less than a full query timeout + grace.
    pub fn reset(&mut self) -> Result<(), String> {
        if self.solver == Solver::Z3 && !self.timeout.is_zero() {
            let cap = Duration::from_secs(Self::z3_hard_secs(self.timeout));
            let needed = self
                .timeout
                .saturating_add(HARD_TIMEOUT_GRACE)
                .saturating_add(Duration::from_secs(1));
            if self.spawned_at.elapsed().saturating_add(needed) >= cap {
                return self.respawn();
            }
        }
        if !self.dirty {
            return Ok(());
        }
        if self.send("(reset)\n").is_err() {
            return self.respawn();
        }
        self.dirty = false;
        self.configure_options()
    }

    /// Sends raw SMT-LIB2 commands to the solver without expecting output.
    pub fn send(&mut self, commands: &str) -> Result<(), String> {
        if let Some(log) = &mut self.transcript {
            log.push_str(commands);
        }
        self.dirty = true;
        if let Err(err) = self.stdin.write_all(commands.as_bytes()) {
            return Err(self.write_failed("writing to solver", err));
        }
        self.stdin.flush().map_err(|err| self.write_failed("flushing solver", err))
    }

    /// How the solver exited, once its pipe closed: it has exited or is exiting, and one that
    /// hasn't within a second is stopped (`None`), so this never waits on it.
    fn exit_status(&mut self) -> Option<std::process::ExitStatus> {
        let deadline = Instant::now() + Duration::from_secs(1);
        loop {
            match self.child.try_wait() {
                Ok(Some(status)) => return Some(status),
                Ok(None) if Instant::now() < deadline => {
                    std::thread::sleep(Duration::from_millis(20));
                }
                _ => {
                    self.kill_and_reap();
                    return None;
                }
            }
        }
    }

    /// Why a write to the solver failed. A broken pipe means the solver exited before it had
    /// read its input, so this says how it exited and what it printed, not that a pipe broke:
    /// z3 crashes, for one, on a spec nested some thousands of levels deep.
    fn write_failed(&mut self, doing: &str, err: std::io::Error) -> String {
        if err.kind() != std::io::ErrorKind::BrokenPipe {
            return format!("{doing}: {err}");
        }
        let status = self.exit_status();
        let solver = self.solver.binary();
        // z3 exits cleanly when its process time limit (`-T`) runs out, which can happen while
        // it is still taking in a large query: nothing bounds a write but that limit.
        let hard = Duration::from_secs(Self::z3_hard_secs(self.timeout));
        if self.solver == Solver::Z3
            && !self.timeout.is_zero()
            && status.is_some_and(|s| s.success())
            && self.spawned_at.elapsed() >= hard
        {
            let secs = hard.as_secs();
            return format!(
                "z3 ran out of time while reading the query (its process limit is {secs} s; \
                 raise --timeout to give it more)"
            );
        }
        let how = status.map_or_else(|| "and was stopped".to_owned(), |s| format!("({s})"));
        let printed = self.drain_stderr_after_exit();
        if printed.is_empty() {
            format!("{solver} exited {how} while reading the query")
        } else {
            format!("{solver} exited {how} while reading the query: {printed}")
        }
    }

    /// Runs `(check-sat)` and parses `sat`, `unsat`, or `unknown` (with `(get-info :reason-unknown)`).
    /// Enforces a hard wall-clock deadline via the watchdog thread so a solver that ignores its
    /// internal `:timeout` is killed, cleanly respawned, and reported as `Unknown("timeout")`.
    pub fn check_sat(&mut self) -> Result<CheckSat, String> {
        let timed_out = Arc::new(AtomicBool::new(false));
        let _guard = self.arm_watchdog(&timed_out);

        let send_res = self.send("(check-sat)\n");
        let resp = match send_res {
            Ok(()) => self.read_sexp(),
            Err(e) => Err(e),
        };
        drop(_guard);

        if timed_out.load(Ordering::SeqCst) {
            self.respawn()?;
            return Ok(CheckSat::Unknown("timeout".to_owned()));
        }

        let resp = match resp {
            Ok(r) => r,
            Err(err) => {
                let detail = if err == "solver exited unexpectedly" {
                    let status = self.exit_status();
                    // Z3's `-T` process-wide timeout exits cleanly with `timeout` or EOF; a z3
                    // that crashed is an error, not a timeout.
                    if self.solver == Solver::Z3 && status.is_some_and(|s| s.success()) {
                        self.respawn()?;
                        return Ok(CheckSat::Unknown("timeout".to_owned()));
                    }
                    let stderr = self.drain_stderr_after_exit();
                    match status {
                        _ if !stderr.is_empty() => format!("solver error: {stderr}"),
                        Some(status) => format!("{} exited ({status})", self.solver.binary()),
                        None => err,
                    }
                } else {
                    err
                };
                if self.solver == Solver::Cvc5 {
                    let _ = self.respawn();
                    if Self::is_cvc5_unsupported_error(&detail) {
                        let clean = detail.strip_prefix("solver error: ").unwrap_or(&detail);
                        return Ok(CheckSat::Unknown(format!("cvc5: {clean}")));
                    }
                }
                return Err(detail);
            }
        };

        match resp.as_atom() {
            Some("sat") => Ok(CheckSat::Sat),
            Some("unsat") => Ok(CheckSat::Unsat),
            Some("unknown") => {
                let reason = self.read_reason_unknown();
                Ok(CheckSat::Unknown(reason))
            }
            Some("timeout") => {
                self.respawn()?;
                Ok(CheckSat::Unknown("timeout".to_owned()))
            }
            _ => Err(format!("unexpected solver response to check-sat: {resp:?}")),
        }
    }

    /// Arms the watchdog for one query: whichever comes first of the per-query timeout plus
    /// grace, the whole-proof deadline, or cancellation of the whole-proof token.
    fn arm_watchdog(&self, timed_out: &Arc<AtomicBool>) -> Option<WatchdogGuard> {
        let per_query = (!self.timeout.is_zero())
            .then(|| {
                Instant::now()
                    .checked_add(self.timeout)
                    .and_then(|t| t.checked_add(HARD_TIMEOUT_GRACE))
            })
            .flatten();
        let deadline = match (per_query, self.deadline) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        // A cancellation token still needs a watchdog entry to poll it, even with no deadline.
        let deadline = match deadline {
            Some(dl) => dl,
            None if self.cancel.is_some() => {
                Instant::now().checked_add(Duration::from_secs(365 * 24 * 3600))?
            }
            None => return None,
        };
        Some(Watchdog::global().arm(
            deadline,
            self.child.id(),
            Arc::clone(timed_out),
            self.cancel.clone(),
        ))
    }

    fn read_reason_unknown(&mut self) -> String {
        let timed_out = Arc::new(AtomicBool::new(false));
        let deadline = Instant::now() + Duration::from_secs(2);
        let _guard =
            Watchdog::global().arm(deadline, self.child.id(), Arc::clone(&timed_out), None);
        let ok = self.send("(get-info :reason-unknown)\n").is_ok();
        let info = if ok { self.read_sexp().ok() } else { None };
        drop(_guard);
        if timed_out.load(Ordering::SeqCst) {
            let _ = self.respawn();
            return "timeout".to_owned();
        }
        info.and_then(|s| match s {
            Sexp::List(mut items) if items.len() >= 2 => match items.remove(1) {
                Sexp::Atom(r) => Some(r),
                _ => None,
            },
            _ => None,
        })
        .unwrap_or_else(|| "unknown".to_owned())
    }

    /// Runs `(get-value (exprs...))` after `Sat`, returning the parsed value for each expression.
    pub fn get_values(&mut self, exprs: &[String]) -> Result<Vec<Sexp>, String> {
        if exprs.is_empty() {
            return Ok(Vec::new());
        }
        let mut cmd = String::from("(get-value (");
        for (i, e) in exprs.iter().enumerate() {
            if i > 0 {
                cmd.push(' ');
            }
            cmd.push_str(e);
        }
        cmd.push_str("))\n");
        let timed_out = Arc::new(AtomicBool::new(false));
        let _guard = self.arm_watchdog(&timed_out);
        let send_res = self.send(&cmd);
        let resp = match send_res {
            Ok(()) => self.read_sexp(),
            Err(e) => Err(e),
        };
        drop(_guard);
        if timed_out.load(Ordering::SeqCst) {
            self.respawn()?;
            return Err("solver timed out during get-value".to_owned());
        }
        let resp = resp?;
        let Sexp::List(pairs) = resp else {
            return Err(format!("unexpected solver response to get-value: {resp:?}"));
        };
        if pairs.len() != exprs.len() {
            return Err(format!(
                "solver returned {} values for {} expressions: {pairs:?}",
                pairs.len(),
                exprs.len()
            ));
        }
        pairs.into_iter().map(pair_value).collect()
    }

    pub fn transcript(&self) -> Option<&str> {
        self.transcript.as_deref()
    }

    /// Reads one complete balanced S-expression from solver stdout.
    fn read_sexp(&mut self) -> Result<Sexp, String> {
        let mut buf = String::new();
        let mut depth: i32 = 0;
        let mut in_string = false;
        let mut in_quoted = false;
        let mut saw_token = false;
        loop {
            let mut line = String::new();
            let n = self
                .stdout
                .read_line(&mut line)
                .map_err(|err| format!("reading from solver: {err}"))?;
            if n == 0 {
                if buf.trim().is_empty() {
                    return Err("solver exited unexpectedly".to_owned());
                }
                break;
            }
            let bytes = line.as_bytes();
            let mut i = 0;
            while i < bytes.len() {
                let b = bytes[i];
                if in_string {
                    if b == b'"' {
                        if i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                            i += 1;
                        } else {
                            in_string = false;
                        }
                    }
                } else if in_quoted {
                    if b == b'|' {
                        in_quoted = false;
                    }
                } else {
                    match b {
                        b';' => break,
                        b'"' => {
                            in_string = true;
                            saw_token = true;
                        }
                        b'|' => {
                            in_quoted = true;
                            saw_token = true;
                        }
                        b'(' => {
                            depth += 1;
                            saw_token = true;
                        }
                        b')' => {
                            depth -= 1;
                            saw_token = true;
                        }
                        b' ' | b'\t' | b'\r' | b'\n' => {}
                        _ => saw_token = true,
                    }
                }
                i += 1;
            }
            buf.push_str(&line);
            if saw_token && depth <= 0 && !in_string && !in_quoted {
                break;
            }
        }
        let (sexp, _) = sexp::parse_one(&buf)?;
        if let Sexp::List(items) = &sexp
            && items.first().and_then(Sexp::as_atom) == Some("error")
        {
            let msg = items.get(1).and_then(Sexp::as_atom).unwrap_or("solver error");
            return Err(format!("solver error: {msg}"));
        }
        Ok(sexp)
    }
}

fn pair_value(pair: Sexp) -> Result<Sexp, String> {
    let Sexp::List(items) = pair else {
        return Err(format!("expected (expr val) pair in get-value, got {pair:?}"));
    };
    let [_, value] = <[Sexp; 2]>::try_from(items)
        .map_err(|items| format!("expected 2-element pair in get-value, got {items:?}"))?;
    Ok(value)
}

impl Drop for ExternalSession {
    fn drop(&mut self) {
        let _ = self.stdin.write_all(b"(exit)\n");
        let _ = self.stdin.flush();
        self.kill_and_reap();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn get_value_pairs_require_exactly_an_expression_and_a_value() {
        let parse = |text| sexp::parse_one(text).unwrap().0;
        assert_eq!(pair_value(parse("(x 42)")), Ok(parse("42")));
        assert_eq!(pair_value(parse("(x (mk_State 1 true))")), Ok(parse("(mk_State 1 true)")));
        for malformed in ["x", "()", "(x)", "(x 42 extra)"] {
            assert!(pair_value(parse(malformed)).is_err(), "{malformed}");
        }
    }

    #[test]
    fn watchdog_recovers_session_after_hard_timeout() {
        // Use a short timeout and a query with unbounded nonlinear arithmetic that forces Z3 to
        // time out (either via `:timeout` or via the hard watchdog), then verify the session
        // cleanly recovers and answers a subsequent trivial query.
        let mut session = Session::start(Solver::Z3, Duration::from_millis(200), false)
            .expect("z3 must be installed");
        session
            .send(
                "(declare-fun f (Int) Int)\n\
                 (assert (forall ((x Int) (y Int)) (= (f (+ x y)) (+ (* (f x) (f y)) 1))))\n\
                 (assert (= (f 0) 2))\n",
            )
            .unwrap();
        let started = Instant::now();
        let res = session.check_sat().unwrap();
        assert!(
            started.elapsed() < Duration::from_secs(3),
            "solver exceeded hard timeout bound: {:?}",
            started.elapsed()
        );
        assert!(
            matches!(res, CheckSat::Unknown(_) | CheckSat::Unsat | CheckSat::Sat),
            "unexpected result: {res:?}"
        );
        session.reset().unwrap();
        session.send("(declare-const a Int)\n(assert (= a 42))\n").unwrap();
        assert_eq!(session.check_sat().unwrap(), CheckSat::Sat);
    }
}
