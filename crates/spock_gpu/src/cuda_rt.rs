//! Native NVIDIA CUDA Driver API (`libcuda.so.1`) runtime for `PackedProgram` (RFD0010).
//!
//! Zero build-time CUDA SDK dependencies: dynamically loads `libcuda.so.1` via POSIX `dlopen`
//! and compiles header-free CUDA C++ (`crate::cuda`) to PTX via `clang++`, `libnvrtc`, or `nvcc`.
//!
//! Implements three 100%-exact-state GPU tiers:
//! - **QUOT32 (`total_bits <= 52`, 4 B/slot):** bijective 32-bit CAS quotient table with lazy
//!   L2-resident radix-partitioned scatter/insert.
//! - **INLINE63 (`53..=63` bits, 8 B/slot):** single-kernel native 64-bit `atom.global.cas.b64`
//!   exact table with lazy L2-resident radix-partitioned scatter/insert.
//! - **SLAB (`total_bits > 63`, arbitrary `W` words):** 3-kernel wait-free exact multi-word table.

mod live;

use std::{
    cell::RefCell,
    ffi::{CStr, CString, c_char, c_int, c_void},
    io::Write,
    marker::PhantomData,
    mem,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    ptr,
    rc::Rc,
    sync::OnceLock,
    time::Instant,
};

use crate::{
    GpuStats,
    cuda::{emit_cuda, emit_cuda_inline63, emit_cuda_slab},
    eval::PackedOutcome,
    lower::PackedProgram,
};

const COMPILE_DEADLINE_SECS: u64 = 20;
const BLOCK_THREADS: u32 = 256;

const RTLD_NOW: c_int = 2;
const RTLD_LOCAL: c_int = 0;
const CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT: c_int = 16;
const CU_DEVICE_ATTRIBUTE_L2_CACHE_SIZE: c_int = 38;
const CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR: c_int = 75;
const CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR: c_int = 76;

type CuResult = c_int;
type CuDevice = c_int;
type CuContext = *mut c_void;
type CuModule = *mut c_void;
type CuFunction = *mut c_void;
type CuDevicePtr = u64;

// CUDA Driver API, CUresult: these faults require restarting the process.
// A destroyed context (709), assertion (710), OOM or failed JIT does not.
// Each check or resident worker owns a private context. Never reset the
// device or another worker's context, or retry a process fault on each model.
#[derive(Default)]
struct ProcessFault(OnceLock<CuResult>);

impl ProcessFault {
    fn observe(&self, code: CuResult) {
        if matches!(code, 226 | 700 | 702 | 714..=719 | 721 | 810 | 911) {
            let _ = self.0.set(code);
        }
    }

    fn check(&self) -> Result<(), String> {
        match self.0.get() {
            Some(code) => Err(format!("CUDA error {code} requires a process restart")),
            None => Ok(()),
        }
    }
}

static PROCESS_FAULT: ProcessFault = ProcessFault(OnceLock::new());

pub(super) fn check_process() -> Result<(), String> {
    PROCESS_FAULT.check()
}

// Only an invalid image, missing device binary, invalid PTX or unsupported
// PTX version can justify discarding a cached module and compiling it again.
fn rejected_image(code: CuResult) -> bool {
    matches!(code, 200 | 209 | 218 | 222)
}

#[test]
fn process_faults_disable_future_checks_without_resetting_other_contexts() {
    let fault = ProcessFault::default();
    for code in [0, 1, 2, 100, 200, 209, 218, 222, 701, 709, 710, 720, 909, 999] {
        fault.observe(code);
        assert_eq!(fault.check(), Ok(()), "CUresult {code}");
    }
    std::thread::scope(|scope| {
        scope.spawn(|| fault.observe(700));
    });
    let reason = fault.check().unwrap_err();
    assert!(reason.contains("700") && reason.contains("restart"), "{reason}");
    for code in [0, 2, 710, 719] {
        fault.observe(code);
        assert_eq!(fault.check(), Err(reason.clone()));
    }
}

#[test]
fn only_image_errors_should_evict_cached_ptx() {
    for code in [200, 209, 218, 222] {
        assert!(rejected_image(code));
    }
    for code in [2, 201, 700, 702, 709, 710, 719, 810] {
        assert!(!rejected_image(code));
    }
}

unsafe extern "C" {
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
}

// Own the loader reference until these symbols win publication. Failed
// lookups and racing initializers release their extra reference on return.
struct DriverHandle(*mut c_void);

impl Drop for DriverHandle {
    fn drop(&mut self) {
        // SAFETY: this handle comes from a successful dlopen, owned exactly once.
        unsafe {
            let _ = dlclose(self.0);
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct StatusWords {
    cand_count: u32,
    next_count: u32,
    gen_lo: u32,
    gen_hi: u32,
    fault_kind: u32,
    fault_id: u32,
    batch_flen: u32,
    batch_wins: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct ParamsWords {
    frontier_len: u32,
    seen_count: u32,
    table_mask: u32,
    cand_cap: u32,
    cand_count: u32,
    table_k: u32,
    new_mask: u32,
    new_k: u32,
    disp_bits: u32,
    new_disp_bits: u32,
    frontier_base: u32,
    front_out_base: u32,
    part_k: u32,
    part_mask: u32,
    new_part_mask: u32,
    num_parts_mask: u32,
    slice_cap: u32,
    tgs_per_part: u32,
}

#[allow(non_snake_case)]
struct CudaApi {
    cuInit: unsafe extern "C" fn(u32) -> CuResult,
    cuDeviceGet: unsafe extern "C" fn(*mut CuDevice, c_int) -> CuResult,
    cuDeviceGetAttribute: unsafe extern "C" fn(*mut c_int, c_int, CuDevice) -> CuResult,
    cuDeviceTotalMem_v2: unsafe extern "C" fn(*mut usize, CuDevice) -> CuResult,
    cuCtxCreate_v2: unsafe extern "C" fn(*mut CuContext, u32, CuDevice) -> CuResult,
    cuCtxDestroy_v2: unsafe extern "C" fn(CuContext) -> CuResult,
    cuCtxGetCurrent: unsafe extern "C" fn(*mut CuContext) -> CuResult,
    cuMemAlloc_v2: unsafe extern "C" fn(*mut CuDevicePtr, usize) -> CuResult,
    cuMemFree_v2: unsafe extern "C" fn(CuDevicePtr) -> CuResult,
    cuMemGetInfo_v2: unsafe extern "C" fn(*mut usize, *mut usize) -> CuResult,
    cuMemsetD8_v2: unsafe extern "C" fn(CuDevicePtr, u8, usize) -> CuResult,
    cuMemcpyHtoD_v2: unsafe extern "C" fn(CuDevicePtr, *const c_void, usize) -> CuResult,
    cuMemcpyDtoH_v2: unsafe extern "C" fn(*mut c_void, CuDevicePtr, usize) -> CuResult,
    cuMemcpyDtoD_v2: unsafe extern "C" fn(CuDevicePtr, CuDevicePtr, usize) -> CuResult,
    cuModuleLoadDataEx: unsafe extern "C" fn(
        *mut CuModule,
        *const c_void,
        u32,
        *mut c_int,
        *mut *mut c_void,
    ) -> CuResult,
    cuModuleUnload: unsafe extern "C" fn(CuModule) -> CuResult,
    cuModuleGetFunction: unsafe extern "C" fn(*mut CuFunction, CuModule, *const c_char) -> CuResult,
    cuLaunchKernel: unsafe extern "C" fn(
        CuFunction,
        u32,
        u32,
        u32,
        u32,
        u32,
        u32,
        u32,
        *mut c_void,
        *mut *mut c_void,
        *mut *mut c_void,
    ) -> CuResult,
    cuCtxSynchronize: unsafe extern "C" fn() -> CuResult,
    cuGetErrorName: unsafe extern "C" fn(CuResult, *mut *const c_char) -> CuResult,
}

impl CudaApi {
    fn load() -> Result<&'static Self, String> {
        // Only immutable driver entry points are shared. Failed loads are
        // retryable and every model gets its own context and allocations.
        static DRIVER: OnceLock<CudaApi> = OnceLock::new();
        if let Some(api) = DRIVER.get() {
            return Ok(api);
        }
        let mut handle = ptr::null_mut();
        for name in [c"libcuda.so.1", c"libcuda.so"] {
            // SAFETY: `name` is a valid NUL-terminated static C string passed to POSIX `dlopen`.
            handle = unsafe { dlopen(name.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
            if !handle.is_null() {
                break;
            }
        }
        if handle.is_null() {
            return Err("libcuda.so.1 not found (no NVIDIA CUDA driver installed)".to_owned());
        }
        let library = DriverHandle(handle);
        macro_rules! sym {
            ($name:literal) => {{
                let cname = CString::new($name).map_err(|e| e.to_string())?;
                // SAFETY: `handle` is a valid `dlopen` handle and `cname` is NUL-terminated.
                let p = unsafe { dlsym(handle, cname.as_ptr()) };
                if p.is_null() {
                    return Err(format!("missing CUDA driver symbol {}", $name));
                }
                #[allow(clippy::missing_transmute_annotations)]
                // SAFETY: symbol matches the exact documented CUDA Driver API signature.
                unsafe {
                    mem::transmute(p)
                }
            }};
        }
        let api = Self {
            cuInit: sym!("cuInit"),
            cuDeviceGet: sym!("cuDeviceGet"),
            cuDeviceGetAttribute: sym!("cuDeviceGetAttribute"),
            cuDeviceTotalMem_v2: sym!("cuDeviceTotalMem_v2"),
            cuCtxCreate_v2: sym!("cuCtxCreate_v2"),
            cuCtxDestroy_v2: sym!("cuCtxDestroy_v2"),
            cuCtxGetCurrent: sym!("cuCtxGetCurrent"),
            cuMemAlloc_v2: sym!("cuMemAlloc_v2"),
            cuMemFree_v2: sym!("cuMemFree_v2"),
            cuMemGetInfo_v2: sym!("cuMemGetInfo_v2"),
            cuMemsetD8_v2: sym!("cuMemsetD8_v2"),
            cuMemcpyHtoD_v2: sym!("cuMemcpyHtoD_v2"),
            cuMemcpyDtoH_v2: sym!("cuMemcpyDtoH_v2"),
            cuMemcpyDtoD_v2: sym!("cuMemcpyDtoD_v2"),
            cuModuleLoadDataEx: sym!("cuModuleLoadDataEx"),
            cuModuleUnload: sym!("cuModuleUnload"),
            cuModuleGetFunction: sym!("cuModuleGetFunction"),
            cuLaunchKernel: sym!("cuLaunchKernel"),
            cuCtxSynchronize: sym!("cuCtxSynchronize"),
            cuGetErrorName: sym!("cuGetErrorName"),
        };
        Ok(DRIVER.get_or_init(|| {
            // The process-wide function pointers require one live handle.
            mem::forget(library);
            api
        }))
    }

    fn check(&self, code: CuResult, ctx: &str) -> Result<(), String> {
        if code == 0 {
            return Ok(());
        }
        PROCESS_FAULT.observe(code);
        let mut p: *const c_char = ptr::null();
        // SAFETY: `cuGetErrorName` writes a static NUL-terminated string pointer into `p`.
        let name = unsafe {
            if (self.cuGetErrorName)(code, &mut p) == 0 && !p.is_null() {
                CStr::from_ptr(p).to_string_lossy().into_owned()
            } else {
                format!("CUresult({code})")
            }
        };
        Err(format!("CUDA {ctx} failed: {name} ({code})"))
    }
}

struct CudaCtx {
    api: &'static CudaApi,
    ctx: CuContext,
    sm_major: i32,
    sm_minor: i32,
    sm_count: usize,
    l2_bytes: usize,
    total_mem: usize,
    // Only the resident worker keeps modules between checks.
    modules: Option<RefCell<Vec<CachedModule>>>,
}

/// Driver and device attributes: everything a first `clang++` compile needs,
/// without a CUDA context. `cuInit` is ~30 ms; `cuCtxCreate_v2` is ~170 ms.
struct CudaDevice {
    api: &'static CudaApi,
    dev: CuDevice,
    sm_major: i32,
    sm_minor: i32,
    sm_count: usize,
    l2_bytes: usize,
    total_mem: usize,
}

impl CudaDevice {
    fn probe() -> Result<Self, String> {
        let api = driver()?;
        let mut dev: CuDevice = 0;
        // SAFETY: `dev` is a valid out-pointer.
        api.check(unsafe { (api.cuDeviceGet)(&mut dev, 0) }, "cuDeviceGet")?;
        let mut sm_major = 0;
        let mut sm_minor = 0;
        let mut sm_count = 0;
        let mut l2_bytes = 0;
        // SAFETY: `sm_major` is a valid out-pointer for device `dev`.
        api.check(
            unsafe {
                (api.cuDeviceGetAttribute)(
                    &mut sm_major,
                    CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR,
                    dev,
                )
            },
            "cuDeviceGetAttribute(major)",
        )?;
        // SAFETY: `sm_minor` is a valid out-pointer for device `dev`.
        api.check(
            unsafe {
                (api.cuDeviceGetAttribute)(
                    &mut sm_minor,
                    CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR,
                    dev,
                )
            },
            "cuDeviceGetAttribute(minor)",
        )?;
        // SAFETY: `sm_count` is a valid out-pointer for device `dev`.
        PROCESS_FAULT.observe(unsafe {
            (api.cuDeviceGetAttribute)(&mut sm_count, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, dev)
        });
        // SAFETY: `l2_bytes` is a valid out-pointer for device `dev`.
        PROCESS_FAULT.observe(unsafe {
            (api.cuDeviceGetAttribute)(&mut l2_bytes, CU_DEVICE_ATTRIBUTE_L2_CACHE_SIZE, dev)
        });
        let mut total_mem = 0usize;
        // SAFETY: `total_mem` is a valid out-pointer for device `dev`.
        api.check(unsafe { (api.cuDeviceTotalMem_v2)(&mut total_mem, dev) }, "cuDeviceTotalMem")?;
        Ok(Self {
            api,
            dev,
            sm_major,
            sm_minor,
            sm_count: sm_count.max(16) as usize,
            l2_bytes: l2_bytes.max(2 << 20) as usize,
            total_mem,
        })
    }

    fn create(self) -> Result<CudaCtx, String> {
        let mut ctx: CuContext = ptr::null_mut();
        // SAFETY: `ctx` receives a newly created per-thread CUDA context on `self.dev`.
        self.api
            .check(unsafe { (self.api.cuCtxCreate_v2)(&mut ctx, 0, self.dev) }, "cuCtxCreate")?;
        Ok(CudaCtx {
            api: self.api,
            ctx,
            sm_major: self.sm_major,
            sm_minor: self.sm_minor,
            sm_count: self.sm_count,
            l2_bytes: self.l2_bytes,
            total_mem: self.total_mem,
            modules: None,
        })
    }
}

// The driver is process-wide. Contexts must still be created, used and
// destroyed on the checking thread. Do not cache a transient driver error.
static INITIALIZED: OnceLock<&'static CudaApi> = OnceLock::new();

fn driver() -> Result<&'static CudaApi, String> {
    check_process()?;
    if let Some(api) = INITIALIZED.get() {
        return Ok(api);
    }
    let api = CudaApi::load()?;
    // SAFETY: cuInit(0) initializes the driver and is safe to call repeatedly.
    api.check(unsafe { (api.cuInit)(0) }, "cuInit")?;
    Ok(INITIALIZED.get_or_init(|| api))
}

pub(crate) fn warm_up() {
    if INITIALIZED.get().is_none() {
        static STARTED: std::sync::Once = std::sync::Once::new();
        STARTED.call_once(|| {
            let _ = std::thread::Builder::new().name("spock-cuda-init".into()).spawn(|| {
                let _ = driver();
            });
        });
    }
}

impl CudaCtx {
    fn new() -> Result<Self, String> {
        CudaDevice::probe()?.create()
    }

    fn free_mem(&self) -> usize {
        let mut free = 0usize;
        let mut total = 0usize;
        // SAFETY: `free` and `total` are valid out-pointers in the active CUDA context.
        let rc = unsafe { (self.api.cuMemGetInfo_v2)(&mut free, &mut total) };
        if rc == 0 {
            free
        } else {
            PROCESS_FAULT.observe(rc);
            self.total_mem / 2
        }
    }

    /// Computes hardware-tuned `(part_k, tgs_per_part)` so simultaneously executing partitions
    /// fit cleanly inside the GPU's L2 cache (`<= L2 / 4` per partition, ~2–3 active partitions).
    fn l2_part_params(&self, slot_bytes: usize) -> (u32, usize) {
        let target_part_bytes = (self.l2_bytes / 4).clamp(1 << 20, 4 << 20);
        let slots = (target_part_bytes / slot_bytes).max(1 << 16);
        let part_k = (usize::BITS - 1 - slots.leading_zeros()).clamp(16, 20);
        let tgs_per_part = (self.sm_count * 2).clamp(32, 256).next_power_of_two();
        (part_k, tgs_per_part)
    }

    fn alloc(&self, bytes: usize) -> Result<CudaBuf<'_>, String> {
        let bytes = bytes.max(4);
        let mut dptr: CuDevicePtr = 0;
        // SAFETY: `dptr` receives a newly allocated device buffer of `bytes` bytes.
        self.api.check(unsafe { (self.api.cuMemAlloc_v2)(&mut dptr, bytes) }, "cuMemAlloc")?;
        Ok(CudaBuf { api: self.api, ptr: dptr, len: bytes })
    }

    fn alloc_zeroed(&self, bytes: usize) -> Result<CudaBuf<'_>, String> {
        let buf = self.alloc(bytes)?;
        buf.zero_all()?;
        Ok(buf)
    }

    fn load_ptx(&self, ptx: &str, cache_enabled: bool) -> Result<CudaMod<'_>, (CuResult, String)> {
        // PTX compilation and disk-cache validation have already run. Match
        // the complete image in this context. The most recent entry is last.
        let cache = self.modules.as_ref().filter(|_| cache_enabled && ptx.len() <= MAX_MODULE_PTX);
        if let Some(cache) = cache {
            let mut entries = cache.borrow_mut();
            if let Some(index) = entries.iter().position(|entry| entry.ptx.as_ref() == ptx) {
                let hit = entries.remove(index);
                let owner = Rc::clone(&hit.owner);
                entries.push(hit);
                return Ok(CudaMod { owner, _context: PhantomData });
            }
        }
        let mut c_ptx = Vec::with_capacity(ptx.len() + 1);
        c_ptx.extend_from_slice(ptx.as_bytes());
        c_ptx.push(0);
        let mut module: CuModule = ptr::null_mut();
        // SAFETY: `c_ptx` is a valid NUL-terminated PTX image; `cuModuleLoadDataEx` compiles it
        // into the current CUDA context and writes the handle to `module`.
        let code = unsafe {
            (self.api.cuModuleLoadDataEx)(
                &mut module,
                c_ptx.as_ptr().cast::<c_void>(),
                0,
                ptr::null_mut(),
                ptr::null_mut(),
            )
        };
        self.api.check(code, "cuModuleLoadDataEx").map_err(|reason| (code, reason))?;
        let owner = Rc::new(LoadedModule { api: self.api, module });
        if let Some(cache) = cache
            && !ptx.split_ascii_whitespace().any(|word| word.starts_with(".global"))
        {
            // Generated kernels receive state through arguments. Keep no
            // module declaring mutable device globals across checks.
            let mut entries = cache.borrow_mut();
            if entries.len() == MAX_MODULES {
                // An active tier can still hold a reference to an evicted module.
                entries.remove(0);
            }
            entries.push(CachedModule { ptx: ptx.into(), owner: Rc::clone(&owner) });
        }
        Ok(CudaMod { owner, _context: PhantomData })
    }

    fn launch(
        &self,
        func: CuFunction,
        grid_x: u32,
        block_x: u32,
        args: &mut [*mut c_void],
    ) -> Result<(), String> {
        if grid_x == 0 {
            return Ok(());
        }
        // SAFETY: `func` belongs to a live `CudaMod` in the active context and `args` matches
        // the kernel's exact parameter list.
        self.api.check(
            unsafe {
                (self.api.cuLaunchKernel)(
                    func,
                    grid_x,
                    1,
                    1,
                    block_x,
                    1,
                    1,
                    0,
                    ptr::null_mut(),
                    args.as_mut_ptr(),
                    ptr::null_mut(),
                )
            },
            "cuLaunchKernel",
        )
    }

    fn sync(&self) -> Result<(), String> {
        // SAFETY: synchronizes the active CUDA context created by `CudaCtx::new`.
        self.api.check(unsafe { (self.api.cuCtxSynchronize)() }, "cuCtxSynchronize")
    }
}

impl Drop for CudaCtx {
    fn drop(&mut self) {
        // Unload retained modules while their owning context is still live.
        drop(self.modules.take());
        if !self.ctx.is_null() {
            // SAFETY: `self.ctx` was created by `cuCtxCreate_v2` and is destroyed once here.
            unsafe {
                PROCESS_FAULT.observe((self.api.cuCtxDestroy_v2)(self.ctx));
            }
            self.ctx = ptr::null_mut();
        }
    }
}

#[test]
fn cuda_bindings_outlive_individual_checks() {
    let Ok(first) = CudaCtx::new() else { return };
    let api = first.api;
    first.alloc(4).unwrap().upload_pod(&37u32).unwrap();
    drop(first);
    let second = CudaCtx::new().unwrap();
    assert!(ptr::eq(api, second.api));
    let value = second.alloc_zeroed(4).unwrap().download_pod::<u32>().unwrap();
    assert_eq!(value, 0);
}

struct CudaBuf<'a> {
    api: &'a CudaApi,
    ptr: CuDevicePtr,
    len: usize,
}

impl CudaBuf<'_> {
    fn zero_all(&self) -> Result<(), String> {
        self.zero_bytes(self.len)
    }

    fn zero_bytes(&self, n: usize) -> Result<(), String> {
        let n = n.min(self.len);
        // SAFETY: `self.ptr` owns `self.len >= n` bytes of valid device memory.
        self.api.check(unsafe { (self.api.cuMemsetD8_v2)(self.ptr, 0, n) }, "cuMemsetD8")
    }

    fn upload_slice<T: Copy>(&self, data: &[T]) -> Result<(), String> {
        let bytes = mem::size_of_val(data);
        if bytes == 0 {
            return Ok(());
        }
        if bytes > self.len {
            return Err(format!("CUDA upload overflow: {bytes} > {}", self.len));
        }
        // SAFETY: `data` is readable for `bytes` bytes and `self.ptr` has `>= bytes` capacity.
        self.api.check(
            unsafe { (self.api.cuMemcpyHtoD_v2)(self.ptr, data.as_ptr().cast::<c_void>(), bytes) },
            "cuMemcpyHtoD",
        )
    }

    fn upload_pod<T: Copy>(&self, val: &T) -> Result<(), String> {
        let bytes = mem::size_of::<T>();
        if bytes > self.len {
            return Err(format!("CUDA upload_pod overflow: {bytes} > {}", self.len));
        }
        // SAFETY: `val` is a valid `Copy` POD value and `self.ptr` has `>= bytes` capacity.
        self.api.check(
            unsafe {
                (self.api.cuMemcpyHtoD_v2)(self.ptr, (val as *const T).cast::<c_void>(), bytes)
            },
            "cuMemcpyHtoD(pod)",
        )
    }

    fn download_pod<T: Copy + Default>(&self) -> Result<T, String> {
        let bytes = mem::size_of::<T>();
        if bytes > self.len {
            return Err(format!("CUDA download_pod overflow: {bytes} > {}", self.len));
        }
        let mut out = T::default();
        // SAFETY: `out` is a writable POD value of `bytes` bytes and `self.ptr` has `>= bytes`.
        self.api.check(
            unsafe {
                (self.api.cuMemcpyDtoH_v2)((&mut out as *mut T).cast::<c_void>(), self.ptr, bytes)
            },
            "cuMemcpyDtoH(pod)",
        )?;
        Ok(out)
    }

    fn copy_from_dev(&self, src: &CudaBuf<'_>, bytes: usize) -> Result<(), String> {
        if bytes == 0 {
            return Ok(());
        }
        if bytes > self.len || bytes > src.len {
            return Err("CUDA DtoD copy out of bounds".to_owned());
        }
        // SAFETY: both `self.ptr` and `src.ptr` are valid disjoint device allocations `>= bytes`.
        self.api
            .check(unsafe { (self.api.cuMemcpyDtoD_v2)(self.ptr, src.ptr, bytes) }, "cuMemcpyDtoD")
    }
}

impl Drop for CudaBuf<'_> {
    fn drop(&mut self) {
        if self.ptr != 0 {
            // SAFETY: `self.ptr` was allocated by `cuMemAlloc_v2` and is freed once here.
            unsafe {
                PROCESS_FAULT.observe((self.api.cuMemFree_v2)(self.ptr));
            }
            self.ptr = 0;
        }
    }
}

const MAX_MODULES: usize = 4;
const MAX_MODULE_PTX: usize = 2 * 1024 * 1024;

struct CachedModule {
    ptx: Box<str>,
    owner: Rc<LoadedModule>,
}

struct LoadedModule {
    api: &'static CudaApi,
    module: CuModule,
}

// The cache and active launches share ownership. A checked-out handle
// cannot outlive the context that loaded it, even after eviction.
struct CudaMod<'a> {
    owner: Rc<LoadedModule>,
    _context: PhantomData<&'a CudaCtx>,
}

impl CudaMod<'_> {
    fn func(&self, name: &str) -> Result<CuFunction, String> {
        let cname = CString::new(name).map_err(|e| format!("kernel name {name:?}: {e}"))?;
        let mut f: CuFunction = ptr::null_mut();
        // SAFETY: the owner holds a live module and cname is NUL-terminated.
        self.owner.api.check(
            unsafe {
                (self.owner.api.cuModuleGetFunction)(&mut f, self.owner.module, cname.as_ptr())
            },
            &format!("cuModuleGetFunction({name})"),
        )?;
        Ok(f)
    }
}

impl Drop for LoadedModule {
    fn drop(&mut self) {
        if !self.module.is_null() {
            // SAFETY: `self.module` was loaded by `cuModuleLoadDataEx` and is unloaded once here.
            unsafe {
                PROCESS_FAULT.observe((self.api.cuModuleUnload)(self.module));
            }
            self.module = ptr::null_mut();
        }
    }
}

// Resolve the executable itself: metadata("clang++") inspects the working
// directory, not the PATH entry that actually compiled a cached module.
// The first executable candidate is taken without running `clang++ --version`:
// opening clang and its libraries for the probe alone costs about 50 ms of a
// cold start, and a candidate that cannot compile fails with clang's error.
fn clang_candidate() -> Option<PathBuf> {
    use std::os::unix::fs::PermissionsExt;
    let path = std::env::var_os("PATH").unwrap_or_default();
    std::env::split_paths(&path)
        .chain(["/home/linuxbrew/.linuxbrew/bin", "/usr/bin", "/usr/local/bin"].map(PathBuf::from))
        .filter_map(|dir| std::path::absolute(dir.join("clang++")).ok())
        .find(|cand| {
            std::fs::metadata(cand)
                .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
        })
}

static CLANG: OnceLock<Option<PathBuf>> = OnceLock::new();

fn find_clang() -> Option<&'static Path> {
    CLANG.get_or_init(clang_candidate).as_deref()
}

fn ptx_cache_dir() -> Option<PathBuf> {
    if std::env::var_os("SPOCK_CUDA_NO_CACHE").is_some() {
        return None;
    }
    crate::compiler_cache_dir("cuda-ptx")
}

/// Minimal pure-Rust SHA-256 for collision-free PTX cache keys (zero extra crate deps).
fn sha256_hex(chunks: &[&[u8]]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let total_len: usize = chunks.iter().map(|c| c.len()).sum();
    let mut buf = Vec::with_capacity((total_len + 9).next_multiple_of(64));
    for c in chunks {
        buf.extend_from_slice(c);
    }
    buf.push(0x80);
    while (buf.len() % 64) != 56 {
        buf.push(0);
    }
    buf.extend_from_slice(&((total_len as u64) * 8).to_be_bytes());
    for block in buf.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    }
    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write;
        let _ = write!(out, "{word:08x}");
    }
    out
}

static PTX_TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

// Match CacheDir's newest-writes policy, scoped strictly to Spock's PTX files.
// Other tools and old Spock versions can share the user's cache directory.
const PTX_CACHE_KEEP: usize = 256;
const PTX_FOOTER: &str = "\n// spock-ptx-v3 ";

fn prune_ptx_cache(dir: &Path, keep: usize) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    let candidates: Vec<_> = entries
        .filter_map(|entry| {
            let entry = entry.ok()?;
            let name = entry.file_name();
            let key = name.to_str()?.strip_prefix("spock-")?.strip_suffix(".ptx")?;
            if key.len() != 64 || !key.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
                return None;
            }
            Some(entry)
        })
        .collect();
    // The common not-yet-full cache needs no per-file metadata or PTX I/O.
    if candidates.len() <= keep {
        return;
    }
    let mut files: Vec<_> = candidates
        .into_iter()
        .filter_map(|entry| {
            let meta = entry.metadata().ok()?;
            if !meta.is_file() {
                return None;
            }
            Some((meta.modified().ok()?, entry.path()))
        })
        .collect();
    if files.len() > keep {
        files.sort_unstable();
        let excess = files.len() - keep;
        for (_, path) in files.into_iter().take(excess) {
            // A matching filename alone is insufficient in a user-supplied directory.
            if read_cached_ptx(&path).is_some() {
                let _ = std::fs::remove_file(path);
            }
        }
    }
}

// A valid PTX module for a *different* model can still load successfully.
// Bind the generated bytes to the requested key, treating any mismatch as a miss.
fn ptx_checksum(path: &Path, ptx: &str) -> String {
    sha256_hex(&[path.file_name().unwrap_or_default().as_encoded_bytes(), b"\0", ptx.as_bytes()])
}

fn read_cached_ptx(path: &Path) -> Option<String> {
    let mut entry = std::fs::read_to_string(path).ok()?;
    let (ptx, checksum) = entry.rsplit_once(PTX_FOOTER)?;
    if ptx.is_empty() || ptx_checksum(path, ptx) != checksum {
        return None;
    }
    entry.truncate(ptx.len());
    Some(entry)
}

fn write_cached_ptx(path: &Path, ptx: &str) {
    let Some(dir) = path.parent() else { return };
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let seq = PTX_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp = path.with_extension(format!("ptx.tmp.{}.{seq}", std::process::id()));
    let Ok(mut file) = std::fs::File::create_new(&tmp) else { return };
    let checksum = ptx_checksum(path, ptx);
    if write!(file, "{ptx}{PTX_FOOTER}{checksum}").is_ok() && std::fs::rename(&tmp, path).is_ok() {
        prune_ptx_cache(dir, PTX_CACHE_KEEP);
    } else {
        let _ = std::fs::remove_file(tmp);
    }
}

#[test]
fn ptx_cache_binds_entries_to_keys_and_prunes_only_owned_files() {
    use std::{
        fs,
        time::{Duration, SystemTime},
    };
    let stamp = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("spock-ptx-test-{}-{stamp}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = |i: u32| dir.join(format!("spock-{i:064x}.ptx"));
    for i in 0..4 {
        write_cached_ptx(&path(i), "module");
        assert_eq!(read_cached_ptx(&path(i)).as_deref(), Some("module"));
        let time = SystemTime::UNIX_EPOCH + Duration::from_secs(u64::from(i) + 1);
        fs::File::options().write(true).open(path(i)).unwrap().set_modified(time).unwrap();
    }
    fs::copy(path(0), path(4)).unwrap();
    assert_eq!(read_cached_ptx(&path(4)), None);
    write_cached_ptx(&path(4), "module");
    let changed = fs::read_to_string(path(4)).unwrap().replace("module", "edited");
    fs::write(path(4), changed).unwrap();
    assert_eq!(read_cached_ptx(&path(4)), None);
    fs::remove_file(path(4)).unwrap();

    let unrelated = [
        dir.join(format!("{:064x}.ptx", 1)),
        dir.join("spock-other.ptx"),
        path(8).with_extension("ptx.tmp.1"),
        path(9),
    ];
    for file in &unrelated {
        fs::write(file, "keep").unwrap();
        fs::File::options()
            .write(true)
            .open(file)
            .unwrap()
            .set_modified(SystemTime::UNIX_EPOCH)
            .unwrap();
    }
    std::os::unix::fs::symlink(&unrelated[0], path(5)).unwrap();
    fs::create_dir(path(6)).unwrap();
    prune_ptx_cache(&dir, 2);
    assert!(!path(0).exists() && !path(1).exists());
    assert!(path(2).exists() && path(3).exists());
    assert!(path(5).is_symlink() && path(6).is_dir());
    for file in unrelated {
        assert_eq!(fs::read_to_string(file).unwrap(), "keep");
    }
    fs::remove_dir_all(dir).unwrap();
}

fn ptx_cache_path(dir: &Path, clang: &Path, arch: &str, opt: &str, src: &str) -> Option<PathBuf> {
    use std::os::unix::fs::PermissionsExt;
    let meta = std::fs::metadata(clang).ok()?;
    if !meta.is_file() || meta.permissions().mode() & 0o111 == 0 {
        return None;
    }
    let mt = meta.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?.as_nanos();
    let clang_meta = format!("{}:{mt}", meta.len());
    let key = sha256_hex(&[
        b"spock-ptx-v2\0",
        clang.as_os_str().as_encoded_bytes(),
        b"\0",
        arch.as_bytes(),
        b"\0",
        opt.as_bytes(),
        b"\0",
        clang_meta.as_bytes(),
        b"\0",
        src.as_bytes(),
    ]);
    Some(dir.join(format!("spock-{key}.ptx")))
}

#[test]
fn cached_ptx_skips_compiler_probe() {
    use std::os::unix::fs::PermissionsExt;
    // The compiler selection is process-wide. Give the test its own PATH and
    // a fresh OnceLock even if other tests have already compiled a kernel.
    const CHILD: &str = "SPOCK_TEST_PTX_PROBE";
    if std::env::var_os(CHILD).is_none() {
        let dir = std::env::temp_dir().join(format!("spock-probe-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let clang = dir.join("clang++");
        std::fs::write(&clang, "#!/bin/sh\necho ran >> probes\n").unwrap();
        std::fs::set_permissions(&clang, std::fs::Permissions::from_mode(0o755)).unwrap();
        let status = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "cuda_rt::cached_ptx_skips_compiler_probe"])
            .env(CHILD, "1")
            .env("PATH", &dir)
            .env("SPOCK_CUDA_OPT", "-O2")
            .current_dir(&dir)
            .status()
            .unwrap();
        let probes = std::fs::read_to_string(dir.join("probes")).ok();
        std::fs::remove_dir_all(dir).unwrap();
        assert!(status.success());
        // A cache hit never runs clang. A miss runs it once, without a
        // separate `--version` probe first.
        assert_eq!(probes.as_deref(), Some("ran\n"));
        return;
    }
    let dir = PathBuf::from(std::env::var_os("PATH").unwrap());
    let clang = dir.join("clang++");
    let path = ptx_cache_path(&dir, &clang, "sm_75", "-O2", "test").unwrap();
    write_cached_ptx(&path, "cached image");
    let deadline = Instant::now() + std::time::Duration::from_secs(10);
    let hit = compile_cuda_to_ptx("test", 7, 5, deadline, Some(dir.clone()), true).unwrap();
    assert_eq!(hit, ("cached image".to_owned(), Some(path), true));
    assert!(CLANG.get().is_none());
    assert!(!dir.join("probes").exists());
    assert_eq!(find_clang(), Some(clang.as_path()));
    assert!(!dir.join("probes").exists());
    // A miss invokes the compiler once, with no `--version` probe first.
    let miss = compile_cuda_to_ptx("other", 7, 5, deadline, Some(dir.clone()), false).unwrap();
    assert_eq!((miss.0.as_str(), miss.2), ("", false));
    assert_eq!(std::fs::read_to_string(dir.join("probes")).unwrap(), "ran\n");
}

type PtxImage = (String, Option<PathBuf>, bool);

fn compile_cuda_to_ptx(
    src: &str,
    sm_major: i32,
    sm_minor: i32,
    deadline: Instant,
    cache_dir: Option<PathBuf>,
    allow_cache: bool,
) -> Result<PtxImage, String> {
    if src.len() > crate::msl::MAX_SOURCE_BYTES {
        return Err(format!(
            "generated CUDA ({} bytes) exceeds GPU compile cap of {} bytes",
            src.len(),
            crate::msl::MAX_SOURCE_BYTES
        ));
    }
    let arch = format!("sm_{sm_major}{sm_minor}");
    // -O1 compiles about a quarter faster than -O2 and the kernels run the
    // same (measured on sm_75, RFD0010); override with SPOCK_CUDA_OPT.
    let opt_flag = std::env::var("SPOCK_CUDA_OPT").unwrap_or_else(|_| "-O1".to_owned());

    // A cache hit proves only that we have this image; do not even resolve
    // the compiler for it.
    static FIRST: OnceLock<Option<PathBuf>> = OnceLock::new();
    let first = if allow_cache && cache_dir.is_some() && CLANG.get().is_none() {
        FIRST.get_or_init(clang_candidate).as_deref()
    } else {
        None
    };
    let key = |path: &Path| {
        let dir = cache_dir.as_deref()?;
        ptx_cache_path(dir, path, &arch, &opt_flag, src)
    };
    let first_path = first.and_then(key);
    if let Some(path) = &first_path
        && let Some(cached) = read_cached_ptx(path)
    {
        return Ok((cached, first_path, true));
    }

    let Some(clang) = find_clang() else {
        return Err("clang++ not found for CUDA->PTX compilation".to_owned());
    };
    // The executable can change while it runs. Bind a new image to its
    // metadata at compile time.
    let cache_path = key(clang);
    if allow_cache
        && cache_path != first_path
        && let Some(cached) = cache_path.as_deref().and_then(read_cached_ptx)
    {
        return Ok((cached, cache_path, true));
    }

    let mut child = Command::new(clang)
        .args([
            "-x",
            "cuda",
            "--cuda-device-only",
            "-nocudainc",
            "-nocudalib",
            &format!("--cuda-gpu-arch={arch}"),
            &opt_flag,
            "-S",
            "-",
            "-o",
            "-",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn {}: {e}", clang.display()))?;

    let src_owned = src.to_owned();
    if let Some(mut stdin) = child.stdin.take() {
        std::thread::spawn(move || {
            let _ = stdin.write_all(src_owned.as_bytes());
        });
    }
    let mut stdout = child.stdout.take().ok_or("missing clang++ stdout")?;
    let mut stderr = child.stderr.take().ok_or("missing clang++ stderr")?;
    let out_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = std::io::Read::read_to_end(&mut stdout, &mut buf);
        buf
    });
    let err_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = std::io::Read::read_to_end(&mut stderr, &mut buf);
        buf
    });

    // Poll until exit or deadline; on timeout, kill & reap `clang++` so no orphan keeps running.
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                    return Err(format!(
                        "CUDA->PTX compile exceeded {COMPILE_DEADLINE_SECS}s compile budget"
                    ));
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("failed waiting on {}: {e}", clang.display()));
            }
        }
    };
    let out_bytes = out_handle.join().unwrap_or_default();
    let err_bytes = err_handle.join().unwrap_or_default();
    if !status.success() {
        let err = String::from_utf8_lossy(&err_bytes);
        return Err(format!(
            "CUDA->PTX compile failed ({arch}): {}",
            err.chars().take(600).collect::<String>()
        ));
    }
    let ptx = String::from_utf8(out_bytes).map_err(|e| format!("non-UTF8 PTX: {e}"))?;
    if let Some(ref path) = cache_path {
        write_cached_ptx(path, &ptx);
    }
    Ok((ptx, cache_path, false))
}

/// Compiles CUDA source to PTX and loads it into `ctx`, deducting only compile+ptxas duration
/// from `budget` (never BFS wall time) and self-healing corrupt cached PTX entries once.
fn compile_and_load<'a>(
    ctx: &'a CudaCtx,
    src: &str,
    budget: &mut std::time::Duration,
) -> Result<(CudaMod<'a>, f64, f64, usize), String> {
    load_or_compile(ctx, src, budget, None)
}

fn load_or_compile<'a>(
    ctx: &'a CudaCtx,
    src: &str,
    budget: &mut std::time::Duration,
    prepared: Option<(PtxImage, std::time::Duration)>,
) -> Result<(CudaMod<'a>, f64, f64, usize), String> {
    if budget.is_zero() {
        return Err(format!("CUDA JIT exceeded {COMPILE_DEADLINE_SECS}s compile budget"));
    }
    let start = Instant::now();
    let deadline = start + *budget;
    let prior_clang = prepared.as_ref().map_or(std::time::Duration::ZERO, |(_, clang)| *clang);
    let (ptx, cache_path, from_cache) = match prepared {
        Some((image, _)) => image,
        None => {
            compile_cuda_to_ptx(src, ctx.sm_major, ctx.sm_minor, deadline, ptx_cache_dir(), true)?
        }
    };
    // A prepared image compiled before `start`, while the context was created.
    let mut clang_dur = if prior_clang.is_zero() { start.elapsed() } else { prior_clang };
    if Instant::now() >= deadline {
        return Err(format!(
            "CUDA JIT exceeded {COMPILE_DEADLINE_SECS}s compile budget before ptxas"
        ));
    }
    let (module, ptx_len) = match ctx.load_ptx(&ptx, cache_path.is_some()) {
        Ok(m) => (m, ptx.len()),
        Err((code, _)) if from_cache && rejected_image(code) => {
            if let Some(ref path) = cache_path {
                let _ = std::fs::remove_file(path);
            }
            let retry = Instant::now();
            if retry >= deadline {
                return Err(format!("CUDA JIT exceeded {COMPILE_DEADLINE_SECS}s compile budget"));
            }
            let (fresh_ptx, fresh_path, _) = compile_cuda_to_ptx(
                src,
                ctx.sm_major,
                ctx.sm_minor,
                deadline,
                ptx_cache_dir(),
                false,
            )?;
            clang_dur += retry.elapsed();
            if Instant::now() >= deadline {
                return Err(format!(
                    "CUDA JIT exceeded {COMPILE_DEADLINE_SECS}s compile budget before ptxas"
                ));
            }
            (
                ctx.load_ptx(&fresh_ptx, fresh_path.is_some()).map_err(|(_, reason)| reason)?,
                fresh_ptx.len(),
            )
        }
        Err((_, reason)) => return Err(reason),
    };
    // A failed load and a fresh compile share one deadline. Debit the
    // elapsed interval once, including the retry in the clang timing only.
    let elapsed = start.elapsed() + prior_clang;
    *budget = budget.saturating_sub(elapsed);
    let clang_ms = clang_dur.as_secs_f64() * 1000.0;
    let ptxas_ms = elapsed.saturating_sub(clang_dur).as_secs_f64() * 1000.0;
    Ok((module, clang_ms, ptxas_ms, ptx_len))
}

#[inline]
fn checked_u32(val: usize, what: &str) -> Result<u32, String> {
    u32::try_from(val).map_err(|_| format!("{what} ({val}) exceeds u32::MAX"))
}

#[inline]
fn quot32_disp_bits(total_bits: u32, table_k: u32) -> u32 {
    let b = total_bits.max(16);
    let q = b.saturating_sub(table_k);
    (32u32.saturating_sub(q)).clamp(6, 12)
}

#[inline]
fn biject_b_cpu(lo: u32, hi: u32, total_bits: u32) -> u64 {
    let b = total_bits.max(16);
    let mask = if b >= 64 { u64::MAX } else { (1u64 << b) - 1 };
    let s1 = b / 2;
    let s2 = b.div_ceil(3);
    let mut x = (u64::from(lo) | (u64::from(hi) << 32)) & mask;
    x = (x ^ (x >> s1)) & mask;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9) & mask;
    x = (x ^ (x >> s2)) & mask;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb) & mask;
    x = (x ^ (x >> s1)) & mask;
    x.wrapping_add(0x9e37_79b9_7f4a_7c15) & mask
}

#[inline]
fn hash_u2_cpu(lo: u32, hi: u32) -> u32 {
    let mut x = u64::from(lo) | (u64::from(hi) << 32);
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^= x >> 31;
    x as u32
}

#[inline]
fn hash_state_cpu(words: &[u32]) -> u32 {
    let mut h: u64 = 0x9e37_79b9_7f4a_7c15;
    for &word in words {
        h ^= u64::from(word)
            .wrapping_add(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(h << 6)
            .wrapping_add(h >> 2);
    }
    h ^= h >> 30;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 27;
    h = h.wrapping_mul(0x94d0_49bb_1331_11eb);
    h ^= h >> 31;
    h as u32
}

fn decode_fault(prog: &PackedProgram, st: StatusWords, depth: u32) -> Option<PackedOutcome> {
    match st.fault_kind {
        0 => None,
        1 => {
            if (st.fault_id & 0x8000_0000) != 0 {
                let idx = (st.fault_id & 0x7FFF_FFFF) as usize;
                let name = prog
                    .layout
                    .fields
                    .get(idx)
                    .map(|f| f.name.clone())
                    .unwrap_or_else(|| "State".to_owned());
                Some(PackedOutcome::InvariantViolated { name, depth: depth + 1 })
            } else {
                let name = prog
                    .invariants
                    .get(st.fault_id as usize)
                    .map(|(n, _)| n.clone())
                    .unwrap_or_else(|| "invariant".to_owned());
                Some(PackedOutcome::InvariantViolated { name, depth: depth + 1 })
            }
        }
        2 => {
            let name = prog
                .step_properties
                .get(st.fault_id as usize)
                .map(|(n, _)| n.clone())
                .unwrap_or_else(|| "step_property".to_owned());
            Some(PackedOutcome::StepPropertyViolated { name, depth: depth + 1 })
        }
        3 => Some(PackedOutcome::Deadlock { depth }),
        4 => Some(PackedOutcome::IntOverflow),
        8 => Some(PackedOutcome::SeqOverflow),
        9 => Some(PackedOutcome::SetDomainExceeded),
        10 => Some(PackedOutcome::LoopBudgetExceeded),
        _ => Some(PackedOutcome::EvalError),
    }
}

// The narrow kernel uses one warp. Each flat action emits at most one
// candidate per parent, so there can be at most WIDTH candidates and wins.
// All five scratch buffers and both frontiers start with >= 65,536 slots.
#[derive(Default)]
struct NarrowBatch {
    streak: usize,
    kernel: Option<CuFunction>,
    work_limit: Option<usize>,
}

impl NarrowBatch {
    const WIDTH: usize = 32;

    #[allow(clippy::too_many_arguments)]
    fn run(
        &mut self,
        ctx: &CudaCtx,
        module: &CudaMod<'_>,
        prog: &PackedProgram,
        status: &CudaBuf<'_>,
        mut pointers: [CuDevicePtr; 7],
        mut params: ParamsWords,
        limit: usize,
        seen_count: usize,
        frontier_len: usize,
    ) -> Result<Option<StatusWords>, String> {
        let mut max_frontier = (Self::WIDTH / prog.actions.len().max(1)) as u32;
        if frontier_len > max_frontier as usize {
            self.streak = 0;
            return Ok(None);
        }
        self.streak += 1;
        if self.streak < 8 {
            return Ok(None);
        }
        let work = *self.work_limit.get_or_insert_with(|| crate::lower::batch_work_limit(prog));
        let capacity = limit.saturating_sub(seen_count) / Self::WIDTH;
        let mut steps = capacity.min(work).min(16 << (self.streak - 8).min(3)) as u32;
        if steps < 2 {
            return Ok(None);
        }
        let kernel = match self.kernel {
            Some(f) => f,
            None => *self.kernel.insert(module.func("narrow_levels")?),
        };
        params.frontier_len = frontier_len as u32;
        params.seen_count = checked_u32(seen_count, "cuda narrow seen count")?;
        params.cand_cap = Self::WIDTH as u32;
        params.slice_cap = Self::WIDTH as u32;
        status.upload_pod(&StatusWords::default())?;
        let mut st = status.ptr;
        let mut args = [ptr::null_mut(); 11];
        for (arg, p) in args.iter_mut().zip(&mut pointers) {
            *arg = ptr::from_mut(p).cast();
        }
        args[7] = ptr::from_mut(&mut st).cast();
        args[8] = ptr::from_mut(&mut params).cast();
        args[9] = ptr::from_mut(&mut steps).cast();
        args[10] = ptr::from_mut(&mut max_frontier).cast();
        ctx.launch(kernel, 1, Self::WIDTH as u32, &mut args)?;
        ctx.sync()?;
        Ok(Some(status.download_pod()?))
    }
}

/// Runs `prog` on the default NVIDIA CUDA GPU via `libcuda.so.1`.
pub fn run_cuda(
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
) -> Result<(PackedOutcome, GpuStats), String> {
    run_cuda_init(
        &CudaCtx::new()?,
        prog,
        &crate::Initial::Rows(init_packed.into()),
        init_generated,
        max_distinct,
        None,
    )
}

/// A prewarmed, private CUDA context for one dedicated worker thread.
/// Create, use and drop it on that thread. The raw context handle keeps
/// the session from being sent to or shared with other threads.
pub struct CudaSession {
    context: CheckContext,
}

impl CudaSession {
    /// Probe the driver and device. The context is created on the first check
    /// (or by [`CudaSession::ensure_context`]), so its creation can overlap the
    /// first `clang++` compile.
    pub fn new() -> Result<Self, String> {
        let device = CudaDevice::probe()?;
        check_process()?;
        Ok(Self { context: CheckContext { ctx: None, device: Some(device), resident: true } })
    }

    /// Create the worker's context now, without running a check.
    pub fn ensure_context(&mut self) -> Result<(), String> {
        if self.context.ctx.is_some() {
            return Ok(());
        }
        let ctx = self.context.open()?;
        self.context.ctx = Some(ctx);
        Ok(())
    }

    /// Run a complete check with fresh buffers and search state.
    /// Passing None bypasses both the disk PTX cache and module reuse.
    pub fn check(
        &mut self,
        program: &spock_ir::Program,
        options: &spock_engine::Options,
        cache_root: Option<&Path>,
    ) -> Result<crate::GpuCheckResult, String> {
        if !self.healthy() {
            return Err("CUDA session is no longer usable".into());
        }
        let _cache = crate::CacheScope::enter(cache_root);
        crate::check_with_context(
            program,
            options,
            crate::GpuOptions::default(),
            crate::Backend::Auto,
            &mut self.context,
        )
    }

    /// Retire this worker after a failed dispatch or a process-wide fault.
    /// An ineligible model can return before dispatch and leave it healthy.
    pub fn healthy(&self) -> bool {
        (self.context.ctx.is_some() || self.context.device.is_some()) && check_process().is_ok()
    }
}

// Ordinary checks acquire a context lazily and keep it only for layout
// retries. A resident worker also keeps it between completed checks.
#[derive(Default)]
pub(super) struct CheckContext {
    ctx: Option<CudaCtx>,
    // A resident worker's probed device, until its first context is created.
    device: Option<CudaDevice>,
    resident: bool,
}

impl CheckContext {
    /// Take the context, creating it on this thread when none is held yet.
    fn open(&mut self) -> Result<CudaCtx, String> {
        if let Some(ctx) = self.ctx.take() {
            check_process()?;
            return Ok(ctx);
        }
        if self.resident {
            let device =
                self.device.take().ok_or_else(|| "CUDA session is no longer usable".to_owned())?;
            let mut ctx = device.create()?;
            ctx.modules = Some(RefCell::default());
            return Ok(ctx);
        }
        CudaCtx::new()
    }

    pub(super) fn run(
        &mut self,
        prog: &PackedProgram,
        init_packed: &crate::Initial<'_>,
        init_generated: u64,
        max_distinct: Option<u64>,
    ) -> Result<(PackedOutcome, GpuStats), String> {
        if self.ctx.is_some() {
            return self.attempt(|ctx| {
                run_cuda_init(ctx, prog, init_packed, init_generated, max_distinct, None)
            });
        }
        // The driver's first context costs ~170 ms and the first `clang++`
        // compile ~240 ms; neither needs the other, so run them together.
        let device = match self.device.take() {
            Some(device) => device,
            None if self.resident => return Err("CUDA session is no longer usable".into()),
            None => CudaDevice::probe()?,
        };
        let source = first_module_source(prog)?;
        let (major, minor) = (device.sm_major, device.sm_minor);
        let cache = ptx_cache_dir();
        let deadline = Instant::now() + std::time::Duration::from_secs(COMPILE_DEADLINE_SECS);
        let (ctx, prepared) = std::thread::scope(|scope| {
            let compile = std::thread::Builder::new()
                .name("spock-cuda-ptx".into())
                .spawn_scoped(scope, move || {
                    let start = Instant::now();
                    let image = compile_cuda_to_ptx(&source, major, minor, deadline, cache, true);
                    (image, start.elapsed())
                })
                .ok();
            let ctx = device.create();
            let prepared = compile
                .and_then(|handle| handle.join().ok())
                .and_then(|(image, clang)| image.ok().map(|image| (image, clang)));
            (ctx, prepared)
        });
        let mut ctx = ctx?;
        if self.resident {
            ctx.modules = Some(RefCell::default());
        }
        self.ctx = Some(ctx);
        self.attempt(move |ctx| {
            run_cuda_init(ctx, prog, init_packed, init_generated, max_distinct, prepared)
        })
    }

    fn attempt(
        &mut self,
        run: impl FnOnce(&CudaCtx) -> Result<(PackedOutcome, GpuStats), String>,
    ) -> Result<(PackedOutcome, GpuStats), String> {
        // Take ownership until the attempt completes. An error or panic
        // drops the context instead of handing it to the next request.
        let ctx = self.open()?;
        if self.resident {
            let mut current = ptr::null_mut();
            // SAFETY: current is a valid out-pointer on the owning thread.
            ctx.api.check(unsafe { (ctx.api.cuCtxGetCurrent)(&mut current) }, "cuCtxGetCurrent")?;
            if current != ctx.ctx {
                return Err("CUDA worker's private context is no longer current".into());
            }
        }
        let result = run(&ctx)?;
        if self.resident {
            // All request-local handles and buffers have now been dropped.
            // Surface asynchronous failures before permitting another check.
            check_process()?;
            ctx.sync()?;
        }
        if self.resident
            || matches!(result.0, PackedOutcome::IntOverflow | PackedOutcome::SeqOverflow)
        {
            self.ctx = Some(ctx);
        }
        Ok(result)
    }
}

#[test]
#[ignore = "requires an NVIDIA GPU"]
fn only_layout_retries_keep_the_cuda_context() {
    let mut retry = CheckContext::default();
    let mut original = ptr::null_mut();
    retry
        .attempt(|ctx| {
            original = ctx.ctx;
            Ok((PackedOutcome::IntOverflow, GpuStats::default()))
        })
        .unwrap();
    retry
        .attempt(|ctx| {
            assert_eq!(ctx.ctx, original);
            ctx.alloc(4)?.upload_pod(&37u32)?;
            Ok((PackedOutcome::SeqOverflow, GpuStats::default()))
        })
        .unwrap();
    retry
        .attempt(|ctx| {
            assert_eq!(ctx.ctx, original);
            Ok((PackedOutcome::EvalError, GpuStats::default()))
        })
        .unwrap();
    assert!(retry.ctx.is_none());
    assert!(retry.attempt(|_| Err("driver failure".to_owned())).is_err());
    assert!(retry.ctx.is_none());
}

#[test]
#[ignore = "requires an NVIDIA GPU"]
fn first_check_overlaps_context_creation_with_compilation() {
    use crate::GpuCheckResult;
    use spock_engine::{Options, Outcome};

    let source = "struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State {
                require self.x < 3;
                Self { ..self, x: self.x + 1 }
            }
        }
        model pass { init = State::init; next = State::next; deadlock = false; }";
    let model = spock_types::load("overlap.spock", source, Some("pass"))
        .unwrap_or_else(|d| panic!("{}", d.render("overlap.spock", source)));
    let options = Options { workers: 1, coi: false, por: false, ..Options::default() };
    let mut session = CudaSession::new().unwrap();
    // The worker holds a probed device, not a context, until its first check.
    assert!(session.context.ctx.is_none());
    assert!(session.context.device.is_some());
    let GpuCheckResult::Checked { report, stats, .. } =
        session.check(&model, &options, None).unwrap()
    else {
        panic!("expected a CUDA check")
    };
    assert!(matches!(report.outcome, Outcome::Ok));
    assert_eq!((report.distinct, report.generated), (4, 4));
    assert!(stats.compile_ms > 0.0);
    assert!(session.context.ctx.is_some());
    // A later check reuses the same context and module cache.
    let GpuCheckResult::Checked { stats: second, .. } =
        session.check(&model, &options, None).unwrap()
    else {
        panic!("expected a CUDA check")
    };
    assert!(second.compile_ms <= stats.compile_ms);
}

#[test]
#[ignore = "requires an NVIDIA GPU"]
fn resident_checks_keep_only_the_context() {
    use crate::GpuCheckResult;
    use spock_engine::{Options, Outcome};

    let source = "struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State {
                require self.x < 9;
                Self { ..self, x: self.x + 1 }
            }
            fn small(self) -> Bool { self.x < 3 }
        }
        model pass { init = State::init; next = State::next; deadlock = false; }
        model fail { init = State::init; next = State::next; invariants = [State::small]; }";
    let load = |name| {
        spock_types::load("session.spock", source, Some(name))
            .unwrap_or_else(|d| panic!("{}", d.render("session.spock", source)))
    };
    let pass = load("pass");
    let fail = load("fail");
    let options = Options { workers: 1, coi: false, por: false, ..Options::default() };
    let mut session = CudaSession::new().unwrap();
    session.ensure_context().unwrap();
    let original = session.context.ctx.as_ref().unwrap().ctx;
    let limited = Options { max_generated: Some(1), ..options };
    assert!(matches!(session.check(&pass, &limited, None).unwrap(), GpuCheckResult::Ineligible(_)));
    for (model, replay) in [(&pass, false), (&fail, true), (&pass, false)] {
        let result = session.check(model, &options, None).unwrap();
        let GpuCheckResult::Checked { report, replayed_on_cpu, .. } = result else {
            panic!("expected a CUDA check: {result:?}")
        };
        assert_eq!(replayed_on_cpu, replay);
        assert!(report.unchecked.is_empty());
        if replay {
            assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }));
        } else {
            assert!(matches!(report.outcome, Outcome::Ok));
            assert_eq!((report.distinct, report.generated, report.depth), (10, 10, 10));
        }
        assert!(session.healthy());
        assert_eq!(session.context.ctx.as_ref().unwrap().ctx, original);
    }
}

#[test]
#[ignore = "requires an NVIDIA GPU"]
fn resident_modules_match_exact_images_and_respect_cache_policy() {
    let image = |n: usize| {
        format!(
            ".version 6.4\n.target sm_75\n.address_size 64\n.visible .entry probe{n}() {{ ret; }}\n"
        )
    };
    let mut session = CudaSession::new().unwrap();
    session.ensure_context().unwrap();
    let ctx = session.context.ctx.as_ref().unwrap();
    let first = ctx.load_ptx(&image(0), true).unwrap();
    let hit = ctx.load_ptx(&image(0), true).unwrap();
    assert!(Rc::ptr_eq(&first.owner, &hit.owner));
    let uncached = ctx.load_ptx(&image(0), false).unwrap();
    assert!(!Rc::ptr_eq(&first.owner, &uncached.owner));
    let mutable = format!("{}\n.global .u32 counter;\n", image(20));
    let a = ctx.load_ptx(&mutable, true).unwrap();
    let b = ctx.load_ptx(&mutable, true).unwrap();
    assert!(!Rc::ptr_eq(&a.owner, &b.owner));
    for n in 1..=MAX_MODULES {
        let other = ctx.load_ptx(&image(n), true).unwrap();
        assert!(!Rc::ptr_eq(&first.owner, &other.owner));
    }
    assert_eq!(ctx.modules.as_ref().unwrap().borrow().len(), MAX_MODULES);
    // The original handle remains usable after eviction.
    first.func("probe0").unwrap();
    let fresh = ctx.load_ptx(&image(0), true).unwrap();
    assert!(!Rc::ptr_eq(&first.owner, &fresh.owner));
}

#[test]
#[ignore = "requires an NVIDIA GPU"]
fn failed_resident_dispatch_retires_the_session() {
    let mut session = CudaSession::new().unwrap();
    assert!(session.context.attempt(|_| Err("driver failure".into())).is_err());
    assert!(!session.healthy());
    assert!(session.context.attempt(|_| panic!("must not recreate the context")).is_err());
}

/// The first module [`run_cuda_init`] compiles for `prog`.
fn first_module_source(prog: &PackedProgram) -> Result<String, String> {
    if prog.liveness.is_some() { live::recording_source(prog) } else { Ok(emit_cuda(prog)?) }
}

fn run_cuda_init(
    ctx: &CudaCtx,
    prog: &PackedProgram,
    init_packed: &crate::Initial<'_>,
    init_generated: u64,
    max_distinct: Option<u64>,
    prepared: Option<(PtxImage, std::time::Duration)>,
) -> Result<(PackedOutcome, GpuStats), String> {
    let t_compile = Instant::now();
    let prior_clang = prepared.as_ref().map_or(std::time::Duration::ZERO, |(_, clang)| *clang);
    // Cumulative compile-only budget across tiers (never counts BFS wall time: P2-AQ).
    let mut compile_budget = std::time::Duration::from_secs(COMPILE_DEADLINE_SECS);
    if prog.liveness.is_some() {
        if max_distinct.is_some() {
            return Err("max_distinct with liveness falls back to CPU".to_owned());
        }
        return live::run(ctx, prog, init_packed, init_generated, &mut compile_budget, prepared);
    }
    let init_packed = init_packed.rows()?;
    let src = emit_cuda(prog)?;
    let (module, clang_ms, ptxas_ms, ptx_len) =
        load_or_compile(ctx, &src, &mut compile_budget, prepared)?;
    let compile_ms = (t_compile.elapsed() + prior_clang).as_secs_f64() * 1000.0;
    if std::env::var_os("SPOCK_CUDA_DEBUG").is_some() {
        eprintln!(
            "[cuda_rt] clang={clang_ms:.1}ms ptxas={ptxas_ms:.1}ms ptx={}KB sm={}.{} SMs={} L2={}KB free={}MB",
            ptx_len / 1024,
            ctx.sm_major,
            ctx.sm_minor,
            ctx.sm_count,
            ctx.l2_bytes / 1024,
            ctx.free_mem() >> 20,
        );
    }

    if prog.layout.total_bits <= 52 {
        if let Some(res) =
            run_quot32(ctx, &module, prog, init_packed, init_generated, max_distinct, compile_ms)?
        {
            return Ok(res);
        }
        let t2 = Instant::now();
        let src2 = emit_cuda_inline63(prog)?;
        let (mod2, _, _, _) = compile_and_load(ctx, &src2, &mut compile_budget)?;
        let c2 = compile_ms + t2.elapsed().as_secs_f64() * 1000.0;
        if let Some(res) =
            run_inline63(ctx, &mod2, prog, init_packed, init_generated, max_distinct, c2)?
        {
            return Ok(res);
        }
        let t3 = Instant::now();
        let src3 = emit_cuda_slab(prog)?;
        let (mod3, _, _, _) = compile_and_load(ctx, &src3, &mut compile_budget)?;
        let c3 = c2 + t3.elapsed().as_secs_f64() * 1000.0;
        return run_slab(ctx, &mod3, prog, init_packed, init_generated, max_distinct, c3);
    }
    if prog.layout.total_bits <= 63 {
        if let Some(res) =
            run_inline63(ctx, &module, prog, init_packed, init_generated, max_distinct, compile_ms)?
        {
            return Ok(res);
        }
        let t3 = Instant::now();
        let src3 = emit_cuda_slab(prog)?;
        let (mod3, _, _, _) = compile_and_load(ctx, &src3, &mut compile_budget)?;
        let c3 = compile_ms + t3.elapsed().as_secs_f64() * 1000.0;
        return run_slab(ctx, &mod3, prog, init_packed, init_generated, max_distinct, c3);
    }
    run_slab(ctx, &module, prog, init_packed, init_generated, max_distinct, compile_ms)
}

#[allow(clippy::too_many_arguments)]
fn run_quot32(
    ctx: &CudaCtx,
    module: &CudaMod<'_>,
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
    compile_ms: f64,
) -> Result<Option<(PackedOutcome, GpuStats)>, String> {
    let (quot_part_k, tgs_per_part) = ctx.l2_part_params(4);

    let f_step = module.func("expand_and_insert")?;
    let f_rehash = module.func("rehash_table")?;

    let t_bfs = Instant::now();
    let w = prog.layout.words;
    let total_bits = prog.layout.total_bits;
    let k_min = total_bits.saturating_sub(26).max(16);
    let init_k =
        (init_packed.len().saturating_mul(4)).max(1 << k_min).next_power_of_two().trailing_zeros();
    let mut table_k: u32 = init_k.max(k_min);
    if table_k >= 32 {
        return Ok(None);
    }
    let mut table_cap: usize = 1usize << table_k;
    let mut part_k: u32 = table_k.min(quot_part_k);
    let mut part_mask: u32 = (1u32 << part_k) - 1;
    let mut disp_bits = quot32_disp_bits(total_bits, table_k);

    let mut host_table = vec![0u32; table_cap];
    let mut host_front: Vec<u64> = Vec::with_capacity(init_packed.len());
    let mut seen_count: usize = 0;
    for st in init_packed {
        let lo = st[0];
        let hi = if w > 1 { st[1] } else { 0 };
        let h = biject_b_cpu(lo, hi, total_bits);
        let home = (h as usize) & (table_cap - 1);
        let pbase = home & !(part_mask as usize);
        let lhome = home & (part_mask as usize);
        let max_disp = (1u32 << disp_bits) - 1;
        let qshift = ((h >> table_k) as u32) << disp_bits;
        let mut placed = false;
        for d in 0..max_disp {
            let slot = pbase | ((lhome + d as usize) & (part_mask as usize));
            let entry = qshift | (d + 1);
            let cur = host_table[slot];
            if cur == entry {
                placed = true;
                break;
            }
            if cur == 0 {
                host_table[slot] = entry;
                host_front.push(u64::from(lo) | (u64::from(hi) << 32));
                seen_count += 1;
                placed = true;
                break;
            }
        }
        if !placed {
            return Ok(None);
        }
    }

    let front_cap = seen_count.saturating_mul(4).max(1 << 18);
    let mut seen_table = ctx.alloc(table_cap * 4)?;
    seen_table.upload_slice(&host_table)?;
    drop(host_table);
    let mut frontier_a = ctx.alloc(front_cap * 8)?;
    frontier_a.upload_slice(&host_front)?;
    drop(host_front);
    let mut frontier_b = ctx.alloc(front_cap * 8)?;
    let status_buf = ctx.alloc_zeroed(mem::size_of::<StatusWords>())?;
    let mut scatter_buf: Option<CudaBuf<'_>> = None;
    let mut bucket_counts_buf: Option<CudaBuf<'_>> = None;
    let mut scatter_slots: usize =
        (ctx.free_mem() / 16 / 8).clamp(1 << 22, 1 << 26).next_power_of_two();

    let mut frontier_len = seen_count;
    let mut generated = init_generated;
    let mut depth: u32 = u32::from(frontier_len > 0);
    let mut growth_ratio: f64 = 3.0;
    let mut avg_fanout: f64 = prog.actions.len().clamp(2, 12) as f64;
    let mut stats = GpuStats {
        compile_ms,
        state_words: w,
        flat_actions: prog.actions.len(),
        table_cap,
        max_tg_expand: BLOCK_THREADS as usize,
        ..GpuStats::default()
    };

    if let Some(max) = max_distinct
        && seen_count as u64 > max
    {
        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
        return Ok(Some((
            PackedOutcome::MaxDistinctExceeded { distinct: seen_count as u64, generated, depth },
            stats,
        )));
    }

    let mut narrow = NarrowBatch::default();
    while frontier_len > 0 {
        stats.levels += 1;
        if max_distinct.is_none()
            && let Some(st) = narrow.run(
                ctx,
                module,
                prog,
                &status_buf,
                [frontier_a.ptr, frontier_b.ptr, seen_table.ptr, 0, 0, 0, 0],
                ParamsWords {
                    table_mask: (table_cap - 1) as u32,
                    part_mask,
                    table_k,
                    disp_bits,
                    ..ParamsWords::default()
                },
                table_cap * 58 / 100,
                seen_count,
                frontier_len,
            )?
        {
            // The kernel returns only completed levels, so a fault refers to
            // the frontier at the same depth as in the one-level path.
            depth += st.next_count;
            if matches!(st.fault_kind, 6 | 7) {
                return Ok(None);
            }
            if let Some(out) = decode_fault(prog, st, depth) {
                stats.table_cap = table_cap;
                stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                return Ok(Some((out, stats)));
            }
            if st.next_count % 2 != 0 {
                mem::swap(&mut frontier_a, &mut frontier_b);
            }
            generated += (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
            seen_count += st.batch_wins as usize;
            frontier_len = st.batch_flen as usize;
            continue;
        }

        let est_new = ((frontier_len as f64) * growth_ratio).ceil() as usize;
        let max_possible = frontier_len.saturating_mul(prog.actions.len().max(1));
        let free_cap_slots = (ctx.free_mem() / 3 / 8).max(1 << 20);
        // Size proactively for sudden fanout bursts on small/medium frontiers without bloating
        // giant 10M+ frontiers (any true overflow still faults 7 and falls back cleanly).
        let burst_target = if frontier_len <= (1 << 18) { max_possible.min(1 << 23) } else { 0 };
        let desired_front = est_new
            .saturating_mul(2)
            .max(frontier_len.saturating_mul(4))
            .max(burst_target)
            .min(max_possible)
            .min(free_cap_slots)
            .max(1 << 20);
        let mut b_cap = frontier_b.len / 8;
        if desired_front > b_cap {
            let tg = Instant::now();
            b_cap = desired_front.next_power_of_two();
            if b_cap * 8 > ctx.free_mem().saturating_sub(256 << 20) && b_cap > (1 << 21) {
                b_cap /= 2;
            }
            checked_u32(b_cap, "cuda quot32 frontier_b cap")?;
            frontier_b = ctx.alloc(b_cap * 8)?;
            stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
        }

        let est_seen = seen_count.saturating_add(est_new.max(frontier_len * 2).max(burst_target));
        if est_seen * 100 > table_cap * 58 || seen_count * 100 > table_cap * 50 {
            let grow_mul = if est_new * 4 >= table_cap { 4 } else { 2 };
            let mut new_cap = table_cap.saturating_mul(grow_mul);
            while est_seen * 100 > new_cap * 52 {
                new_cap = new_cap.saturating_mul(2);
            }
            let headroom = 384usize << 20;
            let mut free_now = ctx.free_mem();
            if new_cap * 4 + headroom > free_now && scatter_buf.is_some() {
                scatter_buf = None;
                free_now = ctx.free_mem();
            }
            while new_cap > table_cap * 2 && new_cap * 4 + headroom > free_now {
                new_cap /= 2;
            }
            let can_grow = new_cap < (1usize << 32) && new_cap * 4 + headroom <= free_now;
            if !can_grow && seen_count * 100 < table_cap * 78 {
                // Keep running in the current table safely under 78% load.
            } else {
                if new_cap >= (1usize << 32) {
                    return Ok(None);
                }
                let tr = Instant::now();
                let new_k = new_cap.trailing_zeros();
                let new_part_k = new_k.min(quot_part_k);
                let new_part_mask = (1u32 << new_part_k) - 1;
                let new_disp_bits = quot32_disp_bits(total_bits, new_k);
                let new_table = ctx.alloc_zeroed(new_cap * 4)?;
                let old_cap_u32 = checked_u32(table_cap, "cuda quot32 rehash old_cap")?;
                status_buf.upload_pod(&StatusWords::default())?;
                let mut params = ParamsWords {
                    seen_count: old_cap_u32,
                    table_mask: (table_cap - 1) as u32,
                    table_k,
                    new_mask: (new_cap - 1) as u32,
                    new_k,
                    disp_bits,
                    new_disp_bits,
                    part_k,
                    part_mask,
                    new_part_mask,
                    ..ParamsWords::default()
                };
                let mut p0 = seen_table.ptr;
                let mut p1 = new_table.ptr;
                let mut p2 = status_buf.ptr;
                let mut args: [*mut c_void; 4] = [
                    (&mut p0 as *mut u64).cast(),
                    (&mut p1 as *mut u64).cast(),
                    (&mut p2 as *mut u64).cast(),
                    (&mut params as *mut ParamsWords).cast(),
                ];
                let grid = old_cap_u32.div_ceil(BLOCK_THREADS);
                ctx.launch(f_rehash, grid, BLOCK_THREADS, &mut args)?;
                ctx.sync()?;
                let rst: StatusWords = status_buf.download_pod()?;
                if rst.fault_kind != 0 {
                    return Ok(None);
                }
                seen_table = new_table;
                table_cap = new_cap;
                table_k = new_k;
                part_k = new_part_k;
                part_mask = new_part_mask;
                disp_bits = new_disp_bits;
                stats.rehashes += 1;
                stats.rehash_ms += tr.elapsed().as_secs_f64() * 1000.0;
            }
        }

        let num_parts = 1usize << (table_k - part_k);
        let est_gen = ((frontier_len as f64) * avg_fanout).ceil() as usize;
        // Engage L2-resident radix-partitioned mode once table exceeds GPU L2 (>= 4 partitions).
        let use_partitioned = num_parts >= 4 && est_gen >= 1 << 17;

        let (level_gen, next_count) = if !use_partitioned {
            let t1 = Instant::now();
            let fl_u32 = checked_u32(frontier_len, "cuda quot32 frontier_len")?;
            let sc_u32 = checked_u32(seen_count, "cuda quot32 seen_count")?;
            let bc_u32 = checked_u32(b_cap, "cuda quot32 cand_cap")?;
            status_buf.upload_pod(&StatusWords::default())?;
            let mut params = ParamsWords {
                frontier_len: fl_u32,
                seen_count: sc_u32,
                table_mask: (table_cap - 1) as u32,
                cand_cap: bc_u32,
                table_k,
                disp_bits,
                part_k,
                part_mask,
                ..ParamsWords::default()
            };
            let mut p0 = frontier_a.ptr;
            let mut p1 = seen_table.ptr;
            let mut p2 = frontier_b.ptr;
            let mut p3 = status_buf.ptr;
            let mut args: [*mut c_void; 5] = [
                (&mut p0 as *mut u64).cast(),
                (&mut p1 as *mut u64).cast(),
                (&mut p2 as *mut u64).cast(),
                (&mut p3 as *mut u64).cast(),
                (&mut params as *mut ParamsWords).cast(),
            ];
            let grid = fl_u32.div_ceil(BLOCK_THREADS);
            ctx.launch(f_step, grid, BLOCK_THREADS, &mut args)?;
            ctx.sync()?;
            stats.commit_ms += t1.elapsed().as_secs_f64() * 1000.0;

            let st: StatusWords = status_buf.download_pod()?;
            if st.fault_kind == 6 || st.fault_kind == 7 {
                return Ok(None);
            }
            if let Some(out) = decode_fault(prog, st, depth) {
                stats.table_cap = table_cap;
                stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                return Ok(Some((out, stats)));
            }
            let lg = (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
            (lg, st.next_count as usize)
        } else {
            let f_scatter = module.func("expand_scatter")?;
            let f_insert = module.func("insert_partitions")?;
            if scatter_buf.is_none() {
                let tg = Instant::now();
                scatter_slots =
                    (ctx.free_mem() / 4 / 8).clamp(1 << 22, 1 << 26).next_power_of_two();
                scatter_buf = Some(ctx.alloc(scatter_slots * 8)?);
                if bucket_counts_buf.is_none() {
                    bucket_counts_buf = Some(ctx.alloc_zeroed(16_384 * 64)?);
                }
                stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
            }
            let (Some(sbuf), Some(bcbuf)) = (scatter_buf.as_ref(), bucket_counts_buf.as_ref())
            else {
                return Err("the scatter buffers were not allocated".to_owned());
            };
            let slice_cap = scatter_slots / num_parts;
            let safe_gen_per_chunk = ((scatter_slots as f64) * 0.72) as usize;
            let mut chunk_limit =
                ((safe_gen_per_chunk as f64) / avg_fanout.max(1.0)).floor().max(1024.0) as usize;
            let mut chunk_start: usize = 0;
            let mut level_gen_acc: u64 = 0;
            let mut next_acc: usize = 0;

            while chunk_start < frontier_len {
                let mut cur_chunk = (frontier_len - chunk_start).min(chunk_limit);
                let chunk_gen = loop {
                    let t1 = Instant::now();
                    bcbuf.zero_bytes(num_parts * 64)?;
                    status_buf.upload_pod(&StatusWords::default())?;
                    let cur_u32 = checked_u32(cur_chunk, "cuda quot32 scatter chunk")?;
                    let mut params = ParamsWords {
                        frontier_len: cur_u32,
                        frontier_base: checked_u32(chunk_start, "cuda quot32 scatter base")?,
                        part_k,
                        num_parts_mask: (num_parts - 1) as u32,
                        slice_cap: checked_u32(slice_cap, "cuda quot32 slice_cap")?,
                        ..ParamsWords::default()
                    };
                    let mut p0 = frontier_a.ptr;
                    let mut p1 = sbuf.ptr;
                    let mut p2 = bcbuf.ptr;
                    let mut p3 = status_buf.ptr;
                    let mut args: [*mut c_void; 5] = [
                        (&mut p0 as *mut u64).cast(),
                        (&mut p1 as *mut u64).cast(),
                        (&mut p2 as *mut u64).cast(),
                        (&mut p3 as *mut u64).cast(),
                        (&mut params as *mut ParamsWords).cast(),
                    ];
                    ctx.launch(
                        f_scatter,
                        cur_u32.div_ceil(BLOCK_THREADS),
                        BLOCK_THREADS,
                        &mut args,
                    )?;
                    ctx.sync()?;
                    stats.expand_ms += t1.elapsed().as_secs_f64() * 1000.0;

                    let st: StatusWords = status_buf.download_pod()?;
                    if st.fault_kind == 6 {
                        if cur_chunk <= 256 {
                            return Ok(None);
                        }
                        cur_chunk /= 2;
                        chunk_limit = cur_chunk;
                        continue;
                    }
                    if let Some(out) = decode_fault(prog, st, depth) {
                        stats.table_cap = table_cap;
                        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                        return Ok(Some((out, stats)));
                    }
                    break (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
                };

                let needed_b = next_acc.saturating_add(chunk_gen as usize);
                if needed_b > b_cap {
                    let tg = Instant::now();
                    let pow2 = needed_b.next_power_of_two();
                    let new_b_cap = if pow2 * 8 <= ctx.free_mem().saturating_sub(256 << 20) {
                        pow2
                    } else {
                        needed_b.next_multiple_of(1 << 20)
                    };
                    checked_u32(new_b_cap, "cuda quot32 frontier_b grow")?;
                    let new_b = ctx.alloc(new_b_cap * 8)?;
                    if next_acc > 0 {
                        new_b.copy_from_dev(&frontier_b, next_acc * 8)?;
                    }
                    frontier_b = new_b;
                    b_cap = new_b_cap;
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                }

                let t2 = Instant::now();
                status_buf.upload_pod(&StatusWords::default())?;
                let mut params = ParamsWords {
                    table_mask: (table_cap - 1) as u32,
                    cand_cap: checked_u32(b_cap, "cuda quot32 insert cand_cap")?,
                    table_k,
                    disp_bits,
                    front_out_base: checked_u32(next_acc, "cuda quot32 insert out_base")?,
                    part_k,
                    part_mask,
                    num_parts_mask: (num_parts - 1) as u32,
                    slice_cap: checked_u32(slice_cap, "cuda quot32 insert slice_cap")?,
                    tgs_per_part: tgs_per_part as u32,
                    ..ParamsWords::default()
                };
                let mut p0 = sbuf.ptr;
                let mut p1 = bcbuf.ptr;
                let mut p2 = seen_table.ptr;
                let mut p3 = frontier_b.ptr;
                let mut p4 = status_buf.ptr;
                let mut args: [*mut c_void; 6] = [
                    (&mut p0 as *mut u64).cast(),
                    (&mut p1 as *mut u64).cast(),
                    (&mut p2 as *mut u64).cast(),
                    (&mut p3 as *mut u64).cast(),
                    (&mut p4 as *mut u64).cast(),
                    (&mut params as *mut ParamsWords).cast(),
                ];
                ctx.launch(
                    f_insert,
                    checked_u32(num_parts * tgs_per_part, "cuda quot32 insert grid")?,
                    BLOCK_THREADS,
                    &mut args,
                )?;
                ctx.sync()?;
                stats.claim_ms += t2.elapsed().as_secs_f64() * 1000.0;

                let st: StatusWords = status_buf.download_pod()?;
                if st.fault_kind == 6 || st.fault_kind == 7 {
                    return Ok(None);
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.table_cap = table_cap;
                    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                    return Ok(Some((out, stats)));
                }
                level_gen_acc += chunk_gen;
                next_acc += st.next_count as usize;
                chunk_start += cur_chunk;
            }
            (level_gen_acc, next_acc)
        };

        generated += level_gen;
        if frontier_len >= 1024 {
            let obs_fan = (level_gen as f64) / (frontier_len as f64);
            avg_fanout = (avg_fanout * 0.4 + obs_fan * 0.6).clamp(1.0, 64.0);
        }
        if next_count == 0 {
            break;
        }
        let obs = (next_count as f64) / (frontier_len.max(1) as f64);
        growth_ratio = (growth_ratio * 0.4 + obs * 0.6).clamp(0.5, 16.0);
        seen_count += next_count;
        depth += 1;
        if let Some(max) = max_distinct
            && seen_count as u64 > max
        {
            stats.table_cap = table_cap;
            stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
            return Ok(Some((
                PackedOutcome::MaxDistinctExceeded {
                    distinct: seen_count as u64,
                    generated,
                    depth,
                },
                stats,
            )));
        }
        mem::swap(&mut frontier_a, &mut frontier_b);
        frontier_len = next_count;
    }

    stats.table_cap = table_cap;
    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
    Ok(Some((PackedOutcome::Ok { distinct: seen_count as u64, generated, depth }, stats)))
}

#[allow(clippy::too_many_arguments)]
fn run_inline63(
    ctx: &CudaCtx,
    module: &CudaMod<'_>,
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
    compile_ms: f64,
) -> Result<Option<(PackedOutcome, GpuStats)>, String> {
    let (i63_part_k, tgs_per_part) = ctx.l2_part_params(8);

    let f_step = module.func("expand_and_insert_i63")?;
    let f_rehash = module.func("rehash_table_i63")?;

    let t_bfs = Instant::now();
    let w = prog.layout.words;
    let init_k =
        (init_packed.len().saturating_mul(4)).max(1 << 16).next_power_of_two().trailing_zeros();
    let mut table_k: u32 = init_k.max(16);
    let mut table_cap: usize = 1usize << table_k;
    let mut part_k: u32 = table_k.min(i63_part_k);
    let mut part_mask: u32 = (1u32 << part_k) - 1;

    let mut host_table = vec![0u64; table_cap];
    let mut host_front: Vec<u64> = Vec::with_capacity(init_packed.len());
    let mut seen_count: usize = 0;
    for st in init_packed {
        let lo = st[0];
        let hi = if w > 1 { st[1] } else { 0 };
        let raw = u64::from(lo) | (u64::from(hi) << 32);
        let key = raw | 0x8000_0000_0000_0000u64;
        let home = (hash_u2_cpu(lo, hi) as usize) & (table_cap - 1);
        let pbase = home & !(part_mask as usize);
        let lhome = home & (part_mask as usize);
        let mut placed = false;
        for d in 0..=part_mask {
            let slot = pbase | ((lhome + d as usize) & (part_mask as usize));
            let cur = host_table[slot];
            if cur == key {
                placed = true;
                break;
            }
            if cur == 0 {
                host_table[slot] = key;
                host_front.push(raw);
                seen_count += 1;
                placed = true;
                break;
            }
        }
        if !placed {
            return Ok(None);
        }
    }

    let front_cap = seen_count.saturating_mul(4).max(1 << 18);
    let mut seen_table = ctx.alloc(table_cap * 8)?;
    seen_table.upload_slice(&host_table)?;
    drop(host_table);
    let mut frontier_a = ctx.alloc(front_cap * 8)?;
    frontier_a.upload_slice(&host_front)?;
    drop(host_front);
    let mut frontier_b = ctx.alloc(front_cap * 8)?;
    let status_buf = ctx.alloc_zeroed(mem::size_of::<StatusWords>())?;
    let mut scatter_buf: Option<CudaBuf<'_>> = None;
    let mut bucket_counts_buf: Option<CudaBuf<'_>> = None;
    let mut scatter_slots: usize =
        (ctx.free_mem() / 16 / 8).clamp(1 << 22, 1 << 26).next_power_of_two();

    let mut frontier_len = seen_count;
    let mut generated = init_generated;
    let mut depth: u32 = u32::from(frontier_len > 0);
    let mut growth_ratio: f64 = 3.0;
    let mut avg_fanout: f64 = prog.actions.len().clamp(2, 12) as f64;
    let mut stats = GpuStats {
        compile_ms,
        state_words: w,
        flat_actions: prog.actions.len(),
        table_cap,
        max_tg_expand: BLOCK_THREADS as usize,
        ..GpuStats::default()
    };

    if let Some(max) = max_distinct
        && seen_count as u64 > max
    {
        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
        return Ok(Some((
            PackedOutcome::MaxDistinctExceeded { distinct: seen_count as u64, generated, depth },
            stats,
        )));
    }

    let mut narrow = NarrowBatch::default();
    while frontier_len > 0 {
        stats.levels += 1;
        if max_distinct.is_none()
            && let Some(st) = narrow.run(
                ctx,
                module,
                prog,
                &status_buf,
                [frontier_a.ptr, frontier_b.ptr, seen_table.ptr, 0, 0, 0, 0],
                ParamsWords {
                    table_mask: (table_cap - 1) as u32,
                    part_mask,
                    ..ParamsWords::default()
                },
                table_cap * 58 / 100,
                seen_count,
                frontier_len,
            )?
        {
            // The kernel returns only completed levels, so a fault refers to
            // the frontier at the same depth as in the one-level path.
            depth += st.next_count;
            if matches!(st.fault_kind, 6 | 7) {
                return Ok(None);
            }
            if let Some(out) = decode_fault(prog, st, depth) {
                stats.table_cap = table_cap;
                stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                return Ok(Some((out, stats)));
            }
            if st.next_count % 2 != 0 {
                mem::swap(&mut frontier_a, &mut frontier_b);
            }
            generated += (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
            seen_count += st.batch_wins as usize;
            frontier_len = st.batch_flen as usize;
            continue;
        }

        let est_new = ((frontier_len as f64) * growth_ratio).ceil() as usize;
        let max_possible = frontier_len.saturating_mul(prog.actions.len().max(1));
        let free_cap_slots = (ctx.free_mem() / 3 / 8).max(1 << 20);
        // P0-W: size proactively for sudden fanout bursts on small/medium frontiers without
        // bloating giant 10M+ frontiers (any true overflow still faults 7 and falls back to SLAB).
        let burst_target = if frontier_len <= (1 << 18) { max_possible.min(1 << 23) } else { 0 };
        let desired_front = est_new
            .saturating_mul(2)
            .max(frontier_len.saturating_mul(4))
            .max(burst_target)
            .min(max_possible)
            .min(free_cap_slots)
            .max(1 << 20);
        let mut b_cap = frontier_b.len / 8;
        if desired_front > b_cap {
            let tg = Instant::now();
            b_cap = desired_front.next_power_of_two();
            if b_cap * 8 > ctx.free_mem().saturating_sub(256 << 20) && b_cap > (1 << 21) {
                b_cap /= 2;
            }
            checked_u32(b_cap, "cuda inline63 frontier_b cap")?;
            frontier_b = ctx.alloc(b_cap * 8)?;
            stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
        }

        let est_seen = seen_count.saturating_add(est_new.max(frontier_len * 2).max(burst_target));
        if est_seen * 100 > table_cap * 60 || seen_count * 100 > table_cap * 52 {
            let mut new_cap = table_cap.saturating_mul(2);
            while est_seen * 100 > new_cap * 52 {
                new_cap = new_cap.saturating_mul(2);
            }
            let headroom = 384usize << 20;
            let mut free_now = ctx.free_mem();
            if new_cap * 8 + headroom > free_now && scatter_buf.is_some() {
                scatter_buf = None;
                free_now = ctx.free_mem();
            }
            while new_cap > table_cap * 2 && new_cap * 8 + headroom > free_now {
                new_cap /= 2;
            }
            let can_grow = new_cap * 8 + headroom <= free_now;
            if !can_grow && seen_count * 100 < table_cap * 80 {
                // Stay at current table_cap to fit within discrete GPU VRAM (e.g. 11 GiB 2080 Ti).
            } else {
                let tr = Instant::now();
                let new_k = new_cap.trailing_zeros();
                let new_part_k = new_k.min(i63_part_k);
                let new_part_mask = (1u32 << new_part_k) - 1;
                let new_table = ctx.alloc_zeroed(new_cap * 8)?;
                let old_cap_u32 = checked_u32(table_cap, "cuda inline63 rehash old_cap")?;
                status_buf.upload_pod(&StatusWords::default())?;
                let mut params = ParamsWords {
                    seen_count: old_cap_u32,
                    new_mask: (new_cap - 1) as u32,
                    new_part_mask,
                    ..ParamsWords::default()
                };
                let mut p0 = seen_table.ptr;
                let mut p1 = new_table.ptr;
                let mut p2 = status_buf.ptr;
                let mut args: [*mut c_void; 4] = [
                    (&mut p0 as *mut u64).cast(),
                    (&mut p1 as *mut u64).cast(),
                    (&mut p2 as *mut u64).cast(),
                    (&mut params as *mut ParamsWords).cast(),
                ];
                ctx.launch(
                    f_rehash,
                    old_cap_u32.div_ceil(BLOCK_THREADS),
                    BLOCK_THREADS,
                    &mut args,
                )?;
                ctx.sync()?;
                let rst: StatusWords = status_buf.download_pod()?;
                if rst.fault_kind != 0 {
                    return Ok(None);
                }
                seen_table = new_table;
                table_cap = new_cap;
                table_k = new_k;
                part_k = new_part_k;
                part_mask = new_part_mask;
                stats.rehashes += 1;
                stats.rehash_ms += tr.elapsed().as_secs_f64() * 1000.0;
            }
        }

        let num_parts = 1usize << (table_k - part_k);
        let est_gen = ((frontier_len as f64) * avg_fanout).ceil() as usize;
        let use_partitioned = num_parts >= 4 && est_gen >= 1 << 17;

        let (level_gen, next_count) = if !use_partitioned {
            let t1 = Instant::now();
            let fl_u32 = checked_u32(frontier_len, "cuda inline63 frontier_len")?;
            let sc_u32 = checked_u32(seen_count, "cuda inline63 seen_count")?;
            let bc_u32 = checked_u32(b_cap, "cuda inline63 cand_cap")?;
            status_buf.upload_pod(&StatusWords::default())?;
            let mut params = ParamsWords {
                frontier_len: fl_u32,
                seen_count: sc_u32,
                table_mask: (table_cap - 1) as u32,
                cand_cap: bc_u32,
                part_k,
                part_mask,
                ..ParamsWords::default()
            };
            let mut p0 = frontier_a.ptr;
            let mut p1 = seen_table.ptr;
            let mut p2 = frontier_b.ptr;
            let mut p3 = status_buf.ptr;
            let mut args: [*mut c_void; 5] = [
                (&mut p0 as *mut u64).cast(),
                (&mut p1 as *mut u64).cast(),
                (&mut p2 as *mut u64).cast(),
                (&mut p3 as *mut u64).cast(),
                (&mut params as *mut ParamsWords).cast(),
            ];
            ctx.launch(f_step, fl_u32.div_ceil(BLOCK_THREADS), BLOCK_THREADS, &mut args)?;
            ctx.sync()?;
            stats.commit_ms += t1.elapsed().as_secs_f64() * 1000.0;

            let st: StatusWords = status_buf.download_pod()?;
            if st.fault_kind == 6 || st.fault_kind == 7 {
                return Ok(None);
            }
            if let Some(out) = decode_fault(prog, st, depth) {
                stats.table_cap = table_cap;
                stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                return Ok(Some((out, stats)));
            }
            let lg = (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
            (lg, st.next_count as usize)
        } else {
            let f_scatter = module.func("expand_scatter_i63")?;
            let f_insert = module.func("insert_partitions_i63")?;
            if scatter_buf.is_none() {
                let tg = Instant::now();
                scatter_slots =
                    (ctx.free_mem() / 4 / 8).clamp(1 << 22, 1 << 26).next_power_of_two();
                scatter_buf = Some(ctx.alloc(scatter_slots * 8)?);
                if bucket_counts_buf.is_none() {
                    bucket_counts_buf = Some(ctx.alloc_zeroed(16_384 * 64)?);
                }
                stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
            }
            let (Some(sbuf), Some(bcbuf)) = (scatter_buf.as_ref(), bucket_counts_buf.as_ref())
            else {
                return Err("the scatter buffers were not allocated".to_owned());
            };
            let slice_cap = scatter_slots / num_parts;
            let safe_gen_per_chunk = ((scatter_slots as f64) * 0.72) as usize;
            let mut chunk_limit =
                ((safe_gen_per_chunk as f64) / avg_fanout.max(1.0)).floor().max(1024.0) as usize;
            let mut chunk_start: usize = 0;
            let mut level_gen_acc: u64 = 0;
            let mut next_acc: usize = 0;

            while chunk_start < frontier_len {
                let mut cur_chunk = (frontier_len - chunk_start).min(chunk_limit);
                let chunk_gen = loop {
                    let t1 = Instant::now();
                    bcbuf.zero_bytes(num_parts * 64)?;
                    status_buf.upload_pod(&StatusWords::default())?;
                    let cur_u32 = checked_u32(cur_chunk, "cuda inline63 scatter chunk")?;
                    let mut params = ParamsWords {
                        frontier_len: cur_u32,
                        frontier_base: checked_u32(chunk_start, "cuda inline63 scatter base")?,
                        part_k,
                        num_parts_mask: (num_parts - 1) as u32,
                        slice_cap: checked_u32(slice_cap, "cuda inline63 slice_cap")?,
                        ..ParamsWords::default()
                    };
                    let mut p0 = frontier_a.ptr;
                    let mut p1 = sbuf.ptr;
                    let mut p2 = bcbuf.ptr;
                    let mut p3 = status_buf.ptr;
                    let mut args: [*mut c_void; 5] = [
                        (&mut p0 as *mut u64).cast(),
                        (&mut p1 as *mut u64).cast(),
                        (&mut p2 as *mut u64).cast(),
                        (&mut p3 as *mut u64).cast(),
                        (&mut params as *mut ParamsWords).cast(),
                    ];
                    ctx.launch(
                        f_scatter,
                        cur_u32.div_ceil(BLOCK_THREADS),
                        BLOCK_THREADS,
                        &mut args,
                    )?;
                    ctx.sync()?;
                    stats.expand_ms += t1.elapsed().as_secs_f64() * 1000.0;

                    let st: StatusWords = status_buf.download_pod()?;
                    if st.fault_kind == 6 {
                        if cur_chunk <= 256 {
                            return Ok(None);
                        }
                        cur_chunk /= 2;
                        chunk_limit = cur_chunk;
                        continue;
                    }
                    if let Some(out) = decode_fault(prog, st, depth) {
                        stats.table_cap = table_cap;
                        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                        return Ok(Some((out, stats)));
                    }
                    break (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
                };

                let needed_b = next_acc.saturating_add(chunk_gen as usize);
                if needed_b > b_cap {
                    let tg = Instant::now();
                    let pow2 = needed_b.next_power_of_two();
                    let new_b_cap = if pow2 * 8 <= ctx.free_mem().saturating_sub(256 << 20) {
                        pow2
                    } else {
                        needed_b.next_multiple_of(1 << 20)
                    };
                    checked_u32(new_b_cap, "cuda inline63 frontier_b grow")?;
                    let new_b = ctx.alloc(new_b_cap * 8)?;
                    if next_acc > 0 {
                        new_b.copy_from_dev(&frontier_b, next_acc * 8)?;
                    }
                    frontier_b = new_b;
                    b_cap = new_b_cap;
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                }

                let t2 = Instant::now();
                status_buf.upload_pod(&StatusWords::default())?;
                let mut params = ParamsWords {
                    table_mask: (table_cap - 1) as u32,
                    cand_cap: checked_u32(b_cap, "cuda inline63 insert cand_cap")?,
                    front_out_base: checked_u32(next_acc, "cuda inline63 insert out_base")?,
                    part_k,
                    part_mask,
                    num_parts_mask: (num_parts - 1) as u32,
                    slice_cap: checked_u32(slice_cap, "cuda inline63 insert slice_cap")?,
                    tgs_per_part: tgs_per_part as u32,
                    ..ParamsWords::default()
                };
                let mut p0 = sbuf.ptr;
                let mut p1 = bcbuf.ptr;
                let mut p2 = seen_table.ptr;
                let mut p3 = frontier_b.ptr;
                let mut p4 = status_buf.ptr;
                let mut args: [*mut c_void; 6] = [
                    (&mut p0 as *mut u64).cast(),
                    (&mut p1 as *mut u64).cast(),
                    (&mut p2 as *mut u64).cast(),
                    (&mut p3 as *mut u64).cast(),
                    (&mut p4 as *mut u64).cast(),
                    (&mut params as *mut ParamsWords).cast(),
                ];
                ctx.launch(
                    f_insert,
                    checked_u32(num_parts * tgs_per_part, "cuda inline63 insert grid")?,
                    BLOCK_THREADS,
                    &mut args,
                )?;
                ctx.sync()?;
                stats.claim_ms += t2.elapsed().as_secs_f64() * 1000.0;

                let st: StatusWords = status_buf.download_pod()?;
                if st.fault_kind == 6 || st.fault_kind == 7 {
                    return Ok(None);
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.table_cap = table_cap;
                    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                    return Ok(Some((out, stats)));
                }
                level_gen_acc += chunk_gen;
                next_acc += st.next_count as usize;
                chunk_start += cur_chunk;
            }
            (level_gen_acc, next_acc)
        };

        generated += level_gen;
        if frontier_len >= 1024 {
            let obs_fan = (level_gen as f64) / (frontier_len as f64);
            avg_fanout = (avg_fanout * 0.4 + obs_fan * 0.6).clamp(1.0, 64.0);
        }
        if next_count == 0 {
            break;
        }
        let obs = (next_count as f64) / (frontier_len.max(1) as f64);
        growth_ratio = (growth_ratio * 0.4 + obs * 0.6).clamp(0.5, 16.0);
        seen_count += next_count;
        depth += 1;
        if let Some(max) = max_distinct
            && seen_count as u64 > max
        {
            stats.table_cap = table_cap;
            stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
            return Ok(Some((
                PackedOutcome::MaxDistinctExceeded {
                    distinct: seen_count as u64,
                    generated,
                    depth,
                },
                stats,
            )));
        }
        mem::swap(&mut frontier_a, &mut frontier_b);
        frontier_len = next_count;
    }

    stats.table_cap = table_cap;
    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
    Ok(Some((PackedOutcome::Ok { distinct: seen_count as u64, generated, depth }, stats)))
}

#[allow(clippy::too_many_arguments)]
fn run_slab(
    ctx: &CudaCtx,
    module: &CudaMod<'_>,
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
    compile_ms: f64,
) -> Result<(PackedOutcome, GpuStats), String> {
    let f_expand = module.func("expand_frontier")?;
    let f_claim = module.func("claim_candidates")?;
    let f_commit = module.func("commit_winners")?;
    let f_rehash = module.func("rehash_table")?;

    let t_bfs = Instant::now();
    let w = prog.layout.words;
    let mut table_cap: usize =
        (init_packed.len().saturating_mul(4)).max(1 << 16).next_power_of_two();
    let mut slab_cap: usize = init_packed.len().saturating_mul(4).max(1 << 16).next_power_of_two();

    let mut host_table = vec![0u32; table_cap];
    let mut host_slab = vec![0u32; slab_cap * w];
    let mut host_front: Vec<u32> = Vec::with_capacity(init_packed.len());
    let mut seen_count: usize = 0;
    for st in init_packed {
        let mut slot = (hash_state_cpu(st) as usize) & (table_cap - 1);
        loop {
            let entry = host_table[slot];
            if entry == 0 {
                let sid = seen_count;
                host_table[slot] = (sid + 1) as u32;
                host_slab[sid * w..(sid + 1) * w].copy_from_slice(&st[..w]);
                host_front.push(sid as u32);
                seen_count += 1;
                break;
            }
            let osid = (entry - 1) as usize;
            if host_slab[osid * w..(osid + 1) * w] == st[..w] {
                break;
            }
            slot = (slot + 1) & (table_cap - 1);
        }
    }

    let mut seen_table = ctx.alloc(table_cap * 4)?;
    seen_table.upload_slice(&host_table)?;
    drop(host_table);
    let mut seen_slab = ctx.alloc(slab_cap * w * 4)?;
    seen_slab.upload_slice(&host_slab[..seen_count * w])?;
    drop(host_slab);

    let mut front_a_cap = seen_count.saturating_mul(4).max(1 << 16);
    let mut front_b_cap = front_a_cap;
    let mut frontier_a = ctx.alloc(front_a_cap * 4)?;
    frontier_a.upload_slice(&host_front)?;
    drop(host_front);
    let mut frontier_b = ctx.alloc(front_b_cap * 4)?;

    let mut cand_cap: usize =
        (ctx.total_mem / 16 / (w * 4)).clamp(1 << 16, 1 << 23).next_power_of_two();
    let mut candidates = ctx.alloc(cand_cap * w * 4)?;
    let mut win_cap = cand_cap;
    let mut winner_slots = ctx.alloc(win_cap * 4)?;
    let mut winner_sids = ctx.alloc(win_cap * 4)?;
    let status_buf = ctx.alloc_zeroed(mem::size_of::<StatusWords>())?;

    let mut frontier_len = seen_count;
    let mut generated = init_generated;
    let mut depth: u32 = u32::from(frontier_len > 0);
    let mut avg_fanout: f64 = prog.actions.len().clamp(2, 12) as f64;
    let mut novel_ratio: f64 = 1.0;
    let mut stats = GpuStats {
        compile_ms,
        state_words: w,
        flat_actions: prog.actions.len(),
        table_cap,
        slab_cap,
        max_tg_expand: BLOCK_THREADS as usize,
        ..GpuStats::default()
    };

    if let Some(max) = max_distinct
        && seen_count as u64 > max
    {
        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
        return Ok((
            PackedOutcome::MaxDistinctExceeded { distinct: seen_count as u64, generated, depth },
            stats,
        ));
    }

    let mut narrow = NarrowBatch::default();
    while frontier_len > 0 {
        stats.levels += 1;
        if max_distinct.is_none()
            && let Some(st) = narrow.run(
                ctx,
                module,
                prog,
                &status_buf,
                [
                    frontier_a.ptr,
                    frontier_b.ptr,
                    seen_table.ptr,
                    seen_slab.ptr,
                    candidates.ptr,
                    winner_slots.ptr,
                    winner_sids.ptr,
                ],
                ParamsWords {
                    table_mask: (table_cap - 1) as u32,
                    new_k: checked_u32(slab_cap, "cuda narrow slab cap")?,
                    ..ParamsWords::default()
                },
                (table_cap * 58 / 100).min(slab_cap),
                seen_count,
                frontier_len,
            )?
        {
            // The kernel returns only completed levels, so a fault refers to
            // the frontier at the same depth as in the one-level path.
            depth += st.next_count;
            if matches!(st.fault_kind, 6 | 7) {
                return Err(format!("CUDA SLAB narrow overflow (fault {})", st.fault_kind));
            }
            if let Some(out) = decode_fault(prog, st, depth) {
                stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                stats.table_cap = table_cap;
                stats.slab_cap = slab_cap;
                return Ok((out, stats));
            }
            if st.next_count % 2 != 0 {
                mem::swap(&mut frontier_a, &mut frontier_b);
                mem::swap(&mut front_a_cap, &mut front_b_cap);
            }
            generated += (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
            seen_count += st.batch_wins as usize;
            frontier_len = st.batch_flen as usize;
            continue;
        }
        let safe_cand = ((cand_cap as f64) * 0.72) as usize;
        let mut chunk_limit =
            ((safe_cand as f64) / avg_fanout.max(1.0)).floor().max(256.0) as usize;
        let mut chunk_start = 0usize;
        let mut level_gen = 0u64;
        let mut level_new = 0usize;

        while chunk_start < frontier_len {
            let mut cur_chunk = (frontier_len - chunk_start).min(chunk_limit);
            let (chunk_gen, cand_count) = loop {
                let t1 = Instant::now();
                status_buf.upload_pod(&StatusWords::default())?;
                let cur_u32 = checked_u32(cur_chunk, "cuda slab chunk")?;
                let mut params = ParamsWords {
                    frontier_len: cur_u32,
                    frontier_base: checked_u32(chunk_start, "cuda slab base")?,
                    cand_cap: checked_u32(cand_cap, "cuda slab cand_cap")?,
                    ..ParamsWords::default()
                };
                let mut p0 = frontier_a.ptr;
                let mut p1 = seen_slab.ptr;
                let mut p2 = candidates.ptr;
                let mut p3 = status_buf.ptr;
                let mut args: [*mut c_void; 5] = [
                    (&mut p0 as *mut u64).cast(),
                    (&mut p1 as *mut u64).cast(),
                    (&mut p2 as *mut u64).cast(),
                    (&mut p3 as *mut u64).cast(),
                    (&mut params as *mut ParamsWords).cast(),
                ];
                ctx.launch(f_expand, cur_u32.div_ceil(BLOCK_THREADS), BLOCK_THREADS, &mut args)?;
                ctx.sync()?;
                stats.expand_ms += t1.elapsed().as_secs_f64() * 1000.0;

                let st: StatusWords = status_buf.download_pod()?;
                if st.fault_kind == 6 {
                    if cur_chunk <= 64 {
                        let new_cc = cand_cap.saturating_mul(2);
                        candidates = ctx.alloc(new_cc * w * 4)?;
                        cand_cap = new_cc;
                        if cand_cap > win_cap {
                            win_cap = cand_cap;
                            winner_slots = ctx.alloc(win_cap * 4)?;
                            winner_sids = ctx.alloc(win_cap * 4)?;
                        }
                    } else {
                        cur_chunk /= 2;
                        chunk_limit = cur_chunk;
                    }
                    continue;
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                    stats.table_cap = table_cap;
                    stats.slab_cap = slab_cap;
                    return Ok((out, stats));
                }
                let cg = (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
                break (cg, st.cand_count as usize);
            };

            if cand_count > 0 {
                // Size `seen_slab` for the exact worst case (`seen_count + cand_count`, linear
                // memory) so sudden novelty bursts after low-novelty levels never trip fault 6
                // (P2-AR). Size `seen_table` with the observed novelty ratio (3x margin) while
                // guaranteeing even a 100% novelty spike stays <= 75% load factor.
                let est_new = (((cand_count as f64) * novel_ratio * 3.0).ceil() as usize)
                    .max(cand_count / 3)
                    .min(cand_count);
                let max_needed_slab = seen_count.saturating_add(cand_count);
                let needed_table = seen_count.saturating_add(est_new);
                if max_needed_slab > slab_cap {
                    let tg = Instant::now();
                    let new_sc =
                        max_needed_slab.max(slab_cap.saturating_mul(2)).next_power_of_two();
                    let new_slab = ctx.alloc(new_sc * w * 4)?;
                    if seen_count > 0 {
                        new_slab.copy_from_dev(&seen_slab, seen_count * w * 4)?;
                    }
                    seen_slab = new_slab;
                    slab_cap = new_sc;
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                }
                if needed_table * 100 > table_cap * 58
                    || max_needed_slab * 100 > table_cap * 75
                    || seen_count * 100 > table_cap * 52
                {
                    let tr = Instant::now();
                    let grow_mul = if est_new * 4 >= table_cap { 4 } else { 2 };
                    let mut new_cap = table_cap.saturating_mul(grow_mul);
                    while needed_table * 100 > new_cap * 50 || max_needed_slab * 100 > new_cap * 75
                    {
                        new_cap = new_cap.saturating_mul(2);
                    }
                    let new_table = ctx.alloc_zeroed(new_cap * 4)?;
                    let old_u32 = checked_u32(table_cap, "cuda slab rehash old_cap")?;
                    status_buf.upload_pod(&StatusWords::default())?;
                    let mut params = ParamsWords {
                        seen_count: old_u32,
                        new_mask: (new_cap - 1) as u32,
                        ..ParamsWords::default()
                    };
                    let mut p0 = seen_table.ptr;
                    let mut p1 = seen_slab.ptr;
                    let mut p2 = new_table.ptr;
                    let mut p3 = status_buf.ptr;
                    let mut args: [*mut c_void; 5] = [
                        (&mut p0 as *mut u64).cast(),
                        (&mut p1 as *mut u64).cast(),
                        (&mut p2 as *mut u64).cast(),
                        (&mut p3 as *mut u64).cast(),
                        (&mut params as *mut ParamsWords).cast(),
                    ];
                    ctx.launch(
                        f_rehash,
                        old_u32.div_ceil(BLOCK_THREADS),
                        BLOCK_THREADS,
                        &mut args,
                    )?;
                    ctx.sync()?;
                    let rst: StatusWords = status_buf.download_pod()?;
                    if rst.fault_kind != 0 {
                        return Err("CUDA SLAB rehash table overflow".to_owned());
                    }
                    seen_table = new_table;
                    table_cap = new_cap;
                    stats.rehashes += 1;
                    stats.rehash_ms += tr.elapsed().as_secs_f64() * 1000.0;
                }
                let needed_fb = level_new.saturating_add(cand_count);
                if needed_fb > front_b_cap {
                    let tg = Instant::now();
                    let new_fc = needed_fb.next_power_of_two();
                    let new_fb = ctx.alloc(new_fc * 4)?;
                    if level_new > 0 {
                        new_fb.copy_from_dev(&frontier_b, level_new * 4)?;
                    }
                    frontier_b = new_fb;
                    front_b_cap = new_fc;
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                }
                if cand_count > win_cap {
                    let tg = Instant::now();
                    win_cap = cand_count.next_power_of_two();
                    winner_slots = ctx.alloc(win_cap * 4)?;
                    winner_sids = ctx.alloc(win_cap * 4)?;
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                }

                // A table entry is a claim (bit 31 set) or a committed `sid + 1`, so every id
                // must stay below 2^31: past it a committed entry reads as a claim (P3).
                if seen_count.saturating_add(cand_count) >= 1 << 31 {
                    return Err(format!(
                        "CUDA SLAB would hold {} states, over its limit of 2^31 - 1",
                        seen_count.saturating_add(cand_count)
                    ));
                }
                let t2 = Instant::now();
                status_buf.upload_pod(&StatusWords::default())?;
                let cc_u32 = checked_u32(cand_count, "cuda slab cand_count")?;
                let mut params = ParamsWords {
                    seen_count: checked_u32(seen_count, "cuda slab seen_count")?,
                    table_mask: (table_cap - 1) as u32,
                    cand_cap: checked_u32(front_b_cap, "cuda slab front_b_cap")?,
                    cand_count: cc_u32,
                    new_k: checked_u32(slab_cap, "cuda slab slab_cap")?,
                    front_out_base: checked_u32(level_new, "cuda slab out_base")?,
                    slice_cap: checked_u32(win_cap, "cuda slab win_cap")?,
                    ..ParamsWords::default()
                };
                let mut p0 = candidates.ptr;
                let mut p1 = seen_table.ptr;
                let mut p2 = seen_slab.ptr;
                let mut p3 = winner_slots.ptr;
                let mut p4 = winner_sids.ptr;
                let mut p5 = frontier_b.ptr;
                let mut p6 = status_buf.ptr;
                let mut args: [*mut c_void; 8] = [
                    (&mut p0 as *mut u64).cast(),
                    (&mut p1 as *mut u64).cast(),
                    (&mut p2 as *mut u64).cast(),
                    (&mut p3 as *mut u64).cast(),
                    (&mut p4 as *mut u64).cast(),
                    (&mut p5 as *mut u64).cast(),
                    (&mut p6 as *mut u64).cast(),
                    (&mut params as *mut ParamsWords).cast(),
                ];
                ctx.launch(f_claim, cc_u32.div_ceil(BLOCK_THREADS), BLOCK_THREADS, &mut args)?;
                ctx.sync()?;
                stats.claim_ms += t2.elapsed().as_secs_f64() * 1000.0;

                let st: StatusWords = status_buf.download_pod()?;
                if st.fault_kind == 6 || st.fault_kind == 7 {
                    return Err(format!("CUDA SLAB claim overflow (fault {})", st.fault_kind));
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                    stats.table_cap = table_cap;
                    stats.slab_cap = slab_cap;
                    return Ok((out, stats));
                }
                let wins = st.next_count as usize;
                if wins > 0 {
                    let t3 = Instant::now();
                    let mut p0 = seen_table.ptr;
                    let mut p1 = winner_slots.ptr;
                    let mut p2 = winner_sids.ptr;
                    let mut p3 = status_buf.ptr;
                    let mut args: [*mut c_void; 4] = [
                        (&mut p0 as *mut u64).cast(),
                        (&mut p1 as *mut u64).cast(),
                        (&mut p2 as *mut u64).cast(),
                        (&mut p3 as *mut u64).cast(),
                    ];
                    let w_u32 = checked_u32(wins, "cuda slab wins")?;
                    ctx.launch(f_commit, w_u32.div_ceil(BLOCK_THREADS), BLOCK_THREADS, &mut args)?;
                    ctx.sync()?;
                    stats.commit_ms += t3.elapsed().as_secs_f64() * 1000.0;
                    seen_count += wins;
                    level_new += wins;
                }
                if cand_count >= 1024 {
                    let obs_nov = (wins as f64) / (cand_count as f64);
                    novel_ratio = (novel_ratio * 0.4 + obs_nov * 0.6).clamp(0.05, 1.0);
                }
            }

            level_gen += chunk_gen;
            chunk_start += cur_chunk;
        }

        generated += level_gen;
        if frontier_len >= 512 {
            let obs_fan = (level_gen as f64) / (frontier_len as f64);
            avg_fanout = (avg_fanout * 0.4 + obs_fan * 0.6).clamp(1.0, 64.0);
        }
        if level_new == 0 {
            break;
        }
        depth += 1;
        if let Some(max) = max_distinct
            && seen_count as u64 > max
        {
            stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
            stats.table_cap = table_cap;
            stats.slab_cap = slab_cap;
            return Ok((
                PackedOutcome::MaxDistinctExceeded {
                    distinct: seen_count as u64,
                    generated,
                    depth,
                },
                stats,
            ));
        }
        mem::swap(&mut frontier_a, &mut frontier_b);
        mem::swap(&mut front_a_cap, &mut front_b_cap);
        frontier_len = level_new;
    }

    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
    stats.table_cap = table_cap;
    stats.slab_cap = slab_cap;
    Ok((PackedOutcome::Ok { distinct: seen_count as u64, generated, depth }, stats))
}
