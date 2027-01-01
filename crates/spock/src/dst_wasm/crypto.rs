//! Extension 4: Deterministic Native Host Crypto & Compression (`spock_dst`).
//!
//! Offloads CPU-heavy hashing, HMAC, and deflate compression from WASM bytecode to native
//! Rust while preserving 100% bit-for-bit determinism.

use std::io::{Read as _, Write as _};

use flate2::{Compression, read::DeflateDecoder, write::DeflateEncoder};
use sha2::{Digest as _, Sha256};

/// Native SHA-256 (32-byte digest).
pub fn sha256(input: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(input);
    h.finalize().into()
}

/// Native RFC 2104 HMAC-SHA256 (32-byte MAC).
pub fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    const BLOCK: usize = 64;
    let mut k = [0u8; BLOCK];
    if key.len() > BLOCK {
        let hashed = sha256(key);
        k[..32].copy_from_slice(&hashed);
    } else {
        k[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; BLOCK];
    let mut opad = [0x5cu8; BLOCK];
    for i in 0..BLOCK {
        ipad[i] ^= k[i];
        opad[i] ^= k[i];
    }
    let mut inner = Sha256::new();
    inner.update(ipad);
    inner.update(msg);
    let inner_hash = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(opad);
    outer.update(inner_hash);
    outer.finalize().into()
}

/// Deterministic raw deflate compression (fixed level 6).
pub fn deflate(input: &[u8]) -> Result<Vec<u8>, std::io::Error> {
    let mut enc = DeflateEncoder::new(Vec::new(), Compression::new(6));
    enc.write_all(input)?;
    enc.finish()
}

/// Deterministic raw deflate decompression with a strict output byte cap
/// (prevents deflate bombs from exhausting host memory before the cap check).
pub fn inflate(input: &[u8], cap: usize) -> Result<Vec<u8>, std::io::Error> {
    let dec = DeflateDecoder::new(input);
    let mut limited = dec.take((cap as u64).saturating_add(1));
    let mut out = Vec::new();
    limited.read_to_end(&mut out)?;
    if out.len() > cap {
        return Err(std::io::Error::new(
            std::io::ErrorKind::WriteZero,
            "inflated output exceeds capacity",
        ));
    }
    Ok(out)
}
