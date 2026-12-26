//! Picks the memory map: flash by default, SRAM with the `sram` feature.
use std::{env, fs, path::PathBuf};

fn main() {
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let map = if env::var_os("CARGO_FEATURE_SRAM").is_some() { "memory-sram.x" } else { "memory-flash.x" };
    fs::copy(map, out.join("memory.x")).unwrap();
    println!("cargo:rustc-link-search={}", out.display());
    println!("cargo:rerun-if-changed=memory-flash.x");
    println!("cargo:rerun-if-changed=memory-sram.x");
}
