use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=lean-src/");
    println!("cargo:rerun-if-changed=lakefile.lean");
    println!("cargo:rerun-if-changed=lean-toolchain");

    // Run `lake build` to ensure Lean files are fresh before Rust compilation
    let status = Command::new("lake")
        .arg("build")
        .status();

    match status {
        Ok(s) if s.success() => {
            println!("cargo:warning=lake build succeeded");
        }
        Ok(s) => {
            println!("cargo:warning=lake build failed with status: {}", s);
        }
        Err(e) => {
            println!("cargo:warning=Could not run lake build: {}. Skipping.", e);
        }
    }
}
