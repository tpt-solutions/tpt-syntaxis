use std::path::Path;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=lean-src/");
    println!("cargo:rerun-if-changed=lakefile.lean");
    println!("cargo:rerun-if-changed=lean-toolchain");

    // lakefile.lean lives at the workspace root, two levels up from this
    // crate — cargo runs build scripts with cwd set to the crate dir, so
    // `lake build` must be pointed there explicitly or it can't find it.
    let manifest_dir = env!("CARGO_MANIFEST_DIR");
    let workspace_root = Path::new(manifest_dir)
        .parent()
        .and_then(Path::parent)
        .expect("tpt-syntaxis-core should be nested two levels under the workspace root");

    // Run `lake build` to ensure Lean files are fresh before Rust compilation
    let status = Command::new("lake")
        .arg("build")
        .current_dir(workspace_root)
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
