# tpt-syntaxis-bridge

Lean 4 LSP/JSON-RPC bridge for TPT Syntaxis.

Spawns and manages `lean --server` as a child process, providing a typed Rust interface for JSON-RPC communication. Handles tactic state synchronization, text document operations, and concurrent query routing.

## Usage

```rust
use tpt_syntaxis_bridge::LeanBridge;

let bridge = LeanBridge::spawn().await?;
let version = bridge.lean_version().await?;
```

## License

MIT OR Apache-2.0
