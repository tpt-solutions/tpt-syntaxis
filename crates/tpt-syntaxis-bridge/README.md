# tpt-syntaxis-bridge

Lean 4 LSP/JSON-RPC bridge for TPT Syntaxis — the sole point of contact between Rust and the Lean proof assistant.

## Overview

`tpt-syntaxis-bridge` spawns and manages a `lean --server` child process, providing a typed async Rust interface for all JSON-RPC communication. It handles:

- **Process lifecycle**: Spawn, monitor, and gracefully shut down the Lean server
- **JSON-RPC protocol**: Full bidirectional communication with request/response matching
- **Tactic state synchronization**: In-memory representation of goals, local context, and messages
- **Document operations**: `textDocument/didOpen`, `textDocument/didChange`, `$/lean/rpc/rpcCall`
- **Concurrent queries**: Async channels for parallel tactic state queries from multiple search branches
- **Notification dispatch**: LSP diagnostics, sorry warnings, and other server notifications

## Architecture

```
Rust (TPT Syntaxis)                    Lean 4 Server
┌─────────────────┐                    ┌─────────────────┐
│   LeanServer    │◀── stdin ─────────│  lean --server   │
│                 │──── stdout ──────▶│                   │
│  ┌───────────┐  │                    │  JSON-RPC handler│
│  │ pending   │  │                    └─────────────────┘
│  │ (id→oneshot)│ │
│  └───────────┘  │
│  ┌───────────┐  │
│  │ notif_rx  │  │
│  │ (mpsc)    │  │
│  └───────────┘  │
└─────────────────┘
```

## Quick Start

```rust
use tpt_syntaxis_bridge::LeanServer;

// Spawn a Lean server
let mut server = LeanServer::spawn(None).await?;

// Initialize the LSP handshake
let info = server.initialize().await?;
println!("Lean version: {:?}", server.lean_version().await?);

// Open a file
server.open_file(&"proof.lean".into()).await?;

// Send a tactic change
server.change_file("file:///proof.lean", 2, "theorem x : True := by\n  trivial").await?;

// Query tactic state
let state = server.rpc_call("getGoalState", None).await?;

// Shut down cleanly
server.shutdown().await?;
```

## Key Types

| Type | Description |
|------|-------------|
| `LeanServer` | Main entry point — manages the Lean child process and all communication |
| `LeanTacticState` | In-memory tactic state: goals, local context, messages |
| `LeanGoal` | A single proof goal with hypothesis and target |
| `LeanMessage` | LSP diagnostic messages (errors, warnings, info) |
| `JsonRpcMessage` | Parsed JSON-RPC message (Request, Response, or Notification) |
| `BridgeError` | Error type for all bridge operations |

## Safety

- All `unsafe` in FFI functions is bounded by preconditions documented on each function
- Process spawned with `kill_on_drop(true)` to prevent zombie processes
- 30-second timeout on all RPC requests to prevent hangs
- Graceful shutdown sends proper LSP shutdown/exit sequence

## License

MIT OR Apache-2.0
