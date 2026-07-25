# tpt-syntaxis-core

Orchestrator, Search Compass, and search algorithms for TPT Syntaxis.

Houses the `DiscoveryBackend` trait, three backend implementations (symbolic, AI, hybrid), the `SearchCompass` for AI-guided heuristic search, and MCTS/beam search algorithms.

## Usage

```rust
use tpt_syntaxis_core::{Config, Orchestrator};

let config = Config::load("config.toml")?;
let orchestrator = Orchestrator::new(config).await?;
orchestrator.run().await?;
```

## License

MIT OR Apache-2.0
