pub mod config;
pub mod backend;
pub mod compass;
pub mod search;
pub mod openrouter;
pub mod orchestrator;
pub mod parallel;

pub use config::{Config, BackendMode};
pub use backend::DiscoveryBackend;
pub use compass::{SearchCompass, CompassAdvice, Strategy, ProofShape};
pub use search::{MctsSearch, BeamSearch, SearchResult};
pub use openrouter::OpenRouterClient;
pub use orchestrator::Orchestrator;
pub use parallel::ParallelSearch;
