pub mod config;
pub mod backend;
pub mod compass;
pub mod search;
pub mod openrouter;
pub mod orchestrator;
pub mod parallel;
pub mod discovery_output;
pub mod verify;

pub use config::{Config, BackendMode};
pub use backend::{DiscoveryBackend, StateEvaluation};
pub use compass::{SearchCompass, CompassAdvice, Strategy, ProofShape};
pub use search::{MctsSearch, MctsConfig, BeamSearch, SearchResult, TranspositionTable, ProgressCallback, SearchProgress};
pub use openrouter::OpenRouterClient;
pub use orchestrator::Orchestrator;
pub use parallel::ParallelSearch;
pub use discovery_output::{DiscoveryWriter, DiscoveryRecord, ProgressRecord};
