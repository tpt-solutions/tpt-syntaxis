pub mod minimize;
pub mod proof;

pub use minimize::{HeuristicVerifier, MinimizationResult, Minimizer, TacticVerifier};
pub use proof::{TacticProof, TacticStep};
