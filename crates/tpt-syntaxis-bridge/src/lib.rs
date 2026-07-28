mod process;
mod rpc;
mod state;

pub use process::LeanServer;
pub use rpc::{JsonRpcMessage, JsonRpcNotification, JsonRpcRequest, JsonRpcResponse};
pub use state::{LeanGoal, LeanLocalContext, LeanMessage, LeanServerInfo, LeanTacticState};

use thiserror::Error;

#[derive(Error, Debug)]
pub enum BridgeError {
    #[error("Failed to spawn lean server: {0}")]
    SpawnFailed(String),

    #[error("JSON-RPC error: {0}")]
    RpcError(String),

    #[error("IO error: {0}")]
    Io(#[from] std::io::Error),

    #[error("Serialize error: {0}")]
    Serialize(#[from] serde_json::Error),

    #[error("Server not running")]
    NotRunning,

    #[error("Timeout waiting for response")]
    Timeout,

    #[error("Invalid document URI: {0}")]
    InvalidUri(String),
}

pub type Result<T> = std::result::Result<T, BridgeError>;
