use anyhow::Result;
use tpt_syntaxis_core::{Config, Orchestrator};
use tracing_subscriber::EnvFilter;

#[tokio::main]
async fn main() -> Result<()> {
    tracing_subscriber::fmt()
        .with_env_filter(
            EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("info")),
        )
        .init();

    let config = if std::path::Path::new("config.toml").exists() {
        Config::load("config.toml")?.expand_env()
    } else {
        Config::default()
    };

    let orchestrator = Orchestrator::new(config).await?;
    orchestrator.run().await?;

    Ok(())
}
