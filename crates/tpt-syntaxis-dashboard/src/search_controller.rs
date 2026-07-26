use std::sync::Arc;
use tokio::sync::Mutex;
use tokio::task::JoinHandle;
use tpt_syntaxis_core::{Config, Orchestrator};

#[derive(Clone)]
pub struct SearchController {
    inner: Arc<Mutex<SearchInner>>,
}

struct SearchInner {
    handle: Option<JoinHandle<()>>,
}

impl SearchController {
    pub fn new() -> Self {
        Self {
            inner: Arc::new(Mutex::new(SearchInner { handle: None })),
        }
    }

    pub async fn start(&self, config: Config) {
        let mut inner = self.inner.lock().await;

        if let Some(handle) = inner.handle.take() {
            handle.abort();
        }

        let handle = tokio::spawn(async move {
            let result: anyhow::Result<()> = async {
                let orchestrator = Orchestrator::new(config).await?;
                orchestrator.run().await?;
                Ok(())
            }
            .await;
            if let Err(e) = result {
                tracing::error!("Search failed: {}", e);
            }
        });

        inner.handle = Some(handle);
    }

    pub async fn stop(&self) {
        let mut inner = self.inner.lock().await;
        if let Some(handle) = inner.handle.take() {
            handle.abort();
            tracing::info!("Search stopped by user");
        }
    }

    #[allow(dead_code)]
    pub async fn is_running(&self) -> bool {
        let inner = self.inner.lock().await;
        match &inner.handle {
            Some(handle) => !handle.is_finished(),
            None => false,
        }
    }
}
