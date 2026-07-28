use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Stdio;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use serde_json::{json, Value};
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tokio::process::{Child, Command};
use tokio::sync::{mpsc, oneshot, Mutex};

use crate::rpc::{JsonRpcMessage, JsonRpcRequest, JsonRpcResponse};
use crate::state::LeanServerInfo;
use crate::{BridgeError, Result};

pub struct LeanServer {
    child: Child,
    stdin_tx: mpsc::Sender<Vec<u8>>,
    pending: Arc<Mutex<HashMap<u64, oneshot::Sender<JsonRpcResponse>>>>,
    next_id: AtomicU64,
    reader_handle: Option<tokio::task::JoinHandle<()>>,
    notif_rx: mpsc::Receiver<crate::rpc::JsonRpcNotification>,
}

impl LeanServer {
    pub async fn spawn(lean_path: Option<&str>) -> Result<Self> {
        let lean_cmd = lean_path.unwrap_or("lean");
        let mut child = Command::new(lean_cmd)
            .arg("--server")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true)
            .spawn()
            .map_err(|e| BridgeError::SpawnFailed(e.to_string()))?;

        let stdin = child.stdin.take().ok_or(BridgeError::SpawnFailed(
            "Failed to capture stdin".to_string(),
        ))?;
        let stdout = child.stdout.take().ok_or(BridgeError::SpawnFailed(
            "Failed to capture stdout".to_string(),
        ))?;

        let (stdin_tx, mut stdin_rx) = mpsc::channel::<Vec<u8>>(32);
        let (notif_tx, notif_rx) = mpsc::channel::<crate::rpc::JsonRpcNotification>(64);
        let pending: Arc<Mutex<HashMap<u64, oneshot::Sender<JsonRpcResponse>>>> =
            Arc::new(Mutex::new(HashMap::new()));
        let pending_clone = pending.clone();

        // Spawn stdin writer task
        let mut stdin = stdin;
        tokio::spawn(async move {
            while let Some(data) = stdin_rx.recv().await {
                let _ = stdin.write_all(&data).await;
                let _ = stdin.flush().await;
            }
        });

        // Spawn stdout reader task
        let reader = BufReader::new(stdout);
        let mut lines = reader.lines();
        let reader_handle = tokio::spawn(async move {
            while let Ok(Some(line)) = lines.next_line().await {
                if let Some(msg) = JsonRpcMessage::parse(&line) {
                    match msg {
                        JsonRpcMessage::Response(resp) => {
                            if let Some(id) = resp.id {
                                let mut pending = pending_clone.lock().await;
                                if let Some(tx) = pending.remove(&id) {
                                    let _ = tx.send(resp);
                                }
                            }
                        }
                        JsonRpcMessage::Notification(notif) => {
                            let _ = notif_tx.send(notif).await;
                        }
                        _ => {}
                    }
                }
            }
        });

        Ok(Self {
            child,
            stdin_tx,
            pending,
            next_id: AtomicU64::new(1),
            reader_handle: Some(reader_handle),
            notif_rx,
        })
    }

    pub async fn send_request(&mut self, method: &str, params: Option<Value>) -> Result<Value> {
        let id = self.next_id.fetch_add(1, Ordering::SeqCst);
        let request = JsonRpcRequest::new(id, method, params);
        let mut msg = serde_json::to_vec(&request)?;
        msg.push(b'\n');

        let (tx, rx) = oneshot::channel();
        {
            let mut pending = self.pending.lock().await;
            pending.insert(id, tx);
        }

        self.stdin_tx
            .send(msg)
            .await
            .map_err(|_| BridgeError::NotRunning)?;

        let response = tokio::time::timeout(std::time::Duration::from_secs(30), rx)
            .await
            .map_err(|_| BridgeError::Timeout)?
            .map_err(|_| BridgeError::NotRunning)?;

        if let Some(error) = response.error {
            return Err(BridgeError::RpcError(format!(
                "Code {}: {}",
                error.code, error.message
            )));
        }

        Ok(response.result.unwrap_or(Value::Null))
    }

    pub async fn send_notification(&mut self, method: &str, params: Option<Value>) -> Result<()> {
        let notification = crate::rpc::JsonRpcNotification {
            jsonrpc: "2.0".to_string(),
            method: method.to_string(),
            params,
        };
        let mut msg = serde_json::to_vec(&notification)?;
        msg.push(b'\n');

        self.stdin_tx
            .send(msg)
            .await
            .map_err(|_| BridgeError::NotRunning)?;

        Ok(())
    }

    pub async fn initialize(&mut self) -> Result<LeanServerInfo> {
        let params = json!({
            "processId": std::process::id(),
            "capabilities": {},
            "rootUri": format!("file:///{}", std::env::current_dir().unwrap_or_default().display()),
        });

        let result = self.send_request("initialize", Some(params)).await?;

        let info: LeanServerInfo = serde_json::from_value(result).unwrap_or_default();

        self.send_notification("initialized", Some(json!({})))
            .await?;

        Ok(info)
    }

    pub async fn lean_version(&mut self) -> Result<String> {
        let result = self.send_request("lean/getVersion", None).await?;
        Ok(result
            .get("version")
            .and_then(|v| v.as_str())
            .unwrap_or("unknown")
            .to_string())
    }

    pub async fn open_file(&mut self, file_path: &PathBuf) -> Result<()> {
        let uri = format!("file:///{}", file_path.display());
        let text = tokio::fs::read_to_string(file_path).await?;

        self.send_notification(
            "textDocument/didOpen",
            Some(json!({
                "textDocument": {
                    "uri": uri,
                    "languageId": "lean4",
                    "version": 1,
                    "text": text
                }
            })),
        )
        .await
    }

    pub async fn change_file(&mut self, uri: &str, version: i64, text: &str) -> Result<()> {
        self.send_notification(
            "textDocument/didChange",
            Some(json!({
                "textDocument": {
                    "uri": uri,
                    "version": version
                },
                "contentChanges": [{
                    "text": text
                }]
            })),
        )
        .await
    }

    pub async fn rpc_call(&mut self, method: &str, params: Option<Value>) -> Result<Value> {
        self.send_request(
            "$/lean/rpc/rpcCall",
            Some(json!({
                "method": method,
                "params": params.unwrap_or(Value::Null)
            })),
        )
        .await
    }

    pub fn is_running(&mut self) -> bool {
        matches!(self.child.try_wait(), Ok(None))
    }

    pub async fn recv_notification(&mut self) -> Option<crate::rpc::JsonRpcNotification> {
        self.notif_rx.recv().await
    }

    pub async fn shutdown(mut self) -> Result<()> {
        let _ = self.send_request("shutdown", None).await;
        let _ = self.send_notification("exit", None).await;
        let _ = self.child.kill().await;
        if let Some(handle) = self.reader_handle.take() {
            handle.abort();
        }
        Ok(())
    }
}
