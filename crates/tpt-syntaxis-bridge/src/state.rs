use serde::{Deserialize, Serialize};
use serde_json::Value;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LeanServerInfo {
    pub capabilities: Value,
    #[serde(default, rename = "serverInfo")]
    pub server_info: Option<ServerInfo>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ServerInfo {
    pub name: String,
    pub version: Option<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LeanTacticState {
    pub goals: Vec<LeanGoal>,
    pub messages: Vec<LeanMessage>,
    pub tactic_pos: Option<Value>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LeanGoal {
    pub name: Option<String>,
    pub hypothesis: Vec<LeanHypothesis>,
    pub target: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LeanHypothesis {
    pub name: String,
    #[serde(rename = "type")]
    pub type_name: String,
    pub value: Option<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LeanLocalContext {
    pub hypotheses: Vec<LeanHypothesis>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LeanMessage {
    pub severity: String,
    pub pos: Option<Value>,
    pub end_pos: Option<Value>,
    pub data: String,
}

impl LeanTacticState {
    pub fn is_goals_empty(&self) -> bool {
        self.goals.is_empty()
    }

    pub fn goal_count(&self) -> usize {
        self.goals.len()
    }

    pub fn targets(&self) -> Vec<&str> {
        self.goals.iter().map(|g| g.target.as_str()).collect()
    }

    pub fn from_rpc_response(value: &Value) -> Self {
        let goals = value
            .get("goals")
            .and_then(|v| serde_json::from_value(v.clone()).ok())
            .unwrap_or_default();

        let messages = value
            .get("messages")
            .and_then(|v| serde_json::from_value(v.clone()).ok())
            .unwrap_or_default();

        Self {
            goals,
            messages,
            tactic_pos: value.get("tacticPos").cloned(),
        }
    }
}
