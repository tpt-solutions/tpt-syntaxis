use crate::patterns::GoalPattern;
use serde::{Deserialize, Serialize};
use tpt_syntaxis_extract::MathlibIndex;

#[cfg(test)]
use tpt_syntaxis_extract::IndexEntry;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Recommendation {
    pub tactic: String,
    pub confidence: f64,
    pub reason: String,
    pub similar_theorems: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct RecommendationContext {
    pub goal_target: String,
    pub hypothesis: Vec<String>,
    pub current_proof: Vec<String>,
}

pub struct Recommender<'a> {
    index: &'a MathlibIndex,
}

impl<'a> Recommender<'a> {
    pub fn new(index: &'a MathlibIndex) -> Self {
        Self { index }
    }

    pub fn recommend(&self, ctx: &RecommendationContext, top_k: usize) -> Vec<Recommendation> {
        let mut recommendations = Vec::new();

        // 1. Pattern-based recommendations
        let pattern = GoalPattern::analyze(&ctx.goal_target);
        for tactic in pattern.suggested_tactics() {
            recommendations.push(Recommendation {
                tactic: tactic.0,
                confidence: tactic.1,
                reason: format!("Goal pattern: {}", pattern.description()),
                similar_theorems: vec![],
            });
        }

        // 2. Similar theorem-based recommendations
        let similar = self.index.hybrid_search(&ctx.goal_target, top_k);
        for (idx, score) in similar {
            if idx < self.index.entries.len() {
                let entry = &self.index.entries[idx];
                // Extract tactic patterns from the theorem name/statement
                let tactics = self.infer_tactics_from_statement(&entry.statement);
                for tactic in tactics {
                    recommendations.push(Recommendation {
                        tactic,
                        confidence: score * 0.8,
                        reason: format!("Similar to {}", entry.name),
                        similar_theorems: vec![entry.name.clone()],
                    });
                }
            }
        }

        // 3. Deduplicate and rank
        recommendations.sort_by(|a, b| {
            b.confidence
                .partial_cmp(&a.confidence)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        recommendations.dedup_by(|a, b| a.tactic == b.tactic);
        recommendations.truncate(top_k);

        recommendations
    }

    pub fn similar_theorems(&self, target: &str, top_k: usize) -> Vec<(String, f64)> {
        self.index
            .hybrid_search(target, top_k)
            .into_iter()
            .filter_map(|(idx, score)| {
                if idx < self.index.entries.len() {
                    Some((self.index.entries[idx].name.clone(), score))
                } else {
                    None
                }
            })
            .collect()
    }

    fn infer_tactics_from_statement(&self, statement: &str) -> Vec<String> {
        let mut tactics = Vec::new();
        let lower = statement.to_lowercase();

        if lower.contains("+") || lower.contains("*") || lower.contains("=") {
            tactics.push("norm_num".to_string());
        }
        if lower.contains("≤") || lower.contains("≥") || lower.contains("<") || lower.contains(">")
        {
            tactics.push("omega".to_string());
            tactics.push("linarith".to_string());
        }
        if lower.contains("comm") {
            tactics.push("simp".to_string());
        }
        if lower.contains("list") || lower.contains("array") {
            tactics.push("simp".to_string());
        }
        if lower.contains("induction") || lower.contains("rec") {
            tactics.push("induction".to_string());
        }

        if tactics.is_empty() {
            tactics.push("simp".to_string());
            tactics.push("aesop".to_string());
        }

        tactics
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_recommender_basic() {
        let mut index = MathlibIndex::new();
        index.add_entry(IndexEntry {
            name: "Nat.add_comm".to_string(),
            file: "test.lean".to_string(),
            line: 0,
            statement: "theorem Nat.add_comm (a b : Nat) : a + b = b + a".to_string(),
            imports: vec![],
            tags: vec!["fundamental".to_string()],
        });
        index.build_vector_index();

        let recommender = Recommender::new(&index);
        let ctx = RecommendationContext {
            goal_target: "a + b = b + a".to_string(),
            hypothesis: vec![],
            current_proof: vec![],
        };

        let recs = recommender.recommend(&ctx, 5);
        assert!(!recs.is_empty());
        assert!(recs[0].confidence > 0.0);
    }

    #[test]
    fn test_similar_theorems() {
        let mut index = MathlibIndex::new();
        index.add_entry(IndexEntry {
            name: "Nat.add_comm".to_string(),
            file: "test.lean".to_string(),
            line: 0,
            statement: "theorem Nat.add_comm : a + b = b + a".to_string(),
            imports: vec![],
            tags: vec![],
        });
        index.build_vector_index();

        let recommender = Recommender::new(&index);
        let similar = recommender.similar_theorems("add_comm", 5);
        assert!(!similar.is_empty());
    }
}
