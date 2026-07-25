use std::collections::HashMap;
use std::collections::HashSet;

/// TF-IDF vector index for semantic search over Mathlib theorems.
/// No external API calls — fully local, preserves zero-cost symbolic mode.
#[derive(Debug, Clone)]
pub struct VectorIndex {
    /// Vocabulary: term -> index in the vector
    vocabulary: HashMap<String, usize>,
    /// IDF weights per term
    idf: Vec<f64>,
    /// Pre-computed TF-IDF vectors per entry index
    vectors: Vec<Vec<f64>>,
    /// Number of documents
    num_docs: usize,
}

impl VectorIndex {
    pub fn new() -> Self {
        Self {
            vocabulary: HashMap::new(),
            idf: Vec::new(),
            vectors: Vec::new(),
            num_docs: 0,
        }
    }

    /// Build the index from a list of (entry_index, text) pairs.
    pub fn build(docs: &[(usize, &str)]) -> Self {
        let mut index = Self::new();
        if docs.is_empty() {
            return index;
        }

        index.num_docs = docs.len();

        // Step 1: Build vocabulary and document frequency
        let mut doc_freq: HashMap<String, usize> = HashMap::new();
        let mut tokenized_docs: Vec<Vec<String>> = Vec::new();

        for (_idx, text) in docs {
            let tokens = tokenize(text);
            let unique_tokens: HashSet<&String> = tokens.iter().collect();
            for token in unique_tokens {
                *doc_freq.entry(token.clone()).or_insert(0) += 1;
            }
            tokenized_docs.push(tokens);
        }

        // Step 2: Assign vocabulary indices and compute IDF
        let mut vocab: Vec<(String, usize)> = doc_freq
            .iter()
            .map(|(term, &count)| (term.clone(), count))
            .collect();
        vocab.sort_by(|a, b| b.1.cmp(&a.1)); // Sort by frequency (most common first)

        index.vocabulary = vocab
            .iter()
            .enumerate()
            .map(|(i, (term, _))| (term.clone(), i))
            .collect();

        index.idf = vec![0.0; index.vocabulary.len()];
        for (term, &count) in &doc_freq {
            if let Some(&i) = index.vocabulary.get(term) {
                // Smoothed IDF: log(N / (df + 1)) + 1
                index.idf[i] = (index.num_docs as f64 / (count as f64 + 1.0)).ln() + 1.0;
            }
        }

        // Step 3: Compute TF-IDF vectors for each document
        index.vectors = Vec::with_capacity(docs.len());
        for tokens in &tokenized_docs {
            let mut tf: HashMap<String, usize> = HashMap::new();
            for token in tokens {
                *tf.entry(token.clone()).or_insert(0) += 1;
            }

            let mut vector = vec![0.0; index.vocabulary.len()];
            for (term, &count) in &tf {
                if let Some(&i) = index.vocabulary.get(term) {
                    let tf_val = count as f64 / tokens.len() as f64;
                    vector[i] = tf_val * index.idf[i];
                }
            }

            // L2 normalize
            let norm: f64 = vector.iter().map(|v| v * v).sum::<f64>().sqrt();
            if norm > 0.0 {
                for v in &mut vector {
                    *v /= norm;
                }
            }

            index.vectors.push(vector);
        }

        index
    }

    /// Find the top-k most similar entries to a query string.
    /// Returns (entry_index, score) pairs sorted by descending score.
    pub fn search(&self, query: &str, top_k: usize) -> Vec<(usize, f64)> {
        if self.vectors.is_empty() || self.vocabulary.is_empty() {
            return vec![];
        }

        let tokens = tokenize(query);
        let mut query_vector = vec![0.0; self.vocabulary.len()];

        let mut tf: HashMap<String, usize> = HashMap::new();
        for token in &tokens {
            *tf.entry(token.clone()).or_insert(0) += 1;
        }

        for (term, &count) in &tf {
            if let Some(&i) = self.vocabulary.get(term) {
                let tf_val = count as f64 / tokens.len().max(1) as f64;
                query_vector[i] = tf_val * self.idf[i];
            }
        }

        // L2 normalize query
        let norm: f64 = query_vector.iter().map(|v| v * v).sum::<f64>().sqrt();
        if norm > 0.0 {
            for v in &mut query_vector {
                *v /= norm;
            }
        }

        // Compute cosine similarity with each document
        let mut results: Vec<(usize, f64)> = self
            .vectors
            .iter()
            .enumerate()
            .map(|(i, doc_vec)| {
                let score: f64 = query_vector
                    .iter()
                    .zip(doc_vec.iter())
                    .map(|(q, d)| q * d)
                    .sum();
                (i, score)
            })
            .filter(|(_, score)| *score > 0.01) // Filter out very low matches
            .collect();

        results.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));
        results.truncate(top_k);
        results
    }

    pub fn len(&self) -> usize {
        self.num_docs
    }

    pub fn is_empty(&self) -> bool {
        self.num_docs == 0
    }
}

fn tokenize(text: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    for word in text.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '\'') {
        if word.len() <= 1 {
            continue;
        }
        let lower = word.to_lowercase();
        tokens.push(lower.clone());

        // Subword tokenization: split on underscores for better matching
        if lower.contains('_') {
            for subword in lower.split('_') {
                if subword.len() > 1 {
                    tokens.push(subword.to_string());
                }
            }
        }
    }
    tokens
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_tokenize() {
        let tokens = tokenize("Nat.add_comm (a b : Nat) : a + b = b + a");
        assert!(tokens.contains(&"nat".to_string()));
        assert!(tokens.contains(&"add_comm".to_string()));
        // Subword split: "add_comm" -> also produces "add" and "comm"
        assert!(tokens.contains(&"add".to_string()));
        assert!(tokens.contains(&"comm".to_string()));
    }

    #[test]
    fn test_build_and_search() {
        let docs = vec![
            (0, "theorem Nat.add_comm (a b : Nat) : a + b = b + a"),
            (1, "theorem Nat.mul_comm (a b : Nat) : a * b = b * a"),
            (2, "theorem List.length_nil : List.length [] = 0"),
            (3, "theorem Fin.val_mk (n : Nat) : (Fin.mk val proof).val = val"),
        ];

        let index = VectorIndex::build(&docs);
        assert_eq!(index.len(), 4);
        assert!(!index.is_empty());

        // Search for "add" — should match Nat.add_comm via subword tokenization
        let results = index.search("add", 2);
        assert!(!results.is_empty());
        // Nat.add_comm should be most relevant
        assert_eq!(results[0].0, 0);
    }

    #[test]
    fn test_search_empty() {
        let index = VectorIndex::new();
        let results = index.search("anything", 5);
        assert!(results.is_empty());
    }

    #[test]
    fn test_cosine_similarity_positive() {
        let docs = vec![
            (0, "theorem add_zero (a : Nat) : a + 0 = a"),
            (1, "theorem mul_one (a : Nat) : a * 1 = a"),
        ];
        let index = VectorIndex::build(&docs);

        // Search for "add" — matches via subword tokenization
        let results = index.search("add", 2);
        assert!(!results.is_empty());
        assert!(results[0].1 > 0.0);
    }
}
