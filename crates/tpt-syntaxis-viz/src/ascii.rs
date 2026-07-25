use super::tree::ProofTree;

impl ProofTree {
    pub fn to_ascii(&self) -> String {
        let mut output = format!("Proof Tree: {}\n", self.metadata.theorem_name);
        output.push_str(&"=".repeat(40));
        output.push('\n');

        for node in &self.nodes {
            let indent = "  ".repeat(node.depth);
            let connector = if node.children.is_empty() { "└── " } else { "├── " };
            let status = if node.is_terminal { " ✓" } else { "" };

            output.push_str(&format!(
                "{}{}[{}] {}{}\n",
                indent,
                connector,
                node.id,
                node.tactic,
                status
            ));
        }

        output.push_str(&"=".repeat(40));
        output.push_str(&format!(
            "\nSteps: {} | Depth: {} | Branches: {:.1}\n",
            self.metadata.total_steps,
            self.metadata.max_depth,
            self.metadata.branching_factor
        ));

        output
    }
}
