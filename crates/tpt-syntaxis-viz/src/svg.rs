use super::tree::ProofTree;

impl ProofTree {
    pub fn to_svg(&self) -> String {
        let node_width = 160;
        let node_height = 40;
        let h_gap = 20;
        let v_gap = 60;

        // Simple layout: depth-based y, index-based x
        let mut svg = format!(
            r#"<svg xmlns="http://www.w3.org/2000/svg" width="{}" height="{}">
<style>
  .node {{ fill: #1e293b; stroke: #38bdf8; stroke-width: 2; rx: 8; }}
  .node-terminal {{ fill: #1e3a2f; stroke: #4ade80; }}
  .label {{ fill: #e2e8f0; font-family: monospace; font-size: 12px; text-anchor: middle; dominant-baseline: central; }}
  .title {{ fill: #38bdf8; font-family: sans-serif; font-size: 14px; font-weight: bold; }}
</style>
<text x="10" y="20" class="title">{}</text>
"#,
            self.nodes.len() * (node_width + h_gap) + 20,
            (self.metadata.max_depth + 2) * (node_height + v_gap) + 40,
            self.metadata.theorem_name
        );

        for node in &self.nodes {
            let x = node.id * (node_width + h_gap) + 10;
            let y = node.depth * (node_height + v_gap) + 40;
            let class = if node.is_terminal {
                "node-terminal"
            } else {
                "node"
            };

            svg.push_str(&format!(
                r#"<rect x="{}" y="{}" width="{}" height="{}" class="{}"/>
<text x="{}" y="{}" class="label">{}</text>
"#,
                x,
                y,
                node_width,
                node_height,
                class,
                x + node_width / 2,
                y + node_height / 2,
                truncate(&node.tactic, 18)
            ));

            // Draw edges to children
            for &child_id in &node.children {
                if child_id < self.nodes.len() {
                    let cx = child_id * (node_width + h_gap) + 10 + node_width / 2;
                    let cy = self.nodes[child_id].depth * (node_height + v_gap) + 40;
                    let px = x + node_width / 2;
                    let py = y + node_height;
                    svg.push_str(&format!(
                        "<line x1=\"{}\" y1=\"{}\" x2=\"{}\" y2=\"{}\" stroke=\"#475569\" stroke-width=\"1\"/>",
                        px, py, cx, cy
                    ));
                }
            }
        }

        svg.push_str("</svg>");
        svg
    }
}

fn truncate(s: &str, max_len: usize) -> String {
    if s.len() <= max_len {
        s.to_string()
    } else {
        format!("{}...", &s[..max_len - 3])
    }
}
