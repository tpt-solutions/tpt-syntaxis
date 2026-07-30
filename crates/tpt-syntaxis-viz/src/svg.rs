use super::layout::NodeLayout;
use super::tree::ProofTree;

impl ProofTree {
    pub fn to_svg(&self) -> String {
        let node_width = 160.0;
        let node_height = 40.0;
        let h_gap = 20.0;
        let v_gap = 60.0;

        let layouts = self.compute_layout(node_width, node_height, h_gap, v_gap);
        let svg_width = layouts
            .iter()
            .map(|l| l.x + node_width)
            .max_by(|a, b| a.partial_cmp(b).unwrap())
            .unwrap_or(800.0)
            + 20.0;
        let svg_height = (self.metadata.max_depth as f64 + 2.0) * (node_height + v_gap) + 40.0;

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
            svg_width,
            svg_height,
            self.metadata.theorem_name
        );

        // Draw edges first (behind nodes)
        for node in &self.nodes {
            for &child_id in &node.children {
                if child_id < self.nodes.len() {
                    let parent_layout = &layouts[node.id];
                    let child_layout = &layouts[child_id];
                    let px = parent_layout.x + node_width / 2.0;
                    let py = parent_layout.y + node_height;
                    let cx = child_layout.x + node_width / 2.0;
                    let cy = child_layout.y;
                    svg.push_str(&format!(
                        "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"#475569\" stroke-width=\"1\"/>",
                        px, py, cx, cy
                    ));
                }
            }
        }

        // Draw nodes
        for (i, node) in self.nodes.iter().enumerate() {
            let layout = &layouts[i];
            let x = layout.x + 10.0;
            let y = layout.y + 40.0;
            let class = if node.is_terminal {
                "node-terminal"
            } else {
                "node"
            };

            svg.push_str(&format!(
                r#"<rect x="{:.1}" y="{:.1}" width="{}" height="{}" class="{}"/>
<text x="{:.1}" y="{:.1}" class="label">{}</text>
"#,
                x,
                y,
                node_width,
                node_height,
                class,
                x + node_width / 2.0,
                y + node_height / 2.0,
                truncate(&node.tactic, 18)
            ));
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
