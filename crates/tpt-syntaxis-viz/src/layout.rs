use super::tree::{ProofTree, ProofTreeNode};

#[derive(Debug, Clone)]
pub struct NodeLayout {
    pub id: usize,
    pub x: f64,
    pub y: f64,
    pub subtree_width: f64,
}

impl ProofTree {
    /// Compute post-order subtree-width layout.
    /// Each node is centered above its children; leaf nodes get unit width.
    /// Returns a Vec<NodeLayout> indexed by node id.
    pub fn compute_layout(
        &self,
        node_width: f64,
        node_height: f64,
        h_gap: f64,
        v_gap: f64,
    ) -> Vec<NodeLayout> {
        let root = self.find_root();
        let mut layouts = vec![
            NodeLayout {
                id: 0,
                x: 0.0,
                y: 0.0,
                subtree_width: 0.0
            };
            self.nodes.len()
        ];
        self.post_order_layout(root, &mut layouts, node_width, node_height, h_gap, v_gap);

        // Shift so the leftmost edge is at 0
        if let Some(min_x) = layouts
            .iter()
            .map(|l| l.x)
            .min_by(|a, b| a.partial_cmp(b).unwrap())
        {
            for layout in &mut layouts {
                layout.x -= min_x;
            }
        }

        layouts
    }

    fn find_root(&self) -> usize {
        let mut is_child = vec![false; self.nodes.len()];
        for node in &self.nodes {
            for &child in &node.children {
                if child < self.nodes.len() {
                    is_child[child] = true;
                }
            }
        }
        is_child.iter().position(|&c| !c).unwrap_or(0)
    }

    fn post_order_layout(
        &self,
        node_id: usize,
        layouts: &mut Vec<NodeLayout>,
        node_width: f64,
        node_height: f64,
        h_gap: f64,
        v_gap: f64,
    ) -> f64 {
        let node = &self.nodes[node_id];

        if node.children.is_empty() {
            let w = node_width;
            layouts[node_id] = NodeLayout {
                id: node_id,
                x: 0.0,
                y: node.depth as f64 * (node_height + v_gap),
                subtree_width: w,
            };
            return w;
        }

        // Post-order: compute children first
        let mut child_layouts: Vec<(usize, f64)> = Vec::new();
        for &child_id in &node.children {
            if child_id < self.nodes.len() {
                let w = self.post_order_layout(
                    child_id,
                    layouts,
                    node_width,
                    node_height,
                    h_gap,
                    v_gap,
                );
                child_layouts.push((child_id, w));
            }
        }

        // Compute total width needed for children
        let total_children_width: f64 = child_layouts.iter().map(|(_, w)| *w).sum();
        let gaps = if child_layouts.len() > 1 {
            h_gap * (child_layouts.len() - 1) as f64
        } else {
            0.0
        };
        let subtree_width = total_children_width + gaps;

        // Position children left-to-right and center parent above them
        let mut x_offset = 0.0;
        for &(child_id, child_width) in &child_layouts {
            layouts[child_id].x = x_offset;
            x_offset += child_width + h_gap;
        }

        let parent_x = (subtree_width - node_width) / 2.0;
        let parent_y = node.depth as f64 * (node_height + v_gap);

        layouts[node_id] = NodeLayout {
            id: node_id,
            x: parent_x,
            y: parent_y,
            subtree_width,
        };

        subtree_width
    }
}

impl ProofTreeNode {
    pub fn layout_x(&self, layouts: &[NodeLayout]) -> f64 {
        layouts.get(self.id).map(|l| l.x).unwrap_or(0.0)
    }

    pub fn layout_y(&self, layouts: &[NodeLayout]) -> f64 {
        layouts.get(self.id).map(|l| l.y).unwrap_or(0.0)
    }
}
