/// Simple matrix type for basic linear algebra operations.
#[derive(Debug, Clone)]
pub struct Matrix {
    pub rows: usize,
    pub cols: usize,
    pub data: Vec<Vec<f64>>,
}

impl Matrix {
    pub fn new(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            data: vec![vec![0.0; cols]; rows],
        }
    }

    pub fn from_vec(data: Vec<Vec<f64>>) -> Self {
        let rows = data.len();
        let cols = data.first().map_or(0, |r| r.len());
        Self { rows, cols, data }
    }

    pub fn identity(n: usize) -> Self {
        let mut m = Self::new(n, n);
        for i in 0..n {
            m.data[i][i] = 1.0;
        }
        m
    }

    pub fn determinant(&self) -> f64 {
        assert_eq!(self.rows, self.cols, "Determinant requires square matrix");
        let n = self.rows;
        if n == 1 {
            return self.data[0][0];
        }
        if n == 2 {
            return self.data[0][0] * self.data[1][1] - self.data[0][1] * self.data[1][0];
        }

        let mut det = 0.0;
        for j in 0..n {
            let minor = self.minor(0, j);
            let sign = if j % 2 == 0 { 1.0 } else { -1.0 };
            det += sign * self.data[0][j] * minor.determinant();
        }
        det
    }

    fn minor(&self, row: usize, col: usize) -> Self {
        let mut data = Vec::new();
        for i in 0..self.rows {
            if i == row {
                continue;
            }
            let mut new_row = Vec::new();
            for j in 0..self.cols {
                if j == col {
                    continue;
                }
                new_row.push(self.data[i][j]);
            }
            data.push(new_row);
        }
        Self::from_vec(data)
    }

    pub fn multiply(&self, other: &Matrix) -> Option<Matrix> {
        if self.cols != other.rows {
            return None;
        }
        let mut result = Matrix::new(self.rows, other.cols);
        for (i, row) in self.data.iter().enumerate() {
            for (j, _) in other.data[0].iter().enumerate() {
                for (k, &row_k) in row.iter().enumerate().take(self.cols) {
                    result.data[i][j] += row_k * other.data[k][j];
                }
            }
        }
        Some(result)
    }

    pub fn transpose(&self) -> Matrix {
        let mut result = Matrix::new(self.cols, self.rows);
        for i in 0..self.rows {
            for j in 0..self.cols {
                result.data[j][i] = self.data[i][j];
            }
        }
        result
    }
}

/// Solve a system of linear equations using Gaussian elimination.
pub fn solve_linear_system(a: &Matrix, b: &[f64]) -> Option<Vec<f64>> {
    let n = a.rows;
    assert_eq!(n, a.cols, "Matrix must be square");
    assert_eq!(n, b.len(), "Dimensions must match");

    let mut aug = a.clone();
    for (i, row) in aug.data.iter_mut().enumerate().take(n) {
        row.push(b[i]);
    }

    // Forward elimination
    for col in 0..n {
        // Find pivot
        let mut max_row = col;
        for row in (col + 1)..n {
            if aug.data[row][col].abs() > aug.data[max_row][col].abs() {
                max_row = row;
            }
        }
        aug.data.swap(col, max_row);

        if aug.data[col][col].abs() < 1e-10 {
            return None; // Singular
        }

        for row in (col + 1)..n {
            let factor = aug.data[row][col] / aug.data[col][col];
            for j in col..=n {
                aug.data[row][j] -= factor * aug.data[col][j];
            }
        }
    }

    // Back substitution
    let mut x = vec![0.0; n];
    for i in (0..n).rev() {
        x[i] = aug.data[i][n];
        for j in (i + 1)..n {
            x[i] -= aug.data[i][j] * x[j];
        }
        x[i] /= aug.data[i][i];
    }

    Some(x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_determinant_2x2() {
        let m = Matrix::from_vec(vec![vec![1.0, 2.0], vec![3.0, 4.0]]);
        assert!((m.determinant() - (-2.0)).abs() < 1e-10);
    }

    #[test]
    fn test_multiply() {
        let a = Matrix::from_vec(vec![vec![1.0, 2.0], vec![3.0, 4.0]]);
        let b = Matrix::from_vec(vec![vec![5.0, 6.0], vec![7.0, 8.0]]);
        let c = a.multiply(&b).unwrap();
        assert!((c.data[0][0] - 19.0).abs() < 1e-10);
        assert!((c.data[0][1] - 22.0).abs() < 1e-10);
        assert!((c.data[1][0] - 43.0).abs() < 1e-10);
        assert!((c.data[1][1] - 50.0).abs() < 1e-10);
    }

    #[test]
    fn test_solve() {
        // 2x + y = 11, 5x + 7y = 13
        // x = 64/9, y = -29/9
        let a = Matrix::from_vec(vec![vec![2.0, 1.0], vec![5.0, 7.0]]);
        let b = vec![11.0, 13.0];
        let x = solve_linear_system(&a, &b).unwrap();
        assert!((x[0] - 64.0 / 9.0).abs() < 1e-6);
        assert!((x[1] - (-29.0 / 9.0)).abs() < 1e-6);
    }
}
