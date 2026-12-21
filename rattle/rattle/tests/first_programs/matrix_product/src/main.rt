// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Display;
use std::ops::{AddAssign, Mul};

#[derive(Debug, Clone, PartialEq)]
struct Matrix<T> {
    rows: usize,
    cols: usize,
    cells: Vec<Vec<T>>,
}

impl<T> Matrix<T>
where
    T: Copy + Default + AddAssign + Mul<Output = T>,
{
    fn zeros(rows: usize, cols: usize) -> Self {
        Matrix { rows, cols, cells: vec![vec![T::default(); cols]; rows] }
    }

    fn from_rows(cells: Vec<Vec<T>>) -> Self {
        Matrix { rows: cells.len(), cols: cells[0].len(), cells }
    }

    fn multiply(&self, other: &Self) -> Result<Self, String> {
        if self.cols != other.rows {
            return Err(format!("{} columns do not match {} rows", self.cols, other.rows));
        }
        let mut result = Self::zeros(self.rows, other.cols);
        for i in 0..self.rows {
            for j in 0..other.cols {
                for k in 0..self.cols {
                    result.cells[i][j] += self.cells[i][k] * other.cells[k][j];
                }
            }
        }
        Ok(result)
    }

    fn transpose(&self) -> Self {
        let mut result = Self::zeros(self.rows, self.cols);
        for (i, row) in self.cells.iter().enumerate() {
            for (j, &value) in row.iter().enumerate() {
                result.cells[j][i] = value;
            }
        }
        result
    }
}

fn show<T: Display>(title: &str, matrix: &Matrix<T>) {
    println!("{title} ({}x{}):", matrix.rows, matrix.cols);
    for row in &matrix.cells {
        for value in row {
            print!("{value:>6}");
        }
        println!();
    }
}

fn main() -> Result<(), String> {
    let square = Matrix::from_rows(vec![vec![1, 1], vec![1, 0]]);
    let mut power = square.clone();
    for _ in 1..10 {
        power = power.multiply(&square)?;
    }
    show("Tenth power", &power);
    println!("Symmetric: {}", power == power.transpose());

    let weather = Matrix::from_rows(vec![vec![0.5, 0.5], vec![1.0, 0.0]]);
    show("Weather in two days", &weather.multiply(&weather)?);

    let wide = Matrix::from_rows(vec![vec![1, 2, 3], vec![4, 5, 6]]);
    show("Square times wide", &square.multiply(&wide)?);
    match wide.multiply(&square) {
        Ok(product) => show("Wide times square", &product),
        Err(message) => println!("Cannot multiply: {message}"),
    }

    show("Wide transposed", &wide.transpose());
    Ok(())
}
