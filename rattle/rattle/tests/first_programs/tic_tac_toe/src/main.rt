// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

#[derive(Debug, Clone, Copy, PartialEq)]
enum Player {
    X,
    O,
}

#[derive(Debug)]
enum MoveError {
    OffBoard(usize),
    Taken { square: usize, by: Player },
}

const LINES: [[usize; 3]; 8] = [
    [0, 1, 2], [3, 4, 5], [6, 7, 8], // rows
    [0, 3, 6], [1, 4, 7], [2, 5, 8], // columns
    [0, 4, 8], [2, 4, 6],            // diagonals
];

struct Game {
    board: [Option<Player>; 9],
    turn: Player,
}

impl Game {
    fn new() -> Self {
        Self { board: [None; 9], turn: Player::X }
    }

    fn play(&mut self, square: usize) -> Result<(), MoveError> {
        if square >= self.board.len() {
            return Err(MoveError::OffBoard(square));
        }
        if let Some(by) = self.board[square] {
            return Err(MoveError::Taken { square, by });
        }
        self.board[square] = Some(self.turn);
        self.turn = match self.turn {
            Player::X => Player::O,
            Player::O => Player::X,
        };
        Ok(())
    }

    fn winner(&self) -> Option<Player> {
        [Player::X, Player::O].into_iter().find(|&player| {
            LINES
                .iter()
                .any(|line| line.iter().all(|&i| self.board[i] == Some(player)))
        })
    }

    fn print(&self) {
        for row in self.board.chunks(3) {
            let marks: Vec<&str> = row
                .iter()
                .map(|square| match square {
                    Some(Player::X) => "X",
                    Some(Player::O) => "O",
                    None => ".",
                })
                .collect();
            println!("  {}", marks.join(" | "));
        }
    }
}

fn main() {
    let games = [vec![4, 1, 4, 0, 8, 9, 6, 3, 2], vec![0, 4, 8, 1, 7, 6, 2, 5, 3]];

    for (i, moves) in games.iter().enumerate() {
        println!("Game {}: {:?}", i + 1, moves);
        let mut game = Game::new();
        for &square in moves {
            match game.play(square) {
                Ok(()) => {}
                Err(MoveError::OffBoard(n)) => println!("There is no square {n}"),
                Err(MoveError::Taken { square, by }) => println!("{by:?} already has {square}"),
            }
        }
        game.print();
        match game.winner() {
            Some(player) => println!("{player:?} wins!\n"),
            None => println!("It's a draw.\n"),
        }
    }
}
