// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a picture to standard output. With `save`, it writes the scene instead.

#![dialect(Rust)]

mod flaws;
mod save;

use std::io::Write;

const USAGE: &str = "usage: demo plain|fast|save stairs|town|room|hall|desk WIDTH HEIGHT > FILE";

fn main() {
    let word = |at| std::env::args().nth(at).expect(USAGE);
    let width: u16 = word(3).parse().expect(USAGE);
    let height: u16 = word(4).parse().expect(USAGE);
    let scene = scenes::named(&word(2), width, height).expect(USAGE);
    if let Err(flaw) = ordinary::check(&scene) {
        eprintln!("the scene is refused: {}", flaws::explain(flaw));
        std::process::exit(1);
    }

    let pixels = match word(1).as_str() {
        "plain" => plain::render(&scene),
        "fast" => fast::render(&scene),
        "save" => return std::io::stdout().write_all(&save::file(&scene)).unwrap(),
        _ => panic!("{USAGE}"),
    };

    let mut file = format!("P6 {width} {height} 255\n").into_bytes();
    for pixel in pixels {
        file.extend_from_slice(&[pixel.red, pixel.green, pixel.blue]);
    }
    std::io::stdout().write_all(&file).unwrap();
}
