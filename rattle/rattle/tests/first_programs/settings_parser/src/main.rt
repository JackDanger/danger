// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt;
use std::num::ParseIntError;

#[derive(Debug, Default)]
struct Settings {
    title: String,
    font_size: u32,
    dark_mode: bool,
    plugins: Vec<String>,
}

#[derive(Debug)]
enum SettingsError {
    MissingEquals(usize),
    UnknownKey(String),
    BadNumber(ParseIntError),
}

impl fmt::Display for SettingsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SettingsError::MissingEquals(line) => write!(f, "line {line} has no '='"),
            SettingsError::UnknownKey(key) => write!(f, "unknown key '{key}'"),
            SettingsError::BadNumber(err) => write!(f, "bad number: {err}"),
        }
    }
}

impl From<ParseIntError> for SettingsError {
    fn from(err: ParseIntError) -> Self {
        SettingsError::BadNumber(err)
    }
}

fn parse_settings(text: &str) -> Result<Settings, SettingsError> {
    let mut settings = Settings::default();

    for (index, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }

        let Some((key, value)) = line.split_once('=') else {
            return Err(SettingsError::MissingEquals(index + 1));
        };
        let value = value.trim();

        match key.trim() {
            "title" => settings.title = value.to_string(),
            "font_size" => settings.font_size = value.parse()?,
            "dark_mode" => settings.dark_mode = value == "yes" || value == "true",
            "plugins" => {
                settings.plugins = value.split(',').map(|p| p.trim().to_string()).collect();
            }
            other => return Err(SettingsError::UnknownKey(other.to_string())),
        }
    }

    Ok(settings)
}

fn main() {
    let samples = [
        "# editor\ntitle = My Notes\nfont_size = 14\n\ndark_mode = yes\nplugins = spell, outline",
        "title = Scratch\nfont_size = large",
        "title = Draft\ndark_mode",
        "volume = 11",
    ];

    for (i, sample) in samples.iter().enumerate() {
        println!("Sample {}:", i + 1);
        match parse_settings(sample) {
            Ok(settings) => {
                let theme = if settings.dark_mode { "dark" } else { "light" };
                println!("  {} at {}pt, {theme} theme", settings.title, settings.font_size);
                println!("  plugins: {:?}", settings.plugins);
            }
            Err(err) => println!("  error: {err}"),
        }
    }
}
