//! The checker's own answers, apart from anything the model writes.
//!
//! [`keep`] moves the stdout that danger reads to a descriptor of the runtime's own, and points
//! descriptor 1 at stderr. From then on a model that prints, with `println!`, with
//! `std::io::stdout()` or with a raw `write(1, ..)`, writes to stderr, and only the runtime's
//! lines, written here, reach the stdout that danger and scripts parse for verdicts.

use std::fmt;
use std::io::Write;
use std::sync::OnceLock;

static OUT: OnceLock<std::fs::File> = OnceLock::new();

/// Keeps stdout for the answers, and sends descriptor 1 to stderr. Once; a no-op off Unix.
pub fn keep() {
    #[cfg(unix)]
    OUT.get_or_init(|| {
        use std::os::fd::FromRawFd;
        unsafe extern "C" {
            fn dup(fd: i32) -> i32;
            fn dup2(from: i32, to: i32) -> i32;
        }
        let _ = std::io::stdout().flush();
        // SAFETY: dup and dup2 on the standard descriptors; the new one is owned by the File.
        unsafe {
            let fd = dup(1);
            assert!(fd >= 0, "cannot keep stdout for the answers");
            assert!(dup2(2, 1) >= 0, "cannot send the program's stdout to stderr");
            std::fs::File::from_raw_fd(fd)
        }
    });
}

fn write(text: &str) {
    match OUT.get() {
        Some(file) => {
            let _ = (&*file).write_all(text.as_bytes());
        }
        None => {
            let mut out = std::io::stdout().lock();
            let _ = out.write_all(text.as_bytes());
            let _ = out.flush();
        }
    }
}

/// One line of the answers.
pub fn line(args: fmt::Arguments<'_>) {
    let mut text = args.to_string();
    text.push('\n');
    write(&text);
}

/// Text of the answers, without a newline.
pub fn text(args: fmt::Arguments<'_>) {
    write(&args.to_string());
}
