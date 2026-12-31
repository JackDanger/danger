//! The image through which a program that the daemon links calls foreign code: what the system's linker
//! makes of libc, of the libraries of build scripts and of the names that the program calls. The
//! compiler asks for it by its path once it has compiled a program that needs it.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::backend::IMAGE_SCRIPT;

fn beside(image: &Path, ending: &str) -> PathBuf {
    let mut name = image.as_os_str().to_owned();
    name.push(ending);
    PathBuf::from(name)
}

/// Keeps what the image is linked with besides the program's imports, and drops one that was linked with
/// something else. `prepared` is the folder that has the libraries of build scripts, if there are any.
pub(super) fn expect(image: &Path, prepared: &Path, has_libraries: bool) -> Result<(), String> {
    let cannot = |path: &Path, e: std::io::Error| format!("cannot write {}: {e}", path.display());
    let folder = image.parent().ok_or("an image needs a folder")?;
    fs::create_dir_all(folder).map_err(|e| cannot(folder, e))?;

    let list = prepared.join("native-links.txt");
    let words = if has_libraries {
        fs::read_to_string(&list).map_err(|e| format!("cannot read {}: {e}", list.display()))?
    } else {
        String::new()
    };
    let (mut arguments, mut parts) = (String::new(), Vec::new());
    for word in words.lines().filter(|word| !word.is_empty()) {
        let Some(place) = word.strip_prefix("@DIR@/") else {
            arguments.push_str(&format!("{word}\n"));
            parts.push(word.as_bytes().to_vec());
            continue;
        };
        // Another plan may replace the prepared folder.
        let bytes = fs::read(prepared.join(place)).map_err(|e| format!("cannot read {place}: {e}"))?;
        let copy = beside(image, &format!(".{}", place.replace('/', "-")));
        if fs::read(&copy).ok().as_ref() != Some(&bytes) {
            fs::write(&copy, &bytes).map_err(|e| cannot(&copy, e))?;
        }
        arguments.push_str(&format!("{}\n", copy.display()));
        parts.push(crate::cli::toolchain::sha256_bytes(&bytes).into_bytes());
    }
    let kept = format!("{arguments}{}\n", crate::cli::toolchain::sha256_bytes(&parts.join(&0)));
    let path = beside(image, ".arguments");
    if fs::read_to_string(&path).ok().as_ref() != Some(&kept) {
        let _ = fs::remove_file(image);
        fs::write(&path, kept).map_err(|e| cannot(&path, e))?;
    }
    Ok(())
}

/// Links the image with the imports that the compiler left beside it.
pub(super) fn link(image: &Path) -> Result<(), String> {
    let path = beside(image, ".arguments");
    let kept = fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let mut arguments: Vec<&str> = kept.lines().collect();
    arguments.pop();
    let part = beside(image, &format!(".part-{}", std::process::id()));
    let script = format!("set -euo pipefail\n{IMAGE_SCRIPT}\nchoose_clang\nchoose_image_linker\nlink_image \"$@\"\n");
    let output = Command::new("bash")
        .args(["-c", &script, "link-image"])
        .arg(beside(image, ".imports.o"))
        .arg(&part)
        .args(arguments)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("cannot run bash: {e}"))?;
    for ending in [".stubs.c", ".stubs.o"] {
        let _ = fs::remove_file(beside(&part, ending));
    }
    if !output.status.success() {
        let _ = fs::remove_file(&part);
        return Err(format!("the system's linker could not link the program's foreign code:\n{}", String::from_utf8_lossy(&output.stderr)));
    }
    fs::rename(&part, image).map_err(|e| format!("cannot write {}: {e}", image.display()))
}
