//! Rust's relative #[path] is relative to the *input*, not to Danger's cache.
//! Embed explicitly named, ordinary Rust leaf modules in both generated
//! files. This keeps the native program portable to a separate build host.
use crate::ast::Program;
use crate::diag::{Error, Result};
use std::borrow::Cow;
use std::path::{Component, Path};

pub fn with_sources<'a>(input: &'a Program, model: &Path) -> Result<Cow<'a, Program>> {
    // Resolve once per generation. Both builds see the same bytes even
    // during an edit. Welcome, --list and the MIR explorer never stage them.
    let mut program = Cow::Borrowed(input);
    for (index, item) in input.rust_items.iter().enumerate() {
        if item.keyword != "mod" || !item.body.last().is_some_and(|t| t.is(";")) {
            continue;
        }
        let Some(i) = item.attrs.windows(6).position(|a| {
            a[0].is("#") && a[1].is("[") && a[2].is("path") && a[3].is("=") && a[5].is("]")
        }) else {
            continue;
        };
        let token = &item.attrs[i + 4];
        let bad_path = || {
            Error::at(
                token.line,
                "use a literal #[path] to a .dg or .rs helper under the model's directory",
            )
        };
        let relative = crate::cargo::unquote(&token.text).ok_or_else(bad_path)?;
        let path = Path::new(&relative);
        if !path.extension().is_some_and(|s| s == "rs" || s == "dg") {
            return Err(bad_path());
        }
        let mut file = model.parent().unwrap_or(Path::new("")).to_owned();
        for part in path.components() {
            match part {
                Component::CurDir => continue,
                Component::Normal(s) if !s.to_string_lossy().starts_with('.') => file.push(s),
                _ => return Err(bad_path()),
            }
            if file.is_symlink() {
                return Err(bad_path());
            }
        }
        if !file.is_file() {
            return Err(Error::at(
                token.line,
                format!(
                    "cannot find module {}. Check its #[path] relative to {}.",
                    file.display(),
                    model.display()
                ),
            ));
        }
        let item = &mut program.to_mut().rust_items[index];
        item.module_source = Some(std::fs::read_to_string(&file).map_err(|err| {
            Error::at(token.line, format!("cannot read {}: {err}", file.display()))
        })?);
        item.attrs.drain(i..i + 6);
    }
    Ok(program)
}
