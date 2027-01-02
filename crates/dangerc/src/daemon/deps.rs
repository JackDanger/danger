//! Prebuilt Rattle artifacts (`.rti`, `.rtc`, `.rtb`, `.rtg`, `.rts`, `.rto`) for immutable
//! registry and git dependencies so incremental daemons load them as `Origin::Built` instead
//! of keeping full AST and query `Session`s resident in RAM.

use crate::backend::{LocalToolchain, Target};
use crate::cargo::panic::Panics;
use crate::cli::toolchain::{sha256_bytes, sha256_file};
use crate::daemon::stdlib::{rattle_target_flag, FileStamp, STDLIB_LIST};
use crate::daemon::daemon_threads;
use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub(crate) fn enabled() -> bool {
    !matches!(
        std::env::var("DANGER_NO_DEP_PREBUILD").as_deref(),
        Ok("1" | "true" | "yes" | "on")
    )
}

pub(crate) struct DepBuildSpec<'a> {
    pub(crate) crate_name: &'a str,
    pub(crate) package_id: &'a str,
    pub(crate) root_file: &'a Path,
    pub(crate) unit_dir: &'a Path,
    pub(crate) direct_deps: Vec<(String, PathBuf)>,
    pub(crate) direct_dep_keys: Vec<String>,
    pub(crate) transitive_rtgs: Vec<PathBuf>,
    pub(crate) crate_options: Vec<String>,
    pub(crate) proc_macros: Vec<String>,
    pub(crate) panics: Panics,
}

pub(crate) struct PrebuiltDep {
    pub(crate) key: String,
    pub(crate) dir: PathBuf,
}

fn sanitize_name(name: &str) -> String {
    name.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' || c == '-' { c } else { '_' })
        .collect()
}

fn collect_unit_files(base: &Path, dir: &Path, out: &mut Vec<(String, PathBuf)>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        let ft = entry
            .file_type()
            .map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        let path = entry.path();
        if ft.is_dir() {
            collect_unit_files(base, &path, out)?;
        } else if ft.is_file() {
            let rel = path
                .strip_prefix(base)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, path));
        } else if ft.is_symlink() {
            return Err(format!("symlink {} in unit directory prevents prebuilding", path.display()));
        }
    }
    Ok(())
}

pub(crate) fn dep_key(
    target: Target,
    release: bool,
    stdlib_key: &str,
    spec: &DepBuildSpec<'_>,
) -> Result<String, String> {
    let rel_root = spec
        .root_file
        .strip_prefix(spec.unit_dir)
        .unwrap_or(spec.root_file)
        .to_string_lossy()
        .replace('\\', "/");
    let mut files = Vec::new();
    collect_unit_files(spec.unit_dir, spec.unit_dir, &mut files)?;
    files.sort_by(|a, b| a.0.cmp(&b.0));

    let mut material = format!(
        "dep-built-v1\nstdlib:{stdlib_key}\ncrate:{}\npkg:{}\ntarget:{}\nrelease:{release}\nroot:{rel_root}\n",
        spec.crate_name,
        spec.package_id,
        rattle_target_flag(target).unwrap_or("x86_64-linux"),
    );
    if spec.panics != Panics::Abort {
        material.push_str(&format!("panics:{:?}\n", spec.panics));
    }
    for (rel, path) in files {
        let hash = sha256_file(&path)?;
        material.push_str(&format!("file:{rel}={hash}\n"));
    }
    let mut dep_keys = spec.direct_dep_keys.clone();
    dep_keys.sort();
    for dk in dep_keys {
        material.push_str(&format!("dep:{dk}\n"));
    }
    for opt in &spec.crate_options {
        material.push_str(&format!("opt:{opt}\n"));
    }
    for pair in spec.proc_macros.chunks(2) {
        if let [flag, val] = pair {
            material.push_str(&format!("pm:{flag}={val}\n"));
            if let Some((_, expander)) = val.split_once('=') {
                let stamp = FileStamp::of(Path::new(expander))
                    .map(FileStamp::encode)
                    .unwrap_or_default();
                material.push_str(&format!("pm-stamp:{expander}={stamp}\n"));
            }
        }
    }
    let digest = sha256_bytes(material.as_bytes());
    Ok(format!("{}-{}", sanitize_name(spec.crate_name), &digest[..20]))
}

fn dep_outputs(dir: &Path, crate_name: &str, is_arm64: bool, unwinds: bool) -> bool {
    let extensions: &[&str] = match (is_arm64, unwinds) {
        (true, false) => &["rti", "rtc", "rtb"],
        (true, true) => &["rti", "rtc", "rtb", "rtb.unwind"],
        (false, false) => &["rti", "rtc", "rtb", "rtg", "rts", "rto"],
        (false, true) => &["rti", "rtc", "rtb", "rtb.unwind", "rtg", "rtg.unwind", "rts", "rto"],
    };
    extensions
        .iter()
        .all(|ext| dir.join(format!("{crate_name}.{ext}")).is_file())
}

fn dep_complete(dir: &Path, crate_name: &str, is_arm64: bool, unwinds: bool) -> bool {
    dir.join(".complete").is_file() && dep_outputs(dir, crate_name, is_arm64, unwinds)
}

pub(crate) fn ensure_dep_built(
    tc: &LocalToolchain,
    target: Target,
    release: bool,
    stdlib_key: &str,
    spec: &DepBuildSpec<'_>,
) -> Result<PrebuiltDep, String> {
    let key = dep_key(target, release, stdlib_key, spec)?;
    let parent = tc.mir_cache.join("dep-built");
    let dir = parent.join(&key);
    let is_arm64 = target == Target::Aarch64;
    let unwinds = spec.panics != Panics::Abort;
    if dep_complete(&dir, spec.crate_name, is_arm64, unwinds) {
        return Ok(PrebuiltDep { key, dir });
    }

    fs::create_dir_all(&parent).map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
    let lock_path = parent.join(format!(".{key}.lock"));
    let lock_file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&lock_path)
        .map_err(|e| format!("cannot open {}: {e}", lock_path.display()))?;
    lock_file
        .lock()
        .map_err(|e| format!("cannot lock {}: {e}", lock_path.display()))?;

    if dep_complete(&dir, spec.crate_name, is_arm64, unwinds) {
        return Ok(PrebuiltDep { key, dir });
    }

    let tmp = parent.join(format!(".tmp-{key}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).map_err(|e| format!("cannot create {}: {e}", tmp.display()))?;

    let build_res = build_dep_into(tc, target, release, is_arm64, &tmp, spec);
    if let Err(err) = build_res {
        let _ = fs::remove_dir_all(&tmp);
        return Err(err);
    }
    if !dep_outputs(&tmp, spec.crate_name, is_arm64, unwinds) {
        let _ = fs::remove_dir_all(&tmp);
        return Err(format!("prebuilt outputs incomplete for {}", spec.crate_name));
    }
    fs::write(tmp.join(".complete"), b"ok\n")
        .map_err(|e| format!("cannot finalize dep cache for {}: {e}", spec.crate_name))?;
    if dir.exists() {
        fs::remove_dir_all(&dir).map_err(|e| format!("cannot replace {}: {e}", dir.display()))?;
    }
    fs::rename(&tmp, &dir).map_err(|e| format!("cannot publish {}: {e}", dir.display()))?;
    Ok(PrebuiltDep { key, dir })
}

fn build_dep_into(
    tc: &LocalToolchain,
    target: Target,
    release: bool,
    is_arm64: bool,
    out: &Path,
    spec: &DepBuildSpec<'_>,
) -> Result<(), String> {
    let target_flag = rattle_target_flag(target);
    let threads = daemon_threads().unwrap_or(4);
    let mut common: Vec<OsString> = vec![
        "--library-crates".into(),
        STDLIB_LIST.into(),
        "--crate-name".into(),
        spec.crate_name.into(),
        "--max-macro-steps".into(),
        "67108864".into(),
        "--threads".into(),
        threads.to_string().into(),
    ];
    if let Some(tf) = target_flag {
        common.push("--target".into());
        common.push(tf.into());
    }
    let unwinds = spec.panics != Panics::Abort;
    if unwinds {
        common.push("--panic".into());
        common.push("unwind".into());
    }
    for opt in &spec.crate_options {
        common.push(opt.into());
    }
    for pm in &spec.proc_macros {
        common.push(pm.into());
    }
    let mut seen_deps = BTreeSet::new();
    for (dep_name, dep_dir) in &spec.direct_deps {
        if seen_deps.insert(dep_name.as_str()) {
            common.push("--interface".into());
            common.push(dep_dir.join(format!("{dep_name}.rti")).into_os_string());
            common.push("--codegen-interface".into());
            common.push(dep_dir.join(format!("{dep_name}.rtc")).into_os_string());
        }
    }

    let rti = out.join(format!("{}.rti", spec.crate_name));
    let rtc = out.join(format!("{}.rtc", spec.crate_name));
    let rtb = out.join(format!("{}.rtb", spec.crate_name));

    let mut cmd = Command::new(&tc.rattle);
    cmd.arg("interface")
        .args(&common)
        .arg("--output")
        .arg(&rti)
        .arg("--codegen-output")
        .arg(&rtc)
        .arg(spec.root_file);
    run_checked(&mut cmd, &format!("dep interface {}", spec.crate_name))?;

    let mut cmd = Command::new(&tc.rattle);
    cmd.arg("bodies").args(&common).arg("--output").arg(&rtb);
    if !is_arm64 {
        cmd.arg("--export-output")
            .arg(out.join(format!("{}.rtg", spec.crate_name)));
    }
    cmd.arg(spec.root_file);
    run_checked(&mut cmd, &format!("dep bodies {}", spec.crate_name))?;

    if !is_arm64 {
        let rts = out.join(format!("{}.rts", spec.crate_name));
        let rto = out.join(format!("{}.rto", spec.crate_name));
        let mut cmd = Command::new(&tc.rattle);
        cmd.arg("object")
            .arg("--library-crates")
            .arg(STDLIB_LIST)
            .arg("--crate-name")
            .arg(spec.crate_name)
            .arg("--threads")
            .arg(threads.to_string());
        if unwinds {
            cmd.arg("--panic").arg("unwind");
            if spec.panics == Panics::UnwindAll {
                cmd.arg("--unwind-as-rust");
            }
        }
        if release {
            cmd.arg("--no-debug-assertions").arg(spec.crate_name);
        }
        cmd.arg("--output").arg(&rts).arg(&rtb);
        for rtg in &spec.transitive_rtgs {
            cmd.arg(rtg);
        }
        run_checked(&mut cmd, &format!("dep object {}", spec.crate_name))?;
        #[cfg(unix)]
        {
            let _ = fs::remove_file(&rto);
            let target_name = format!("{}.rts", spec.crate_name);
            std::os::unix::fs::symlink(&target_name, &rto)
                .map_err(|e| format!("cannot link {}: {e}", rto.display()))?;
        }
        #[cfg(not(unix))]
        {
            fs::copy(&rts, &rto).map_err(|e| format!("cannot copy {}: {e}", rto.display()))?;
        }
    }
    Ok(())
}

fn run_checked(cmd: &mut Command, label: &str) -> Result<(), String> {
    let out = cmd
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("cannot run {label}: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("{label} failed ({}):\n{}", out.status, stderr.trim()));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{dep_complete, dep_key, DepBuildSpec};
    use crate::backend::Target;
    use crate::cargo::panic::Panics;
    use std::fs;

    #[test]
    fn dep_key_is_deterministic_and_sensitive_to_options_and_dep_keys() {
        let root = std::env::temp_dir().join(format!("ddep-key-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("src")).unwrap();
        let lib = root.join("src/lib.rs");
        fs::write(&lib, "pub fn answer() -> u32 { 42 }\n").unwrap();

        let base = DepBuildSpec {
            crate_name: "demo_dep",
            package_id: "registry+demo_dep-1.0.0",
            root_file: &lib,
            unit_dir: &root,
            direct_deps: Vec::new(),
            direct_dep_keys: vec!["sub-1".into()],
            transitive_rtgs: Vec::new(),
            crate_options: vec!["--edition".into(), "demo_dep/2021".into()],
            proc_macros: Vec::new(),
            panics: Panics::Abort,
        };
        let k1 = dep_key(Target::X86_64, false, "std1", &base).unwrap();
        let k2 = dep_key(Target::X86_64, false, "std1", &base).unwrap();
        assert_eq!(k1, k2);
        assert!(k1.starts_with("demo_dep-"), "{k1}");

        let with_feature = DepBuildSpec {
            crate_options: vec![
                "--edition".into(),
                "demo_dep/2021".into(),
                "--feature".into(),
                "demo_dep/std".into(),
            ],
            ..DepBuildSpec {
                crate_name: base.crate_name,
                package_id: base.package_id,
                root_file: base.root_file,
                unit_dir: base.unit_dir,
                direct_deps: Vec::new(),
                direct_dep_keys: vec!["sub-1".into()],
                transitive_rtgs: Vec::new(),
                crate_options: Vec::new(),
                proc_macros: Vec::new(),
                panics: Panics::Abort,
            }
        };
        let k3 = dep_key(Target::X86_64, false, "std1", &with_feature).unwrap();
        assert_ne!(k1, k3);

        let with_other_dep = DepBuildSpec {
            crate_name: base.crate_name,
            package_id: base.package_id,
            root_file: base.root_file,
            unit_dir: base.unit_dir,
            direct_deps: Vec::new(),
            direct_dep_keys: vec!["sub-2".into()],
            transitive_rtgs: Vec::new(),
            crate_options: base.crate_options.clone(),
            proc_macros: Vec::new(),
            panics: Panics::Abort,
        };
        let k4 = dep_key(Target::X86_64, false, "std1", &with_other_dep).unwrap();
        assert_ne!(k1, k4);

        let with_unwind = DepBuildSpec {
            crate_name: base.crate_name,
            package_id: base.package_id,
            root_file: base.root_file,
            unit_dir: base.unit_dir,
            direct_deps: Vec::new(),
            direct_dep_keys: vec!["sub-1".into()],
            transitive_rtgs: Vec::new(),
            crate_options: base.crate_options.clone(),
            proc_macros: Vec::new(),
            panics: Panics::UnwindAll,
        };
        let k_unwind = dep_key(Target::X86_64, false, "std1", &with_unwind).unwrap();
        assert_ne!(k1, k_unwind);

        fs::write(&lib, "pub fn answer() -> u32 { 7 }\n").unwrap();
        let k5 = dep_key(Target::X86_64, false, "std1", &base).unwrap();
        assert_ne!(k1, k5);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn dep_complete_checks_marker_and_all_extensions() {
        let dir = std::env::temp_dir().join(format!("ddep-complete-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        assert!(!dep_complete(&dir, "foo", false, false));
        fs::write(dir.join(".complete"), b"ok\n").unwrap();
        for ext in ["rti", "rtc", "rtb"] {
            fs::write(dir.join(format!("foo.{ext}")), b"x").unwrap();
        }
        assert!(dep_complete(&dir, "foo", true, false));
        assert!(!dep_complete(&dir, "foo", true, true));
        assert!(!dep_complete(&dir, "foo", false, false));
        fs::write(dir.join("foo.rtb.unwind"), b"mode unwind\n").unwrap();
        assert!(dep_complete(&dir, "foo", true, true));
        for ext in ["rtg", "rts", "rto"] {
            fs::write(dir.join(format!("foo.{ext}")), b"x").unwrap();
        }
        assert!(dep_complete(&dir, "foo", false, false));
        assert!(!dep_complete(&dir, "foo", false, true));
        fs::write(dir.join("foo.rtg.unwind"), b"mode unwind\n").unwrap();
        assert!(dep_complete(&dir, "foo", false, true));
        let _ = fs::remove_dir_all(&dir);
    }
}
