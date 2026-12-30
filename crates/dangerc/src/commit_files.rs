// Which files tell that the commit of a checkout changed. `build.rs` includes this file.

fn git(dir: &std::path::Path, args: &[&str]) -> Option<String> {
    let out = std::process::Command::new("git").arg("-C").arg(dir).args(args).output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

/// Existing files and folders, one of which changes when the checkout at `dir` gets another commit.
/// Cargo builds again on every call while one that it watches is missing, and a fresh clone has no
/// `packed-refs`. A branch that only `packed-refs` names gets a file in its folder with the next commit.
fn commit_files(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
    let path = |name: &str| git(dir, &["rev-parse", "--path-format=absolute", "--git-path", name]).map(std::path::PathBuf::from);
    let mut files: Vec<_> = ["HEAD", "packed-refs"].into_iter().filter_map(path).filter(|p| p.exists()).collect();
    if let Some(branch) = git(dir, &["symbolic-ref", "-q", "HEAD"]).and_then(|name| path(&name)) {
        files.extend(branch.ancestors().find(|p| p.exists()).map(std::path::Path::to_path_buf));
    }
    files
}

#[cfg(test)]
mod tests {
    use super::{commit_files, git};
    use std::time::SystemTime;

    #[test]
    fn what_a_build_watches_exists_and_changes_with_the_commit() {
        let dir = std::env::temp_dir().join(format!("danger-commit-files-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let run = |args: &[&str]| git(&dir, args).unwrap_or_else(|| panic!("git {args:?}"));
        let commit = || run(&["-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", "commit", "-q", "--allow-empty", "-m", "m"]);
        let changed = || commit_files(&dir).iter().map(|p| p.metadata().unwrap().modified().unwrap()).max().unwrap();
        let later = |than: SystemTime| {
            std::thread::sleep(std::time::Duration::from_millis(20));
            commit();
            assert!(changed() > than, "{:?}", commit_files(&dir));
        };
        run(&["init", "-q"]);
        commit();
        assert!(!dir.join(".git/packed-refs").exists());
        assert_eq!(commit_files(&dir).len(), 2, "HEAD and the branch: {:?}", commit_files(&dir));
        later(changed());
        run(&["pack-refs", "--all"]);
        assert_eq!(commit_files(&dir).len(), 3, "and packed-refs: {:?}", commit_files(&dir));
        later(changed());
        run(&["checkout", "-q", "--detach"]);
        later(changed());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
