//! Consume the artifact in the same shell that built it. Program execution
//! is opt-in. A normal build only downloads the compiler output.
use super::{shell_quote, BuildHost, Capture, Target};
use std::process::ExitCode;

pub(crate) struct RemoteBuild {
    pub host: BuildHost,
    pub script: String,
    pub output: String,
    pub description: String,
    pub target: Target,
}

impl RemoteBuild {
    fn request_artifact(&mut self) {
        self.script
            .push_str(&format!("cat \"$dir/\"{}\n", shell_quote(&self.output)));
    }

    fn receipt(bytes: &[u8]) -> Result<(), String> {
        if bytes != b"compiled\n" {
            return Err("the build host did not confirm the library compiled".into());
        }
        Ok(())
    }

    pub fn check_library(mut self) -> Result<std::process::Output, String> {
        self.request_artifact();
        let mut output = self.host.run(self.script, Capture::Both)?;
        if output.status.success() {
            Self::receipt(&output.stdout)?;
            output.stdout.clear();
        }
        Ok(output)
    }

    pub fn download(mut self, library: bool) -> Result<Vec<u8>, String> {
        self.request_artifact();
        let bytes = self.host.build(self.script, &self.description)?;
        if library {
            Self::receipt(&bytes)?;
        } else {
            let machine: u16 = match self.target {
                Target::X86_64 => 62,
                Target::Aarch64 => 183,
            };
            if !bytes.starts_with(b"\x7fELF\x02\x01")
                || bytes.get(18..20) != Some(&machine.to_le_bytes()[..])
            {
                return Err(format!("the build host did not return a {} Linux executable. Send shell startup messages to stderr and check `danger doctor --probe`.",self.target.name()));
            }
        }
        Ok(bytes)
    }

    pub fn execute(mut self, args: &[String]) -> Result<ExitCode, String> {
        let target = self.target.name();
        let binary = shell_quote(&self.output);
        let argv = args
            .iter()
            .map(|v| shell_quote(v))
            .collect::<Vec<_>>()
            .join(" ");
        // No exec here. The shell must run its EXIT cleanup even on failure.
        // Run in the job's temporary directory with stdin closed to the script.
        self.script.push_str(&format!(r#"
# A Rattle panic uses a trap. The private build directory is discarded
# immediately, so avoid dumping the process's memory to the host's disk.
ulimit -c 0
runner=()
if [[ $(uname -m) != {target} ]]; then
  command -v qemu-{target} >/dev/null || {{ echo "Install qemu-{target} on the build host to run this target." >&2; exit 2; }}
  runner=(qemu-{target})
fi
(cd "$dir" && "${{runner[@]}}" ./{} {argv} </dev/null)
"#,binary));
        let output = self.host.run(self.script, Capture::Stream)?;
        Ok(ExitCode::from(output.status.code().unwrap_or(1) as u8))
    }
}
