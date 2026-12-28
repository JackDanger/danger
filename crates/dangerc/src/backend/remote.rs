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

    fn valid_executable(bytes: &[u8], target: Target) -> bool {
        let elf_machine: u16 = match target {
            Target::X86_64 => 62,
            Target::Aarch64 => 183,
            Target::Riscv64 => 243,
        };
        let is_elf = bytes.starts_with(b"\x7fELF\x02\x01")
            && bytes.get(18..20) == Some(&elf_machine.to_le_bytes()[..]);
        let macho_cpu = match target {
            Target::X86_64 => [0x07, 0x00, 0x00, 0x01],
            Target::Aarch64 => [0x0c, 0x00, 0x00, 0x01],
            Target::Riscv64 => return is_elf,
        };
        let is_macho = bytes.len() >= 16
            && bytes[0..4] == [0xcf, 0xfa, 0xed, 0xfe]
            && bytes[4..8] == macho_cpu
            && bytes[12..16] == [0x02, 0x00, 0x00, 0x00];
        is_elf || is_macho
    }

    pub fn download(mut self, library: bool) -> Result<Vec<u8>, String> {
        self.request_artifact();
        let bytes = self.host.build(self.script, &self.description)?;
        if library {
            Self::receipt(&bytes)?;
        } else if !Self::valid_executable(&bytes, self.target) {
            return Err(format!("the build host did not return a {} Linux executable (or macOS Mach-O executable). Send shell startup messages to stderr and check `danger doctor --probe`.", self.target.name()));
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
host_arch=$(uname -m)
[[ $host_arch != arm64 ]] || host_arch=aarch64
runner=()
if [[ $host_arch != {target} ]]; then
  command -v qemu-{target} >/dev/null || {{ echo "Install qemu-{target} on the build host to run this target." >&2; exit 2; }}
  runner=(qemu-{target})
fi
(cd "$dir" && ${{runner[@]+"${{runner[@]}}"}} ./{} {argv} </dev/null)
"#,binary));
        let output = self.host.run(self.script, Capture::Stream)?;
        Ok(ExitCode::from(output.status.code().unwrap_or(1) as u8))
    }
}

#[cfg(test)]
mod tests {
    use super::{RemoteBuild, Target};

    #[test]
    fn validates_elf_and_macho_executables_by_target() {
        let mut elf_x64 = [0u8; 24];
        elf_x64[..6].copy_from_slice(b"\x7fELF\x02\x01");
        elf_x64[18..20].copy_from_slice(&62u16.to_le_bytes());
        assert!(RemoteBuild::valid_executable(&elf_x64, Target::X86_64));
        assert!(!RemoteBuild::valid_executable(&elf_x64, Target::Aarch64));

        let mut elf_arm64 = [0u8; 24];
        elf_arm64[..6].copy_from_slice(b"\x7fELF\x02\x01");
        elf_arm64[18..20].copy_from_slice(&183u16.to_le_bytes());
        assert!(RemoteBuild::valid_executable(&elf_arm64, Target::Aarch64));
        assert!(!RemoteBuild::valid_executable(&elf_arm64, Target::X86_64));

        let mut macho_arm64 = [0u8; 24];
        macho_arm64[0..4].copy_from_slice(&[0xcf, 0xfa, 0xed, 0xfe]);
        macho_arm64[4..8].copy_from_slice(&[0x0c, 0x00, 0x00, 0x01]);
        macho_arm64[12..16].copy_from_slice(&[0x02, 0x00, 0x00, 0x00]);
        assert!(RemoteBuild::valid_executable(&macho_arm64, Target::Aarch64));
        assert!(!RemoteBuild::valid_executable(&macho_arm64, Target::X86_64));

        assert!(!RemoteBuild::valid_executable(b"not a binary", Target::Aarch64));
    }
}
