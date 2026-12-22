"""Render a tap formula from one native Danger release's SHA256SUMS."""
import re
import sys
from pathlib import Path


def formula(tag, manifest):
    if not re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+", tag):
        raise ValueError(f"invalid tag {tag!r}")
    sums = {}
    for line in manifest.splitlines():
        digest, name = line.split()
        if name in sums or not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError(f"invalid checksum entry for {name}")
        sums[name] = digest
    version = tag[1:]
    result = f'''class Danger < Formula
  desc "Model-check concurrent programs and compile them to native code"
  homepage "https://github.com/JackDanger/danger"
  license "Apache-2.0"
'''
    for os, triple in [("macos", "apple-darwin"), ("linux", "unknown-linux-gnu")]:
        result += f"\n  on_{os} do\n"
        for arch, condition in [("aarch64", "if Hardware::CPU.arm?"), ("x86_64", "else")]:
            file = f"danger-{version}-{arch}-{triple}.tar.gz"
            result += f'''    {condition}
      url "https://github.com/JackDanger/danger/releases/download/{tag}/{file}"
      sha256 "{sums[file]}"
'''
        result += "    end\n  end\n"
    return result + '''
  def install
    bin.install "bin/danger"
    bin.install "bin/danger-go-check" if File.exist?("bin/danger-go-check")
    lib.install "lib/danger"
    generate_completions_from_executable(bin/"danger", "completions")
  end

  def caveats
    <<~EOS
      Run `danger demo` immediately (no Rust toolchain required).

      Custom `.dg` models and Rust builds use `cargo` and `rustc` from PATH
      (such as rustup at https://rustup.rs, or `brew install rust`).
    EOS
  end

  test do
    assert_path_exists bash_completion/"danger"
    assert_path_exists zsh_completion/"_danger"
    assert_path_exists fish_completion/"danger.fish"
    assert_match version.to_s, shell_output("#{bin}/danger --version")
    assert_match "Usage: danger build", shell_output("#{bin}/danger build --help")
    assert_match "nothing_lost", shell_output("#{bin}/danger demo --source")
    assert_match "The atomic counter passed", shell_output("#{bin}/danger demo")
    assert_match "counter", shell_output("#{bin}/danger example")
    doctor = Utils.popen_read(bin/"danger", "doctor", "--json")
    assert_match '"name":"Runtime","status":"ok"', doctor
  end
end
'''


if __name__ == "__main__":
    print(formula(sys.argv[1], Path(sys.argv[2]).read_text()), end="")
