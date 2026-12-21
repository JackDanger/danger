# Sourced by the scripts that run on the fork's build host. It sets host, the shell command that
# runs a bash script on the host, and remote_root, the text that names DANGER_FORK_ROOT there.
host=${DANGER_BUILD_HOST:-}
[ -n "$host" ] || {
  echo "error: $(basename "$0") runs on the fork's build host: set DANGER_BUILD_HOST to a shell command that runs bash there, such as 'ssh HOST bash -s', or 'bash -s' on the host itself" >&2
  exit 2
}
remote_root='${DANGER_FORK_ROOT:-$HOME/danger-fork}'
