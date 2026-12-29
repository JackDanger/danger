#!/bin/bash
# Drive compile.sh with a deterministic compiler stub. No LLVM installation
# is required, so this also exercises the system Bash 3.2 on macOS.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'find "$tmp" -depth -delete' EXIT
cd "$tmp"
mkdir -p runtime/compiler-rt runtime/musl/include bin
cp "$root/rattle/rattle/tools/mir-llvm/compile.sh" .
touch runtime/runtime.c runtime/compiler-rt/{a,b,c,d}.c runtime/musl/{a,b}.c
cat >bin/nproc <<'SH'
#!/bin/bash
echo "${TEST_CORES:-8}"
SH
cat >emit <<'SH'
#!/bin/bash
while [[ $1 != --output ]]; do shift; done
touch "$2"
SH
cat >compiler <<'SH'
#!/bin/bash
set -euo pipefail
args=("$@")
source=
while [[ $1 != -o ]]; do
  if [[ $1 == -c ]]; then shift; source=$1; fi
  shift
done
out=$2
case $source in
  */runtime.c) n=1 ;;
  */compiler-rt/a.c) n=2 ;;
  */compiler-rt/b.c) n=3 ;;
  */compiler-rt/c.c) n=4 ;;
  */compiler-rt/d.c) n=5 ;;
  */musl/a.c) n=6 ;;
  */musl/b.c) n=7 ;;
  *.ll) touch program "$out"; exit 0 ;;
  '') printf '%s\n' "${args[@]}" | grep '\.o$' >link; touch "$out"; exit 0 ;;
  *) exit 99 ;;
esac
echo "$$" >"$n.pid"
# No next batch before the previous one has drained.
first=$(( (n-1) / WIDTH * WIDTH + 1 ))
for ((i=1; i<first; i++)); do [[ -e $i.done ]] || exit 41; done
if [[ $n == 1 ]]; then
  # Force the first batch to overlap. Bound the wait on a broken driver.
  for ((i=0; i<200 && WIDTH>1; i++)); do
    [[ -e $WIDTH.pid ]] && break
    sleep 0.01
  done
  [[ -e $WIDTH.pid ]] || exit 42
  case $MODE in
    fail) exit 17 ;;
    term) kill -TERM "$PPID" ;;
  esac
  sleep 0.05
elif [[ $n == 2 && $MODE != ok ]]; then
  sleep 0.15
elif [[ $n == 6 && $MODE == late ]]; then
  exit 23
fi
touch "$out" "$n.done"
SH
chmod +x compiler emit bin/nproc
export CLANG=$PWD/compiler MIR_LLVM=$PWD/emit PATH=$PWD/bin:$PATH
unset DANGER_JOBS PARALLEL CARGO_BUILD_JOBS NUM_JOBS MIR_LLVM_CACHE_FILE TEST_CORES

check() (
  export WIDTH=$2 MODE=$3
  mkdir "$1"
  cd "$1"
  expected=$4
  shift 4
  status=0
  env "$@" /bin/bash ../compile.sh --crate probe --output 'result path' probe.rtm || status=$?
  [[ $status == "$expected" ]]
  for pidfile in *.pid; do
    if kill -0 "$(cat "$pidfile")" 2>/dev/null; then echo 'orphan compiler' >&2; exit 1; fi
  done
  if [[ $MODE == ok ]]; then
    printf 'result path%s.o\n' '' .runtime .a .b .c .d .musl-a .musl-b >order
    cmp order link
    [[ -e 'result path' && -f 7.done ]]
  elif [[ $MODE == late ]]; then
    [[ -f 7.done && ! -e program && ! -e link ]]
  else
    [[ -f 2.done && ! -e 3.pid && ! -e program && ! -e link ]]
  fi
)
check capped 4 ok 0
check serial 1 ok 0 DANGER_JOBS=1
check override 1 ok 0 PARALLEL=1 DANGER_JOBS=8
check cargo 1 ok 0 CARGO_BUILD_JOBS=1
check width 2 ok 0 NUM_JOBS=2
check cores 3 ok 0 TEST_CORES=3
check invalid 1 ok 0 PARALLEL=bad
check failure 2 fail 17 PARALLEL=2
check signal 2 term 143 PARALLEL=2
check partial 4 late 23
