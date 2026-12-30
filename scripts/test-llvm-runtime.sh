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
if [[ ${1:-} == --version ]]; then
  echo "stub-clang ${TEST_CLANG_VER:-1.0}"
  exit 0
fi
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
if [[ $MODE != cached ]]; then
  # No next batch before the previous one has drained.
  first=$(( (n-1) / WIDTH * WIDTH + 1 ))
  for ((i=1; i<first; i++)); do [[ -e $i.done ]] || exit 41; done
fi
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
printf 'obj:%s:%s\n' "$source" "${TEST_CLANG_VER:-1.0}" >"$out"
touch "$n.done"
SH
chmod +x compiler emit bin/nproc
export CLANG=$PWD/compiler MIR_LLVM=$PWD/emit PATH=$PWD/bin:$PATH
unset DANGER_JOBS PARALLEL CARGO_BUILD_JOBS NUM_JOBS MIR_LLVM_CACHE_FILE TEST_CORES DANGER_LLVM_RUNTIME_CACHE TEST_CLANG_VER

check() (
  export WIDTH=$2 MODE=$3
  mkdir "$1"
  cd "$1"
  export DANGER_LLVM_RUNTIME_CACHE="$PWD/rt-cache"
  expected=$4
  shift 4
  status=0
  env "$@" /bin/bash ../compile.sh --crate probe --output 'result path' probe.rtm || status=$?
  [[ $status == "$expected" ]]
  for pidfile in *.pid; do
    [[ -e $pidfile ]] || continue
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

# Runtime object content-hash caching: warm build skips Clang for all 7
# unchanged runtime objects, while touching a C source, header, compiler
# version, or target flag invalidates only the affected cache keys.
export DANGER_LLVM_RUNTIME_CACHE="$tmp/shared-rt-cache"
run_cached() (
  local stage=$1
  shift
  export WIDTH=1 MODE=cached
  mkdir "$stage"
  cd "$stage"
  env "$@" /bin/bash ../compile.sh --crate probe --output 'result path' probe.rtm
  printf 'result path%s.o\n' '' .runtime .a .b .c .d .musl-a .musl-b >order
  cmp order link
  [[ -e 'result path' ]]
)

count_compiled() {
  local dir=$1 n=0 f
  for f in "$dir"/*.done; do
    [[ -e $f ]] && n=$((n + 1))
  done
  echo "$n"
}

run_cached cache_cold
[[ $(count_compiled cache_cold) == 7 ]]

run_cached cache_warm
[[ $(count_compiled cache_warm) == 0 ]]
for suffix in .runtime .a .b .c .d .musl-a .musl-b; do
  cmp "cache_cold/result path${suffix}.o" "cache_warm/result path${suffix}.o"
done

# Modifying one C source recompiles only that single runtime object.
echo '/* updated */' >> runtime/compiler-rt/b.c
run_cached cache_one_source
[[ $(count_compiled cache_one_source) == 1 ]]
[[ -f cache_one_source/3.done ]]

# Modifying a runtime header invalidates all runtime objects.
echo '/* header */' > runtime/musl/include/math.h
run_cached cache_header_change
[[ $(count_compiled cache_header_change) == 7 ]]

# Repeating after the header change hits the cache again.
run_cached cache_after_header
[[ $(count_compiled cache_after_header) == 0 ]]

# Changing target CPU flags invalidates all runtime objects.
run_cached cache_flag_change CPU=x86-64
[[ $(count_compiled cache_flag_change) == 7 ]]

# Changing clang --version invalidates all runtime objects.
run_cached cache_clang_ver TEST_CLANG_VER=2.0
[[ $(count_compiled cache_clang_ver) == 7 ]]

# No stray temp files left behind in the cache directory.
for stray in "$DANGER_LLVM_RUNTIME_CACHE"/*.tmp.*; do
  if [[ -e $stray ]]; then echo "stray temp file: $stray" >&2; exit 1; fi
done
