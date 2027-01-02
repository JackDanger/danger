#!/usr/bin/env bash
set -euo pipefail

usage="usage: rattle-proof-kit.sh [--release-library] [--unwind] [--program BAZEL_TARGET | --extend KIT]

Runs on the build host, as \`DANGER_BUILD_HOST\`'s shell reads it:
  sh -c \"\$DANGER_BUILD_HOST\" < scripts/rattle-proof-kit.sh

Copies what proving a single-file Danger program needs out of the fork checkout, once Bazel has
proved its standard library there with the checkout's compiler: that compiler, each library
crate's interfaces, bodies, contracts and theorem, the two checked logics with their hashes, and
the logic's sources. Bazel's outputs are hard links, since Bazel replaces an output instead of
rewriting it, so a kit takes little disk and its bytes can't change. The kit goes to RATTLE_PROOFS_ROOT/<hash of every file in it>, read-only, and
\`current\` there links to it. \`rattle-verdict.sh\` reads the kit, so later edits and rebuilds in
the shared checkout can't mix two builds into one verdict.

The logic's libraries, in the order every step gives them, are read from Bazel's own command lines
for a proved program, --program (default //tests/first_programs/word_frequency), which must name
the libraries of the hash lists, in their order, and use no option that rattle-verdict.sh doesn't.
Before it links \`current\`, the kit has to prove a trivial program safe and refuse a read out of
bounds, so a compiler that Bazel's library proofs don't match, or proving that silently stopped,
leaves \`current\` as it was.

With --release-library, the library is the one Bazel proved with
--//bazel:library_debug_assertions=false, and the kit becomes \`current-release\`, which
\`rattle-verdict.sh --release\` reads. Both modes write the same Bazel outputs, so make each kit right after
Bazel builds its mode.

For the LLVM back end, the kit also holds the library's sources and each crate's .references,
which the kit's compiler writes with \`rattle mir\` in the library's mode. They are mir-llvm's
alias facts, which it uses only where a function's header matches the verified MIR. The sources
must be the ones proved: the kit's compiler has to rebuild each crate's .rti, .rtc and .rtb from
them byte for byte, or there is no kit. --extend KIT
makes a new kit of KIT's files plus these, with the library of RATTLE_SOURCES and no Bazel, for a
kit made before kits held them; give --release-library exactly when KIT's library is a release one.
  DANGER_FORK_ROOT    where the defaults below are (default ~/danger-fork)
  RATTLE_SOURCES      the fork's rattle/ directory (default DANGER_FORK_ROOT/rattle/rattle)
  BAZEL               the Bazel that proved the library (default bazel)
  DANGER_LIMIT        a command that runs the rest of its arguments within the time limit its first
                      gives, and within whatever memory limit the host sets (default timeout)
  RATTLE_BAZEL_OUTPUT_BASE
                      the --output_base of the Bazel run that proved the library, when it isn't the
                      checkout's own, as for a run with --symlink_prefix=/ that leaves another
                      agent's bazel-bin alone
  RATTLE_PROOFS_ROOT  where kits are kept (default DANGER_FORK_ROOT/proofs)"

program=//tests/first_programs/word_frequency:word_frequency
settings=() link=current mode=debug unwind= extend=
while [ $# -gt 0 ]; do
  case $1 in
    --program) program=$2; shift 2 ;;
    --release-library) settings+=(--//bazel:library_debug_assertions=false); link=current-release; mode=release; shift ;;
    --unwind) settings+=(--//bazel:panic_unwind=true); unwind=1; shift ;;
    --extend) extend=$(realpath "$2"); shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
done
[ -z "$unwind" ] || link="$link-unwind"

fork_root=${DANGER_FORK_ROOT:-$HOME/danger-fork}
sources=${RATTLE_SOURCES:-$fork_root/rattle/rattle}
root=${RATTLE_PROOFS_ROOT:-$fork_root/proofs}
startup=()
if [ -n "${RATTLE_BAZEL_OUTPUT_BASE:-}" ]; then
  startup=(--output_base="$RATTLE_BAZEL_OUTPUT_BASE")
  execroot=$RATTLE_BAZEL_OUTPUT_BASE/execroot/_main
else
  execroot=$(readlink -f "$sources/bazel-$(basename "$sources")")
fi
crates=(core os access global alloc heap std)
declare -A below=([core]="" [os]="core" [access]="core os" [heap]="core access os" [global]="core"
  [alloc]="core global" [std]="core access alloc global heap os")
crate_files=(rti rtc rtb contracts contracts.below contracts.records contracts.layouts theorem)

mkdir -p "$root"
staging=$(mktemp -d "$root/.staging.XXXXXX")
trap 'if [ -d "$staging" ]; then find "$staging" -type d -exec chmod u+w {} +; find "$staging" -type f -delete; find "$staging" -depth -type d -empty -delete; fi' EXIT

stage_from_bazel() {
  mkdir -p "$staging/library" "$staging/bazel" "$staging/src"
  timeout 600 env -C "$sources" "${BAZEL:-bazel}" "${startup[@]}" aquery --curses=no --noshow_progress --output=text "${settings[@]}" \
    "mnemonic(\"RattleTheorem|RattleVerdict\", $program)" 2> /dev/null > "$staging/aquery.txt"
  python3 -I - "$staging" "$execroot" "$staging/aquery.txt" <<'EOF'
import re, shlex, sys
staging, execroot, query = sys.argv[1:]
known = {
    "Theorem": {"--crate-name", "--output", "--threads", "--logic-hashes", "--logic", "--checked-logic",
                "--interface", "--codegen-interface", "--contracts", "--untracked", "--panic"},
    "Verdict": {"--crate-name", "--output", "--threads", "--logic-hashes", "--logic", "--checked-logic",
                "--no-fallback", "--bodies", "--panic"},
}
lists = {"Theorem": ("logic.list", "logic.hashes"), "Verdict": ("linux_logic.list", "linux_logic.hashes")}
seen = set()
for m in re.finditer(r"Mnemonic: Rattle(\w+).*?Command Line: \(exec (.*?)\)\n", open(query).read(), re.S):
    step, words = m.group(1), shlex.split(m.group(2).replace("\\\n", " "))
    unknown = {w for w in words if w.startswith("--")} - known[step]
    if unknown:
        sys.exit(f"Bazel's {step.lower()} step now passes {sorted(unknown)}, which rattle-verdict.sh doesn't")
    roots = [words[i + 1] for i, w in enumerate(words) if w == "--logic"]
    listed, hashed = lists[step]
    hashes = words[words.index("--logic-hashes") + 1]
    if not hashes.endswith("/bazel/" + hashed):
        sys.exit(f"the {step.lower()} step reads {hashes}, not {hashed}")
    names = [line.split()[0] for line in open(f"{execroot}/{hashes}") if line.strip()]
    if step == "Theorem":
        interface = words[words.index("--interface") + 1]
        open(f"{staging}/bin.path", "w").write(interface.split("/library/")[0] + "\n")
    if [root.split("=")[0] for root in roots] != names:
        sys.exit(f"the {step.lower()} step's --logic libraries differ from {hashed}")
    open(f"{staging}/{listed}", "w").writelines(root + "\n" for root in roots)
    seen.add(step)
if seen != set(known):
    sys.exit("no theorem and verdict command lines for the program")
EOF
  local bin crate kind path
  bin=$execroot/$(cat "$staging/bin.path")
  rm -f -- "$staging/bin.path" "$staging/aquery.txt"

  cp -L --link "$bin/rattle" "$staging/rattle"
  for crate in "${crates[@]}"; do
    mkdir -p "$staging/library/$crate"
    for kind in "${crate_files[@]}"; do cp -L --link "$bin/library/$crate/$crate.$kind" "$staging/library/$crate/"; done
    if [ -n "$unwind" ]; then
      for opt_kind in rtb.unwind theorem.unwind; do
        [ -f "$bin/library/$crate/$crate.$opt_kind" ] || {
          echo "missing $bin/library/$crate/$crate.$opt_kind for --unwind proof kit" >&2
          exit 1
        }
        cp -L --link "$bin/library/$crate/$crate.$opt_kind" "$staging/library/$crate/"
      done
    fi
  done
  cp -RL --link "$bin/bazel/checked_logic" "$bin/bazel/checked_linux_logic" "$bin/bazel/logic.hashes" "$bin/bazel/linux_logic.hashes" "$staging/bazel/"
  while IFS='=' read -r _ path; do
    mkdir -p "$staging/src/$(dirname "$path")"
    [ -e "$staging/src/$path" ] || cp -RL "$execroot/$path" "$staging/src/$path"
    [ -d "$staging/src/$path" ] || { echo "the logic's $path is missing from $execroot" >&2; exit 1; }
  done < "$staging/linux_logic.list"
}

stage_from_kit() {
  [ -s "$extend/linux_logic.list" ] || { echo "no kit at $extend" >&2; exit 1; }
  [ ! -d "$extend/references" ] || { echo "$extend already holds the library's .references" >&2; exit 1; }
  cp -R --link "$extend/." "$staging/"
  find "$staging" -type d -exec chmod u+w {} +
}

add_library_references() {
  local library_sources=$1 crate_list crate lower
  crate_list=$(IFS=,; echo "${crates[*]}")
  mkdir -p "$staging/references" "$staging/src/library"
  for crate in "${crates[@]}"; do
    cp -RL "$library_sources/$crate" "$staging/src/library/$crate"
    local mode_options=() interfaces=()
    [ "$mode" = release ] && mode_options=(--no-debug-assertions "$crate")
    [ -n "$unwind" ] && mode_options+=(--panic unwind)
    for lower in ${below[$crate]}; do
      interfaces+=(--interface "$staging/library/$lower/$lower.rti" --codegen-interface "$staging/library/$lower/$lower.rtc")
    done
    local step=(env -C "$staging/src" "$staging/rattle")
    local crate_options=(--crate-name "$crate" --library-crates "$crate_list" "${mode_options[@]}")
    "${step[@]}" interface "${crate_options[@]}" --output "$staging/references/$crate.rti" \
      --codegen-output "$staging/references/$crate.rtc" "${interfaces[@]}" "library/$crate/src/lib.rt"
    "${step[@]}" bodies "${crate_options[@]}" --output "$staging/references/$crate.rtb" \
      --export-output "$staging/references/$crate.rtg" "${interfaces[@]}" "library/$crate/src/lib.rt"
    for kind in rti rtc rtb ${unwind:+rtb.unwind}; do
      cmp -s "$staging/references/$crate.$kind" "$staging/library/$crate/$crate.$kind" || {
        echo "$library_sources/$crate doesn't give the $crate.$kind that Bazel proved, so its .references would describe other code. Both library modes write the same Bazel outputs, so build this kit's mode last" >&2
        exit 1
      }
    done
    "${step[@]}" mir "${crate_options[@]}" --output "$staging/references/$crate.rtm" "${interfaces[@]}" "library/$crate/src/lib.rt"
    rm -f -- "$staging/references/$crate".{rti,rtc,rtb,rtg,rtm} "$staging/references/$crate".{rtb,rtg,rtm}.unwind
  done
}

if [ -n "$extend" ]; then
  stage_from_kit
  add_library_references "$sources/library"
else
  stage_from_bazel
  add_library_references "$execroot/library"
fi

smoke() {
  local name=$1 body=$2 cache
  cache=$(mktemp -d "$root/.smoke.XXXXXX")
  printf '%s\n' "$body" > "$cache/$name.rs"
  local logic=() interfaces=() contracts=()
  while read -r line; do logic+=(--logic "$line"); done < "$staging/logic.list"
  for crate in core std; do interfaces+=(--interface "$staging/library/$crate/$crate.rti" --codegen-interface "$staging/library/$crate/$crate.rtc"); done
  for crate in "${crates[@]}"; do contracts+=(--contracts "$staging/library/$crate/$crate.contracts"); done
  "${DANGER_LIMIT:-timeout}" 10m env -C "$staging/src" "$staging/rattle" theorem --crate-name "$name" --edition "$name/2021" \
    ${unwind:+--panic unwind} \
    --output "$cache/theorem" --threads 4 --logic-hashes "$staging/bazel/logic.hashes" "${logic[@]}" \
    --checked-logic "$staging/bazel/checked_logic" "${interfaces[@]}" "${contracts[@]}" --untracked "$cache/$name.rs" \
    > "$cache/log" 2>&1
  local status=$?
  if [ "$status" -eq 0 ] && [ -n "$unwind" ] && [ "$name" = trivial ]; then
    local vlogic=() vbodies=() vtheorems=()
    while read -r line; do vlogic+=(--logic "$line"); done < "$staging/linux_logic.list"
    for crate in "${crates[@]}"; do
      vbodies+=(--bodies "$staging/library/$crate/$crate.rtb")
      vtheorems+=("$staging/library/$crate/$crate.theorem")
    done
    "${DANGER_LIMIT:-timeout}" 10m env -C "$staging/src" "$staging/rattle" bodies --crate-name "$name" --edition "$name/2021" \
      --panic unwind --threads 1 --output "$cache/$name.rtb" --export-output "$cache/$name.rtg" "${interfaces[@]}" "$cache/$name.rs" \
      >> "$cache/log" 2>&1 && \
    "${DANGER_LIMIT:-timeout}" 10m env -C "$staging/src" "$staging/rattle" verdict --crate-name "$name" --panic unwind --no-fallback \
      --output "$cache/verdict" --threads 4 --logic-hashes "$staging/bazel/linux_logic.hashes" "${vlogic[@]}" \
      --checked-logic "$staging/bazel/checked_linux_logic" "${vbodies[@]}" --bodies "$cache/$name.rtb" "${vtheorems[@]}" "$cache/theorem" \
      >> "$cache/log" 2>&1 && \
    "$cache/verdict" >> "$cache/log" 2>&1
    status=$?
  fi
  find "$cache" -type f -delete
  find "$cache" -depth -type d -empty -delete
  return $status
}
smoke_trivial='fn main() { println!("{}", std::env::args().count()); }'
if [ -n "$unwind" ]; then
  smoke_trivial='#![panic(unwind)] fn main() { let r = std::panic::catch_unwind(|| { if std::env::args().count() > 0 { panic!("smoke"); } }); assert!(r.is_err()); }'
fi
smoke trivial "$smoke_trivial" \
  || { echo "the kit can't prove a trivial program; has Bazel proved //library/... with this compiler?" >&2; exit 1; }
if smoke out_of_bounds 'fn main() { let v = vec![1u64]; let n = std::env::args().count(); println!("{}", unsafe { *v.as_ptr().add(n + 10) }); }'; then
  echo "the kit proved a read out of bounds, so its proofs can't be trusted" >&2
  exit 1
fi

kit_hash=$(env -C "$staging" find . -type f -print0 | sort -z | env -C "$staging" xargs -0 sha256sum | sha256sum | cut -c1-16)
kit=$root/$kit_hash
if [ ! -d "$kit" ]; then
  find "$staging" -type f -links 1 -exec chmod a-w {} +
  find "$staging" -type d -exec chmod a-w {} +
  chmod u+w "$staging"
  mv -T -- "$staging" "$kit"
  chmod u-w "$kit"
fi
ln -sfn "$kit_hash" "$root/$link"
echo "$kit"
