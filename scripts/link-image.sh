#!/usr/bin/env bash
# Sourced for its functions, which make the image through which a Rattle program calls foreign code.
choose_clang() {
  local cand
  clang=${CLANG:-}
  [ -z "$clang" ] || return 0
  clang=clang-19
  for cand in clang-19 clang-20 clang-18 clang; do
    if command -v "$cand" > /dev/null 2>&1; then
      clang=$cand
      break
    fi
  done
}

choose_image_linker() {
  image_linker=("$clang" --target=x86_64-unknown-linux-gnu -fuse-ld=lld)
  if ! command -v "$clang" > /dev/null; then
    [ "$(uname -sm)" = "Linux x86_64" ] && command -v cc > /dev/null \
      || { echo "a Rattle build that calls foreign code needs cc on x86_64 Linux, or $clang and ld.lld, on PATH" >&2; return 1; }
    image_linker=(cc)
  fi
}

# link_image IMPORTS IMAGE [ARGUMENT...]: what the system's linker makes of a program's imports, of
# libc and of the libraries. What no library defines traps when it is called.
link_image() {
  local imports=$1 image=$2 undefined sym
  shift 2
  local link=("${image_linker[@]}" -Wl,--unresolved-symbols=ignore-all "$imports")
  local libraries=(-Wl,--start-group "$@" -Wl,--end-group -lpthread -ldl -lm)
  "${link[@]}" "${libraries[@]}" -o "$image" || return
  undefined=$(ldd -r "$image" 2>&1 | sed -n 's/^undefined symbol: \([^[:space:]]*\).*/\1/p' | LC_ALL=C sort -u || true)
  [ -n "$undefined" ] || return 0
  while IFS= read -r sym; do
    printf 'void %s(void) { __builtin_trap(); }\n' "$sym"
  done <<< "$undefined" > "$image.stubs.c"
  "${image_linker[@]}" -O2 -fPIC -c "$image.stubs.c" -o "$image.stubs.o" || return
  "${link[@]}" "$image.stubs.o" "${libraries[@]}" -o "$image"
}
