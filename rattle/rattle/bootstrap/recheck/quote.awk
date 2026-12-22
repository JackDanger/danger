# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Turns a listing of quoted MIR into modules. The variable crates names each crate's code, in order.
# The last check compares the modules with what was proved. So this is trusted only to keep a file's MIR.

function surface(text,    out, parts, count, i, name) {
  gsub(/ \{0\}|\\nat /, "", text)
  count = split(text, parts, "\"")
  out = parts[1]
  for (i = 2; i < count; i += 2) {
    name = parts[i]
    if (name in short) name = short[name]
    else if (!sub(/^RattleLanguage\.Syntax\./, "M.", name)) sub(/.*\./, "", name)
    out = out name parts[i + 1]
  }
  gsub(/\.M\./, ".", out)
  return out
}

function header(file) {
  print "from " (terms ? terms : "Build.Terms") " use cons, nil\nfrom Prim.Native.Nat use ℕ\nfrom RattleGenerated.Terms use string_of" > file
  print "from RattleIeee.Float use binary32, binary64\nfrom RattleIeee.Arithmetic use ties_away, ties_even, toward_negative, toward_positive, toward_zero" > file
  print "from RattleIntegers.Integer use negsuc, pos, ℤ\nuse RattleLanguage.Syntax as M" > file
  print "from std.Bool use false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Option use none, some" > file
}

function with_modules(file,    i) {
  header(file)
  for (i = 1; i <= modules; i++) print "use Build.Mir" i > file
}

# Each field of a crate's code lists items, which go on the end of that field's list.
function gather(code,    fields, field, count, i, rest, id, name) {
  split(code, fields, /; (impls|functions|statics|thread_locals) = /)
  for (field = 1; field <= 5; field++)
    for (rest = fields[field]; match(rest, /([0-9]+; 1 = )?"Quoted[^"]*"/); rest = substr(rest, RSTART + RLENGTH)) {
      name = substr(rest, RSTART, RLENGTH); id = name
      sub(/[^"]*"/, "", name); sub(/"/, "", name)
      if (!sub(/;.*/, "", id)) id = static_id[name]
      if (id !~ /^[0-9]+$/) { print "error: an item has no id" > "/dev/stderr"; exit 1 }
      ids[field, ++total[field]] = id; names[field, total[field]] = short[name]
      printf "%s ", id > "crates"
    }
  print "" > "crates"
}

function padded(id) { return sprintf("x%40s", id) }

# The tree that inserting the items from the last to the first gives.
function index_of(field,    i, at, key, root) {
  for (i = total[field]; i > 0; i--) {
    key = padded(ids[field, i])
    if (!root) { root = i; continue }
    for (at = root; ; ) {
      if (key == padded(ids[field, at])) { names[field, at] = names[field, i]; break }
      if (key < padded(ids[field, at])) { if (!((field, at) in lower)) { lower[field, at] = i; break } at = lower[field, at] }
      else { if (!((field, at) in higher)) { higher[field, at] = i; break } at = higher[field, at] }
    }
  }
  write(field, root)
}

function write(field, at) {
  if (!at) { printf "empty" > whole; return }
  printf "(node " > whole
  write(field, (field, at) in lower ? lower[field, at] : 0)
  printf " %s (λ _. %s) ", ids[field, at], names[field, at] > whole
  write(field, (field, at) in higher ? higher[field, at] : 0)
  printf ")" > whole
}

!/^"Quoted/ { next }
{ name = substr($1, 2, length($1) - 2); rest = substr($0, length($1) + 4) }
name ~ /\.code$/ { if ($2 == "=") code[name] = rest; next }
$2 == ":" {
  if (!modules || size > 200000) { close(file); file = "src/Mir" ++modules ".antt"; header(file); size = 0 }
  short[name] = "Mir" modules ".item" ++items
  print "\nabbrev pub item" items " : " surface(rest) > file
  is_static = rest ~ /Static"$/
  next
}
{
  if (is_static && match(rest, /[0-9]+/)) static_id[name] = substr(rest, RSTART, RLENGTH)
  rest = surface(rest); size += length(rest)
  print "item" items " = " rest > file
}

END {
  for (i = 1; i <= modules; i++) print "pub mod Mir" i >> "src/Lib.antt"

  file = "src/Crates.antt"
  with_modules(file)
  print "from RattleGuarantees.Crates use CrateCode" > file
  count = split(crates, listed, " ")
  for (i = 1; i <= count; i++) {
    print "\nabbrev pub crate" i " : CrateCode\ncrate" i " = " surface(code[listed[i]]) > file
    all = all "crate" i " ∷ "
    gather(code[listed[i]])
  }
  print "\nabbrev pub value : List CrateCode\nvalue = " all "[]" > file

  whole = "src/Indices.antt"
  with_modules(whole)
  print "from RattleMini.Index use Index, Indices, empty, node" > whole
  split("types impls functions statics thread_locals", label, " ")
  split("TypeDefinition Impl Function Static ThreadLocal", type, " ")
  for (field = 1; field <= 5; field++) {
    printf "\nabbrev pub %s : Index M.%s\n%s = ", label[field], type[field], label[field] > whole
    index_of(field)
    print "" > whole
    record = record label[field] " = " label[field] "; "
  }
  print "\nabbrev pub value : Indices\nvalue = record { " record "}" > whole
  printf "" > "statics"
  for (i = 1; i <= total[4]; i++) print ids[4, i] > "statics"
}
