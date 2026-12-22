# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Writes enums and structs as antt's types, each after those that it uses. A line "#file PREFIX. NAMES"
# comes before each file, and says which of its types are wanted.

function antt_type(it,    inner) {
  if (it ~ /^u([0-9]|size)/ || it == "ItemId") return "ℕ"
  if (it ~ /^i[0-9]/) return "ℤ"
  if (it == "bool") return "Bool"
  if (match(it, /^Vec<.*>$/)) return "List " antt_type(substr(it, 5, length(it) - 5))
  # Another crate's type that shares its name with a variant is imported under this one.
  return it in named ? named[it] : it in variant ? "the-" it : it
}

function emit(name,    count, fields, i, words, n, j, line, used) {
  if (name in emitted) return
  emitted[name] = 1
  n = split(body[name], words, /[^A-Za-z0-9_]+/)
  for (j = 1; j <= n; j++) if (words[j] in uses && uses[words[j]] ~ (" " name " ")) emit(words[j])

  print "\npub", kind[name] == "enum" ? "data" : "record", named[name] parameter[name], ": Type 0 where"
  count = split(body[name], fields, "\n")
  for (i = 1; i < count; i++) {
    n = split(fields[i], words, " ")
    if (kind[name] == "struct") { print "  pub", words[1], ":", antt_type(words[2]); continue }
    line = "  " words[1] " :"
    for (j = 2; j <= n; j++) {
      if (words[j] ~ /:$/) { line = line " (" substr(words[j], 1, length(words[j]) - 1) " : " antt_type(words[j + 1]) ") →"; j++ }
      else line = line " " antt_type(words[j]) " →"
    }
    print line, named[name]
  }
}

/^#file / { prefix = substr($2, 1, length($2) - 1); wanted = "^(" $3 ")$"; next }
{ sub(/ *\/\/.*/, ""); gsub(/pub(\(crate\))? /, "") }
/^}/ { name = "" }
/^(enum|struct) / {
  split($2, head, /[<>]/)
  if (head[1] !~ wanted) next
  name = head[1]; order[++total] = name; kind[name] = $1; named[name] = prefix name
  if (head[2] != "") parameter[name] = " (" head[2] " : Type 0)"
  next
}
!name || /^ *(#|$)/ { next }
# A variant may take several lines.
{ held = held " " $0 }
kind[name] == "enum" && held ~ /{[^}]*$/ { next }
{
  gsub(/[(){},]|= [0-9]+/, " ", held)
  if (kind[name] == "struct") sub(/:/, "", held)
  n = split(held, words, " ")
  if (kind[name] == "enum") variant[words[1]] = 1
  for (j = 2; j <= n; j++) { word = words[j]; gsub(/Vec<|>/, "", word); uses_of[name, word] = 1 }
  body[name] = body[name] held "\n"; held = ""
}

END {
  for (pair in uses_of) { split(pair, both, SUBSEP); if (both[2] in kind) uses[both[2]] = uses[both[2]] " " both[1] " " }
  # A type of the crate's root that shares its name with a variant gets a suffix.
  for (i = 1; i <= total; i++) if (named[order[i]] in variant) named[order[i]] = named[order[i]] "-Type"
  for (i = 1; i <= total; i++) emit(order[i])
}
