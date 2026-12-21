# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Reads the README, the cases and then the compiler's errors, and prints each difference.

function fail(text) {
  print text
  failed = 1
}

function end_error() {
  if (!error) return
  if (owner && words[owner] && index(error, words[owner])) refused[owner] = 1
  else fail("unexpected " error)
  error = owner = ""
}

FNR == 1 {
  end_error()
  current = ""
}

FILENAME ~ /\.md$/ {
  if (/^## /) in_list = /What is unsupported/
  if (in_list && sub(/^- /, "")) {
    sub(/\. .*/, ".")
    listed[$0] = 0
  }
  next
}

# A case lasts until the next one.
FILENAME ~ /\.rt$/ {
  if (sub(/^\/\/ Limit: /, "")) {
    current = FILENAME ":" FNR
    refused[current] = 0
    if ($0 in listed) listed[$0]++
    else fail(current ": the README lacks this limit: " $0)
  }
  if (sub(/^\/\/ Error: /, "")) words[current] = $0
  if (sub(/^\/\/ Wrong: /, "")) wrong[current] = $0
  case_at[FILENAME ":" FNR] = current
  next
}

/^error/ { end_error() }

/^error/ || error { error = error $0 "\n" }

!owner && $1 == "-->" {
  place = $2
  sub(/:[0-9]+$/, "", place)
  owner = case_at[place]
}

END {
  end_error()
  for (limit in listed) if (!listed[limit]) fail("this limit has no case: " limit)
  for (at in refused) {
    if (refused[at]) continue
    if (at in wrong) fail(at ": this case lacks its error, and it must never prove: " wrong[at])
    else fail(at ": this case lacks its error; if it proves, delete it and its limit")
  }
  exit failed
}
