#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/require-soundness.sh COMMIT

Fails unless .github/workflows/soundness.yml has passed on exactly this commit, given by its full
SHA, and no run of it there has failed. It also fails if GitHub doesn't say. Each run tries other
programs, so one that passes doesn't excuse one that fails. To repeat a failed run with the same
programs, run its failed jobs again.
  GITHUB_REPOSITORY   the repository (default JackDanger/danger)"

[ $# = 1 ] || { echo "$usage" >&2; exit 2; }
[[ $1 =~ ^[0-9a-f]{40}$ ]] || { echo "error: \`$1\` is not a commit's full SHA" >&2; exit 2; }
commit=$1 repository=${GITHUB_REPOSITORY:-JackDanger/danger}

runs=$(gh api --paginate "repos/$repository/actions/workflows/soundness.yml/runs?head_sha=$commit&per_page=100" \
  --jq '.workflow_runs[] | [.head_sha, .status, (.conclusion // "none"), .html_url] | @tsv') \
  || { echo "error: GitHub doesn't say whether the soundness checks passed on $commit" >&2; exit 1; }

passed= failed= waiting=
while IFS=$'\t' read -r sha status conclusion url; do
  [ "$sha" = "$commit" ] || continue
  case $status/$conclusion in
    completed/success) passed=$url ;;
    completed/cancelled | completed/skipped) ;;
    completed/*) failed=$url ;;
    *) waiting=$url ;;
  esac
done <<< "$runs"

if [ -n "$failed" ]; then
  echo "error: the soundness checks failed on $commit: $failed" >&2
  exit 1
elif [ -n "$waiting" ]; then
  echo "error: the soundness checks are still to finish on $commit: $waiting" >&2
  exit 1
elif [ -z "$passed" ]; then
  echo "error: the soundness checks have not passed on $commit
Run them on a branch or tag at that commit, and then run this again:
  gh workflow run soundness.yml -R $repository --ref REF" >&2
  exit 1
fi
echo "The soundness checks passed on $commit: $passed"
