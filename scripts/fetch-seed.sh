#!/usr/bin/env bash
# Unpacks the toolchain of the newest release that has one for x86-64 Linux into DIR.
# A release's toolchain may come hours after the release itself, or not at all.
#   fetch-seed.sh DIR
set -euo pipefail
dir=$1
target=x86_64-unknown-linux-gnu
mkdir -p "$dir"
tag=$(gh api "repos/$GITHUB_REPOSITORY/releases?per_page=50" \
  --jq "[.[] | select(any(.assets[]; .name | test(\"^danger-rattle-.*-$target\\\\.tar\\\\.gz$\")))][0].tag_name // empty")
[[ -n "$tag" ]] || { echo "error: none of the last 50 releases has a toolchain for $target" >&2; exit 1; }
echo "Building with the toolchain of $tag"
gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "danger-rattle-*-$target.tar.gz" --dir "$dir"
tar -xzf "$dir"/danger-rattle-*-"$target".tar.gz -C "$dir"
