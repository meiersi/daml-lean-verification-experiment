#!/usr/bin/env bash
# Fetch the reference checkouts listed in scripts/refs.tsv into _refs/<name>,
# shallow, at the pinned commit. Idempotent: a checkout already at its pin is
# left alone. _refs/ is gitignored; these are for reading, never for building.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
mkdir -p "$root/_refs"
grep -v '^#' "$root/scripts/refs.tsv" | while IFS=$'\t' read -r name url commit _why; do
  dest="$root/_refs/$name"
  if [[ "$(git -C "$dest" rev-parse HEAD 2>/dev/null || true)" == "$commit" ]]; then
    echo "ok      $name ${commit:0:10}"; continue
  fi
  rm -rf "$dest"; git init -q "$dest"
  git -C "$dest" fetch -q --depth 1 "$url" "$commit"
  git -C "$dest" -c advice.detachedHead=false checkout -q FETCH_HEAD
  echo "fetched $name ${commit:0:10}"
done
