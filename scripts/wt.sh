#!/usr/bin/env bash
set -euo pipefail

# Manage isolated git worktrees for concurrent agent sessions without duplicating
# the ~8 GB `.lake/packages` cache. On macOS APFS, clones `.lake/build` CoW so
# new worktrees start pre-built without build lock contention.

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO_NAME="$(basename "$ROOT")"

usage() {
  cat <<'EOF'
Usage:
  scripts/wt.sh new <slug> [base-ref]   Create ../sonatina-wt-<slug> on branch wt/<slug>
  scripts/wt.sh clean <slug> [--force]  Remove worktree and delete branch wt/<slug>
  scripts/wt.sh list                    List active git worktrees
EOF
}

cmd_new() {
  local slug="${1:-}"
  local base="${2:-HEAD}"
  if [[ -z "$slug" ]]; then
    usage >&2
    exit 2
  fi
  local parent
  parent="$(dirname "$ROOT")"
  local wt_dir="${parent}/${REPO_NAME}-wt-${slug}"
  local branch="wt/${slug}"

  if [[ -e "$wt_dir" ]]; then
    echo "error: worktree path already exists: $wt_dir" >&2
    exit 1
  fi

  git -C "$ROOT" worktree add -b "$branch" "$wt_dir" "$base"

  mkdir -p "${wt_dir}/.lake"
  if [[ -d "${ROOT}/.lake/packages" ]]; then
    ln -s "${ROOT}/.lake/packages" "${wt_dir}/.lake/packages"
  fi
  if [[ -d "${ROOT}/.lake/build" ]]; then
    if [[ "$(uname -s)" == "Darwin" ]]; then
      cp -c -R "${ROOT}/.lake/build" "${wt_dir}/.lake/build" 2>/dev/null || true
    fi
  fi

  echo "Created worktree: $wt_dir (branch: $branch)"
  echo "  packages: symlinked to ${ROOT}/.lake/packages (read-only cache; never run lake update in worktrees)"
  echo "  next: cd \"$wt_dir\" && python3 scripts/verify.py --fast"
}

cmd_clean() {
  local slug="${1:-}"
  local force="${2:-}"
  if [[ -z "$slug" ]]; then
    usage >&2
    exit 2
  fi
  local parent
  parent="$(dirname "$ROOT")"
  local wt_dir="${parent}/${REPO_NAME}-wt-${slug}"
  local branch="wt/${slug}"

  if [[ "$force" == "--force" ]]; then
    git -C "$ROOT" worktree remove --force "$wt_dir"
    git -C "$ROOT" branch -D "$branch"
  else
    git -C "$ROOT" worktree remove "$wt_dir"
    git -C "$ROOT" branch -d "$branch"
  fi
  echo "Cleaned worktree $wt_dir ($branch)"
}

case "${1:-}" in
  new)
    shift
    cmd_new "$@"
    ;;
  clean)
    shift
    cmd_clean "$@"
    ;;
  list)
    git -C "$ROOT" worktree list
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac
