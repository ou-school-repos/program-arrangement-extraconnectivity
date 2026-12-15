#!/usr/bin/env bash
# Run a command and persist its transient combined output under .tmp/logs/.
#
# Usage: scripts/run_logged.sh <name> -- <command> [args...]
#
# The log is written atomically: it is replaced only after the command runs.
# The wrapped command's exit status is preserved.

set -euo pipefail

if [ "$#" -lt 3 ] || [ "$2" != "--" ]; then
	echo "usage: $0 <name> -- <command> [args...]" >&2
	exit 2
fi

name="$1"
shift 2

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
log_dir="${LOG_DIR:-$repo_root/.tmp/logs}"
mkdir -p "$log_dir"

log_path="$log_dir/${name}.log"
tmp_path="$(mktemp "${TMPDIR:-/tmp}/run-logged.XXXXXX")"
trap 'rm -f -- "$tmp_path"' EXIT

set +e
"$@" 2>&1 | tee "$tmp_path"
status="${PIPESTATUS[0]}"
set -e

mv "$tmp_path" "$log_path"
chmod 0644 "$log_path"
trap - EXIT
exit "$status"
