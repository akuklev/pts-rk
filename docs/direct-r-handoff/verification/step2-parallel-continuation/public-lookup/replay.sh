#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
host=akuklev@100.94.101.11
pool=/home/akuklev/pts-rk-step2.QkHy3sCq
local_run=$(mktemp -d "${TMPDIR:-/tmp}/public-lookup.XXXXXXXX")
mkdir -p "$local_run/src/PublicLookupStep"
tar -xzf "$here/support.tar.gz" -C "$local_run/src"
cp "$repo"/theories/self_consistency/manuscript_step2/public_lookup/*.v "$local_run/src/PublicLookupStep/"
cp "$here/audit.py" "$local_run/"
cd "$local_run"
shasum -a 256 -c "$here/sources.sha256"
remote=$(ssh -o BatchMode=yes "$host" "mktemp -d '$pool/public-lookup.XXXXXXXX'")
printf '%s\n' "$remote" > "$local_run/remote"
printf '%s\n' "$local_run" "$remote"
rsync -a audit.py src "$host:$remote/"
date -u +%FT%TZ > "$local_run/launch"
set +e
ssh -o BatchMode=yes "$host" "source '$pool/nov29-pass.tXWo3ekb/env.sh' && cd '$remote' && python3 audit.py" > "$local_run/run.log" 2>&1
rc=$?
set -e
date -u +%FT%TZ > "$local_run/process-end"
printf '%s\n' "$rc" > "$local_run/exit"
cat "$local_run/run.log"
audit=$(head -1 "$local_run/run.log")
[[ "$audit" == "$remote"/audit.* ]]
mkdir "$local_run/evidence"
rsync -a --exclude src "$host:$audit/" "$local_run/evidence/"
date -u +%FT%TZ > "$local_run/retrieved"
exit "$rc"
