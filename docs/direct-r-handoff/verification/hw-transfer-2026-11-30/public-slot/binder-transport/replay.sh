#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
host=akuklev@100.94.101.11
pool=/home/akuklev/pts-rk-step2.QkHy3sCq
local_run=$(mktemp -d "${TMPDIR:-/tmp}/binder-transport.XXXXXXXX")
remote=$(ssh -o BatchMode=yes "$host" "mktemp -d '$pool/binder-transport.XXXXXXXX'")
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
