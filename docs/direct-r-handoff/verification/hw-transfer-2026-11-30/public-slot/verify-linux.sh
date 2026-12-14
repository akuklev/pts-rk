#!/usr/bin/env bash
# Rebuild this proof in a fresh overlay of the 29 November Linux worker.
set -euo pipefail
cd "$(dirname "$0")"
host=akuklev@100.94.101.11
pool=/home/akuklev/pts-rk-step2.QkHy3sCq
dest=$(mktemp -d "${TMPDIR:-/tmp}/public-slot-linux.XXXXXXXX")
remote=$(ssh -o BatchMode=yes "$host" "mktemp -d '$pool/public-slot-audit.XXXXXXXX'")
printf '%s\n' "$remote" > "$dest/remote"
printf 'Local evidence: %s\nWorker scratch: %s\n' "$dest" "$remote"
rsync -a audit.py src "$host:$remote/"
date -u +%FT%TZ > "$dest/launch"
set +e
ssh -o BatchMode=yes "$host" "source '$pool/nov29-pass.tXWo3ekb/env.sh' && cd '$remote' && python3 audit.py" > "$dest/audit.log" 2>&1
rc=$?
set -e
date -u +%FT%TZ > "$dest/process-end"
cat "$dest/audit.log"
audit=$(head -1 "$dest/audit.log")
[[ "$audit" == "$remote"/audit.* ]]
mkdir "$dest/evidence"
rsync -a --exclude src "$host:$audit/" "$dest/evidence/"
date -u +%FT%TZ > "$dest/retrieved"
printf '%s\n' "$rc" > "$dest/exit"
exit "$rc"
