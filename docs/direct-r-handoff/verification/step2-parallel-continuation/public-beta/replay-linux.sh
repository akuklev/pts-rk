#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(cd "$here/../../../../.." && pwd -P)
host=${PUBLIC_BETA_HOST:-akuklev@100.94.101.11}
pool=/home/akuklev/pts-rk-step2.QkHy3sCq
work=$(mktemp -d "${TMPDIR:-/tmp}/public-beta-linux.XXXXXXXX")
mkdir -p "$work/src/PublicBeta"
tar -xzf "$here/support.tar.gz" -C "$work/src"
cp "$repo"/theories/self_consistency/manuscript_step2/public_beta/*.v "$work/src/PublicBeta/"
cp "$here/audit.py" "$work/"
(cd "$work" && shasum -a 256 -c "$here/sources.sha256")
remote=$(ssh -o BatchMode=yes "$host" "mktemp -d '$pool/public-beta-audit.XXXXXXXX'")
printf '%s\n' "$remote" > "$work/remote"
rsync -a "$work/src" "$work/audit.py" "$host:$remote/"
date -u +%FT%TZ > "$work/launch"
echo "$work"
if ssh -o BatchMode=yes "$host" "source '$pool/nov29-pass.tXWo3ekb/env.sh' && cd '$remote' && python3 -u audit.py" > "$work/audit.log" 2>&1; then rc=0; else rc=$?; fi
date -u +%FT%TZ > "$work/process-end"
cat "$work/audit.log"
audit=$(head -1 "$work/audit.log")
[[ "$audit" == "$remote"/audit.* ]]
mkdir "$work/evidence"
rsync -a --exclude src "$host:$audit/" "$work/evidence/"
date -u +%FT%TZ > "$work/retrieved"
printf '%s\n' "$rc" > "$work/exit"
exit "$rc"
