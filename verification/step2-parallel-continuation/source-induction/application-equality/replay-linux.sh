#!/usr/bin/env bash
set -euo pipefail
package=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$package" rev-parse --show-toplevel)
host=akuklev@100.94.101.11
pool=/home/akuklev/pts-rk-step2.QkHy3sCq
local_run=$(mktemp -d "${TMPDIR:-/tmp}/pts-app-equality.XXXXXXXX")
cd "$local_run"
tar -xzf "$package/sources.tar.gz"
for unit in ApplicationEqualityRows ApplicationEqualityTransport ApplicationEquality; do
  cmp "native-src/SourceInduction/$unit.v" "$repo/theories/self_consistency/manuscript_step2/source_induction/$unit.v"
done
cp "$package"/{native.py,coverage.py,native-plan.json} .
worker=$(ssh -o BatchMode=yes "$host" "mktemp -d '$pool/app-equality.XXXXXXXX'")
printf '%s\n' "$worker" > worker-path
printf '%s\n' "$local_run" "$worker"
rsync -a native.py coverage.py native-plan.json native-src "$host:$worker/"
ssh -o BatchMode=yes "$host" "cd '$worker' && source '$pool/nov29-pass.tXWo3ekb/env.sh' && python3 -u native.py build && python3 -u coverage.py" 2>&1 | tee run.log
rsync -a "$host:$worker/native-logs" "$host:$worker/native-inventory.json" "$host:$worker/native-coverage.json" "$host:$worker/native-result.json" ./
