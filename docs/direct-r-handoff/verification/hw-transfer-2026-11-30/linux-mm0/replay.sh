#!/usr/bin/env bash
# Run on little-endian Linux from a fresh directory containing the supplied ZIP.
set -euo pipefail
umask 077
export LC_ALL=C TZ=UTC PATH=/usr/bin:/bin
archive=hw-universal-transfer-verification.zip
pin=471e0966fe7d83127f82c2fd15543a35d1a2bd863439c3a38757e33a475cd3e0
test ! -e verification-run
mkdir bundle tmp
export TMPDIR="$PWD/tmp"
{
    date -u --iso-8601=ns
    pwd -P
    id -un
    hostname
    uname -srm
    cat /etc/os-release
    python3 -I -c 'import sys; print(sys.version, sys.byteorder)'
    gcc --version
    sha256sum /usr/bin/python3 /usr/bin/gcc
    printf 'Virtual memory limit (KiB): '; ulimit -v
    stat -c '%s bytes %n' "$archive"
    printf '%s  %s\n' "$pin" "$archive" | sha256sum -c -
} | tee environment.log
unzip -q "$archive" -d bundle
chmod -R a-w bundle
set +e
env -i PATH="$PATH" LC_ALL=C TZ=UTC TMPDIR="$TMPDIR" \
    python3 -B -E -s bundle/verify_portable_bundle_v2.py \
    --bundle bundle --output verification-run --seconds-per-step 300 2>&1 | tee driver.log
codes=("${PIPESTATUS[@]}")
set -e
{
    date -u --iso-8601=ns
    printf 'driver_exit=%s\ntee_exit=%s\n' "${codes[0]}" "${codes[1]}"
    sha256sum "$archive" bundle/BUNDLE_MANIFEST.json verification-run/verification-report.json
} | tee completion.log
test "${codes[1]}" = 0
exit "${codes[0]}"
