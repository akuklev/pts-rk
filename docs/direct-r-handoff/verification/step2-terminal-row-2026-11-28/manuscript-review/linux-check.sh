#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
remote_root=/home/akuklev/pts-rk-step2.QkHy3sCq
host=akuklev@100.94.101.11
rdir=$(ssh -o BatchMode=yes "$host" "mktemp -d $remote_root/manuscript-cut.XXXXXXXX")
dest=$(mktemp -d "$PWD/linux.XXXXXXXX")
echo "$rdir" > "$dest/path"
rsync -a CutObstruction.v "$host:$rdir/"
ssh -o BatchMode=yes "$host" "cd '$rdir' && bash -s" <<'REMOTE'
set -eu
joined=/home/akuklev/pts-rk-step2.QkHy3sCq/nov29-pass.tXWo3ekb
source "$joined/env.sh"
hostname > host
rocq --version > version
date -u +%FT%TZ > start
args=(-Q "$joined/base" '' -Q "$PWD" ManuscriptReview)
rocq compile -q "${args[@]}" CutObstruction.v > compile.log 2>&1
rocq check "${args[@]}" ManuscriptReview.CutObstruction > kernel.log 2>&1
date -u +%FT%TZ > end
sha256sum CutObstruction.v CutObstruction.vo compile.log kernel.log > hashes
gzip -c kernel.log > kernel.log.gz
REMOTE
rsync -a "$host:$rdir/{host,version,start,end,hashes,compile.log,kernel.log.gz}" "$dest/"
cat "$dest/host" "$dest/start" "$dest/end"
tail -2 "$dest/compile.log"
gzip -dc "$dest/kernel.log.gz" | tail -2
echo "$dest"
