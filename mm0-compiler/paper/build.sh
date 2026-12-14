#!/usr/bin/env bash
set -euo pipefail
paper=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$paper/../.." && pwd)
template="$root/internal-consistency"
work=$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-hilbert-paper.XXXXXXXX")
echo "Paper build in $work"
export PYTHONDONTWRITEBYTECODE=1
python3 "$paper/prepare.py" "$work"
for file in markdown.cls markdown.sty markdown verified-badges.sty badges; do
  ln -s "$root/latex/$file" "$work/$file"
done
cp -R "$root/latex/tex" "$work/tex"
cat "$template/tex/"{disclosure,sources,math-notation}.tex >> "$work/tex/preamble.tex"
cp "$paper/hilbert-roundtrip.LaTeX.md" "$work/hilbert-roundtrip.tex"
cp "$paper/bibliography.bib" "$work/"
cd "$work"
mkdir texmf-var
export TEXMFVAR="$work/texmf-var" TEXMFCACHE="$work/texmf-var"
latexmk -lualatex -interaction=nonstopmode -halt-on-error hilbert-roundtrip.tex > build.log 2>&1 || {
  tail -60 build.log >&2
  exit 1
}
texlua "$template/check-badges.lua" hilbert-roundtrip.pdf
cp hilbert-roundtrip.pdf "$paper/"
