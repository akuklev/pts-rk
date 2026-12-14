set -eu
src="theories/self_consistency/$1.v"
overlay="_build/marked-callee/overlay/$1.v"
cp "$src" "$overlay"
bash _build/marked-callee/compile.sh "$overlay"
