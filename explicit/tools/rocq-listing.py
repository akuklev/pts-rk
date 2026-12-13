"""Generate the manuscript's local, declaration-addressable Rocq companion."""
from html import escape
from pathlib import Path
import re

paper = Path(__file__).resolve().parents[1]
src = paper.parent / "theories" / "ExplicitPTS"
manuscript = (paper / "Explicit-PTS-rk.tex").read_text()
links = set(re.findall(r"[\\%]RocqLink\{(\w+\.\w+)\}", manuscript))
audit = set(re.findall(r"^Print Assumptions (\w+\.\w+)\.", (src / "Audit.v").read_text(), re.M))
declaration = re.compile(r"^(?:Inductive|Record|Fixpoint|Definition|Lemma|Theorem|Corollary) (\w+)")
anchors = set()
sections = []
for path in sorted(src.glob("*.v")):
    lines = []
    for line in path.read_text().splitlines():
        anchor = declaration.match(line)
        if anchor:
            name = f"{path.stem}.{anchor[1]}"
            anchors.add(name)
            lines.append(f'<span id="{name}">{escape(line)}</span>')
        else:
            lines.append(escape(line))
    source = f"../theories/ExplicitPTS/{path.name}"
    sections.append(f'<h2 id="{path.stem}"><a href="{source}">{path.name}</a></h2>\n'
                    + '<pre>' + '\n'.join(lines) + '</pre>')
if not links or links - (anchors & audit):
    raise ValueError(f"Unresolved manuscript references: {links - (anchors & audit)}")
html = """<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width">
<title>Explicit PTS-rk · Rocq sources</title>
<style>body{max-width:90ch;margin:2em auto;padding:0 1em;color:#20242a}
pre{overflow:auto;line-height:1.45}a{color:#1f4e79}span:target{background:#ffefb0}</style>
<h1>Explicit PTS-rk</h1><p>Rocq declarations linked from the
<a href="Explicit-PTS-rk.pdf">manuscript</a>. Each filename opens the source in the checkout.</p>
""" + "\n".join(sections) + "\n</html>\n"
(paper / "rocq.html").write_text(html)
print(f"Resolved {len(links)} manuscript references to audited Rocq declarations.")
