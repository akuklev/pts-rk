"""Measure the gap from the last prose line to the first formula line, in PDF points."""
from pathlib import Path
import sys

import pymupdf


for name in sys.argv[1:]:
    with pymupdf.open(name) as doc:
        lines = [(page.number, "".join(span["text"] for span in line["spans"]), line["bbox"])
                 for page in doc for block in page.get_text("dict")["blocks"]
                 for line in block.get("lines", ())]
    for section, title in (("1.3", "What the typechecker must know"), ("2.2", "Where substitution went")):
        heading = next(i for i, (_, text, _) in enumerate(lines) if title in text)
        first = next(i for i in range(heading + 1, len(lines)) if "⇝" in lines[i][1])
        page, _, formula = lines[first]
        previous, _, prose = lines[first - 1]
        assert page == previous, "The lead-in and formula are on different pages"
        print(f"{Path(name)}  §{section}  p. {page + 1}  {formula[1] - prose[3]:.2f} pt")
