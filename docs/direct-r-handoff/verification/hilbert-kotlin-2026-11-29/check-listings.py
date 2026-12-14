from collections import Counter
from pathlib import Path
import re
import sys

manuscript, directory = map(Path, sys.argv[1:])
source = manuscript.read_text()
expected = re.findall(r'^%KotlinLines\{(\w+\.kt)\}\{(\d+)\}\{(\d+)\}$',
                      source, flags=re.M)
caption = re.compile(r'\s*((?:Hilbert|Catalogue|Decoding|Checks)\.kt)\s+lines (\d+)–(\d+)\s*')
number = re.compile(r'\s*(\d+)(?:\s|$)')
header = re.compile(rb'P6\s+(?:#[^\n]*\n\s*)*(\d+)\s+(\d+)\s+255\s')
palette = [(0,112,33),(143,33,0),(5,41,125),(186,97,214),(64,112,160),(0,112,32)]
woven = re.findall(r'\\begin\{Verbatim\}[^\n]*\n(.*?)\\end\{Verbatim\}', source, re.S)
if woven:
    total = sum(len(block.splitlines()) for block in woven)
    next_line = 1
    colors = []
    palette = {(0, 127, 0), (186, 33, 33), (105, 120, 33), (0, 0, 255), (176, 0, 64)}
    for page in sorted(directory.glob('*.txt')):
        first = next_line
        for line in page.read_text(encoding='utf-8', errors='replace').splitlines():
            m = number.match(line)
            if m and int(m[1]) == next_line and (next_line != 1 or '@package' in line):
                next_line += 1
        if first == next_line:
            continue
        ppm = page.with_suffix('.ppm').read_bytes()
        image = ppm[header.match(ppm).end():]
        freq = Counter(zip(image[::3], image[1::3], image[2::3]))
        hits = sum(freq[c] >= 5 for c in palette)
        assert hits >= 2, page
        colors.append(hits)
    assert next_line == total + 1, (next_line, total)
    print(f'{len(woven)} listings, {total} consecutive visible lines, {len(colors)} highlighted pages')
    sys.exit()
seen, colors = [], []
for page in sorted(directory.glob('*.txt')):
    rows = page.read_text(encoding='utf-8', errors='replace').splitlines()
    captions = [(i, m.groups()) for i, line in enumerate(rows) if (m := caption.fullmatch(line))]
    if not captions:
        continue
    for start, (name, first, last) in captions:
        got = []
        for line in rows[start+1:]:
            if caption.fullmatch(line):
                break
            if m := number.match(line):
                got.append(int(m[1]))
            if len(got) == int(last) - int(first) + 1:
                break
        assert got == list(range(int(first), int(last)+1)), (page.name, name, first, last, got)
        seen.append((name,first,last))
    ppm = page.with_suffix('.ppm').read_bytes()
    body = ppm[header.match(ppm).end():]
    freq = Counter(zip(body[::3],body[1::3],body[2::3]))
    hits = {rgb for rgb in freq if freq[rgb] >= 5 and any(max(abs(a-b) for a,b in zip(rgb,p)) <= 2 for p in palette)}
    assert len(hits) >= 2, (page.name,hits)
    colors.append(len(hits))
assert seen == expected
total = sum(int(hi)-int(lo)+1 for _,lo,hi in seen)
print(f'{len(seen)} listings, {total} visible source lines, {len(colors)} highlighted pages, {min(colors)}–{max(colors)} observed syntax colors')
