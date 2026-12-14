"""Check the printed byline and each visible code snippet against the .lkt source."""
from pathlib import Path
import re
import sys

import pymupdf
from literate_kotlin.document import parts

manuscript, pdf = map(Path, sys.argv[1:])
decl = re.compile(r'^@(?=package\b|import\b|(?:enum|sealed|operator|inline|data|class|def|val)\b)', re.MULTILINE)
snippets = [decl.sub('', b.text) for b, _ in parts(manuscript.read_text()) if b.kind == 'code']
expected = ''.join(''.join(s.split()) for s in snippets)
doc = pymupdf.open(pdf)
authors = [doc[0].search_for(name)[0] for name in ('Alexander Kuklev', 'Pavel Sokolov', 'GPT6')]
assert max(r.y0 for r in authors) - min(r.y0 for r in authors) < 1
assert all(a.x1 < b.x0 for a, b in zip(authors, authors[1:]))
seen, colors, pages = [], set(), set()
size = None
for number, page in enumerate(doc, 1):
    rows = [line['spans'] for b in page.get_text('dict')['blocks'] for line in b.get('lines', [])]
    digits = [s for row in rows for s in row if s['text'].strip().isdigit()]
    for row in rows:
        body = ''.join(s['text'] for s in row)
        if body.strip() == snippets[0].strip():
            size = row[0]['size']
        if size is None or not all(abs(s['size'] - size) < .03 for s in row):
            continue
        if not any('DejaVuSansMono' in s['font'] for s in row):
            continue
        assert not any(abs(s['origin'][1] - row[0]['origin'][1]) < 1 and
                       s['bbox'][2] < row[0]['bbox'][0] for s in digits), (number, body)
        seen.append(''.join(body.split()))
        colors.update(s['color'] for s in row)
        pages.add(number)
actual = ''.join(seen)
if actual != expected:
    at = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b), min(len(actual), len(expected)))
    raise AssertionError((at, expected[max(0,at-35):at+100], actual[max(0,at-35):at+100]))
assert len(colors) >= 4 and actual.count('@Test') == 8
print(f'{len(doc)} pages, three authors on one line, {len(snippets)} complete unnumbered listings, '
      f'{len(pages)} highlighted pages, eight test annotations')
