"""Compare declaration inventories emitted by the pinned mm0-rs MMU exporter."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys


def inventory(path):
    entries = {}
    for record in Path(path).read_bytes().strip().split(b"\n\n"):
        header = re.match(rb"\(((?:local )?(?:theorem|def)|sort|term|axiom) ([^ ()\n]+)", record)
        if header is None or header.groups() in entries:
            raise ValueError(f"unexpected or duplicate MMU declaration: {record[:80]!r}")
        key = header.groups()
        if key[0].endswith(b"theorem"):
            # The first '(' at column one after the header opens the proof
            # dummy list. Everything before it is binders, hypotheses and result.
            entries[key] = record[:record.index(b"\n(")]
        else:
            entries[key] = record
    return entries


before, after = map(inventory, sys.argv[1:])
if before != after:
    changed = [k for k in before.keys() | after.keys() if before.get(k) != after.get(k)]
    sys.exit(f"different MMU declarations: {sorted(changed)[:10]}")
public = {b"theorem", b"axiom", b"sort", b"term", b"def"}
if [k for k in before if k[0] in public] != [k for k in after if k[0] in public]:
    sys.exit("public declaration order differs")
for kind, count in sorted(Counter(kind for kind, _ in before).items()):
    records = [v for (k, _), v in sorted(before.items()) if k == kind]
    digest = sha256(b"\n\n".join(records) + b"\n").hexdigest()
    print(kind.decode(), count, digest)
