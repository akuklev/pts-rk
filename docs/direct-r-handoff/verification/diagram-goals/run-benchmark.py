"""Time the extracted executable; bound the real schema attempt and record its failure phase."""
import json
from pathlib import Path
import subprocess
import sys
import time

bench = Path(sys.argv[1]).resolve()
for mode, radius in [('arithmetic', 31), ('arithmetic', 511), ('schema', 0), ('schema', 1), ('screened-schema', 0), ('screened-schema', 1), ('screened-schema', 511)]:
    start = time.monotonic()
    proc = subprocess.Popen([bench, mode, str(radius)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    stop = None
    try:
        out, err = proc.communicate(timeout=10)
    except subprocess.TimeoutExpired:
        stop = '10 second elapsed limit'
        proc.kill()
        out, err = proc.communicate()
    print(json.dumps(dict(mode=mode, radius=radius, exit=proc.returncode, limit=stop,
                          wall_seconds=time.monotonic()-start,
                          stdout=out.strip(), stderr=err.strip())), flush=True)
