"""Check pristine Ranks using the freshly compiled, byte-matched PTSrk closure."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import sys

here = Path(__file__).resolve().parent
repo = here.parents[4]
u = runpy.run_path(str(repo/'tools/check-step2-handoff.py'))
work = Path(sys.argv[1]).resolve()
prefix = Path(os.getenv('DIRECT_R_LOCAL_HOME', Path.home()/'.local/share/pts-rk-ci'))/'opam'/os.getenv('DIRECT_R_LOCAL_SWITCH','pts-rk-ci')
env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ['PATH']}", OCAMLPATH=str(prefix/'lib'),
           OPAM_SWITCH_PREFIX=str(prefix), ROCQLIB=str(prefix/'lib/coq'), ROCQRUNTIMELIB=str(prefix/'lib/rocq-runtime'))
c = u['Checks'](work,env)
rev = u['BASELINE']
tree = c.run('pristine-tree',['git','ls-tree','-r',rev,'--','theories'],repo)
blobs = {path:blob for blob,path in re.findall(r'blob (\w+)\t(.*)',tree.read_text())}
base = work/'src/PTSrk'
matched = []
for source in sorted(base.glob('*.v')):
    data = source.read_bytes()
    blob = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()
    assert blob == blobs['theories/'+source.name]
    matched.append(source.name)
log = c.run('pristine-kernel',['rocq','check','-o','-bytecode-compiler','yes','-Q',
        work/'build/default/PTSrk','PTSrk','PTSrk.Ranks'],work/'src')
raw = log.read_text()
seen = set(re.findall(r'^Checking library: (\S+)\s*$',raw,re.M))
assert {s[6:]+'.v' for s in seen if s.startswith('PTSrk.')} == set(matched)
candidate = (work/'candidate.log').read_text()
footer = raw[raw.index('CONTEXT SUMMARY'):]
assert footer == candidate[candidate.index('CONTEXT SUMMARY'):]
(work/'pristine-footer.txt').write_text(footer)
u['write_json'](work/'pristine-result.json',dict(commit=rev,byte_matched=matched,
    checked_libraries=len(seen),context_matches_candidate=True,footer_sha256=u['digest'](work/'pristine-footer.txt')))
