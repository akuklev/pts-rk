"""Check literal field/degree readback against a previously audited rounds build.

Run in a fresh directory containing this script, RoundReadback.v and
ReadbackProbe.v. Supply the directory checked by worker.py as argv[1].
"""
import datetime
import hashlib
import json
from pathlib import Path
import platform
import re
import subprocess
import sys

base = Path(sys.argv[1]).resolve()
dest = Path.cwd()
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
receipt = json.loads((base/'receipt.json').read_text())
assert digest(base/'objects.json') == receipt['objects_sha256']
assert digest(base/'roots.json') == receipt['roots_sha256']
assert digest(base/'staged.json') == receipt['staged_sha256']
assert receipt['identical_context']
build = base/'build/default'
for source, expected in json.loads((base/'objects.json').read_text()).items():
    assert digest(build/Path(source).with_suffix('.vo')) == expected, source

# Extend only the rounds loadpath. The original checked objects remain in place.
rounds = dest/'ManuscriptPassRounds'
rounds.mkdir()
for obj in (build/'ManuscriptPassRounds').glob('*.vo'):
    (rounds/obj.name).symlink_to(obj)
(rounds/'RoundReadback.v').write_bytes((dest/'RoundReadback.v').read_bytes())
probe = dest/'ReadbackAudit'
probe.mkdir()
(probe/'ReadbackProbe.v').write_bytes((dest/'ReadbackProbe.v').read_bytes())
args = []
for library in sorted(f.name for f in (base/'src').iterdir() if f.is_dir()):
    directory = rounds if library == 'ManuscriptPassRounds' else build/library
    args.extend(['-Q', str(directory), library])
args.extend(['-Q', str(probe), 'ReadbackAudit'])
def run(name, argv):
    utc = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
    log = dest/(name+'.log')
    start = utc()
    with log.open('wb') as out:
        status = subprocess.run(argv, stdout=out, stderr=subprocess.STDOUT).returncode
    (dest/(name+'.json')).write_text(json.dumps(dict(argv=argv, start=start, end=utc(), exit=status,
                                                       log_sha256=digest(log)),indent=2)+'\n')
    assert status == 0, log.read_text()[-1400:]
    print(name, status, flush=True)
    return log.read_text()
run('readback', ['rocq','compile','-q',*args,str(rounds/'RoundReadback.v')])
report = run('probe', ['rocq','compile','-q',*args,str(probe/'ReadbackProbe.v')])
names = re.findall(r'^BEGIN (\w+)\nClosed under the global context\nEND \1$', report, re.M)
assert names == ['at_round','shared_field','descending','final_degree']
raw = run('kernel',['rocq','check','-o','-bytecode-compiler','yes',*args,'RoundRunAudit.Probe','ReadbackAudit.ReadbackProbe'])
checked = set(re.findall(r'^Checking library: (\S+)\s*$',raw,re.M))
required = set(json.loads((base/'roots.json').read_text())['candidate'])
required.update(['ReadbackAudit.ReadbackProbe','ManuscriptPassRounds.RoundReadback'])
assert required <= checked and 'Modules were successfully checked' in raw
assert raw[raw.index('CONTEXT SUMMARY'):] == (base/'context.txt').read_text()
result = dict(host=platform.node(), base_receipt=digest(base/'receipt.json'), closed=names,
              candidate_libraries=len(checked), identical_context=True,
              sources={p.name:digest(p) for p in [dest/'RoundReadback.v',dest/'ReadbackProbe.v',dest/'readback.py']},
              objects={p.name:digest(p) for p in [rounds/'RoundReadback.vo',probe/'ReadbackProbe.vo']})
(dest/'readback-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
