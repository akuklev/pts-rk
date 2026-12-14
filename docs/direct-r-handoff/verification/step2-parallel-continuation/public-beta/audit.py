"""Fresh Linux build of the isolated branch and an original-checker kernel audit."""
from pathlib import Path
import platform
import re
import shutil
import sys
import tempfile

work = Path(__file__).resolve().parent
pool = work.parent
cache = pool / 'nov29-pass.tXWo3ekb'
principal = pool / 'nov29-principal-pass.9cq6mko_'
product = pool / 'step2-pass-product.Yu9YPQFe'
sys.path.insert(0, str(cache))
from shared import coherent, compile_unit, inspect, now, read, rel, save, sha, stage

out = Path(tempfile.mkdtemp(prefix='audit.', dir=work))
print(out, flush=True)
logs = out / 'logs'
logs.mkdir()
src = out / 'src'
flags = []
for path in [cache/'base', cache/'generations/build.v3p5xq0v/lib', principal/'src', src]:
    flags.extend(['-Q', str(path), ''])
units = ['ReturnedFormation.Window', 'ReturnedFormation.Formed', 'RetainedCut.Cut',
         'RetainedCut.Observed', 'RetainedCut.Strict', 'RetainedCut.Seed', 'RetainedCut.Lower',
         'PublicBeta.ObservedBody', 'PublicBeta.Adjacent', 'PublicBeta.FourRows',
         'PublicBeta.Stored', 'PublicBeta.Site']
start = now()
pins = read(cache/'handoff/pass-single-terminal-linux.json')['toolchain']
for name, info in pins['executables'].items():
    assert sha(Path(shutil.which(name))) == info['sha256'], name
assert platform.node() == pins['host']
pristine = pool/'nov29-successive.6YXFxeDM/native-01/logs/pristine-check.log'
assert sha(pristine) == '32b615323d3e3a6e9f279b8c9ffd028c2208bec49d6c8015cda4502ea0e49130'
def footer(raw):
    assert raw.count(b'CONTEXT SUMMARY') == 1
    return raw[raw.index(b'CONTEXT SUMMARY'):]
reference = footer(pristine.read_bytes())
(out/'context.txt').write_bytes(reference)
sources = {}
for unit in units:
    path = rel(unit, '.v')
    (src/path).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(work/'src'/path, src/path)
    sources[unit] = compile_unit(unit, src, flags, logs)
    assert sources[unit]['source_sha256'] == sha(work/'src'/path)
save(out/'sources.json', sources)

manifests = {
    product/'audit.lest03k1/kernel.json':
        'eb70bb8eb899f79bc30cb7f15c6680ce87e617037fe10eb6eddcfc427110e9e8',
    cache/'matched-body.06jf4mfa/kernel-author.json':
        '1f090978601f81da7b21ff3d7cc0d24f34753129deafc19b708fa6a795e0d931',
}
known = {}
for manifest, digest in manifests.items():
    assert sha(manifest) == digest
    for unit, row in read(manifest).items():
        known.setdefault(unit, set()).add(row['sha256'])

def kernel(label, targets):
    cmd = ['rocq', 'check', '-o', '-bytecode-compiler', 'yes', *flags,
           'Stdlib.Arith.PeanoNat', 'Corelib.ssr.ssrunder']
    for unit in targets:
        cmd.extend(['-norec', unit])
    log = logs / (label + '.log')
    stage(cmd, log, out)
    raw = log.read_bytes()
    assert b'Modules were successfully checked' in raw
    assert footer(raw) == reference
    checked = set(re.findall(r'^Checking library: (\S+)', raw.decode(), re.M))
    assert set(targets) <= checked
    files = [Path(p) for p in re.findall(r'^\[intern (.+?\.vo) \.\.\.', raw.decode(), re.M)]
    rows = inspect(files)
    coherent(rows)
    return checked, rows

checked, rows = kernel('kernel', units)
missing = sorted(n for n,r in rows.items() if n not in checked and r['sha256'] not in known.get(n, ()))
if missing:
    checked, rows = kernel('kernel-supplement', units+missing)
for n, r in rows.items():
    assert n in checked or r['sha256'] in known.get(n, ()), n
for unit in units:
    assert sources[unit]['sha256'] == rows[unit]['sha256']
save(out/'coverage.json', {n:dict(sha256=r['sha256'], checked=n in checked) for n,r in rows.items()})
reports = [u+'.'+d for u in units if u.startswith('PublicBeta.') for d in sources[u]['reports']]
declarations = out/'declarations.v'
declarations.write_text('Require PublicBeta.Site PublicBeta.Stored PublicBeta.FourRows PublicBeta.Adjacent PublicBeta.ObservedBody ReturnedFormation.Window ReturnedFormation.Formed RetainedCut.Cut RetainedCut.Strict RetainedCut.Seed RetainedCut.Lower RetainedCut.Observed.\n' +
    '\n'.join('Check '+d+'.\nPrint Assumptions '+d+'.' for d in reports)+'\n')
stage(['rocq','repl','-q','-batch',*flags,'-l',str(declarations)],logs/'declarations.log',out)
assert (logs/'declarations.log').read_bytes().count(b'Closed under the global context') == len(reports)
save(out/'result.json', dict(start=start,end=now(),toolchain=pins,loaded=len(rows),checked=len(checked),
    uncovered=0,prior_manifests={str(p):h for p,h in manifests.items()},pristine_log=str(pristine),
    pristine_sha256=sha(pristine),footer_sha256=sha(out/'context.txt'),sources_sha256=sha(out/'sources.json'),
    coverage_sha256=sha(out/'coverage.json'),reports=reports,root=units[-1],directory=str(out)))
print('Checked',len(rows),'loaded libraries,',len(checked),'in this kernel invocation,',len(reports),'closed reports',flush=True)
