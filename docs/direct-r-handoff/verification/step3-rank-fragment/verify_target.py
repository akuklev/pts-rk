"""Rebuild the local replay on the same object fingerprints as guarded Step 2."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import tarfile
import tempfile

from modules import units

repo = Path.cwd()
here = Path(__file__).resolve().parent
transfer = repo / 'theories/self_consistency/hw_transfer'
work = Path(tempfile.mkdtemp(prefix='target-', dir=repo/'_build/rank-fragment-dec3'))
print(work, flush=True)
spec = importlib.util.spec_from_file_location('audit', here.parent /
    'step2-parallel-continuation/compact-typing/audit.py')
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
pristine = work / 'upstream'
pristine.mkdir()
audit.pristine(repo, pristine)
rocq, *prior = json.loads((repo/'_build/finite-selection-dec3/zero-fresh/flags.json').read_text())
os.environ['OCAMLPATH'] = str(Path(rocq).parents[1]/'lib')

# The diagonal Step 2 proof has a larger upstream load path. Rebuild the three
# supplementary hierarchy units against its actual PTSrk.Syntax fingerprint.
units_here = {'HierarchyTest': 'CarrierLaw Numerals Controls',
              **{k:v for k,v in units.items() if not k.endswith('Controls')},
              'ProofSpecific':'Target Direct', 'RankFragmentTarget':'Instance Functional',
              'TargetControls':'TargetControl'}
old = {prior[i+2]:Path(prior[i+1]) for i in range(0,len(prior),3)}
paths = {**old, **{ns:work/ns for ns in units_here}}
flags = [item for ns,path in paths.items() for item in ('-Q', str(path), ns)]
for ns, names in units_here.items():
    paths[ns].mkdir()
    if ns in old:
        for obj in old[ns].glob('*.vo'):
            if obj.stem not in names.split():
                (paths[ns]/obj.name).symlink_to(obj)
source_map = {}
roots = set()
reports = 0
for ns,names in units_here.items():
    for name in names.split():
        unit = ns+'.'+name
        location = (here.parent/'step3-proof-specific' if ns=='ProofSpecific'
                    else here if ns=='TargetControls' else transfer/ns)
        src = location/(name+'.v')
        p = paths[ns]/src.name
        shutil.copyfile(src,p)
        log = audit.run(work,unit,[rocq,'compile','-q',*flags,p],repo)
        count = src.read_text().count('Print Assumptions')
        assert log.read_text().count('Closed under the global context') == count, log
        reports += count
        roots.add(unit)
        source_map[unit] = dict(path=str(src.relative_to(repo)), sha256=audit.digest(p),
                                object=audit.digest(p.with_suffix('.vo')), closed=count)
audit.write(work/'sources.json',source_map)
accepted = set(json.loads((pristine/'pristine.json').read_text())['objects'].values())
for directory, member in [(here.parent/'step3-proof-specific','audit/coverage.json'),
                          (here,'objects.json')]:
    receipt = json.loads((directory/'receipt.json').read_text())
    archive = directory/'evidence.tar.gz'
    expected = receipt['archive']['sha256'] if 'archive' in receipt else receipt['archive_sha256']
    assert audit.digest(archive) == expected
    with tarfile.open(archive) as t:
        values = json.load(t.extractfile(member)).values()
        accepted.update(v['object'] if isinstance(v,dict) else v for v in values)
maps = sorted(paths.items(), key=lambda m:len(str(m[1])), reverse=True)
def logical(p):
    for ns,d in maps:
        if p.is_relative_to(d):
            return ns+'.'+'.'.join(p.relative_to(d).with_suffix('').parts)
    if '/user-contrib/' in str(p):
        return str(p).split('/user-contrib/')[-1][:-3].replace('/','.')
    if '/theories/' in str(p):
        return 'Corelib.'+str(p).split('/theories/')[-1][:-3].replace('/','.')
    raise ValueError(p)
roots.update(['Stdlib.Arith.PeanoNat','Corelib.ssr.ssrunder'])
for attempt in range(4):
    kernel = audit.run(work,'kernel'+str(attempt),[rocq,'check','-bytecode-compiler','yes','-o',
                       *flags,*(a for name in sorted(roots) for a in ('-norec',name))],repo)
    checked, objects, context = audit.parse_kernel(kernel)
    coverage = {logical(p):dict(path=str(p),object=audit.digest(p)) for p in objects}
    assert len(coverage) == len(objects) and roots<=checked
    missing = {k for k,v in coverage.items() if k not in checked and v['object'] not in accepted}
    if not missing:
        break
    roots.update(missing)
else:
    raise RuntimeError(missing)
assert context == (pristine/'pristine-context.txt').read_bytes()
for k,v in coverage.items():
    v['verification'] = 'direct' if k in checked else 'inherited-sha256'
audit.write(work/'coverage.json',coverage)
files = [*sorted(work.glob('*.log')), *sorted(work.glob('*.json')), *sorted(work.glob('*/*.v')),
         *sorted(pristine.glob('*.log')), *sorted(pristine.glob('*.json')), pristine/'pristine-context.txt']
out = work/'evidence.tar.gz'
with tarfile.open(out,'w:gz') as t:
    for p in files:
        t.add(p,arcname=str(p.relative_to(work)))
with tarfile.open(out) as t:
    assert set(t.getnames()) == {str(p.relative_to(work)) for p in files}
    for p in files:
        assert hashlib.sha256(t.extractfile(str(p.relative_to(work))).read()).hexdigest()==audit.digest(p)
receipt = dict(units=len(source_map),closed_reports=reports,loaded=len(objects),direct=len(checked),
               inherited=len(objects)-len(checked),uncovered=0,pristine=json.loads((pristine/'pristine.json').read_text())['libraries'],
               context=audit.digest(pristine/'pristine-context.txt'),kernel=audit.digest(kernel),
               members_read_back=len(files),archive_sha256=audit.digest(out))
audit.write(work/'receipt.json',receipt)
print(receipt,flush=True)
