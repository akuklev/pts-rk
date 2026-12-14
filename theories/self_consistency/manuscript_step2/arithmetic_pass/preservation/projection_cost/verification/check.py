"""Recompile the projection, check every reachable object and compare a rebuilt upstream kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('stage', type=Path)
parser.add_argument('bank', type=Path, help='registered-compound installed directory')
parser.add_argument('physical', type=Path, help='compiled ManuscriptPhysicalSigned directory')
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
repo = next(p for p in root.parents if (p/'tools/check-step2-handoff.py').is_file())
u = runpy.run_path(str(repo/'tools/check-step2-handoff.py'))
stage = args.stage.resolve()
stage.mkdir(parents=True, exist_ok=False)
src, build, logs, installed = [stage/k for k in ('src','build','logs','installed')]
for p in (src, logs, installed):
    p.mkdir()
lib, audit = 'ManuscriptProjectionCost', 'ProjectionCostAudit'
for p in args.bank.resolve().iterdir():
    if p.is_dir():
        (installed/p.name).symlink_to(p, target_is_directory=True)
(installed/'ManuscriptPhysicalSigned').mkdir()
for obj in args.physical.resolve().glob('*.vo'):
    (installed/'ManuscriptPhysicalSigned'/obj.name).symlink_to(obj)
dirs = {}
for path, _, names in os.walk(installed, followlinks=True):
    if any(n.endswith('.vo') for n in names):
        p = Path(path)
        dirs['.'.join(p.relative_to(installed).parts)] = p
for ns in (lib, audit):
    (src/ns).mkdir()
project = '(lang dune 3.23)\n(using rocq 0.13)\n(name pts-rk)\n(package (name pts-rk))\n'
(src/'dune-project').write_text(project)
files = sorted(root.glob('*.v'))
for f in files:
    assert not re.search(r'\b(?:Admitted|admit|Conjecture|Axiom|Axioms|Parameter|Parameters)\b|Unset (?:Guard|Universe) Checking',f.read_text()),f
    shutil.copyfile(f,src/lib/f.name)
reports = [lib+'.'+s for s in (
    'GraftRows.paid_leaf Graft.congruence SelectorKey.represented SelectorKey.paid_tree '
    'SelectorRows.written ScopedSelector.write ProductSelector.evaluated Prices.selector Prices.graft Join.priced '
    'Projected.projected OpenBody.endpoint ShiftBody.shifted Bare.codomain Payload.erasure Payload.physical '
    'Receiver.recycle Receiver.next_digit Packet.bounded_fields Endpoint.fields Accepted.fields Accepted.at_slot Accepted.processed'
).split()]
lines = [f'From {lib} Require '+' '.join(f.stem for f in files)+'.']
for name in reports:
    lines.extend([f'Goal True. idtac "BEGIN {name}". Abort.',f'Print Assumptions {name}.',
                  f'Goal True. idtac "END {name}". Abort.'])
(src/audit/'Probe.v').write_text('\n'.join(lines)+'\n')
for ns,extra in [(lib,[]),(audit,[lib])]:
    deps = ' '.join(['Stdlib','Equations','Ltac2',*sorted(dirs),*extra])
    (src/ns/'dune').write_text(f'(rocq.theory (name {ns}) (package pts-rk) (theories {deps}))\n')
home = Path(os.getenv('DIRECT_R_LOCAL_HOME',Path.home()/'.local/share/pts-rk-ci'))
switch = os.getenv('DIRECT_R_LOCAL_SWITCH','pts-rk-ci')
prefix = home/'opam'/switch
env = dict(os.environ,PATH=f"{prefix}/bin:{home}/bin:{os.environ['PATH']}",OPAMROOT=str(home/'opam'),
           OPAMSWITCH=switch,OPAM_SWITCH_PREFIX=str(prefix),OCAMLPATH=str(prefix/'lib'),COQPATH=str(installed),ROCQPATH=str(installed))
checks = u['Checks'](logs,env)
versions = checks.run('versions',['opam','list','--installed','--color=never','--columns=name,version','--short',*u['PINNED']],repo)
assert dict(l.split() for l in versions.read_text().splitlines() if l.split() and l.split()[0] in u['PINNED'])==u['PINNED']
def compile(name, source, output, target):
    return checks.run(name,['dune','build','--root',source,'--build-dir',output,'--cache=disabled','-j','1',
                            '--display=short','--no-buffer',target],source)
u['coverage'](compile('registered',src,build,audit+'/Probe.vo'),reports)
dirs.update({ns:build/'default'/ns for ns in [lib,audit]})
flags = [v for ns in sorted(dirs,key=lambda n:(len(n.split('.')),n)) for v in ('-Q',dirs[ns],ns)]
kernel = ['rocq','check','-o','-bytecode-compiler','yes']
candidate = checks.run('candidate',[*kernel,*flags,audit+'.Probe'],src).read_text()
pristine = stage/'pristine'
(pristine/'PTSrk').mkdir(parents=True)
(pristine/'dune-project').write_text(project)
(pristine/'PTSrk/dune').write_text('(rocq.theory (name PTSrk) (package pts-rk) (theories Stdlib Equations))\n')
listed = checks.run('upstream-tree',['git','ls-tree','-r',u['BASELINE'],'--','theories'],repo)
blobs = {k:v for v,k in re.findall(r'blob (\w+)\t(theories/[^/]+\.v)$',listed.read_text(),re.M)}
assert 'theories/Ranks.v' in blobs
for name,blob in blobs.items():
    f = repo/name
    data = f.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()==blob,f
    (pristine/'PTSrk'/f.name).write_bytes(data)
compile('pristine-build',pristine,stage/'pristine-build','PTSrk/Ranks.vo')
base = checks.run('pristine',[*kernel,'-Q',stage/'pristine-build/default/PTSrk','PTSrk','PTSrk.Ranks'],pristine).read_text()
def libs(t):
    assert 'Modules were successfully checked' in t
    return set(re.findall(r'^Checking library: (\S+)\s*$',t,re.M))
checked,baseline = libs(candidate),libs(base)
assert 'PTSrk.Ranks' in baseline and audit+'.Probe' in checked
context = candidate[candidate.index('CONTEXT SUMMARY'):]
assert context==base[base.index('CONTEXT SUMMARY'):]
(logs/'context.txt').write_text(context)
interned = {Path(p).resolve() for p in re.findall(r'^\[intern (.*?) \.\.\.$',candidate,re.M)}
sources = {}
for f in (repo/'theories').rglob('dune'):
    m = re.search(r'\(rocq\.theory\s*\(name\s+([^ )]+)',f.read_text())
    if m:
        sources[m[1]] = f.parent
sources[lib],sources[audit] = root,src/audit
inventory = {}
for k in sorted(checked):
    ns,m = k.rsplit('.',1)
    if ns not in dirs:
        assert k.startswith(('Stdlib.','Corelib.','Equations.','Ltac2.')),k
        continue
    vo = dirs[ns]/(m+'.vo')
    assert vo.resolve() in interned,vo
    f = sources[ns]/(m+'.v')
    frozen = stage/'sources'/ns/(m+'.v')
    frozen.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(f,frozen)
    inventory[k] = dict(source=u['digest'](frozen),object=u['digest'](vo),
                        path=str(f.relative_to(repo)) if f.is_relative_to(repo) else None)
u['write_json'](logs/'inputs.json',inventory)
u['write_json'](logs/'result.json',dict(status='passed',reports=reports,checked=len(checked),pristine=len(baseline),
    project=len(inventory)-1,projection_modules=len(files),identical_context=True,baseline_commit=u['BASELINE'],versions=u['PINNED']))
