"""Fresh one-job compilation and recursive check against the sealed insertion bank."""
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
parser.add_argument('bank', type=Path, help='verified operand-acceptance stage with insertion supplement')
args = parser.parse_args()
here = Path(__file__).resolve().parent
root = here.parent
repo = next(p for p in root.parents if (p/'tools/check-step2-handoff.py').is_file())
utils = runpy.run_path(str(repo/'tools/check-step2-handoff.py'))
stage, bank = args.stage.resolve(), args.bank.resolve()
stage.mkdir(parents=True, exist_ok=False)
src, build, logs, installed = [stage/k for k in ('src','build','logs','installed')]
for p in [src, logs, installed]:
    p.mkdir()
lib, audit = 'ManuscriptOperandWalk', 'OperandWalkAudit'
previous = bank/'insertion'
def load(p):
    return json.loads(p.read_bytes())
stale_objects = load(previous/'logs/objects.json')
oldpaths = load(bank/'complete/inventory.json')
for d in (previous/'installed').iterdir():
    (installed/d.name).symlink_to(d, target_is_directory=True)
insertion = 'ManuscriptOperandInsertion'
(installed/insertion).symlink_to(previous/'build/default'/insertion, target_is_directory=True)
namespaces = sorted({key.rsplit('.', 1)[0] for key in stale_objects})
for ns in [lib, audit]:
    (src/ns).mkdir()
shutil.copyfile(previous/'src/dune-project',src/'dune-project')
files = sorted(root.glob('*.v'))
for f in files:
    shutil.copyfile(f, src/lib/f.name)
assert not any(re.search(r'\b(?:Admitted|admit|Conjecture|Axiom|Axioms|Parameter|Parameters)\b|Unset (?:Guard|Universe) Checking',p.read_text()) for p in files)
reports = [f'{lib}.{name}' for name in (
    'WalkState.small WalkGoal.small WalkInduction.run WalkCalls.invoke Parts.product '
    'WireReadings.lambda_classifier WireReadings.application_classifier LabelReadings.lambda '
    'LabelReadings.application Readings.three VariableConversion.variable VariableConversion.conversion '
    'Formation.sort_case Product.formation Binder.lift Lambda.abstraction Application.elimination '
    'Six.rules Six.insert InitialContext.declaration InitialContext.root Funded.weaken Endpoint.bound Endpoint.younger'
).split()]
lines = [f'From {lib} Require '+ ' '.join(p.stem for p in files)+'.']
for name in reports:
    lines.extend([f'Goal True. idtac "BEGIN {name}". Abort.',f'Print Assumptions {name}.',
                  f'Goal True. idtac "END {name}". Abort.'])
(src/audit/'Probe.v').write_text('\n'.join(lines)+'\n')
for ns, extra in [(lib,[]),(audit,[lib])]:
    # Mounted .vo files have no transitive Dune theory metadata.
    deps = ' '.join(['Stdlib','Equations','Ltac2',*namespaces,*extra])
    (src/ns/'dune').write_text(f'(rocq.theory (name {ns}) (package pts-rk) (theories {deps}))\n')
home = Path(os.getenv('DIRECT_R_LOCAL_HOME',Path.home()/'.local/share/pts-rk-ci'))
switch = os.getenv('DIRECT_R_LOCAL_SWITCH','pts-rk-ci')
prefix = home/'opam'/switch
env = dict(os.environ, PATH=f"{prefix}/bin:{home}/bin:{os.environ['PATH']}",
    OPAMROOT=str(home/'opam'), OPAMSWITCH=switch, OPAM_SWITCH_PREFIX=str(prefix),
    OCAMLPATH=str(prefix/'lib'), COQPATH=str(installed), ROCQPATH=str(installed))
checks = utils['Checks'](logs, env)
versions = checks.run('versions',['opam','list','--installed','--color=never','--columns=name,version',
    '--short',*utils['PINNED']],repo)
assert dict(l.split() for l in versions.read_text().splitlines() if l.split() and l.split()[0] in utils['PINNED']) == utils['PINNED']
def compile_target(label, source, output, target):
    return checks.run(label,['dune','build','--root',source,'--build-dir',output,'--cache=disabled',
        '-j','1','--display=short','--no-buffer',target],source)
reg = compile_target('registered',src,build,audit+'/Probe.vo')
utils['coverage'](reg,reports)
dirs = {ns:installed/Path(*ns.split('.')) for ns in namespaces}
dirs.update({ns:build/'default'/ns for ns in [lib,audit]})
flags = [v for ns in sorted(dirs,key=lambda n:(len(n.split('.')),n)) for v in ('-Q',dirs[ns],ns)]
kernel = ['rocq','check','-o','-bytecode-compiler','yes']
raw = checks.run('candidate',[*kernel,*flags,audit+'.Probe'],src).read_text()
pristine = stage/'pristine'
(pristine/'PTSrk').mkdir(parents=True)
oldbase = Path(load(bank/'direct/pristine.json')['cwd'])/'pristine-src'
for f in [oldbase/'dune-project',oldbase/'PTSrk/dune',*(oldbase/'PTSrk').glob('*.v')]:
    shutil.copyfile(f, pristine/f.relative_to(oldbase))
listed = checks.run('upstream-tree',['git','ls-tree','-r',utils['BASELINE'],'--','theories'],repo)
blobs = {k:v for v,k in re.findall(r'blob (\w+)\t(.*)',listed.read_text())}
for f in (pristine/'PTSrk').glob('*.v'):
    data = f.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()==blobs['theories/'+f.name]
compile_target('pristine-build',pristine,stage/'pristine-build','PTSrk/Ranks.vo')
base = checks.run('pristine',[*kernel,'-Q',stage/'pristine-build/default/PTSrk','PTSrk','PTSrk.Ranks'],pristine).read_text()
def libraries(text):
    assert 'Modules were successfully checked' in text
    return set(re.findall(r'^Checking library: (\S+)\s*$',text,re.M))
checked, baseline = libraries(raw), libraries(base)
assert 'PTSrk.Ranks' in baseline
context = raw[raw.index('CONTEXT SUMMARY'):]
assert context == base[base.index('CONTEXT SUMMARY'):]
(logs/'context.txt').write_text(context)
interned = {Path(p).resolve() for p in re.findall(r'^\[intern (.*?) \.\.\.$',raw,re.M)}
inventory = {}
for key in sorted(checked):
    ns, m = key.rsplit('.',1)
    if ns not in dirs:
        assert key.startswith(('Corelib.','Stdlib.','Ltac2.','Equations.')),key
        continue
    obj = dirs[ns]/(m+'.vo')
    assert obj.resolve() in interned, obj
    f = obj.with_suffix('.v')
    rec = dict(source=utils['digest'](f), object=utils['digest'](obj))
    if ns==audit:
        path = None
    elif ns==lib:
        path = root/(m+'.v')
    else:
        assert stale_objects[key]==rec, key
        path = repo/oldpaths[key]['path'] if key in oldpaths else root.parent/'telescope'/(m+'.v')
    if path:
        assert utils['digest'](path)==rec['source'],path
    item = stage/'sources'/ns/f.name
    item.parent.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(f,item)
    inventory[key] = dict(**rec,path=str(path.relative_to(repo)) if path else None)
assert {lib+'.'+p.stem for p in files}|{audit+'.Probe'} <= inventory.keys()
utils['write_json'](logs/'inputs.json',inventory)
utils['write_json'](logs/'result.json',dict(status='passed',reports=reports,checked=len(checked),
    pristine=len(baseline),project=len(inventory)-1,weakening_modules=len(files),
    identical_context=True,baseline_commit=utils['BASELINE'],versions=utils['PINNED']))
