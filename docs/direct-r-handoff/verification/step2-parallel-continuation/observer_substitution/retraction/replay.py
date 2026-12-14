"""Fresh isolated kernel check of same-observer Shift retraction and selected substitution through coded binder paths in original EA."""
import argparse
import hashlib
import os
import json
import subprocess
import sys
from pathlib import Path
import re
import runpy
import shutil

here = Path(__file__).resolve().parent
repo = here.parents[5]
arg = argparse.ArgumentParser(description=__doc__)
arg.add_argument('output', type=Path, help='fresh build and evidence directory')
arg.add_argument('--erasing',action='store_true',help='append the erasing-redex audit to a previously completed retraction audit')
opts = arg.parse_args()
work = opts.output.resolve()
extra = opts.erasing
if extra:
    previous = json.loads((work/'result.json').read_text())
    assert previous['status']=='passed' and not (work/'erasing-compile.json').exists()
else:
    work.mkdir(parents=True)
src = work/'src'
build = work/'build'
utils = runpy.run_path(str(repo/'tools/check-step2-handoff.py'))
save = utils['write_json']
digest = utils['digest']
home = Path(os.getenv('DIRECT_R_LOCAL_HOME',Path.home()/'.local/share/pts-rk-ci'))
switch = os.getenv('DIRECT_R_LOCAL_SWITCH','pts-rk-ci')
prefix = home/'opam'/switch
env = dict(os.environ, PATH=f"{prefix}/bin:{home}/bin:{os.environ['PATH']}",
           OPAMROOT=str(home/'opam'), OPAMSWITCH=switch, OPAM_SWITCH_PREFIX=str(prefix),
           OCAMLPATH=str(prefix/'lib'), ROCQLIB=str(prefix/'lib/coq'), ROCQRUNTIMELIB=str(prefix/'lib/rocq-runtime'))
checks = utils['Checks'](work,env)
def run(name, command, cwd):
    return checks.run(('erasing-' if extra else '')+name,command,cwd)
versions = run('versions',['opam','list','--installed','--color=never','--columns=name,version',
    '--short',*utils['PINNED']],repo)
assert dict(line.split() for line in versions.read_text().splitlines()
            if line.split() and line.split()[0] in utils['PINNED']) == utils['PINNED']
rev = run('revision',['git','rev-parse','HEAD'],repo).read_text().strip()
base = repo/'theories'
sc = 'PTSrk.SelfConsistency'
nc = 'PTSrk.NormalizationComplexity'
obs = 'PTSrk.FiniteObservations'
local = 'ObserverSubstitution'
paths = {'PTSrk':base,nc:base/'NormalizationComplexity',sc:base/'self_consistency',
         obs:base/'self_consistency/manuscript_step2/constant_separation',
         local:base/'self_consistency/manuscript_step2/observer_substitution'}
consumer = 'ObserverExpansion'
paths[consumer] = base/'self_consistency/manuscript_step2/observer_expansion'
deps = {consumer:f'PTSrk {sc} {obs} {local}','PTSrk':'',nc:'PTSrk',sc:f'PTSrk {nc}',obs:f'PTSrk {sc} {nc}',local:f'PTSrk {sc} {nc} {obs}'}
owned = ['NumeralOrder','ShiftOrder','ShiftPreimage','PullResources','PullLookup','PullInduction','PullNodes',
         'PullBranches','PullShift','PullInsertion','SubstitutePullPath']
if extra:
    owned = ['ErasingBeta']
    prior_inputs = json.loads((work/'inputs.json').read_text())
    for lib, sha in prior_inputs.items():
        ns, mod = lib.rsplit('.',1)
        assert digest(src/ns/(mod+'.v')) == sha
    assert utils['source_map'](src,build) == json.loads((work/'objects.json').read_text())
todo = [(local,mod) for mod in owned] + ([] if extra else [(consumer,'BankBinder')])
inputs = dict(prior_inputs) if extra else {}
src.mkdir(exist_ok=extra)
if not extra:
    (src/'dune-project').write_text('(lang dune 3.23)\n(using rocq 0.13)\n(name pts-rk)\n(package (name pts-rk))\n')
    for ns in paths:
        (src/ns).mkdir()
        (src/ns/'dune').write_text(f'(rocq.theory (name {ns}) (package pts-rk) (theories Stdlib Equations {deps[ns]}))\n')
    for ns in [local,consumer]:
        shutil.copyfile(paths[ns]/'dune',src/ns/'dune')
while todo:
    ns,mod = todo.pop()
    key = ns+'.'+mod
    if key in inputs:
        continue
    p = src/ns/(mod+'.v')
    shutil.copyfile(paths[ns]/p.name,p)
    inputs[key] = digest(p)
    source = p.read_text()
    for lib,names in re.findall(r'^From ([\w.]+) Require (?:Import |Export )?([\w()\s-]+)\.',source,re.M):
        if lib in paths:
            todo.extend((lib,name) for name in names.replace('-(notations)','').split())
    for names in re.findall(r'^Require (?:Import |Export )?([\w\s.]+?)\.(?=\s|$)',source,re.M):
        for name in names.split():
            lib,_,m = name.rpartition('.')
            lib = lib or ns
            if lib in paths and (paths[lib]/(m+'.v')).is_file():
                todo.append((lib,m))
prefix = 'erasing-' if extra else ''
save(work/(prefix+'inputs.json'),inputs)
reports = [mod+'.'+name for mod in owned for name in re.findall(r'^Print Assumptions (\w+)\.',
           (src/local/(mod+'.v')).read_text(),re.M)]
if not extra:
    reports += ['BankBinder.initial', 'BankBinder.under_binder']
lines = [f'From {local} Require '+' '.join(owned)+'.', f"From {consumer} Require {'Audit' if extra else 'BankBinder'}."]
audit = 'ErasingAudit' if extra else 'Audit'
for name in reports:
    lines.extend([f'Goal True. idtac "BEGIN {name}". Abort.',f'Print Assumptions {name}.',
                  f'Goal True. idtac "END {name}". Abort.'])
(src/consumer/(audit+'.v')).write_text('\n'.join(lines)+'\n')
log = run('compile',['dune','build','--root',src,'--build-dir',build,'--cache=disabled',
    '--display=short','--no-buffer','-j','4',consumer+'/'+audit+'.vo'],src)
utils['coverage'](log,reports)
save(work/(prefix+'objects.json'),utils['source_map'](src,build))
pristine = utils['BASELINE']
tree = run('pristine-tree',['git','ls-tree','-r',pristine,'--','theories'],repo)
blobs = {path:blob for blob,path in re.findall(r'blob (\w+)\t(.*)',tree.read_text())}
for p in (src/'PTSrk').glob('*.v'):
    data = p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest() == blobs['theories/'+p.name]
load = [arg for ns in paths for arg in ('-Q',build/'default'/ns,ns)]
unsafe = re.compile(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture)\b|Unset (?:Guard|Universe) Checking')
for mod in owned:
    assert not unsafe.search((src/local/(mod+'.v')).read_text()), mod
seen = {}
footers = []
for label,endpoints in [('pristine',['PTSrk.Ranks']),('candidate',[consumer+'.'+audit])]:
    raw = run(label,['rocq','check','-o','-bytecode-compiler','yes',*load,*endpoints],src).read_text()
    libs = set(re.findall(r'^Checking library: (\S+)\s*$',raw,re.M))
    assert set(endpoints) <= libs and 'Modules were successfully checked' in raw
    if label == 'candidate':
        assert set(inputs) <= libs
    seen[label] = len(libs)
    footers.append(raw[raw.index('CONTEXT SUMMARY'):])
assert footers[0] == footers[1]
assert all(digest(paths[k.rsplit('.',1)[0]]/(k.rsplit('.',1)[1]+'.v'))==v for k,v in inputs.items())
(work/(prefix+'context.txt')).write_text(footers[0])
save(work/(prefix+'result.json'),dict(status='passed',revision=rev,pristine=pristine,versions=utils['PINNED'],
    reports=reports,checked=seen,identical_context=True,input_sha256=digest(work/(prefix+'inputs.json')),
    objects={m:str(build/'default'/local/(m+'.vo')) for m in owned}))

if not extra:
    subprocess.run([sys.executable, __file__, str(work), '--erasing'],check=True)
