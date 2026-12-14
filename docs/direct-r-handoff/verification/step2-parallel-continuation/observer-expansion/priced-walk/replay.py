"""Fresh recursive kernel check of the priced demand-only inverse in original EA."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import runpy
import shutil

here = Path(__file__).resolve().parent
repo = here.parents[5]
arg = argparse.ArgumentParser(description=__doc__)
arg.add_argument('output', type=Path, help='fresh build and evidence directory')
work = arg.parse_args().output.resolve()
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
versions = checks.run('versions',['opam','list','--installed','--color=never','--columns=name,version',
    '--short',*utils['PINNED']],repo)
assert dict(line.split() for line in versions.read_text().splitlines()
            if line.split() and line.split()[0] in utils['PINNED']) == utils['PINNED']
rev = checks.run('revision',['git','rev-parse','HEAD'],repo).read_text().strip()
base = repo/'theories'
sc = 'PTSrk.SelfConsistency'
nc = 'PTSrk.NormalizationComplexity'
obs = 'PTSrk.FiniteObservations'
local = 'ObserverExpansion'
shift = 'ObserverSubstitution'
measure = 'ManuscriptObservationCost'
paths = {'PTSrk':base,nc:base/'NormalizationComplexity',sc:base/'self_consistency',
         obs:base/'self_consistency/manuscript_step2/constant_separation',
         measure:base/'self_consistency/manuscript_step2/observation_cost',
         shift:base/'self_consistency/manuscript_step2/observer_substitution',
         local:base/'self_consistency/manuscript_step2/observer_expansion'}
deps = {'PTSrk':'',nc:'PTSrk',sc:f'PTSrk {nc}',obs:f'PTSrk {sc} {nc}',measure:f'PTSrk {sc} {nc} {obs}',shift:f'PTSrk {sc} {nc} {obs}',local:f'PTSrk {sc} {nc} {obs} {shift} {measure}'}
window = 'ManuscriptObserverWindow'
joint = 'ObserverExpansionPriced'
paths[window] = paths[local].parent/'observer_window'
paths[joint] = paths[local]/'priced'
deps[window] = f'PTSrk {sc} {nc} {obs} {measure} {local}'
deps[joint] = f'PTSrk {sc} {nc} {obs} {measure} {local} {window}'
walk_modules = [p.stem for p in sorted(paths[local].glob('Walk*.v'))]
joint_modules = ['ScratchPrice', 'PricedGraft', 'PricedEndpoint']
selected = [(local, m) for m in walk_modules] + [(joint, m) for m in joint_modules]
todo = selected.copy()
inputs = {}
src.mkdir()
(src/'dune-project').write_text('(lang dune 3.23)\n(using rocq 0.13)\n')
for ns in paths:
    (src/ns).mkdir()
    (src/ns/'dune').write_text(f'(rocq.theory (name {ns}) (theories Stdlib Equations {deps[ns]}))\n')
while todo:
    ns,mod = todo.pop()
    key = ns+'.'+mod
    if key in inputs:
        continue
    p = src/ns/(mod+'.v')
    shutil.copyfile(paths[ns]/p.name,p)
    inputs[key] = digest(p)
    source = p.read_text()
    for lib,names in re.findall(r'^From ([\w.]+) Require\s+(?:(?:Import|Export)\s+)?([\w()\s-]+)\.',source,re.M):
        if lib in paths:
            todo.extend((lib,name) for name in names.replace('-(notations)','').split())
    for names in re.findall(r'^Require\s+(?:(?:Import|Export)\s+)?([\w\s.]+?)\.(?=\s|$)',source,re.M):
        for name in names.split():
            lib,_,m = name.rpartition('.')
            lib = lib or ns
            if lib in paths and (paths[lib]/(m+'.v')).is_file():
                todo.append((lib,m))
save(work/'inputs.json',inputs)
reports = [mod+'.'+name for ns,mod in selected for name in re.findall(r'^Print Assumptions (\w+)\.',
           (src/ns/(mod+'.v')).read_text(),re.M)]
reports += ['WalkView.inspector','WalkInclusion.grows','PullShift.same_table','CostFormation.from_weight']
required = {'PricedEndpoint.universal','PricedEndpoint.construct','PricedGraft.from_models','ScratchPrice.actual_walk',
            'WalkObserver.from_walk','WalkReplay.body','WalkPaid.operands','WalkInduction.run','WalkCollect.from_original',
            'WalkCostGraft.from_walk_at','WalkCost.quantitative_at'}
assert required <= set(reports) and len(reports) == len(set(reports))
lines = [f'From {local} Require '+' '.join(walk_modules)+'.',f'From {joint} Require '+' '.join(joint_modules)+'.',
         f'From {shift} Require PullShift.',f'From {window} Require CostFormation.']
for name in reports:
    lines.extend([f'Goal True. idtac "BEGIN {name}". Abort.',f'Print Assumptions {name}.',
                  f'Goal True. idtac "END {name}". Abort.'])
(src/joint/'Audit.v').write_text('\n'.join(lines)+'\n')
log = checks.run('compile',['dune','build','--root',src,'--build-dir',build,'--cache=disabled',
    '--display=short','--no-buffer','-j','4',joint+'/Audit.vo'],src)
utils['coverage'](log,reports)
save(work/'objects.json',utils['source_map'](src,build))
pristine = utils['BASELINE']
tree = checks.run('pristine-tree',['git','ls-tree','-r',pristine,'--','theories'],repo)
blobs = {path:blob for blob,path in re.findall(r'blob (\w+)\t(.*)',tree.read_text())}
for p in (src/'PTSrk').glob('*.v'):
    data = p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest() == blobs['theories/'+p.name]
load = [arg for ns in paths for arg in ('-Q',build/'default'/ns,ns)]
unsafe = re.compile(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture)\b|Unset (?:Guard|Universe) Checking')
for ns,mod in selected:
    assert not unsafe.search((src/ns/(mod+'.v')).read_text()), mod
seen = {}
footers = []
for label,endpoints in [('pristine',['PTSrk.Ranks']),('candidate',[joint+'.Audit'])]:
    raw = checks.run(label,['rocq','check','-o','-bytecode-compiler','yes',*load,*endpoints],src).read_text()
    libs = set(re.findall(r'^Checking library: (\S+)\s*$',raw,re.M))
    assert set(endpoints) <= libs and 'Modules were successfully checked' in raw
    if label == 'candidate':
        assert set(inputs) <= libs
    seen[label] = len(libs)
    footers.append(raw[raw.index('CONTEXT SUMMARY'):])
assert footers[0] == footers[1]
assert all(digest(paths[k.rsplit('.',1)[0]]/(k.rsplit('.',1)[1]+'.v'))==v for k,v in inputs.items())
(work/'context.txt').write_text(footers[0])
save(work/'result.json',dict(status='passed',revision=rev,pristine=pristine,versions=utils['PINNED'],
    reports=reports,checked=seen,identical_context=True,input_sha256=digest(work/'inputs.json'),
    source_count=len(inputs), registration_sha256={ns:digest(paths[ns]/'dune') for ns in [local,joint]},
    objects={ns+'.'+m:str(build/'default'/ns/(m+'.vo')) for ns,m in selected}))
