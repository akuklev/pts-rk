"""Rebuild paired cap transport, root firing, the bounded positive pass router, and physical lambda-body inversion; compare its recursive kernel context to pristine PTSrk."""
import argparse
import hashlib
import os
import json
from pathlib import Path
import re
import runpy
import shutil

here = Path(__file__).resolve().parent
repo = here.parents[6]
arg = argparse.ArgumentParser(description=__doc__)
arg.add_argument('output', type=Path, help='fresh evidence directory')
arg.add_argument('--extend',type=Path,help='initial fresh cap workspace to extend with routing')
args=arg.parse_args()
work=args.output.resolve()
work.mkdir(parents=True)
stage=args.extend.resolve() if args.extend else work
src=stage/'src'
build=stage/'build'
first_inputs=json.loads((stage/'inputs.json').read_text()) if args.extend else {}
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
    return checks.run(name,command,cwd)
versions = run('versions',['opam','list','--installed','--color=never','--columns=name,version',
    '--short',*utils['PINNED']],repo)
assert dict(line.split() for line in versions.read_text().splitlines()
            if line.split() and line.split()[0] in utils['PINNED']) == utils['PINNED']
rev = run('revision',['git','rev-parse','HEAD'],repo).read_text().strip()
base = repo/'theories'
sc = 'PTSrk.SelfConsistency'
nc = 'PTSrk.NormalizationComplexity'
obs = 'PTSrk.FiniteObservations'
paths = {'PTSrk':base,nc:base/'NormalizationComplexity',sc:base/'self_consistency',
         obs:base/'self_consistency/manuscript_step2/constant_separation'}
target = 'ManuscriptPositiveRouting'
core = 'ManuscriptPositiveDescent'
# The four large, established theories are staged at their transitive module
# slice. Each manuscript component uses its actual package declaration.
major = {'PTSrk',nc,sc,obs}
deps = {'PTSrk':'',nc:'PTSrk',sc:f'PTSrk {nc}',obs:f'PTSrk {sc} {nc}'}
paths['Interpretation_of_R'] = base/'Interpretation_of_R'
paths['PTSrk.Combinatory'] = base/'CombinatoryLogic-rk'
major.update(['Interpretation_of_R','PTSrk.Combinatory'])
deps.update({'Interpretation_of_R':'PTSrk','PTSrk.Combinatory':f'PTSrk {nc} Interpretation_of_R'})
available = {}
for project in (base/'self_consistency/manuscript_step2').rglob('dune'):
    stanza = project.read_text()
    name = re.search(r'\(rocq.theory\s+\(name ([\w.]+)\)',stanza)
    imports = re.search(r'\(theories\s+([^()]+)\)',stanza)
    if name and imports:
        available[name[1]] = project.parent,imports[1].split()
principal = 'ManuscriptPrincipalLambda'
pending = [target, principal]
while pending:
    name = pending.pop()
    if name in major or name in {'Stdlib','Equations','Ltac2'} or name in paths:
        continue
    directory,required = available[name]
    paths[name] = directory
    pending.extend(required)
owned = {ns:sorted(p.stem for p in paths[ns].glob('*.v')) for ns in (core,target,principal)}
todo = [(ns,mod) for ns,mods in owned.items() for mod in mods]
inputs = {}
src.mkdir(exist_ok=bool(args.extend))
(src/'dune-project').write_text('(lang dune 3.23)\n(using rocq 0.13)\n(name pts-rk)\n(package (name pts-rk))\n')
for ns in paths:
    (src/ns).mkdir(exist_ok=bool(args.extend))
    if ns not in major:
        shutil.copyfile(paths[ns]/'dune',src/ns/'dune')
    else:
        (src/ns/'dune').write_text(f'(rocq.theory (name {ns}) (package pts-rk) (theories Stdlib Equations {deps[ns]}))\n')
while todo:
    ns,mod = todo.pop()
    key = ns+'.'+mod
    if key in inputs:
        continue
    p = src/ns/(mod+'.v')
    if key in first_inputs:
        assert digest(p)==first_inputs[key]==digest(paths[ns]/p.name), key
    elif not p.exists() or digest(p)!=digest(paths[ns]/p.name):
        shutil.copyfile(paths[ns]/p.name,p)
    inputs[key] = digest(p)
    source = p.read_text()
    for lib,names in re.findall(r'^From\s+([\w.]+)\s+Require\s+(?:(?:Import|Export)\s+)?([\w()\s-]+)\.',source,re.M):
        if lib in paths:
            todo.extend((lib,name) for name in names.replace('-(notations)','').split())
    for names in re.findall(r'^Require (?:Import |Export )?([\w\s.]+?)\.(?=\s|$)',source,re.M):
        for name in names.split():
            lib,_,m = name.rpartition('.')
            lib = lib or ns
            if lib in paths and (paths[lib]/(m+'.v')).is_file():
                todo.append((lib,m))
assert set(first_inputs)<=set(inputs)
save(work/'inputs.json',inputs)
if args.extend:
    save(work/'extension.json',dict(initial=str(stage), initial_input_sha256=digest(stage/'inputs.json'),
        matching=len(first_inputs), compiled_before_extension=len(list((build/'default').rglob('*.vo')))))
reports = [f'{ns}.{mod}.{name}' for ns,mods in owned.items() for mod in mods
           for name in re.findall(r'^Print Assumptions (\w+)\.',(src/ns/(mod+'.v')).read_text(),re.M)]
lines = [f'From {ns} Require '+ ' '.join(mods)+'.' for ns,mods in owned.items()]
audit_theory = 'PeakAudit'
audit = 'Probe'
(src/audit_theory).mkdir(exist_ok=bool(args.extend))
(src/audit_theory/'dune').write_text(
    f'(rocq.theory (name {audit_theory}) (package pts-rk) (theories Stdlib {core} {target} {principal}))\n')
for name in reports:
    lines.extend([f'Goal True. idtac "BEGIN {name}". Abort.',f'Print Assumptions {name}.',
                  f'Goal True. idtac "END {name}". Abort.'])
(src/audit_theory/(audit+'.v')).write_text('\n'.join(lines)+'\n')
log = run('compile',['dune','build','--root',src,'--build-dir',build,'--cache=disabled',
    '--display=short','--no-buffer','-j','4',audit_theory+'/'+audit+'.vo'],src)
utils['coverage'](log,reports)
if args.extend:
    shutil.copytree(src,work/'src')
save(work/'objects.json',utils['source_map'](src,build))
pristine = utils['BASELINE']
tree = run('pristine-tree',['git','ls-tree','-r',pristine,'--','theories'],repo)
blobs = {path:blob for blob,path in re.findall(r'blob (\w+)\t(.*)',tree.read_text())}
for p in (src/'PTSrk').glob('*.v'):
    data = p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest() == blobs['theories/'+p.name]
load = [arg for ns in [*paths,audit_theory] for arg in ('-Q',build/'default'/ns,ns)]
unsafe = re.compile(r'\b(?:Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture)\b|Unset (?:Guard|Universe) Checking')
for ns,mods in owned.items():
    for mod in mods:
        assert not unsafe.search((src/ns/(mod+'.v')).read_text()), mod
seen = {}
footers = []
for label,endpoints in [('pristine',['PTSrk.Ranks']),('candidate',[audit_theory+'.'+audit])]:
    raw = run(label,['rocq','check','-o','-bytecode-compiler','yes',*load,*endpoints],src).read_text()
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
    objects_sha256=digest(work/'objects.json'), source_objects=len(utils['source_map'](src,build))))
