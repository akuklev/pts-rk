"""Build and recursively check the fixed-level R compiler in a fresh directory."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import zipfile

here = Path(__file__).resolve().parent
repo = here.parents[4]
utils = runpy.run_path(str(repo / 'tools/check-step2-handoff.py'))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('scratch', type=Path)
parser.add_argument('--dependencies', action='store_true', help='stage only the upstream development build')
parser.add_argument('--pts', action='store_true', help='include the original PTS endpoint and its imports')
args = parser.parse_args()
work = args.scratch.resolve()
work.mkdir(parents=True)
src = work / 'src'
build = work / 'build'
home = Path(os.getenv('DIRECT_R_LOCAL_HOME', Path.home() / '.local/share/pts-rk-ci'))
switch = os.getenv('DIRECT_R_LOCAL_SWITCH', 'pts-rk-ci')
prefix = home / 'opam' / switch
env = dict(os.environ, PATH=f"{prefix}/bin:{home}/bin:{os.environ['PATH']}",
           OPAMROOT=str(home/'opam'), OPAMSWITCH=switch, OPAM_SWITCH_PREFIX=str(prefix),
           OCAMLPATH=str(prefix/'lib'), ROCQLIB=str(prefix/'lib/coq'),
           ROCQRUNTIMELIB=str(prefix/'lib/rocq-runtime'))
checks = utils['Checks'](work, env)
save = utils['write_json']
digest = utils['digest']
versions = checks.run('versions', ['opam','list','--installed','--color=never',
    '--columns=name,version','--short',*utils['PINNED']], repo)
assert dict(line.split() for line in versions.read_text().splitlines()
            if line.split() and line.split()[0] in utils['PINNED']) == utils['PINNED']
checks.run('revision',['git','rev-parse','HEAD'],repo)
bundle = repo / '_build/hw-nov30'
r = 'Interpretation_of_R'
f = r + '.functional'
dirs = {'PTSrk':repo/'theories', r:repo/'theories'/r,
        f:repo/'theories'/r/'functional', 'Hw':bundle/'work/roots/repository/rocq',
        'AppendixA':here.parent/'finite-models','Robinson':here}
deps = {'PTSrk':'Equations',r:'Equations PTSrk',f:'Equations PTSrk '+r,
        'Hw':'','AppendixA':'Hw','Robinson':'Equations PTSrk '+f+' Hw AppendixA'}
todo = [(f,'DirectRFunctionalSyntax'),('AppendixA','FiniteModel')]
if args.pts:
    dirs['Fragments'] = here.parent/'finite-presentation'
    deps['Fragments'] = 'Hw AppendixA'
    deps['Robinson'] += ' Fragments'
    todo.extend([(f,'DirectRTheorem7'),('Hw','ProofCode'),('Fragments','CodedFragments')])
owned = ['FiniteFold','ModelDiagram']
if args.pts:
    owned.append('FinitePTS')
if not args.dependencies:
    todo.append(('Robinson',owned[-1]))
inputs = {}
src.mkdir()
(src/'dune-project').write_text('(lang dune 3.23)\n(using rocq 0.13)\n')
for ns in dirs:
    folder = src/ns
    folder.mkdir()
    (folder/'dune').write_text(f'(rocq.theory (name {ns}) (theories Stdlib {deps[ns]}))\n')
with zipfile.ZipFile(bundle/'hw.zip') as archive:
    index = {r['path']:r['sha256'] for r in map(json.loads,archive.read('index/files.jsonl').splitlines())}
while todo:
    ns, mod = todo.pop()
    key = ns+'.'+mod
    if key in inputs:
        continue
    path = dirs[ns]/(mod+'.v')
    stage = src/ns/path.name
    shutil.copyfile(path,stage)
    inputs[key] = digest(stage)
    if ns == 'Hw':
        assert inputs[key] == index['roots/repository/rocq/'+path.name]
    for names in re.findall(r'^Require (?:Import |Export )?([\w ]+)\.',stage.read_text(),re.M):
        todo.extend((ns,m) for m in names.split() if (dirs[ns]/(m+'.v')).is_file())
    for dep, names in re.findall(r'^From ([\w.]+) Require (?:Import |Export )?([\w\s()\-]+)\.', stage.read_text(), re.M):
        if dep in dirs:
            todo.extend((dep,m) for m in names.replace('-(notations)','').split())
save(work/'inputs.json',inputs)
targets = [f+'/DirectRFunctionalSyntax.vo','AppendixA/FiniteModel.vo']
roots = [f+'.DirectRFunctionalSyntax','AppendixA.FiniteModel']
if args.pts:
    targets += [f+'/DirectRTheorem7.vo','Hw/ProofCode.vo','Fragments/CodedFragments.vo']
    roots += [f+'.DirectRTheorem7','Hw.ProofCode','Fragments.CodedFragments']
if not args.dependencies:
    reports = re.findall(r'^Print Assumptions ([\w.]+)\.', '\n'.join((here/(mod+'.v')).read_text() for mod in owned),re.M)
    lines = ['From Robinson Require Import '+' '.join(owned)+'.']
    for name in reports:
        lines.extend([f'Goal True. idtac "BEGIN {name}". Abort.',f'Print Assumptions {name}.',f'Goal True. idtac "END {name}". Abort.'])
    (src/'Robinson/Audit.v').write_text('\n'.join(lines)+'\n')
    targets = ['Robinson/Audit.vo']
command = ['dune','build','--root',src,'--build-dir',build,'--cache=disabled',
           '--display=short','--no-buffer','-j','4']
log = checks.run('compile',command+targets,src)
if not args.dependencies:
    utils['coverage'](log,reports)
    load = [arg for ns in dirs for arg in ('-Q',build/'default'/ns,ns)]
    counts = {}
    footers = []
    for label, endpoints in [('upstream',roots),('candidate',['Robinson.Audit'])]:
        log = checks.run(label,['rocq','check','-o','-bytecode-compiler','yes',*load,*endpoints],src)
        raw = log.read_text()
        seen = set(re.findall(r'^Checking library: (\S+)\s*$',raw,re.M))
        assert set(endpoints) <= seen
        if label == 'candidate':
            assert set(inputs) <= seen
        counts[label] = len(seen)
        footers.append(raw[raw.index('CONTEXT SUMMARY'):])
    assert footers[0] == footers[1]
    assert all(digest(dirs[k.rsplit('.',1)[0]]/(k.rsplit('.',1)[1]+'.v')) == v for k,v in inputs.items())
    save(work/'result.json',dict(status='passed',reports=reports,checked=counts,
         context_matches_upstream=True,inputs_sha256=digest(work/'inputs.json'),versions=utils['PINNED']))
