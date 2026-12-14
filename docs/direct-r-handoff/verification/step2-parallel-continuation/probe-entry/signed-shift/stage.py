"""Stage the complete source closure of the signed-shift library."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

repo = Path(__file__).resolve().parents[6]
work = Path(sys.argv[1]).resolve()
source = work / 'src'
source.mkdir(parents=True)
base = repo / 'theories'
root = 'ManuscriptSignedShift'
paths = {'PTSrk':base, 'PTSrk.SelfConsistency':base/'self_consistency',
         'PTSrk.NormalizationComplexity':base/'NormalizationComplexity',
         'Interpretation_of_R':base/'Interpretation_of_R'}
for file in (base/'self_consistency/manuscript_step2').rglob('dune'):
    found = re.search(r'\(rocq.theory\s+\(name ([\w.]+)\)', file.read_text())
    if found:
        paths[found[1]] = file.parent
selected = sorted(p.stem for p in paths[root].glob('*.v'))
todo = [(root,n) for n in selected]
units, edges = {}, {}
while todo:
    ns, name = todo.pop()
    key = ns+'.'+name
    if key in units:
        continue
    file = paths[ns]/(name+'.v')
    out = source/ns/file.name
    out.parent.mkdir(exist_ok=True)
    shutil.copyfile(file,out)
    units[key] = {'source':str(file.relative_to(repo)), 'sha256':hashlib.sha256(out.read_bytes()).hexdigest()}
    text = out.read_text()
    uses = set()
    for lib,names in re.findall(r'^From ([\w.]+) Require\s+(?:(?:Import|Export)\s+)?([\w()\s-]+)\.',text,re.M):
        if lib in paths:
            uses.update((lib,n) for n in names.replace('-(notations)','').split())
    for names in re.findall(r'^Require\s+(?:(?:Import|Export)\s+)?([\w\s.]+?)\.(?=\s|$)',text,re.M):
        for qualified in names.split():
            lib,_,unit = qualified.rpartition('.')
            lib = lib or ns
            if lib in paths and (paths[lib]/(unit+'.v')).is_file():
                uses.add((lib,unit))
    todo.extend(uses)
    edges.setdefault(ns,set()).update(lib for lib,_ in uses if lib!=ns)
(source/'dune-project').write_text('(lang dune 3.23)\n(using rocq 0.13)\n')
for ns, deps in edges.items():
    (source/ns/'dune').write_text('(rocq.theory (name '+ns+') (theories Stdlib Equations '+' '.join(sorted(deps))+'))\n')
reports = [mod+'.'+n for mod in selected for n in re.findall(r'^Print Assumptions (\w+)\.',(source/root/(mod+'.v')).read_text(),re.M)]
required = {'BetaRows.shifted_substitution','Requests.clause','Induction.walk','Endpoint.original','Allocated.at_receiver','Existence.construct'}
assert required <= set(reports)
probe = ['From '+root+' Require '+' '.join(selected)+'.','Set Printing Width 120.']
for name in reports:
    probe.extend(['Check '+name+'.',f'Goal True. idtac "BEGIN {name}". Abort.',f'Print Assumptions {name}.',f'Goal True. idtac "END {name}". Abort.'])
(source/root/'Audit.v').write_text('\n'.join(probe)+'\n')
pin = '723cf2ec61c737ae82ba33d2e7db44f650122b0e'
for file in (source/'PTSrk').glob('*.v'):
    assert file.read_bytes() == subprocess.check_output(['git','show',pin+':theories/'+file.name],cwd=repo),file
meta = {'modules':units, 'libraries':sorted(edges), 'reports':reports, 'pristine':pin,
        'head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip(),
        'registered_dune_sha256':hashlib.sha256((paths[root]/'dune').read_bytes()).hexdigest()}
(work/'inputs.json').write_text(json.dumps(meta,indent=2,sort_keys=True)+'\n')
shutil.copyfile(Path(__file__).with_name('verify.py'),work/'verify.py')
print(len(units),'modules,',len(reports),'reports')
