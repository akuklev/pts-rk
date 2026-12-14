"""Rebuild the extracted frozen sources with one job and compare both recursive kernel contexts."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('archive_directory', type=Path)
parser.add_argument('output', type=Path, help='new build directory')
parser.add_argument('--prepare-only', action='store_true', help='verify the manifest and stage sources only')
opt = parser.parse_args()
frozen, work = opt.archive_directory.resolve(), opt.output.resolve()
work.mkdir(parents=True, exist_ok=False)
src, build = work/'src', work/'build'
shutil.copytree(frozen/'sources',src)
u = runpy.run_path(str(frozen/'tools/check-step2-handoff.py'))
inputs = json.loads((frozen/'logs/inputs.json').read_text())
result = json.loads((frozen/'logs/result.json').read_text())
libs = sorted({k.rsplit('.',1)[0] for k in inputs})
expected = set(inputs)
assert expected == {f.parent.name+'.'+f.stem for f in src.glob('*/*.v')}
for key, row in inputs.items():
    ns, mod = key.rsplit('.',1)
    assert u['digest'](src/ns/(mod+'.v'))==row['source'],key
pristine = work/'pristine'
(pristine/'PTSrk').mkdir(parents=True)
shutil.copyfile(src/'dune-project',pristine/'dune-project')
shutil.copyfile(frozen/'upstream/dune',pristine/'PTSrk/dune')
for name,sha in json.loads((frozen/'upstream/sources.json').read_text()).items():
    path = src/'PTSrk'/name
    if not path.exists():
        path = frozen/'upstream'/name
    assert u['digest'](path)==sha
    shutil.copyfile(path,pristine/'PTSrk'/name)
if opt.prepare_only:
    print(f'{len(inputs)} frozen modules and both Dune stages prepared')
    raise SystemExit
home = Path(os.getenv('DIRECT_R_LOCAL_HOME',Path.home()/'.local/share/pts-rk-ci'))
switch = os.getenv('DIRECT_R_LOCAL_SWITCH','pts-rk-ci')
prefix = home/'opam'/switch
env = dict(os.environ,PATH=f"{prefix}/bin:{home}/bin:{os.environ['PATH']}",OPAMROOT=str(home/'opam'),
    OPAMSWITCH=switch,OPAM_SWITCH_PREFIX=str(prefix),OCAMLPATH=str(prefix/'lib'),ROCQPATH='',COQPATH='')
ck = u['Checks'](work,env)
ver = ck.run('versions',['opam','list','--installed','--color=never','--columns=name,version',
    '--short',*u['PINNED']],work)
assert dict(l.split() for l in ver.read_text().splitlines() if l.split() and l.split()[0] in u['PINNED'])==u['PINNED']
def build_target(label, stage, dest, target):
    return ck.run(label,['dune','build','--root',stage,'--build-dir',dest,'--cache=disabled',
        '-j','1','--display=short','--no-buffer',target],stage)
probe = 'OperandWalkAudit.Probe'
built = build_target('candidate-compile',src,build,'OperandWalkAudit/Probe.vo')
u['coverage'](built,result['reports'])
build_target('pristine-compile',pristine,work/'pristine-build','PTSrk/Ranks.vo')
contexts = []
for name, base, theories, root in [('candidate',build,libs,probe),('pristine',work/'pristine-build',['PTSrk'],'PTSrk.Ranks')]:
    flags = [arg for ns in theories for arg in ('-Q',base/'default'/ns,ns)]
    log = ck.run(name,['rocq','check','-o','-bytecode-compiler','yes',*flags,root],work).read_text()
    seen = set(re.findall(r'^Checking library: (\S+)\s*$',log,re.M))
    assert root in seen and 'Modules were successfully checked' in log
    assert len(seen)==result['checked' if name=='candidate' else 'pristine']
    if name=='candidate':
        assert inputs.keys()<=seen
    contexts.append(log[log.index('CONTEXT SUMMARY'):])
assert contexts[0]==contexts[1]==(frozen/'logs/context.txt').read_text()
u['write_json'](work/'result.json',dict(status='passed',checked=result['checked'],
    pristine=result['pristine'],closed=len(result['reports']),identical_context=True))
