"""Run against an unpacked source-only stage in the pinned Rocq environment."""
import datetime as dt
import hashlib
import json
from pathlib import Path
import platform
import re
import subprocess
import sys
from time import monotonic

work=Path(__file__).resolve().parent
src=work/'src'
build=work/'build'
logs=work/'logs'
logs.mkdir(exist_ok=True)
meta=json.loads((work/'inputs.json').read_text())
root='ManuscriptSignedShift'
def save(name,obj):
    (logs/(name+'.json')).write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()
def run(name,argv,limit):
    argv=list(map(str,argv))
    begin=now()
    start=monotonic()
    log=logs/(name+'.log')
    with log.open('wb') as out:
        try:
            p=subprocess.run(argv,cwd=src,stdout=out,stderr=subprocess.STDOUT,timeout=limit)
            status=p.returncode
        except subprocess.TimeoutExpired:
            status=124
    save(name,dict(argv=argv,cwd=str(src),start=begin,end=now(),seconds=monotonic()-start,exit=status,limit=limit,sha256=digest(log)))
    if status:
        raise SystemExit(f'{name} failed with {status}: {log}')
    return log.read_text()
retry=(logs/'compile.json').exists()
if retry:
    assert json.loads((logs/'compile.json').read_text())['exit']==124
    for n in ('compile.log','compile.json'):
        (logs/n).rename(logs/n.replace('compile','compile-timeout'))
versions=run('versions' ,['rocq','--version'],20)
assert '9.2' in versions and '4.14.2' in versions
run('installed',['dune','--version'],20)
assert (logs/'installed.log').read_text().strip()=='3.23.1'
for key,u in meta['modules'].items():
    ns,unit=key.rsplit('.',1)
    assert digest(src/ns/(unit+'.v'))==u['sha256']
compiled=run('compile',['dune','build','--root',src,'--build-dir',build,'--cache=disabled','--display=short','--no-buffer','-j',sys.argv[1],root+'/Audit.vo'],600 if retry else 3600)
for name in meta['reports']:
    r=re.search(r'^BEGIN '+re.escape(name)+r'\n(.*?)^END '+re.escape(name)+r'$',compiled,re.M|re.S)
    assert r and r[1].strip()=='Closed under the global context',name
objects={}
for key,u in meta['modules'].items():
    ns,unit=key.rsplit('.',1)
    objects[key]=digest(build/'default'/ns/(unit+'.vo'))
save('objects',objects)
flags=[a for ns in meta['libraries'] for a in ['-Q',build/'default'/ns,ns]]
counts={};footers=[]
for name,endpoint in [('pristine','PTSrk.Ranks'),('candidate',root+'.Audit')]:
    text=run(name,['rocq','check','-o','-bytecode-compiler','yes',*flags,endpoint],3600)
    checked=set(re.findall(r'^Checking library: (\S+)$',text,re.M))
    assert 'Modules were successfully checked' in text and endpoint in checked
    if name=='candidate':assert meta['modules'].keys()<=checked
    counts[name]=len(checked)
    footers.append(text[text.index('CONTEXT SUMMARY'):])
assert footers[0]==footers[1]
(logs/'context.txt').write_text(footers[0])
save('result',dict(status='passed',system=platform.system(),counts=counts,identical_context=True,pristine=meta['pristine'],
                    reports=meta['reports'],source_count=len(objects),inputs_sha256=digest(work/'inputs.json'),objects_sha256=digest(logs/'objects.json')))
print(counts,len(objects),len(meta['reports']),flush=True)
