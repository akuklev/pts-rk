import hashlib,json,sys,re,os,subprocess,time
from pathlib import Path
from datetime import datetime,timezone
here=Path(__file__).resolve().parent
pool=Path('/home/akuklev/pts-rk-step2.QkHy3sCq')
nov=pool/'nov29-pass.tXWo3ekb'
principal=pool/'nov29-principal-pass.9cq6mko_'
roots=[nov/'base',nov/'generations/build.v3p5xq0v/lib',principal/'src',pool/'step2-pass-product.Yu9YPQFe/src']
plan=json.loads((here/'native-plan.json').read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def dest(n,extension):return Path(*n.split('.')).with_suffix(extension)
def sources(n):
 rel=dest(n,'.v')
 return [p/rel for p in [*reversed(roots),nov/'family-product.jt4y7nxe/sources',nov/'check-pass-formed-family-linux.77lzf94b/audit/sources'] if (p/rel).is_file()]
def objects(n):
 rel=dest(n,'.vo')
 return [p/rel for p in reversed(roots) if (p/rel).is_file()]
def save(name,d): (here/name).write_text(json.dumps(d,indent=2)+'\n')
def now():return datetime.now(timezone.utc).isoformat()
checks={n:dict(objects=list(map(str,objects(n))),sources={str(p):sha(p) for p in sources(n)},mac_source=h) for n,h in plan['comparison'].items()}
missing=[n for n in plan['external'] if not n.startswith(('Stdlib.','Corelib.')) and not objects(n)]
save('native-inventory.json',dict(roots=list(map(str,roots)),comparison=checks,missing_externals=missing,
    project_objects={n:list(map(str,objects(n))) for n in plan['plan']}))
print('missing externals',missing,flush=True)
if sys.argv[1]=='inspect':sys.exit()
logs=here/'native-logs';logs.mkdir(exist_ok=True)
flags=[x for p in roots+[here/'native-src'] for x in ['-Q',str(p),'']]
def run(n,cmd):
 start=now()
 with (logs/(n+'.log')).open('wb') as f:code=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,cwd=here).returncode
 save('native-logs/'+n+'.json',dict(argv=cmd,exit=code,start=start,end=now(),log_sha256=sha(logs/(n+'.log'))))
 if code:raise RuntimeError((logs/(n+'.log')).read_text()[-1000:])
for n in plan['plan']:
 p=here/'native-src'/dest(n,'.v')
 assert sha(p)==plan['sources'][n]
 if p.with_suffix('.vo').exists():continue
 print('compile',n,flush=True)
 run(n,['rocq','compile','-q','-time',*flags,str(p)])
print('all compiled',flush=True)
run('root-kernel',['rocq','check','-o','-bytecode-compiler','yes',*flags,'Stdlib.Arith.PeanoNat','Corelib.ssr.ssrunder',*sum((['-norec',n] for n in plan['plan']),[])])
