"""Native object coverage of the three tag-14 modules and their source build."""
import json,platform,re,sys
from pathlib import Path
here=Path(__file__).resolve().parent
pool=here.parent
cache=pool/'nov29-pass.tXWo3ekb'
sys.path.insert(0,str(cache))
from shared import coherent, inspect, now, read, save, sha, stage
plan=read(here/'native-plan.json')
logs=here/'native-logs'
units=plan['plan']
roots=[cache/'base',cache/'generations/build.v3p5xq0v/lib',pool/'nov29-principal-pass.9cq6mko_/src',pool/'step2-pass-product.Yu9YPQFe/src',here/'native-src']
flags=[x for p in roots for x in ['-Q',str(p),'']]
start=now()
pr=pool/'nov29-successive.6YXFxeDM/native-01/logs/pristine-check.log'
assert sha(pr)=='32b615323d3e3a6e9f279b8c9ffd028c2208bec49d6c8015cda4502ea0e49130'
def footer(p):
 raw=p.read_bytes()
 assert raw.count(b'CONTEXT SUMMARY')==1
 return raw[raw.index(b'CONTEXT SUMMARY'):]
reference=footer(pr)
known={}
for path,digest in [(roots[3].parent/'audit.lest03k1/kernel.json','eb70bb8eb899f79bc30cb7f15c6680ce87e617037fe10eb6eddcfc427110e9e8'),
                    (cache/'matched-body.06jf4mfa/kernel-author.json','1f090978601f81da7b21ff3d7cc0d24f34753129deafc19b708fa6a795e0d931')]:
 assert sha(path)==digest
 for name,row in read(path).items():known.setdefault(name,set()).add(row['sha256'])
def review(log):
 s=log.read_text()
 assert 'Modules were successfully checked' in s and footer(log)==reference
 checked=set(re.findall(r'^Checking library: (\S+)',s,re.M))
 files=[Path(p) for p in re.findall(r'^\[intern (.+?\.vo) \.\.\.',s,re.M)]
 rows=inspect(files);coherent(rows)
 return checked,rows
checked,rows=review(logs/'root-kernel.log')
assert set(units)<=checked
missing=sorted(n for n,v in rows.items() if n not in checked and v['sha256'] not in known.get(n,()))
if missing:
 cmd=['rocq','check','-o','-bytecode-compiler','yes',*flags,'Stdlib.Arith.PeanoNat','Corelib.ssr.ssrunder']
 for n in units+missing:cmd.extend(['-norec',n])
 stage(cmd,logs/'supplement.log',here)
 checked,rows=review(logs/'supplement.log')
assert all(n in checked or r['sha256'] in known.get(n,()) for n,r in rows.items())
for n in units:
 p=(roots[-1]/Path(*n.split('.'))).with_suffix('.v')
 assert sha(p)==plan['sources'][n] and sha(p.with_suffix('.vo'))==rows[n]['sha256']
save(here/'native-coverage.json',{n:dict(sha256=r['sha256'],checked=n in checked) for n,r in rows.items()})
reports=['ApplicationEqualityRows.left_rule14','ApplicationEqualityTransport.projected14',
         'ApplicationEqualityTransport.with_formation14','ApplicationEquality.physical14','ApplicationEquality.application_equality_builder']
decl=here/'declarations.v'
decl.write_text('From SourceInduction Require ApplicationEquality ApplicationEqualityTransport ApplicationEqualityRows.\n'+
 '\n'.join('Check '+x+'.\nPrint Assumptions '+x+'.' for x in reports)+'\n')
l=logs/'declarations.log';stage(['rocq','repl','-q','-batch',*flags,'-l',str(decl)],l,here)
assert l.read_text().count('Closed under the global context')==len(reports) and 'Axioms:' not in l.read_text()
(logs/'context.txt').write_bytes(reference)
save(here/'native-result.json',dict(host=platform.node(),directory=str(here),sources=len(units),reports=reports,
 checked=len(checked),loaded=len(rows),checked_by_prior_hash=len(rows)-len(checked),direct_imports=sum(len(v['imports']) for v in rows.values()),
 supplemental=missing,uncovered=0,same_pristine_footer=True,coverage_sha256=sha(here/'native-coverage.json'),
 source_plan_sha256=sha(here/'native-plan.json'),start=start,end=now()))
print((here/'native-result.json').read_text())
