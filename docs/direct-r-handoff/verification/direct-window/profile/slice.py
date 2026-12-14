"""Profile a finite forced prefix of Rocq's stock lazy extraction."""
import re,sys,pathlib,collections
p=pathlib.Path(__file__).parent
s=(p/'Small.hs').read_text();i=s.index('false_rec ::');blocks=s[i:].strip().split('\n\n')
head=s[:i].replace('module Small where','module Slice where')
fn={};types=[]
for b in blocks:
 m=re.match(r"([a-z][A-Za-z0-9_']*) ::",b)
 if m:fn[m[1]]=b
 else:types.append(b)
tokens=re.compile(r"(?<![A-Za-z0-9_'])[a-z_][A-Za-z0-9_']*")
todo={'consistency0'};used=set()
for k in range(int(sys.argv[1])):
 used|=todo
 todo={x for name in todo for x in tokens.findall(fn[name]) if x in fn and x not in used}
 # Pick a path into the checker trace; skip huge branch writers until actually requested.
 if k>2:todo={x for x in todo if len(fn[x])<30000}
extra=p/'needed'
if extra.exists():used.update(extra.read_text().split())
refs={x for name in used for x in tokens.findall(fn[name]) if x in fn} -used
parts=[]
for n in sorted(used|refs):
 b=fn[n]; off=re.search('^'+re.escape(n)+r'(?=\s|=)(?! ::)',b,re.M)
 if not off:raise ValueError(n)
 parts.append(b if n in used else b[:off.start()]+n+' = Prelude.error "frontier:'+n+'"')
(p/'Slice.hs').write_text(head+'\n\n'.join(types+parts)+'\n')
print(len(used),len(refs),(p/'Slice.hs').stat().st_size)
