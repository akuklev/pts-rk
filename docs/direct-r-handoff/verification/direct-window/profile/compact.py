"""Experimental size probe; outside the proof chain. Compress Peano literals in emitted Haskell."""
from pathlib import Path
import re
p=Path(__file__).parent
s=(p/'CheckedSource.hs').read_text()
# Match literal expressions only, preserving the outer parentheses.
pat=re.compile(r'\((?:S\s+\(\s*){3,}S\s+O(\)+)')
def shrink(m):
 n=m.group().count('S')
 if len(m[1])<n: raise ValueError(m.start())
 return '(literalPeanoCount '+str(n)+')'+')'*(len(m[1])-n)
s,count=pat.subn(shrink,s)
s=s.replace('module CheckedSource where','module Small where').replace('data Nat =','literalPeanoCount :: Prelude.Int -> Nat\nliteralPeanoCount n = if n Prelude.== 0 then O else S (literalPeanoCount (n Prelude.- 1))\n\ndata Nat =')
(p/'Small.hs').write_text(s)
print(count,len(s))
