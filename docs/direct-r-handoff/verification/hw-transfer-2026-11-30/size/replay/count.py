"""Exact occurrence census of the canonical text and v1 trees, by shared subformula."""
from collections import Counter
from dataclasses import dataclass, asdict, replace
from functools import cache
from pathlib import Path
import json
import re
import sys

TAGS = dict(var=0, fn0=1, fn1=2, fn2=3, eq=0, rel1=1, rel2=2, rel3=3, imp=4, not_=5, all=6)
TAGS["not"] = TAGS.pop("not_")
NUMERIC = {"var", "fn0", "fn1", "fn2", "rel1", "rel2", "rel3"}
TERMS = {"var", "fn0", "fn1", "fn2"}
LIMIT = 250_000
entries, ids = [], {}

def intern(tag, *fields):
    key = (tag, *fields)
    if key not in ids:
        if len(entries) >= LIMIT:
            raise ValueError("formula DAG budget")
        ids[key] = len(entries)
        entries.append(key)
    return ids[key]

def var(i): return intern("var", i)
def neg(p): return intern("not", p)
def imp(p,q): return intern("imp",p,q)
def all_(p): return intern("all",p)
def conj(p,q): return neg(imp(p,neg(q)))
def atom(tag, r, *slots):
    terms = tuple(map(var, slots))
    return intern(tag, *terms) if r is None else intern(tag, r, *terms)
def le(i,j): return atom("rel2",0,i,j)
def bounded_ex(bound, body): return neg(all_(imp(le(0,bound+1),neg(body))))
def bounded_all(bound, body): return all_(imp(le(0,bound+1),body))

def actual_source(trace_path="trace.dag"):
    terms, trace = [], []
    for line in Path(trace_path).read_text().splitlines():
        fields = line.split()
        is_term = fields[0] == "t"
        if is_term: fields = fields[1:]
        (terms if is_term else trace).append((fields[0], *map(int,fields[1:])))
    @cache
    def graph(t, depth, extra, z):
        op,*args = terms[t]
        w = depth + extra
        if op == "var":
            i = args[0]
            return atom("eq",None,i+(i>=depth)+extra,z)
        if op == "zero": return atom("rel1",0,z)
        if op in {"succ","exp"}:
            a = graph(args[0],depth,extra+1,0)
            return intern("G1", w, z, int(op=="exp"), a)
        assert op in {"add","mul"}
        a = graph(args[0],depth,extra+2,1)
        b = graph(args[1],depth,extra+2,0)
        return intern("G2", w, z, int(op=="mul"), a,b)
    it = iter(trace)
    def flatten(depth):
        op,*args = next(it)
        if op == "false": return neg(atom("eq",None,depth,depth))
        if op == "and": return conj(flatten(depth),flatten(depth))
        if op == "or": return imp(neg(flatten(depth)),flatten(depth))
        if op == "all":
            b = args[0]
            return bounded_all(b+(b>=depth),flatten(depth+1))
        if op == "ex": return bounded_ex(depth,flatten(depth+1))
        assert op in {"eq","le"}
        left = graph(args[0],depth,2,1)
        right = graph(args[1],depth,2,0)
        rel = atom("eq",None,1,0) if op=="eq" else le(1,0)
        return bounded_ex(depth,bounded_ex(depth+1,conj(left,conj(right,rel))))
    root = all_(all_(neg(flatten(0))))
    assert next(it,None) is None
    return root, dict(input_term_DAG=len(terms),trace_constructors=len(trace),graph_states=graph.cache_info().currsize,
                      predicate_DAG=len(entries))

@dataclass(slots=True,frozen=True)
class Size:
    formulas:int
    terms:int
    text:int # omit final LF internally
    parser_nodes:int
    depth:int # parser root is at 0; constructor name/numeric children are at +1
    cells:int
    maxvar:int
    bits:int # tree_bits before the leading positive-code sentinel
    tree_nodes:int
    tree_depth:int # root at 0

def atom_bits(n):
    return 1+(1 if n==0 else 2*n.bit_length()) # 0 + nat_bits

def node(tag, nums, children):
    fields = [(atom_bits(i),1,0) for i in nums] + [(c.bits,c.tree_nodes,c.tree_depth) for c in children]
    bits, nodes, depth = fields[-1]
    for b,n,d in reversed([(atom_bits(TAGS[tag]),1,0)] + fields[:-1]):
        bits, nodes, depth = 1+b+bits, 1+n+nodes, 1+max(d,depth)
    return Size(
        int(tag not in TERMS)+sum(c.formulas for c in children), int(tag in TERMS)+sum(c.terms for c in children),
        2+len(tag)+len(fields)+sum(len(str(n)) for n in nums)+sum(c.text for c in children),
        2+len(nums)+sum(c.parser_nodes for c in children),1+max([0]+[c.depth for c in children]),
        sum(nums)+sum(c.cells for c in children),max([nums[0] if tag=="var" else -1]+[c.maxvar for c in children]),
        bits,nodes,depth)

templates,roots = [],{}
for line in Path("templates.dag").read_text().splitlines():
    a = line.split()
    if a[0]=="root": roots[a[1],a[2]]=int(a[3])
    else: templates.append((a[0],*map(int,a[1:])))

def fields(row):
    tag,*xs=row
    k=int(tag in NUMERIC)
    return tag,xs[:k],xs[k:]

def template_profile(root):
    # Count literal variable occurrences by (free slot, intervening binders).
    # Also retain the deepest *bound* variable independently of the slot map.
    @cache
    def walk(i,d):
        tag,ns,cs=fields(templates[i])
        cf=[walk(c,d+int(tag=="all")) for c in cs]
        size=node(tag,ns,[s for s,_,_ in cf])
        hist=Counter()
        for _,h,_ in cf: hist.update(h)
        bound=max((k for _,_,k in cf),default=-1)
        if tag=="var":
            x=ns[0]
            if x>=d: hist[x-d,d]+=1
            else: bound=max(bound,x)
        return size,hist,bound
    return walk(root,0)

profiles={k:template_profile(i) for k,i in roots.items()}

@cache
def instance(mode,key,args):
    base,hist,bound=profiles[mode,key]
    text,cells,bits=base.text,base.cells,base.bits
    for (slot,d),count in hist.items():
        old=d+slot
        new=d+args[slot]
        bound=max(bound,new)
        text+=count*(len(str(new))-len(str(old)))
        bits+=count*(atom_bits(new)-atom_bits(old))
        cells+=count*(new-old)
    return replace(base,text=text,bits=bits,cells=cells,maxvar=bound)

EMPTY=Size(0,0,0,0,-10000,0,-1,0,0,-10000)

@cache
def macro(mode,op,w,z,kind):
    # Both holes occur once. Counts are additive and depths are maxima with
    # fixed path offsets, even after insertion of a domain at every All.
    def render(a,b):
        def n(tag,*cs): return node(tag,[],cs)
        def aterm(k,ns,*slots):
            if mode: return instance(mode,k,slots)
            return node("rel"+str(len(slots)),[ns],[node("var",[i],[]) for i in slots])
        def ex(i,x):
            body=n("imp",aterm("order",0,0,i+1),n("not",x))
            if mode: body=n("imp",instance(mode,"domain",(0,)),body)
            return n("not",n("all",body))
        def both(x,y): return n("not",n("imp",x,n("not",y)))
        if op=="G1":
            return ex(w,both(a,aterm("exp" if kind else "succ",1+kind,0,z+1)))
        return ex(w,ex(w+1,both(a,both(b,aterm("mul" if kind else "add",kind,1,0,z+2)))))
    size=render(EMPTY,EMPTY)
    probe=replace(EMPTY,depth=10000,tree_depth=10000)
    cases=[render(probe,EMPTY)]
    if op=="G2": cases.append(render(EMPTY,probe))
    return size,[x.depth-10000 for x in cases],[x.tree_depth-10000 for x in cases]

def combine(v,ad,bd,cs):
    if len(cs)==1: a,b=cs[0],EMPTY
    else: a,b=cs
    return Size(v.formulas+a.formulas+b.formulas,v.terms+a.terms+b.terms,v.text+a.text+b.text,
       v.parser_nodes+a.parser_nodes+b.parser_nodes,max(v.depth,*(d+c.depth for d,c in zip(ad,cs))),
       v.cells+a.cells+b.cells,max(v.maxvar,a.maxvar,b.maxvar),v.bits+a.bits+b.bits,
       v.tree_nodes+a.tree_nodes+b.tree_nodes,max(v.tree_depth,*(d+c.tree_depth for d,c in zip(bd,cs))))

def fold(mode,root):
    sizes={}
    domain=instance(mode,"domain",(0,)) if mode else None
    reachable=set()
    pending=[root]
    while pending:
        i=pending.pop()
        if i in reachable: continue
        reachable.add(i)
        row=entries[i]
        pending.extend(row[4:] if row[0] in {"G1","G2"} else fields(row)[2])
    for i in sorted(reachable):
        row=entries[i]
        if row[0] in {"G1","G2"}:
            size,ad,bd=macro(mode,*row[:4])
            cs=[sizes[c] for c in row[4:]]
            sizes[i]=combine(size,ad,bd,cs)
            continue
        tag,ns,cs=fields(row)
        if mode and tag.startswith("rel"):
            key={"rel1":["zero"],"rel2":["order","succ","exp"],"rel3":["add","mul"]}[tag][ns[0]]
            assert all(entries[c][0]=="var" for c in cs)
            s=instance(mode,key,tuple(entries[c][1] for c in cs))
        elif mode and tag=="all":
            s=node("all",[],[node("imp",[],[domain,sizes[cs[0]]])])
        else: s=node(tag,ns,[sizes[c] for c in cs])
        sizes[i]=s
    return sizes[root]

def output(s):
    d=asdict(s)
    d["ast_nodes"]=s.formulas+s.terms
    d["text_with_LF"]=d.pop("text")+1
    d["minified_text_no_LF"]=d["text_with_LF"]-d["ast_nodes"]
    d["formula_code_bit_length"]=d.pop("bits")+1
    d["formula_code_min_bytes"]=(d["formula_code_bit_length"]+7)//8
    return d

def parse(s):
    tokens=iter(re.findall(r"\(|\)|[^\s()]+",s))
    def one(tag):
        assert tag=="("
        name=next(tokens)
        xs=[]
        for tok in tokens:
            if tok==")": break
            xs.append(one(tok) if tok=="(" else int(tok))
        return intern(name,*xs)
    root=one(next(tokens))
    assert next(tokens,None) is None
    return root

def check_fixture(directory):
    src=parse((directory/"phi").read_text())
    for mode,name in [(None,"phi"),("DoubleS","DoubleS"),("NAT0","Nat0")]:
        observed=(directory/name).read_text()
        got=fold(mode,src)
        assert got==fold(None,parse(observed)), (mode,name)
        assert got.text+1==len(observed.encode())
    return True

if __name__=="__main__":
    sys.setrecursionlimit(3000)
    root,stats=actual_source()
    counts={name:output(fold(mode,root)) for mode,name in [(None,"encoded_C"),("DoubleS","DoubleS"),("NAT0","NAT0")]}
    # A text proof must print the target and its matching last claim; both omit
    # the formula's LF. A v1 proof packet embeds two tree_bits payloads.
    for name in ["DoubleS","NAT0"]:
        s=counts[name]
        s["canonical_proof_text_lower_bound"]=2*(s["text_with_LF"]-1)
        s["any_accepted_text_proof_bytes_lower_bound"]=2*s["minified_text_no_LF"]
        s["binary_proof_bytes_lower_bound"]=(2*(s["formula_code_bit_length"]-1)+1+7)//8
    assert counts["encoded_C"]["ast_nodes"]==340759120
    f,_=actual_source("fixture.dag")
    literal=output(fold(None,f))
    assert tuple(literal[k] for k in ["ast_nodes","tree_nodes","tree_depth","formula_code_bit_length"])==(161,459,76,1279)
    assert check_fixture(Path(sys.argv[1]))
    kinds=[("eq",None,9,99),("rel1",0,9),("rel2",0,9,99),("rel2",1,9,99),
           ("rel2",2,9,99),("rel3",0,9,99,128),("rel3",1,9,99,128)]
    control_lines=Path("controls.out").read_text().splitlines()
    checks=0
    samples={}
    for line in control_lines:
        name,mode,*values=line.split()
        if name=="sample":
            samples[mode]=dict(zip(["proof_lines","v1_bytes","text_bytes"],map(int,values)))
            continue
        a=atom(*kinds[int(name)])
        v=fold(None if mode=="encoded_C" else mode,all_(imp(a,neg(a))))
        assert [v.tree_nodes,v.tree_depth,v.bits,v.parser_nodes,v.depth,v.text+1]==list(map(int,values))
        checks+=1
    assert checks==21
    counts["small_proof_comparison"]=samples
    print(json.dumps(dict(counts=counts,work=stats,controls=dict(literal_control=literal, extracted_atomic_cases=checks, CLI_fixture=str(Path(sys.argv[1]).resolve()))),indent=2))
