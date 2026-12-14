"""Render Fields.scheme on the two actual source roots. Slot arguments are
de Bruijn indices. Equality is instantiated at target equality in this test
of the identity-preserving presentation. Leaves D, M, V are open formulas.
Conjunction and existential use the syntax of DirectRFunctionalSyntax.
"""
import collections, gzip, hashlib, json, sys
from pathlib import Path

def translate(path, destination):
    rows, index, syntax, scope = [], {}, [], []
    def emit(op, *args):
        key = (op, *args)
        if key in index:
            return index[key]
        if op in ("D","M","V","="):
            required = 1 + max(args)
        elif op == "false":
            required = 0
        elif op in ("all","ex"):
            required = max(0, scope[args[0]]-1)
        elif op in ("imp","and"):
            required = max(scope[a] for a in args)
        else:
            raise ValueError(op)
        i = len(syntax)
        index[key] = i
        syntax.append(key)
        scope.append(required)
        return i
    def value(term, shift, result):
        op, t = term
        if op == "var":
            return emit("=", t+shift, result)
        if op == "V" and t[0] == "var":
            return emit("V",t[1]+shift,result)
        if op == "V":
            return emit("ex",emit("and",emit("D",0),emit("and",
                value(t,shift+1,0),emit("V",0,result+1))))
        raise ValueError(op)
    def relation(key, a, b):
        if a[0] == b[0] == "var":
            return emit(key,a[1],b[1])
        dom = emit("D",0)
        if a[0] == "var":
            body = emit("and",value(b,1,0),emit(key,a[1]+1,0))
        elif b[0] == "var":
            body = emit("and",value(a,1,0),emit(key,0,b[1]+1))
        else:
            sides = emit("and",value(a,2,1),emit("and",value(b,2,0),emit(key,1,0)))
            body = emit("ex",emit("and",dom,sides))
        return emit("ex",emit("and",dom,body))
    read = gzip.open if path.suffix==".gz" else open
    with read(path,"rt") as source:
        for line in source:
            op, *tokens = line.split()
            if op == "root":
                root = rows[int(tokens[1])]
                assert int(tokens[1]) == len(rows)-1 and scope[root] == 0
                break
            a = list(map(int,tokens))
            if op == "var": v = ("var",a[0])
            elif op == "fn1" and a[0]==0: v = ("V",rows[a[1]])
            elif op == "rel2" and a[0]==0: v = relation("M",rows[a[1]],rows[a[2]])
            elif op == "eq": v = relation("=",rows[a[0]],rows[a[1]])
            elif op == "imp": v = emit("imp",rows[a[0]],rows[a[1]])
            elif op == "not": v = emit("imp",rows[a[0]],emit("false"))
            elif op == "all": v = emit("all",emit("imp",emit("D",0),rows[a[0]]))
            else: raise ValueError(line)
            rows.append(v)
        else: raise ValueError("Missing root")
        assert not source.read()
    census = collections.Counter(row[0] for row in syntax)
    with gzip.GzipFile(filename="",fileobj=destination.open("wb"),mode="wb",mtime=0) as out:
        for row in syntax: out.write((" ".join(map(str,row))+"\n").encode())
        out.write(f"root {root}\n".encode())
    return dict(input=path.name,input_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        source_rows=len(rows),template_rows=len(syntax),root=root,free_slots=scope[root],census=census,
        template_sha256=hashlib.sha256(destination.read_bytes()).hexdigest())
if __name__=="__main__":
    print(json.dumps(translate(Path(sys.argv[1]), Path(sys.argv[2])), indent=2))
