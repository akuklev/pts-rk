// The public reader consumes MM0 declarations only. Both the verifier and the
// reader see the same immutable snapshot of the resolved import graph.
import {readFileSync,realpathSync,statSync} from "node:fs";
import {dirname,resolve} from "node:path";
import {certificateLimit,VerificationLimit} from "../verification.mjs";
import {descriptor,frame,pack} from "./scope.mjs";
import {Expressions} from "./nonbinding.mjs";

function need(ok,msg) { if (!ok) throw new Error(msg); }
function* lex(text) {
  const re=/\s+|--[^\n]*|\$[^$]*\$|"[^"\n]*"|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[(){}:;>.=*]/gy;
  for (let at=0;at<text.length;) {
    const m=re.exec(text); need(m,"Invalid MM0 token at "+at); at=re.lastIndex;
    if (!/^\s|^--/.test(m[0])) yield {word:m[0],start:m.index,end:at};
  }
}
function* tokens(text) { for (const t of lex(text)) yield t.word; }
export function resolvePublic(path) {
  const seen=new Set(), active=new Set(), paths=[], chunks=[];
  let size=0;
  function visit(file) {
    file=realpathSync(file);
    need(!active.has(file),"Circular MM0 import");
    if (seen.has(file)) return;
    seen.add(file); active.add(file); paths.push(file);
    size+=statSync(file).size;
    if (size>certificateLimit) throw new VerificationLimit("Resolved MM0 specification exceeds byte budget");
    const text=new TextDecoder("utf-8",{fatal:true}).decode(readFileSync(file));
    let statement=[], start=0, from=0;
    for (const t of lex(text)) {
      if (!statement.length) start=t.start;
      statement.push(t.word);
      if (t.word!==";") continue;
      if (statement[0]==="import") {
        need(statement.length===3 && statement[1].startsWith('"'),"Invalid MM0 import");
        chunks.push(text.slice(from,start),"\n");
        visit(resolve(dirname(file),statement[1].slice(1,-1)));
        chunks.push("\n"); from=t.end;
      }
      statement=[];
    }
    need(!statement.length,"Unterminated MM0 declaration");
    chunks.push(text.slice(from)); active.delete(file);
  }
  visit(path);
  const bytes=Buffer.from(chunks.join(""));
  if (bytes.length>certificateLimit) throw new VerificationLimit("Resolved MM0 text exceeds byte budget");
  return {bytes,paths};
}

export function symbolicPublic(bytes,theorem,scoped=false,definitions=false) {
  const stream=[...tokens(bytes.toString("utf8"))], expr=new Expressions();
  let at=0,wanted=-1;
  const sortNames=new Map(), opNames=new Map(), laws=new Set(), sorts=[], ops=[], rows=[], order=[];
  const prefix=new Map(), infix=new Map(), left=new Set(), right=new Set(), coercions=new Map();
  const max=65535, flags=new Map([["pure",1],["strict",2],["provable",4],["free",8]]);
  const peek=()=>stream[at], take=()=>{ need(at<stream.length,"Unexpected end of MM0 source"); return stream[at++]; };
  function eat(t) { if (peek()!==t) return false; ++at; return true; }
  function expect(t) { need(eat(t),"Expected MM0 token "+t); }
  function name() { const n=take(); need(/^[A-Za-z_][A-Za-z_0-9]*$/.test(n),"Expected MM0 name"); return n; }
  function get(map,key) { need(map.has(key),"Unknown MM0 name "+key); return map.get(key); }
  function fresh(map,key,i) { need(key!=="_" && !map.has(key),"Duplicate or anonymous declaration"); map.set(key,i); }
  function math() { const t=take(); need(t.startsWith("$"),"Expected MM0 math string"); return t.slice(1,-1).trim(); }
  function prec() { const t=take(); if (t==="max") return max;
    need(/^\d+$/.test(t) && +t<max,"Invalid notation precedence"); return +t; }
  function atom() { const t=math(); need(t && !/\s/.test(t),"Expected one notation token"); return t; }
  function literal() { expect("("); const token=atom(); expect(":"); const p=prec(); expect(")"); return {token,p}; }
  function mathTokens(s) {
    const a=[]; let w="";
    function flush() { if (w) a.push(w); w=""; }
    for (const c of s) {
      if (/\s/.test(c)) { flush(); continue; }
      if (right.has(c)) flush();
      w+=c; if (left.has(c)) flush();
    }
    flush(); return a;
  }
  function declaration(def=false) {
    const vars=new Map(), params=[], formals=[], hyps=[], dummies=new Map(), dummySorts=[];
    let next=1n;
    const sortOf=e=>e.head<0 ? (params[-1-e.head] ?? dummySorts[-1-e.head-params.length]) : ops[e.head].sort;
    function coerce(e,to) {
      const from=sortOf(e);
      if (from===to || to===-1 && (sorts[from]&4)) return e;
      const path=get(coercions,from+","+to);
      for (const op of path) e=expr.intern(op,[e]);
      return e;
    }
    function expression(expected=-1) {
      const ts=mathTokens(math()); let j=0;
      function parse(p) {
        const t=ts[j++], rule=prefix.get(t); let e;
        if (t==="(") { e=parse(0); need(ts[j++]===")","Expected closing math parenthesis"); }
        else if (rule) {
          need(rule.p>=p,"Prefix precedence mismatch"); const args=[];
          for (const item of rule.items) {
            if (item.token!==undefined) need(ts[j++]===item.token,"Expected notation literal "+item.token);
            else args[item.arg]=coerce(parse(item.p),ops[rule.id].args[item.arg]);
          }
          e=expr.intern(rule.id,args);
        } else if (vars.has(t)) e=expr.parameter(vars.get(t));
        else {
          const id=get(opNames,t), o=ops[id]; need(!o.args.length || p<=1024,"Application precedence mismatch");
          e=expr.intern(id,o.args.map(s=>coerce(parse(max),s)));
        }
        while (infix.has(ts[j]) && infix.get(ts[j]).p>=p) {
          const {id,p:q,rightAssoc}=infix.get(ts[j++]), [a,b]=ops[id].args;
          e=expr.intern(id,[coerce(e,a),coerce(parse(q+(rightAssoc?0:1)),b)]);
        }
        return e;
      }
      const e=coerce(parse(0),expected); need(j===ts.length,"Trailing public expression"); return e;
    }
    function param(n,d) {
      need(!hyps.length,"Parameter after a hypothesis");
      if (n!=="_") fresh(vars,n,params.length);
      params.push(d.sort); formals.push(d);
    }
    function type() {
      const sort=get(sortNames,name()); let mask=0n;
      while (scoped && /^[A-Za-z_]/.test(peek() ?? "")) {
        const d=formals[get(vars,name())];
        need(d.atom,"Expected a bound dependency"); mask|=d.mask;
      }
      return descriptor(sort,mask);
    }
    while (peek()==="(" || scoped && peek()==="{") {
      const atom=take()==="{", end=atom?"}":")", ns=[];
      do {
        const dummy=def && atom && eat(".");
        ns.push({name:name(),dummy});
      } while (!eat(":"));
      if (peek()?.startsWith("$")) {
        need(!atom,"Bound hypothesis"); const h=expression(); ns.forEach(()=>hyps.push(h));
      } else {
        const d=type(); need(!atom || !d.mask,"Dependencies on a bound formal");
        for (const {name:n,dummy} of ns) {
          if (dummy) { fresh(dummies,n,d.sort); continue; }
          need(!dummies.has(n),"Repeated definition variable");
          param(n,atom?descriptor(d.sort,next,true):d);
          if (atom) next<<=1n;
        }
      }
      expect(end);
    }
    expect(":");
    for (;;) {
      if (peek()?.startsWith("$")) {
        const goal=expression();
        if (!eat(">")) { frame(sorts,formals); return {params,formals,hyps,goal,vars}; }
        hyps.push(goal);
      } else {
        const result=type();
        if (!eat(">")) {
          frame(sorts,formals,result);
          for (const [n,s] of dummies) { fresh(vars,n,params.length+dummySorts.length); dummySorts.push(s); }
          const body=def && eat("=") ? expression(result.sort) : undefined;
          return {params,formals,hyps,sort:result.sort,result,vars,body,dummySorts};
        }
        param("_",result);
      }
    }
  }
  function addCoercion(id,a,b) {
    const paths=[...coercions].map(([key,path])=>[...key.split(",").map(Number),path]);
    const before=[[a,[]],...paths.filter(x=>x[1]===a).map(([s,,p])=>[s,p])];
    const after=[[b,[]],...paths.filter(x=>x[0]===b).map(([,s,p])=>[s,p])];
    for (const [s,l] of before) for (const [t,r] of after) {
      need(s!==t && !coercions.has(s+","+t),"Ambiguous or cyclic coercion");
      coercions.set(s+","+t,[...l,id,...r]);
    }
  }
  while (at<stream.length) {
    let k=take(), mask=0;
    while (flags.has(k)) { mask|=flags.get(k); k=take(); }
    need(!mask || k==="sort","Unexpected sort modifier");
    if (k==="sort") {
      const i=sorts.length; fresh(sortNames,name(),i); sorts.push(mask); order.push(4);
      if (mask&4) coercions.set(i+",-1",[]);
    } else if (k==="term" || definitions && k==="def" || k==="axiom" || k==="theorem") {
      const n=name(), d=declaration(k==="def");
      if (k==="term" || k==="def") {
        need(d.sort!==undefined && !d.hyps.length,"Invalid term signature");
        need(!scoped || !(sorts[d.sort]&1),"Primitive in a pure sort");
        fresh(opNames,n,ops.length); ops.push({sort:d.sort,args:d.params,formals:d.formals,result:d.result,def:k==="def",body:d.body,dummies:d.dummySorts}); order.push(5);
      } else {
        need(d.goal && !laws.has(n),"Invalid assertion declaration"); laws.add(n);
        const kind=k==="axiom"?2:6; order.push(kind);
        if (n===theorem && kind===6) wanted=rows.length;
        rows.push({kind,params:d.params,formals:d.formals,hyps:d.hyps,goal:d.goal,visibleOps:ops.length,visibleSorts:sorts.length});
      }
    } else if (k==="delimiter") {
      const ls=math().split(/\s+/), rs=peek()===";"?ls:math().split(/\s+/);
      for (const [ds,set] of [[ls,left],[rs,right]]) for (const c of ds) {
        need([...c].length===1,"Expected a one-character delimiter"); set.add(c);
      }
    } else if (["prefix","infixl","infixr"].includes(k)) {
      const id=get(opNames,name()); expect(":"); const t=atom(); expect("prec"); const p=prec();
      if (k==="prefix") {
        const args=ops[id].args;
        fresh(prefix,t,{id,p,items:args.map((_,arg)=>({arg,p:arg===args.length-1?p:max}))});
      } else {
        need(ops[id].args.length===2 && p<max,"Invalid infix declaration");
        fresh(infix,t,{id,p,rightAssoc:k==="infixr"});
      }
    } else if (k==="coercion") {
      const id=get(opNames,name()); expect(":"); const a=get(sortNames,name());
      expect(">"); const b=get(sortNames,name());
      need(ops[id].sort===b && String(ops[id].args)===String([a]),"Invalid coercion signature");
      addCoercion(id,a,b);
    } else if (k==="notation") {
      const id=get(opNames,name()), d=declaration();
      need(d.sort===ops[id].sort && String(d.formals.map(pack))===String(ops[id].formals.map(pack)) && pack(d.result)===pack(ops[id].result),"Wrong notation signature");
      expect("="); const {token,p}=literal(),items=[],used=new Set();
      while (peek()!==";") {
        if (peek()==="(") items.push(literal());
        else { const arg=get(d.vars,name()); need(!used.has(arg),"Repeated notation argument"); used.add(arg); items.push({arg}); }
      }
      need(used.size===d.params.length,"Missing notation argument");
      items.forEach((v,j)=>{ if (v.arg!==undefined) v.p=j+1===items.length?p:
          items[j+1].arg!==undefined?max:items[j+1].p+1; });
      fresh(prefix,token,{id,p,items});
    } else throw new Error("Unsupported symbolic MM0 declaration "+k);
    expect(";");
  }
  need(wanted>=0,"Unknown public theorem "+theorem);
  return {expr,sorts,ops,rows,order,wanted,scoped,definitions};
}
