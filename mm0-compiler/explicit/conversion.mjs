// The program supplies the conversion choices. The public reader reconstructs
// their endpoints from the statement, definitions and earlier instructions.
import {encodeNat,readNat} from "../nat.mjs";
import {certificateLimit,VerificationLimit} from "../verification.mjs";
import {header,layout} from "./xpr.mjs";
import {field,tag,ref,arrow,identity} from "./symbolic.mjs";
import {sourceRows,directory,tableImage,need} from "./conversion-source.mjs";
import {start,declaration} from "./conversion-replay.mjs";
import {pack} from "./scope.mjs";

const title=Buffer.from("MM0 definition interpretation v1\n");
const directoryTitle=Buffer.from("MM0 definition directory v2\n");
function* meaning(state) {
  const {model,publicOps,publicModel}=state;
  const roots=publicOps.filter((h,i)=>publicModel.ops[i].def && !publicModel.ops[i].body);
  const needed=new Set(), todo=[...roots];
  while (todo.length) {
    const h=todo.pop();
    if (needed.has(h)) continue;
    needed.add(h);
    const op=model.ops[h];
    if (op.body) {
      const visited=new Set(), work=[op.body];
      while (work.length) {
        const e=work.pop();
        if (visited.has(e)) continue;
        visited.add(e); if (e.head>=0) todo.push(e.head);
        for (const x of e.args) work.push(x);
      }
    }
  }
  const ops=Array.from(model.ops.keys()).filter(h=>needed.has(h)), ids=new Map(ops.map((h,i)=>[h,i]));
  const pub=new Map(publicOps.map((h,i)=>[h,i+1]));
  yield roots.length; for(const h of roots) yield ids.get(h);
  yield ops.length;
  for (const h of ops) {
    const op=model.ops[h]; yield pub.get(h)??0; yield op.formals.length;
    for(const d of op.formals) yield pack(d); yield pack(op.result); yield +op.def;
    if (!op.def) continue;
    const nodes=new Map(), dummy=new Map(), work=[[op.body,false]];
    while (work.length) {
      const [e,ready]=work.pop();
      if (nodes.has(e)) continue;
      if (!ready && e.args.length) {
        work.push([e,true]); for(let i=e.args.length-1;i>=0;--i) work.push([e.args[i],false]);
      } else nodes.set(e,nodes.size);
    }
    yield nodes.size;
    for(const e of nodes.keys()) {
      if(e.head>=0) { yield 2+ids.get(e.head); for (const x of e.args) yield nodes.get(x); }
      else {
        const j=-1-e.head;
        if(j<op.formals.length) { yield 0; yield j; }
        else { if(!dummy.has(j)) dummy.set(j,dummy.size); yield 1; yield dummy.get(j); yield op.dummies[j-op.formals.length]; }
      }
    }
  }
}

// This representation contains the table once, even when descriptor extents
// overlap. Proofs have no part in the interpretation of a definition.
function* pinnedFields(pub,bytes) {
  if(bytes.subarray(0,title.length).equals(title)) {
    for(let i=title.length;i<bytes.length;) {
      const [n,end]=readNat(bytes,i); yield n; i=end;
    }
    return;
  }
  need(bytes.subarray(0,directoryTitle.length).equals(directoryTitle),"Unknown definition interpretation");
  const [length,at]=readNat(bytes,directoryTitle.length);
  need(length<=BigInt(bytes.length-at),"Truncated interpretation table");
  const end=at+Number(length), table=directory(bytes.subarray(at,end)), state=start(pub);
  need(table.pt===Number(length),"Incorrect interpretation table extent");
  let i=end;
  while(state.judgments<=pub.wanted) {
    need(i<bytes.length,"Missing interpretation declaration");
    const kind=bytes[i++],row=table.read(kind);
    if(kind===2 || kind===6 || kind===14) {
      if(kind!==14) {
        need(pub.order[state.visible++]===kind,"Wrong interpretation declaration order");
        ++state.judgments;
      }
    } else declaration(state,row);
  }
  need(i===bytes.length,"Trailing interpretation declarations");
  yield* meaning(state);
}
function pinMeaning(state,expected) {
  if(!state.hiddenBodies && !expected) return;
  need(expected,"Opaque public definition requires an independently supplied definition interpretation");
  const pinned=pinnedFields(state.publicModel,expected);
  for(const field of meaning(state)) {
    const next=pinned.next();
    need(!next.done && BigInt(field)===BigInt(next.value),"Pinned definition interpretation differs");
  }
  need(pinned.next().done,"Pinned definition interpretation differs");
}

function selected(pub,bytes) {
  const records=[]; let publicRows=0,logical=0;
  for(const row of sourceRows(bytes)) {
    records.push(row);
    logical+=1+(row.ds?.length??0)+(row.body?.length??0)+(row.schema?.length??0);
    if((row.kind===2 || row.kind===6) && publicRows++===pub.wanted) {
      const table=tableImage(bytes,records);
      return {records,logical,table,physical:table.length+records.length};
    }
  }
  throw new Error("Missing selected theorem");
}
export function definitionInterpretation(pub,bytes) {
  const state=start(pub);
  const {table,records,physical,logical}=selected(pub,bytes);
  for(const r of records) declaration(state,r);
  if(state.hiddenBodies && logical>physical) {
    const length=encodeNat(table.length);
    if(directoryTitle.length+length.length+physical>certificateLimit)
      throw new VerificationLimit("Definition interpretation exceeds budget");
    return Buffer.concat([directoryTitle,length,table,Buffer.from(records.map(r=>r.kind))]);
  }
  const chunks=[title]; let size=title.length;
  for(const field of meaning(state)) {
    const encoded=encodeNat(field); size+=encoded.length;
    if(size>certificateLimit) throw new VerificationLimit("Definition interpretation exceeds budget");
    chunks.push(encoded);
  }
  return Buffer.concat(chunks);
}

function gates(plan,io) {
  if (!plan) return;
  const tags=new Map(), transports=new Map();
  function label(e) {
    if (!tags.has(e)) tags.set(e,io.fresh());
    return tags.get(e);
  }
  for(const g of plan.gates) {
    if (!g.transport) { io.port(label(g.a),label(g.b)); continue; }
    const a=label(plan.root(g.a)), b=label(plan.root(g.b));
    if (transports.has(a)) io.cite(transports.get(a),a,b);
    else transports.set(a,io.port(a,b));
  }
}
function fields(r,put) {
  const list=xs=>{ put(xs.length); xs.forEach(put); };
  put(r.kind);
  if(r.kind===4) { put(r.flags); return; }
  list(r.ds);
  if(r.kind===5 || r.kind===13) {
    put(r.result); put(+(r.body!==null)); if(r.body) list(r.body);
  } else list(r.schema);
}
export function compileConversion(pub,bytes,expected,audit) {
  const entries=[]; let size=header.length, P=0,D=0,proofBytes=0,active=false;
  function add(b) {
    size+=b.length; if(size>certificateLimit) throw new VerificationLimit("Conversion output exceeds budget");
    if(active) proofBytes+=b.length;
    entries.push(b); return entries.length-1;
  }
  const put=x=>add(field(x)), io={fresh:()=>add(tag),port:(a,b)=>add(identity(a,b)),
    cite:(j,a,b)=>add(Buffer.concat([ref(j),Buffer.of(8),arrow(a,b)]))};
  const {table,records,physical,logical}=selected(pub,bytes);
  const pooled=logical>physical, state=start(pub,audit && {calls:0,unfolds:0,callNodes:0,unfoldNodes:0,unfoldEdges:0});
  put(pooled?76:75); put(pub.wanted);
  if(pooled) { put(table.length); for(const b of table) put(b); }
  D=pooled?physical:logical;
  for(const r of records) {
    const plan=declaration(state,r);
    if(pooled) put(r.kind); else fields(r,put);
    if(plan) {
      put(r.program.length); P+=r.program.length;
      active=true; r.program.forEach(put);
      gates(plan,io); active=false;
    }
  }
  pinMeaning(state,expected);
  const count=encodeNat(entries.length);
  if(size+count.length>certificateLimit) throw new VerificationLimit("Conversion output exceeds budget");
  if(audit) audit({P,D,physical,logical,pooled,scans:state.scans,proofBytes,declarationBytes:size+count.length-proofBytes});
  return Buffer.concat([header,count,...entries]);
}
export function pinConversion(pub,bytes,expected,entries=layout(bytes)) {
  const state=start(pub); let at=0;
  function next() { need(at<entries.length,"Truncated conversion certificate"); return entries[at++]; }
  function nat() {
    const e=next(); const [n,end]=readNat(bytes,e.start+1);
    need(bytes[e.start]===0 && end+3===e.end && bytes[end]===8 && !bytes[end+1] && !bytes[end+2],"Invalid conversion field");
    return n;
  }
  function small() { const n=nat(); need(n<=0xffffffffn*64n+63n,"Invalid conversion operand"); return Number(n); }
  function list(f) { const n=small(); need(n<=entries.length-at,"Truncated conversion list"); return Array.from({length:n},f); }
  const io={fresh(){const i=at,e=next(); need(bytes.subarray(e.start,e.end).equals(tag),"Wrong conversion tag"); return i;},
    port(a,b){const i=at,e=next(); need(bytes.subarray(e.classifier,e.end).equals(arrow(a,b)),"Wrong transport classifier"); return i;},
    cite(j,a,b){const e=next(); need(bytes.subarray(e.start,e.end).equals(Buffer.concat([ref(j),Buffer.of(8),arrow(a,b)])),
      "Wrong shared transport citation");}};
  const mode=small();
  need((mode===75 || mode===76) && small()===pub.wanted,"Wrong conversion theorem or profile");
  let table;
  if(mode===76) {
    const raw=Buffer.from(list(()=>{const b=small(); need(b<256,"Invalid table byte"); return b;}));
    table=directory(raw); need(table.pt===raw.length,"Incorrect table image length");
  }
  while(state.judgments<=pub.wanted) {
    const kind=small(); let r={kind};
    if(table) {
      r=table.read(kind);
      if(kind===6 || kind===14) r.program=list(small);
    } else if(kind===4) r.flags=small();
    else {
      r.ds=list(nat);
      if(kind===5 || kind===13) {
        r.result=nat(); const def=small(); need(def<=1,"Invalid definition flag"); r.body=def?list(small):null;
      } else { need([2,6,14].includes(kind),"Unknown conversion row"); r.schema=list(small); r.program=kind===2?null:list(small); }
    }
    gates(declaration(state,r),io);
  }
  need(at===entries.length,"Trailing conversion entries"); pinMeaning(state,expected);
  return state;
}
