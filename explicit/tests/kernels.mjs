import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { rmSync } from 'node:fs';
import { mkdtemp, readFile, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join, resolve, sep } from 'node:path';
import { pathToFileURL } from 'node:url';
import { spawnSync } from 'node:child_process';
import { kernel, run } from '../tools/run.mjs';

const build = resolve(process.argv[2] ?? '_build/kernels');
const location = pathToFileURL(build + sep);
const checker = await kernel('checker', location);
const elaborator = await kernel('elaborator', location);
const pageBytes = 64 * 1024;
const pageWords = pageBytes / Int32Array.BYTES_PER_ELEMENT;
for (const module of [checker, elaborator]) {
  const initial = module.memory.buffer;
  assert.equal(initial.byteLength, pageBytes);
  module.ensure(pageWords);
  assert.equal(module.memory.buffer, initial);
  new Uint8Array(initial)[0] = 123;
  module.ensure(pageWords + 1);
  assert.equal(module.memory.buffer.byteLength, 2 * pageBytes);
  assert.equal(new Uint8Array(module.memory.buffer)[0], 123);
  assert.throws(() => module.ensure(-1), WebAssembly.RuntimeError);
  assert.equal(module.resource.value, 1);
}
const tmp = await mkdtemp(join(tmpdir(), 'explicit-kernels-'));
process.on('exit', () => rmSync(tmp,{recursive:true,force:true}));
const jar = join(build, 'kernels.jar');
const nativeChecker = process.env.NORM_CHECKER_WASM &&
  (await WebAssembly.instantiate(await readFile(process.env.NORM_CHECKER_WASM))).instance.exports;
const toy = (k, ...args) => [k,...args];
const u = (n=0) => toy(0,n), v = n => toy(1,n), ap = (a,b) => toy(2,a,b);
const lam = (a,b) => toy(3,a,b), pi = (a,b) => toy(4,a,b);
const global = n => toy(6,n), use = (n,a) => toy(7,n,a);
const asLam = (a,B,b) => toy(3,a,B,b);
const cast = (left,right,d,e) => toy(5,left,right,d,e);
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
function rank(n) {
  const d = [];
  for (n = BigInt(n); n > 0n; n = (n-1n)/255n) d.unshift(Number((n-1n)%255n+1n));
  return d;
}
function native([tag,a,b]) {
  if (tag === 0) return [tag,...rank(a),0];
  if (tag === 1) return [tag,a&255,(a>>>8)&255,(a>>>16)&255,a>>>24];
  return [tag,...native(a),...native(b)];
}
const pair = (a,b) => Buffer.from([...native(a),...native(b)]);
function file(entries, digits = [[],[1]]) {
  const w = [0x31525058,digits.length,...digits.flatMap(d => [d.length,...d]),entries.length];
  function put([tag,...fields]) {
    w.push(tag,0);
    const end = w.length-1;
    if (tag === 5) {
      for (const [initial,...steps] of fields.slice(0,2)) {
        w.push(steps.length); put(initial);
        for (const [mark,next] of steps) { w.push(mark); put(next); }
      }
      put(fields[2]); put(fields[3]);
    } else for (const x of fields) Array.isArray(x) ? put(x) : w.push(x);
    w[end] = w.length;
  }
  for (const [type,proof] of entries) { put(type); put(proof); }
  const bytes = Buffer.alloc(w.length*4);
  w.forEach((value,i) => bytes.writeUInt32LE(value,4*i));
  return bytes;
}

// Independent decoder strips the proof decorations and expands dictionary ranks
// back to their native digits. All offsets are checked against consumed data.
function inspect(bytes) {
  let i = 0, casts = 0, contractions = 0;
  function word() { const n = bytes.readUInt32LE(4*i); i++; return n; }
  assert.equal(word(),0x31525058);
  const ranks = Array.from({length:word()}, () =>
    Array.from({length:word()},word).reduce((n,d) => 255n*n+BigInt(d),0n));
  assert.equal(word(),1);
  function node(explicit) {
    const tag = word(), end = word();
    let result;
    if (tag === 0) result = u(ranks[word()]);
    else if (tag === 1) result = v(word());
    else if (tag === 5 && explicit) {
      casts++;
      for (let side=0; side<2; side++) {
        const steps=word(); node(false);
        for (let j=0; j<steps; j++) { contractions++; word(); node(false); }
      }
      node(true); result = node(true);
    } else {
      assert.ok(tag >= 2 && tag <= 4);
      if (explicit && tag === 2) { node(false); node(false); }
      const a = node(explicit);
      if (explicit && tag === 3) node(false);
      result = toy(tag,a,node(explicit));
    }
    assert.equal(i,end);
    return result;
  }
  const type=node(false), subject=node(true);
  assert.equal(4*i,bytes.length);
  return {native:pair(subject,type),casts,contractions};
}
let cases=0;
async function both(name,bytes,accept) {
  cases++;
  const unit = name === 'check' ? checker : elaborator;
  if (name === 'elaborate' && nativeChecker) {
    nativeChecker.prepare(bytes.length);
    new Uint8Array(nativeChecker.memory.buffer).set(bytes,64);
    assert.equal(nativeChecker.check(),Number(accept));
  }
  let result;
  if (accept) result = run(unit,name,bytes);
  else {
    assert.throws(() => run(unit,name,bytes),WebAssembly.RuntimeError);
    assert.equal(unit.resource.value,0);
  }
  const input = join(tmp,'input'), output = join(tmp,'output');
  const sentinel=Buffer.from('prior output');
  const args=['-jar',jar,name];
  if (name==='elaborate') {
    await writeFile(input,bytes);
    await writeFile(output,sentinel);
    args.push(input,output);
  }
  const cli=spawnSync('java',args,{input:name==='check'?bytes:undefined,encoding:'utf8'});
  assert.equal(cli.status,accept?0:1,cli.stderr);
  if (name==='elaborate') assert.deepEqual(await readFile(output),accept?result:sentinel);
  return result;
}
async function ordinary(input) {
  const xpr=await both('elaborate',input,true);
  await both('check',xpr,true);
  const erasure=inspect(xpr);
  assert.deepEqual(erasure.native,input);
  return {xpr,...erasure};
}
const U=u(), X=v(0), id=lam(U,X), idType=pi(U,U);
for (const [t,T] of [
  [U,U], [id,idType], [ap(id,u(10)),U], [pi(U,X),u(1)],
  [lam(u(255),pi(X,U)),pi(u(255),u(256))],
  [lam(u(255n**25n),pi(X,U)),pi(u(255n**25n),u(255n**25n+1n))],
  [lam(U,lam(X,X)),pi(U,ap(lam(U,pi(X,v(1))),X))],
]) await ordinary(pair(t,T));

const hiddenProduct = ap(lam(U,idType),U);
assert.ok((await ordinary(pair(lam(hiddenProduct,lam(U,ap(v(1),X))),
                              pi(hiddenProduct,pi(U,U))))).casts > 0);
const hiddenSort = ap(id,U);
assert.ok((await ordinary(pair(lam(hiddenSort,lam(X,X)),pi(hiddenSort,pi(X,v(1)))))).casts > 0);
const samples = new URL('../examples/',import.meta.url);
const original = await readFile(new URL('consistency.bin',samples));
assert.equal(sha(original),'90f016ab84b0bad725d3a4492552de6777fc97bc670663c70e0e1fc7f14cf6ef');
const witness = await ordinary(original);
assert.deepEqual(witness.xpr,await readFile(new URL('consistency.xpr',samples)));
console.log('Consistency witness:',witness.xpr.length,'bytes,',witness.casts,'casts,',witness.contractions,'marked steps');

for (const bad of [pair(X,U),pair(U,u(1)),pair(ap(U,U),U),pair(ap(id,ap(U,U)),U),
  pair(lam(U,ap(X,X)),idType),Buffer.from([0,255]),Buffer.from([255]),
  Buffer.concat([original.subarray(0,915),Buffer.from(native(U))]),
  Buffer.concat([original,Buffer.alloc(1)]),pair(U,ap(U,U))]) await both('elaborate',bad,false);

const idEntry=[idType,asLam(U,U,X)];
await both('check',file([]),true);
await both('check',file([idEntry,[U,use(0,U)],[idType,global(0)],[U,global(1)]]),true);
// A global may occur in the next entry's literal classifier and lambda domain.
const idAtGlobal = i => [pi(global(i),global(i)),asLam(global(i),global(i),X)];
await both('check',file([[U,U],idAtGlobal(0)]),true);
await both('check',file([[U,U],idAtGlobal(1)]),false);
const dependentType=pi(U,pi(X,v(1)));
await both('check',file([[dependentType,asLam(U,pi(X,v(1)),asLam(X,v(1),X))],
  [pi(U,U),use(0,U)],[U,use(1,U)]]),true);

const dep = asLam(U,pi(X,v(1)),asLam(X,v(1),X));
const applied = toy(2,U,pi(X,v(1)),dep,X);
const underBinder = result => file([[pi(U,result),asLam(U,result,applied)]]);
await both('check',underBinder(pi(X,v(1))),true);
await both('check',underBinder(pi(X,X)),false);

// Both paths contract. On the right the first marked step lies in a lambda annotation.
const beta=ap(id,U), delta=lam(beta,U), complex=ap(delta,U);
const betaProof=toy(2,U,U,asLam(U,U,X),U);
const deltaProof=asLam(betaProof,U,U);
const decorated=toy(2,beta,U,deltaProof,cast([U],[beta,[0,U]],betaProof,U));
const base=cast([U],[beta,[0,U]],betaProof,U); // U now has the literal type beta
const castFile=(mark,mid) => file([[complex,cast([beta,[0,U]],
  [complex,[mark,mid],[0,U]],decorated,base)]]);
await both('check',castFile(2,ap(lam(U,U),U)),true);
await both('check',castFile(1,ap(lam(U,U),U)),false);
await both('check',castFile(2,ap(lam(u(1),U),U)),false);
for (const entries of [
  [[U,global(0)]], [[U,use(1,U)],idEntry], [[U,U],[U,use(0,U)]],
  [idEntry,[u(1),use(0,U)]], [[U,X]], [[idType,asLam(U,u(1),X)]],
  [[U,cast([U],[u(1)],u(1),U)]], [[U,cast([U],[U],u(1),U)]],
  [[U,toy(2,U,U,asLam(U,U,X),asLam(U,U,X))]],
]) await both('check',file(entries),false);
// A carry crosses the entire rank literal. The last digit distinguishes the gap.
const longRank = Array(8192).fill(255), nextRank = Array(longRank.length + 1).fill(1);
const higherProduct = [[pi(u(1),u(2)),asLam(u(1),u(2),pi(X,U))]];
await both('check',file(higherProduct,[[],longRank,nextRank]),true);
await both('check',file(higherProduct,[[],longRank,[...nextRank.slice(0,-1),2]]),false);
const small=file([[U,U]],[[]]);
await both('check',small,true);
for (let size = 1; size <= 3; size++) {
  const tail = Buffer.alloc(size, 0xff);
  await both('check',Buffer.concat([small,tail]),true);
  await both('check',Buffer.concat([small,Buffer.alloc(4),tail]),false);
}
// XPR1, one empty rank, one judgment: the rank-zero universe has its own type.
assert.deepEqual(Array.from({length: small.length / 4}, (_, i) => small.readUInt32LE(4*i)),
  [0x31525058,1,0,1,0,7,0,0,10,0]);
for (const tag of [8, 0xffffffff]) {
  const unknown=Buffer.from(small);
  unknown.writeUInt32LE(tag,4*4);
  await both('check',unknown,false);
}
const wrongOffset=Buffer.from(small); wrongOffset.writeUInt32LE(1,5*4);
for (const bad of [wrongOffset,small.subarray(0,12),small.subarray(0,-1),small.subarray(0,-4),
  Buffer.concat([small,Buffer.alloc(4)]),file([[U,U]],[[1]]),
  file([[U,U]],[[],[],[1]]),file([[U,U]],[[],[2],[1]]),
  file([[u(1),pi(U,X)]],[[],[2]])]) await both('check',bad,false);
if (nativeChecker) console.log('Native oracle matched every ordinary judgment');
console.log(cases,'cross-backend checks passed');
