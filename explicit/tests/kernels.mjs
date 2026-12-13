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
const pageWords = pageBytes / BigInt64Array.BYTES_PER_ELEMENT;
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
function file(entries) {
  const w = [0x32525058,entries.length];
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
  const bytes = Buffer.alloc(w.length*8);
  w.forEach((value,i) => bytes.writeBigInt64LE(BigInt(value),8*i));
  return bytes;
}

// Independent decoder strips the proof decorations and encodes literal ranks
// back to their native digits. All offsets are checked against consumed data.
function inspect(bytes) {
  let i = 0, casts = 0, contractions = 0;
  function integer() { return bytes.readBigInt64LE(8*i++); }
  function word() {
    const n = integer();
    assert.ok(n >= 0n && n <= BigInt(Number.MAX_SAFE_INTEGER));
    return Number(n);
  }
  assert.equal(word(),0x32525058);
  assert.equal(word(),1);
  function node(explicit) {
    const tag = word(), end = word();
    let result;
    if (tag === 0) result = u(integer());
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
  assert.equal(8*i,bytes.length);
  return {native:pair(subject,type),casts,contractions};
}
let cases=0;
async function both(name,bytes,accept,nativeAccept=accept) {
  cases++;
  const unit = name === 'check' ? checker : elaborator;
  if (name === 'elaborate' && nativeChecker) {
    nativeChecker.prepare(bytes.length);
    new Uint8Array(nativeChecker.memory.buffer).set(bytes,64);
    assert.equal(nativeChecker.check(),Number(nativeAccept));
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
  [lam(u((2n**53n+1n)),pi(X,U)),pi(u((2n**53n+1n)),u((2n**53n+1n)+1n))],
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
// These adjacent ranks collapse to one Number. Compare their literal 64-bit words.
const largest = (1n << 63n) - 1n;
function higherProduct(rank, target) {
  return [[pi(u(rank),u(target)),asLam(u(rank),u(target),pi(X,U))]];
}
for (const rank of [1n << 32n, 1n << 53n, largest - 1n]) {
  await both('check',file(higherProduct(rank,rank+1n)),true);
  await both('check',file(higherProduct(rank,rank)),false);
}
await ordinary(pair(u(largest),U));
await both('check',file(higherProduct(largest,0)),false);
await both('elaborate',pair(u(largest+1n),U),false,true);
const small=file([[U,U]]);
assert.deepEqual(Array.from({length: small.length / 8}, (_, i) => small.readBigInt64LE(8*i)),
  [0x32525058n,1n,0n,5n,0n,0n,8n,0n]);
await both('check',small,true);
for (let size = 1; size <= 7; size++) {
  await both('check',Buffer.concat([small,Buffer.alloc(size,0xff)]),true);
}
for (const [slot,value] of [[0,0x31525058n], [1,(1n<<32n)+1n], [2,1n<<32n],
                             [3,(1n<<32n)+5n], [4,-1n], [5,8n], [7,-1n]]) {
  const malformed=Buffer.from(small);
  malformed.writeBigInt64LE(value,8*slot);
  await both('check',malformed,false);
}
for (const bad of [small.subarray(0,12),small.subarray(0,-1),
                   Buffer.concat([small,Buffer.alloc(8)]),file([[U,global(1n<<32n)]])])
  await both('check',bad,false);
if (nativeChecker) console.log('Native oracle checked the original normsubst inputs');
console.log(cases,'cross-backend checks passed');
