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
const global = n => toy(5,n), use = (n,a) => toy(7,n,a);
const asLam = (a,B,b) => toy(3,a,B,b);
const cast = (left,right,d,e) => toy(6,left,right,d,e);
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
const title = 'Explicit PTSrk Proof Certificate v5';
const header = Buffer.from(title + '\n', 'ascii');
function file(entries) {
  const w = [];
  function field(value) {
    const n = BigInt(value);
    assert.ok(n >= 0n && n < 1n << 63n);
    const bytes = Buffer.alloc(n < 0x8000n ? 2 : 8);
    if (bytes.length === 2) bytes.writeUInt16BE(Number(n));
    else bytes.writeBigUInt64BE((1n << 63n) | n);
    w.push(...bytes);
  }
  w.push(...header);
  field(entries.length);
  function put([tag,...fields]) {
    w.push(tag);
    if (tag === 6) {
      for (const [initial,...steps] of fields.slice(0,2)) {
        field(steps.length); put(initial);
        for (const [mark,next] of steps) { field(mark); put(next); }
      }
      put(fields[2]); put(fields[3]);
    } else for (const x of fields) Array.isArray(x) ? put(x) : field(x);
  }
  for (const [type,proof] of entries) { put(type); put(proof); }
  return Buffer.from(w);
}

// Independent decoder strips the proof decorations and encodes literal ranks
// back to their native digits. The final cursor must reach EOF.
function inspect(bytes) {
  let i = 0, casts = 0, contractions = 0;
  function nat() {
    const first = bytes.readUInt16BE(i);
    if (first < 0x8000) { i += 2; return BigInt(first); }
    const value = bytes.readBigUInt64BE(i) & ((1n << 63n) - 1n);
    i += 8;
    return value;
  }
  assert.deepEqual(bytes.subarray(0, header.length), header);
  i = header.length;
  assert.equal(nat(),1n);
  function node(explicit) {
    const tag = bytes[i++];
    let result;
    if (tag === 0) result = u(nat());
    else if (tag === 1) result = v(Number(nat()));
    else if (tag === 6 && explicit) {
      casts++;
      for (let side=0; side<2; side++) {
        const steps=nat(); node(false);
        for (let j=0n; j<steps; j++) { contractions++; nat(); node(false); }
      }
      node(true); result = node(true);
    } else {
      assert.ok(tag >= 2 && tag <= 4);
      if (explicit && tag === 2) { node(false); node(false); }
      const a = node(explicit);
      if (explicit && tag === 3) node(false);
      result = toy(tag,a,node(explicit));
    }
    return result;
  }
  const type=node(false), subject=node(true);
  assert.equal(i,bytes.length);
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
// Keep product statements alive across arena scratch reuse and two table doublings.
const savedProducts = Array.from({length: 40}, () => idEntry);
await both('check',file([...savedProducts, [U,use(0,U)], [U,use(37,U)]]),true);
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
// Under X : U_max, the domain Π(_:X).U₀ has rank 2⁶³. Its identity uses only encodable annotations.
const domainAt = index => pi(v(index),U);
const identityAt = domain => pair(lam(u(largest),lam(domain(0),X)),
                                  pi(u(largest),pi(domain(0),domain(1))));
await ordinary(identityAt(domainAt));
// A rank of 2⁶³ in the codomain must win over the domain's successor 1.
const wideBody = pi(U,domainAt(1));
await both('check',file([[pi(u(largest),u(1)),asLam(u(largest),u(1),wideBody)]]),false);
await both('elaborate',pair(lam(u(largest),wideBody),pi(u(largest),u(1))),false);
// This equivalent domain forces the elaborator to write U_(2⁶³) as a lambda body annotation.
await both('elaborate',identityAt(index => ap(lam(U,domainAt(index+1)),U)),false,true);
await both('elaborate',pair(u(largest+1n),U),false,true);
// A literal prefix contains one entry, the ordinary U0 classifier and the proof's Sort tag.
const sortPrefix = Buffer.concat([header,Buffer.from('000100000000','hex')]);
for (const [value,hex] of [[0n,'0000'], [32767n,'7fff'], [32768n,'8000000000008000'],
                          [0x0123456789abcdefn,'8123456789abcdef'], [largest,'ffffffffffffffff']]) {
  const expected = Buffer.concat([sortPrefix,Buffer.from(hex,'hex')]);
  const {xpr} = await ordinary(pair(u(value),U));
  assert.deepEqual(xpr,expected);
}
const small=file([[U,U]]);
assert.deepEqual(small, Buffer.concat([header,Buffer.from('0001000000000000','hex')]));
await both('check',small,true);
const longRank = Buffer.concat([sortPrefix,Buffer.from('8000000000008000','hex')]);
// Readers follow the flag even for small magnitudes; writers always choose the shorter form.
await both('check',Buffer.concat([sortPrefix,Buffer.from('8000000000000000','hex')]),true);
await both('check',Buffer.concat([header,Buffer.from('8000000000000001000000000000','hex')]),true);
for (let size = 0; size < longRank.length; size++) await both('check',longRank.subarray(0,size),false);
for (const legacy of ['58505233010000000015000000000000000000000000220000000000000000000000',
                      '5850523400000001000000000000000000000000000000000000', '585052350001000000000000'])
  await both('check',Buffer.from(legacy,'hex'),false);
const frame = line => Buffer.concat([Buffer.from(line, 'ascii'), small.subarray(header.length)]);
const crlf = frame(title + '\r\n'), cr = frame(title + '\r');
await both('check',crlf,true);
await both('check',cr,false);
await both('check',frame(title + '\r\r\n'),false);
await both('check',Buffer.concat([Buffer.from([0xff,0x0a]),small.subarray(header.length)]),false);
// 0x0a is the high byte of this count. It belongs to the binary body.
const countWithLF = file(Array.from({length: 0x0a00}, () => [U,U]));
await both('check',countWithLF,true);
await both('check',Buffer.concat([Buffer.from(title + '\r\n'),countWithLF.subarray(header.length)]),true);
for (const line of [title, title + ' \n', title.replace('v5','v4') + '\n'])
  await both('check',frame(line),false);
for (const [offset, byte] of [[1,255], [2,255], [2,6], [2,7], [3,128], [5,8], [6,128]]) {
  const malformed=Buffer.from(small);
  malformed[header.length + offset]=byte;
  await both('check',malformed,false);
}
// Even whitespace after the last proof is trailing binary data.
for (const suffix of [0,0x09,0x0a,0x0d,0x20,0x85,0xff])
  await both('check',Buffer.concat([small,Buffer.from([suffix])]),false);
await both('check',file([[U,global(0xffffffff)]]),false);
await both('check',file([[U,global(largest)]]),false);

// A long entry count and multiple 64 KiB input pages.
const large = file(Array.from({length:32768}, () => [U,U]));
assert.equal(large.subarray(header.length,header.length+8).toString('hex'),'8000000000008000');
await both('check',large,true);
let source, offset, chunk;
const streaming = await kernel('checker',location, target => {
  const n = Math.min(chunk, target.length, source.length-offset);
  target.set(source.subarray(offset,offset+n));
  offset += n;
  return n;
});
for (const [bytes, maxRead, valid] of [[small,1,true],[crlf,1,true],[cr,1,false],[longRank,1,true],[longRank.subarray(0,-1),2,false],[large,3,true],[large,65536,true],
                                       [large.subarray(0,-1),7,false],[Buffer.concat([small,Buffer.alloc(1)]),1,false]]) {
  source=bytes; offset=0; chunk=maxRead;
  if (valid) assert.equal(streaming.checkStdin(),1);
  else assert.throws(() => streaming.checkStdin(),WebAssembly.RuntimeError);
}
if (nativeChecker) console.log('Native oracle checked the original normsubst inputs');
console.log(cases,'cross-backend checks passed');
