import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve, sep } from 'node:path';
import { pathToFileURL } from 'node:url';
import { kernel, load, run } from '../../tools/run.mjs';

const [work, mode, round] = process.argv.slice(2);
const scratch = pathToFileURL(resolve(work) + sep);
const project = process.env.XPR6_PROJECT ? pathToFileURL(resolve(process.env.XPR6_PROJECT) + sep)
                                         : new URL('../../', import.meta.url);
const stock = new URL('bin/', project);
const native = readFileSync(new URL('examples/consistency.bin', project));
const checks = [];
for (const [name, dir] of [['baseline', stock], ['compact', scratch]]) {
  const bytes = readFileSync(new URL(name + '.xpr', scratch));
  const elaborator = await kernel('elaborator', dir);
  assert.deepEqual(run(elaborator, 'elaborate', native), bytes);
  let input = bytes, cursor = 0;
  const mod = await kernel('checker', dir, buffer => {
    const n = Math.min(input.length - cursor, buffer.length);
    buffer.set(input.subarray(cursor, cursor + n));
    cursor += n;
    return n;
  });
  const edges = readFileSync(new URL(name + '-edges.xpr', scratch));
  for (const test of [edges, bytes]) {
    assert.equal(run(mod, 'check', test), 1);
    input = test;
    cursor = 0;
    assert.equal(mod.checkStdin(), 1);
    const wrong = Buffer.from(test);
    wrong[wrong.length - 1] = 126;
    assert.throws(() => run(mod, 'check', wrong));
    assert.throws(() => run(mod, 'check', test.subarray(0, -1)));
  }
  load(mod, bytes);
  if (mode === 'elaborate') {
    load(elaborator, native);
    checks.push(() => {
      elaborator.elaborate(native.length);
      return elaborator.outputSize() === bytes.length ? 1 : 0;
    });
  } else if (mode === 'preloaded') {
    checks.push(() => mod.check(bytes.length));
  } else {
    assert.equal(mode, 'stdin');
    checks.push(() => { cursor = 0; return mod.checkStdin(); });
  }
}
function batch(which, count) {
  const start = process.hrtime.bigint();
  for (let i = 0; i < count; ++i) assert.equal(checks[which](), 1);
  return Number(process.hrtime.bigint() - start) / count / 1000;
}
for (let i = 0; i < 10; ++i) { batch(i % 2, 180); batch(1 - i % 2, 180); }
for (let block = 0; block < 12; ++block) {
  const a = (Number(round) + block) % 2;
  const times = [0, 0];
  for (const which of [a, 1-a, 1-a, a]) times[which] += batch(which, 180) / 2;
  console.log([mode, round, block, ...times].join(','));
}
