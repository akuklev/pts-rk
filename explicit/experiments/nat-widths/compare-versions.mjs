// Alternate the two preloaded checkers on corresponding encodings of the same proof.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {kernel, load} from '../../tools/run.mjs';
import {resolve, sep} from 'node:path';
import {pathToFileURL} from 'node:url';

async function measure(directory) {
  const project = pathToFileURL(resolve(directory) + sep);
  const bytes = readFileSync(new URL('examples/consistency.xpr', project));
  const mod = await kernel('checker', new URL('bin/', project));
  load(mod, bytes);
  return iterations => {
    let accepted = 0;
    const start = process.hrtime.bigint();
    for (let i = 0; i < iterations; ++i) accepted += mod.check(bytes.length);
    const microseconds = Number(process.hrtime.bigint() - start) / iterations / 1000;
    assert.equal(accepted, iterations);
    return microseconds;
  };
}

const [previous, current] = process.argv.slice(2);
if (!previous || !current) throw Error('Usage: compare-versions.mjs EXPLICIT_V6 EXPLICIT_V7');
const v6 = await measure(previous);
const v7 = await measure(current);
for (let i = 0; i < 5; ++i) { v6(200); v7(200); }
const rows = [];
for (let i = 0; i < 16; ++i) {
  const [outside, inside] = i % 2 ? [v7, v6] : [v6, v7];
  const first = outside(150);
  const middle = (inside(150) + inside(150)) / 2;
  const outer = (first + outside(150)) / 2;
  const [oldTime, newTime] = i % 2 ? [middle, outer] : [outer, middle];
  rows.push({v6: oldTime, v7: newTime, change: 100 * (newTime / oldTime - 1)});
}
function median(key) {
  const values = rows.map(row => row[key]).sort((a, b) => a - b);
  return (values[7] + values[8]) / 2;
}
console.log(JSON.stringify({iterationsPerBatch: 150, rounds: 16, warmupPerModule: 1000,
  medianV6: median('v6'), medianV7: median('v7'), medianPairedPercent: median('change'), rows}, null, 2));
