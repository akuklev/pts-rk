import { readFileSync } from 'node:fs';
import { cpus } from 'node:os';

const [wasm, input] = process.argv.slice(2);
const module = await WebAssembly.compile(readFileSync(wasm));
const certificate = readFileSync(input);
const warmup = 20;
const runs = 101;
const samples = [];

for (let run = 0; run < warmup + runs; run++) {
  const { memory, prepare, check } = new WebAssembly.Instance(module).exports;
  const address = prepare(certificate.length);
  new Uint8Array(memory.buffer, address, certificate.length).set(certificate);
  const before = process.hrtime.bigint();
  const verdict = check();
  const milliseconds = Number(process.hrtime.bigint() - before) / 1e6;
  if (verdict !== 1) throw Error('Checker rejected certificate');
  if (run >= warmup) samples.push(milliseconds);
}

samples.sort((a, b) => a - b);
console.log(JSON.stringify({
  node: process.version, cpu: cpus()[0].model, runs, warmup,
  median_ms: samples[Math.floor(runs / 2)]
}));
