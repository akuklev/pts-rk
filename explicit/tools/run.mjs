import { readFile, writeFile } from 'node:fs/promises';
import { pathToFileURL } from 'node:url';

export async function kernel(unit, directory = new URL('../bin/', import.meta.url)) {
  const wasm = await readFile(new URL(unit + '.wasm', directory));
  return (await WebAssembly.instantiate(wasm)).instance.exports;
}

export function load(module, bytes) {
  if (bytes.length > module.memory.buffer.byteLength) throw new RangeError('Input exceeds arena');
  new Uint8Array(module.memory.buffer).set(bytes);
}

export function run(module, name, bytes) {
  load(module, bytes);
  if (name === 'check') return module.check(bytes.length);
  const start = module.elaborate(bytes.length);
  return Buffer.from(new Uint8Array(module.memory.buffer, start, module.outputSize()));
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [name, input, output, ...rest] = process.argv.slice(2);
  if (rest.length || !(name === 'check' && input && !output || name === 'elaborate' && output))
    throw new Error('Expected check INPUT or elaborate INPUT OUTPUT');
  const bytes = await readFile(input);
  const module = await kernel(name === 'check' ? 'checker' : 'elaborator');
  try {
    const result = run(module, name, bytes);
    if (output) await writeFile(output, result);
    else console.log('accepted');
  } catch (err) {
    if (!(err instanceof WebAssembly.RuntimeError || err instanceof RangeError)) throw err;
    const resource = module.resource.value || err instanceof RangeError || /stack/i.test(err.message);
    console.error(resource ? 'Implementation resource exhausted' : 'Certificate rejected');
    process.exitCode = resource ? 2 : 1;
  }
}
