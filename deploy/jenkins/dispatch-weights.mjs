// Read only the trusted project tree. No submitted Lean code executes in this process.
import { lstatSync, readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const base = process.argv[2] ?? '/base';
const { GRH_MODULE_RE, MODULE_RE, MAX_BYTES, MAX_OUTSIDE, importClosure, sourcePath } =
  await import(pathToFileURL(resolve(base, '.github/scripts/outside-guard.mjs')));

const edges = new Map();
function read(name) {
  // An edge into GRH already settles its weight. There is no need to read the
  // hundreds of trusted modules below Main to make a scheduling hint.
  if (GRH_MODULE_RE.test(name)) return Buffer.alloc(0);
  const path = sourcePath(base, name);
  try {
    const st = lstatSync(path);
    return st.isFile() && st.size <= MAX_BYTES ? readFileSync(path) : null;
  } catch { return null; }
}
const weights = {};
for (const [job, names] of Object.entries(JSON.parse(readFileSync(0, 'utf8')))) {
  try {
    const roots = names.filter(n => MODULE_RE.test(n));
    const closure = importClosure(roots, read, '', [], MAX_OUTSIDE, {}, { edges });
    weights[job] = closure.base.some(n => GRH_MODULE_RE.test(n)) ? 3 : 1;
  } catch { weights[job] = 3; }
}
console.log(JSON.stringify(weights));
