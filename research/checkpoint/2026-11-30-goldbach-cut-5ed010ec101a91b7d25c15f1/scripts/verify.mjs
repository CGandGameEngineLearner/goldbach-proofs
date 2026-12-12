import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../', import.meta.url));
const args = process.argv.slice(2);
assert.ok(args.length === 0 || (args.length === 1 && args[0] === '--build'), 'Usage: node scripts/verify.mjs [--build]');
const build = args.includes('--build');
const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex');
const asLF = (bytes) => bytes.toString('utf8').replaceAll('\r\n', '\n');
const manifest = JSON.parse(fs.readFileSync(path.join(root, 'sources.json'), 'utf8'));
const sourcePath = (entry) => entry.vendor ? '.review-vendor/' + entry.path.slice('src/'.length) : entry.path;
const lockBytes = fs.readFileSync(path.join(root, 'lake-manifest.json'));
assert.equal(sha256(asLF(lockBytes)), manifest.dependencyLockSha256, 'Lake dependency lock differs');
const lakeLock = JSON.parse(lockBytes);
assert.equal(lakeLock.packages.find(({ name }) => name === 'mathlib')?.rev, manifest.mathlibCommit);

const moduleName = /^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$/;
const packageImports = new Set(manifest.pinnedPackageImports);
const byModule = new Map();
for (const entry of manifest.modules) {
  const { module, imports } = entry;
  assert.match(module, moduleName);
  assert.ok(!byModule.has(module) && !packageImports.has(module), `Repeated module ${module}`);
  const expectedPath = 'src/' + module.replaceAll('.', '/') + '.lean';
  assert.equal(entry.path, expectedPath);
  if (entry.vendor) assert.ok(Object.hasOwn(manifest.vendors, entry.vendor), `Unknown source vendor for ${module}`);
  const bytes = fs.readFileSync(path.join(root, sourcePath(entry)));
  const digest = sha256(bytes);
  if (digest === entry.sha256) assert.equal(bytes.length, entry.bytes);
  assert.equal(sha256(asLF(bytes)), entry.sha256LF, `Source digest mismatch for ${module}`);
  for (const dependency of imports) {
    assert.ok(byModule.has(dependency) || packageImports.has(dependency), `${module} imports unavailable ${dependency}`);
  }
  byModule.set(module, entry);
}
assert.equal(manifest.modules.at(-1)?.module, manifest.target);
const endpointPath = sourcePath(byModule.get(manifest.target));
const endpoint = asLF(fs.readFileSync(path.join(root, endpointPath))).split('\n');
const statementIndex = endpoint.indexOf('private def assignedFrozenGoal : Prop :=');
assert.ok(statementIndex >= 0, 'Frozen statement declaration missing');
assert.equal(sha256(endpoint[statementIndex + 1].trim()), manifest.frozenStatementSha256);

const reachable = new Set();
function collect(module) {
  if (reachable.has(module) || packageImports.has(module)) return;
  reachable.add(module);
  for (const dependency of byModule.get(module).imports) collect(dependency);
}
collect(manifest.target);
assert.equal(reachable.size, byModule.size, 'Manifest contains unreachable source modules');
const listedSources = new Set(manifest.modules.filter((entry) => !entry.vendor).map(({ path: source }) => source));
for (const source of fs.readdirSync(path.join(root, 'src'), { recursive: true })) {
  const bundledPath = 'src/' + source.split(path.sep).join('/');
  if (source.endsWith('.lean')) assert.ok(listedSources.has(bundledPath), `Unlisted source ${bundledPath}`);
}
console.log(`Verified ${byModule.size} source digests and the manifest's build order.`);
if (!build) process.exit(0);

function command(executable, arguments_, extraOptions = {}) {
  const result = spawnSync(executable, arguments_, { cwd: root, encoding: 'utf8', ...extraOptions });
  if (result.error) throw result.error;
  if (result.status !== 0) {
    throw new Error(`${executable} exited with ${result.status ?? result.signal}\n${result.stderr ?? ''}${result.stdout ?? ''}`);
  }
  return result.stdout ?? '';
}

const version = command('lean', ['--version']).trim();
assert.ok(version.includes(`version ${manifest.leanVersion},`) && version.includes(manifest.leanCommit), `Wrong Lean toolchain: ${version}`);
console.log(version);

const packageLibraries = lakeLock.packages.map(({ name, rev, type }) => {
  const checkout = path.join(root, lakeLock.packagesDir, name);
  assert.equal(type, 'git', `Unexpected Lake package type for ${name}`);
  const actual = command('git', ['-C', checkout, 'rev-parse', 'HEAD']).trim();
  assert.equal(actual, rev, `Wrong pinned revision for ${name}`);
  return path.join(checkout, '.lake/build/lib/lean');
});
const outputParent = path.join(root, '.lake');
const output = fs.mkdtempSync(path.join(outputParent, 'review-objects-'));
const env = { ...process.env, LEAN_PATH: [output, ...packageLibraries].join(path.delimiter) };
delete env.LEAN_SRC_PATH;

const expectedAxioms = ['Classical.choice', 'Quot.sound', 'propext'];
for (const [index, entry] of manifest.modules.entries()) {
  console.log(`[${index + 1}/${manifest.modules.length}] ${entry.module}`);
  const objectFile = path.join(output, entry.module.replaceAll('.', path.sep) + '.olean');
  fs.mkdirSync(path.dirname(objectFile), { recursive: true });
  const sourceRoot = entry.vendor ? '.review-vendor' : 'src';
  const leanArgs = ['-j', '1', '-DmaxHeartbeats=0', `--root=${sourceRoot}`, '-o', objectFile, sourcePath(entry)];
  if (entry.module === manifest.target) {
    const stdout = command('lean', leanArgs, { env });
    process.stdout.write(stdout);
    const axiomLine = stdout.split(/\r?\n/).find((line) => line.startsWith(`'${manifest.theorem}' depends on axioms: [`));
    assert.ok(axiomLine?.endsWith(']'), `Missing axiom report for ${manifest.theorem}`);
    const actualAxioms = axiomLine.slice(axiomLine.indexOf('[') + 1, -1).split(', ').sort();
    assert.deepEqual(actualAxioms, expectedAxioms);
  } else {
    command('lean', leanArgs, { env, stdio: 'inherit' });
  }
}

console.log('The exact target was elaborated from source with the expected three axioms.');
