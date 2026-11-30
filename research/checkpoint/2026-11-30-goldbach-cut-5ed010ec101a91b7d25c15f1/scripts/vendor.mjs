import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { Readable } from 'node:stream';
import { pipeline } from 'node:stream/promises';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../', import.meta.url));
const manifest = JSON.parse(fs.readFileSync(path.join(root, 'sources.json'), 'utf8'));
const vendorRoot = path.join(root, '.review-vendor');
const overrides = new Map();
for (const argument of process.argv.slice(2)) {
  const separator = argument.indexOf('=');
  assert.ok(separator > 0, 'Use vendor-name=archive-path for each local archive.');
  const id = argument.slice(0, separator);
  assert.ok(Object.hasOwn(manifest.vendors, id) && !overrides.has(id), `Unknown or repeated archive name ${id}`);
  overrides.set(id, path.resolve(argument.slice(separator + 1)));
}
const sourceDigest = (bytes) => createHash('sha256').update(bytes.toString('utf8').replaceAll('\r\n', '\n')).digest('hex');
const outputFor = (entry) => path.join(vendorRoot, entry.path.slice('src/'.length));
const hasMatch = (file, entry) => fs.lstatSync(file, { throwIfNoEntry: false })?.isFile() && sourceDigest(fs.readFileSync(file)) === entry.sha256LF;

function archiveCommand(executable, args) {
  const result = spawnSync(executable, args, { cwd: root, encoding: 'utf8', maxBuffer: 32 * 1024 * 1024 });
  if (result.error) throw result.error;
  assert.equal(result.status, 0, result.stderr);
  return result.stdout;
}

const zipTool = spawnSync('unzip', ['-v'], { encoding: 'utf8' }).status === 0 ? 'unzip' : 'tar';
if (zipTool === 'tar') {
  assert.match(archiveCommand('tar', ['--version']), /bsdtar/, 'Install unzip or use BSD tar for ZIP archives.');
}
const listArchive = (archive) => zipTool === 'unzip' ? archiveCommand('unzip', ['-Z1', archive]) : archiveCommand('tar', ['-tf', archive]);
const extractSelected = (archive, destination, names) => zipTool === 'unzip'
  ? archiveCommand('unzip', ['-q', archive, ...names, '-d', destination])
  : archiveCommand('tar', ['-xf', archive, '-C', destination, '--', ...names]);

fs.mkdirSync(vendorRoot, { recursive: true });
assert.ok(fs.lstatSync(vendorRoot).isDirectory(), 'The vendor directory must be a plain directory.');
for (const [id, vendor] of Object.entries(manifest.vendors)) {
  const entries = manifest.modules.filter((entry) => entry.vendor === id);
  if (!overrides.has(id) && entries.every((entry) => hasMatch(outputFor(entry), entry))) {
    console.log(`${id}: verified ${entries.length} cached sources`);
    continue;
  }
  const staging = fs.mkdtempSync(path.join(vendorRoot, 'stage-'));
  try {
    let archive = overrides.get(id);
    if (!archive) {
      const url = `https://codeload.github.com/${vendor.repository}/zip/${vendor.commit}`;
      const response = await fetch(url);
      assert.ok(response.ok && response.body, `Download failed for ${id}: HTTP ${response.status}`);
      archive = path.join(staging, 'sources.zip');
      await pipeline(Readable.fromWeb(response.body), fs.createWriteStream(archive, { flags: 'wx' }));
    }

    const available = new Set(listArchive(archive).split(/\r?\n/).filter(Boolean));
    const firstSource = '/' + entries[0].upstreamPath;
    const archiveRoot = [...available].find((entry) => entry.endsWith(firstSource))?.slice(0, -firstSource.length);
    assert.match(archiveRoot ?? '', new RegExp(`^${vendor.archivePrefix}[A-Za-z0-9-]+$`), `Unexpected archive root for ${id}`);
    const names = entries.map((entry) => `${archiveRoot}/${entry.upstreamPath}`);
    for (const name of names) assert.ok(available.has(name), `Archive is missing ${name}`);
    extractSelected(archive, staging, names);

    for (const [index, entry] of entries.entries()) {
      const source = path.join(staging, names[index]);
      assert.ok(hasMatch(source, entry), `Pinned source digest mismatch for ${entry.module}`);
      const target = outputFor(entry);
      fs.mkdirSync(path.dirname(target), { recursive: true });
      fs.copyFileSync(source, target);
    }
    console.log(`${id}: extracted and verified ${entries.length} pinned sources`);
  } finally {
    assert.equal(path.dirname(staging), vendorRoot);
    fs.rmSync(staging, { recursive: true, force: true });
  }
}
