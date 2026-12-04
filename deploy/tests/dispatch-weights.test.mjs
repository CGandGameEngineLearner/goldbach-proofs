import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';

test('weights follow trusted transitive imports and conservatively handle unavailable sources', t => {
  const root = mkdtempSync(join(tmpdir(), 'dispatch-weights-'));
  t.after(() => rmSync(root, { recursive: true }));
  const guard = '.github/scripts/outside-guard.mjs';
  mkdirSync(dirname(join(root, guard)), { recursive: true });
  copyFileSync(new URL('../../' + guard, import.meta.url), join(root, guard));
  const sources = {
    'ResearchSupport/Defs': 'import Mathlib',
    'Conjectures/Demo/Leaf': 'import ResearchSupport.Defs',
    'Conjectures/Demo/Parent': 'import Conjectures.Demo.Heavy',
    'Conjectures/Demo/Heavy': 'import Main',
    'Migrated/lsernau/grh-lean/grh_show_term/src/Main': 'import Mathlib',
  };
  for (const [name, source] of Object.entries(sources)) {
    const path = join(root, 'lean', name + '.lean');
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, source + '\ntheorem demo : True := trivial\n');
  }
  const input = { plain: ['Mathlib'], light: ['Conjectures.Demo.Leaf'], heavy: ['Conjectures.Demo.Parent'],
    direct: ['Main'], missing: ['Conjectures.Demo.Absent'], unreadable: null };
  const script = fileURLToPath(new URL('../jenkins/dispatch-weights.mjs', import.meta.url));
  const result = spawnSync(process.execPath, [script, root], { input: JSON.stringify(input), encoding: 'utf8' });
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(JSON.parse(result.stdout), { plain: 1, light: 1, heavy: 3, direct: 3, missing: 3, unreadable: 3 });
});
