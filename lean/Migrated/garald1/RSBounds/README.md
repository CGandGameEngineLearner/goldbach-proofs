# RSBounds / Moebius003 vendored closure

This directory vendors the Lean 4.36-compatible closure needed for

```lean
RSBounds.Moebius003.Complete
RSBoundsPort.CoprimeMoebiusLogBound
```

Upstream source: `https://github.com/Garald1/RSBounds`
Port branch: `fuck-tecent/RSBounds:port/mathlib-4.36`
Ported commit: `cd72e23b7710ea7d14bd766455dbe2392e3bfce7`

The upstream root still pins Lean 4.35 / Mathlib `56a005855e`; this copy is built
against the repository's Lean 4.36 / Mathlib `fc4f59e5` pins.

## Scope

Included:

- the import closure of `RSBounds.Moebius003.Complete`;
- `MoebiusCert`;
- the required `vendor/rh100` modules;
- `RSBoundsPort.CoprimeMoebiusLogBound` and `RSBoundsPort.GRHDischarge`.

Excluded:

- the Helfgott appendix files (`HelfgottAppA/EtaPlusSup`, `HelfgottB6/Expand`);
- upstream comparator/challenge files;
- upstream build logs and generated artifacts.

`PORTING.md` is the upstream porting note. `PORT_HARNESS.md` is the upstream
discharge-harness note; the two port modules are kept here as `RSBoundsPort/`.

## Build

From this directory:

```sh
lake exe cache get
lake build RSBounds.Moebius003.Complete
lake build RSBoundsPort.CoprimeMoebiusLogBound
```

The second target uses `Main` from the migrated GRH package and
`TernaryGoldbach.Prelim.LiouvilleBound` from the migrated calr3 package.

## Trusted-import note

This is the vendored source layout proposed in
`CGandGameEngineLearner/goldbach-proofs#8507`. Root `lean/lakefile.toml` and
the Jenkins trusted-source manifest still need the corresponding allow-list
entries before a proof file can import these modules.

## Closure size

The vendored Lean closure is 2,334 files / about 36.7 MB of source.  It contains
`RSBounds.Moebius003.Complete`, `MoebiusCert`, the required `vendor/rh100`
modules, and the two `RSBoundsPort` modules.  The Helfgott appendix files are
not included.

## Proposed repository wiring

1. Root `lean/lakefile.toml`:

   ```toml
   [[require]]
   name = "RSBounds"
   path = "Migrated/garald1/RSBounds"
   ```

   This exposes `RSBoundsPort.CoprimeMoebiusLogBound` to proof files without
   putting the closure in the single proof file.

2. `deploy/jenkins/verdict_manifest.py`:

   - add `RS_SRC = "Migrated/garald1/RSBounds"`;
   - add an `RS_MODULE` regex covering `RSBounds.*`, `MoebiusCert.*`, and
     `RSBoundsPort.*`;
   - extend `MODULE` and `trusted_source` to route those modules to `RS_SRC`.

3. `deploy/jenkins/{prepare_proof,merge_proofs,warm_proof_cache,kernel_replay_cache}.py`:

   - apply the same `RS_SRC` / `RS_MODULE` routing as the existing GRH branch;
   - keep the GRH and RSBounds closures in separate pinned-source groups.

4. Decide the public import name.  The draft candidate is:

   ```lean
   import RSBoundsPort.CoprimeMoebiusLogBound
   ```

   with the theorem

   ```lean
   CoprimeMoebiusDischarge.coprimeMoebiusLogBound
   ```

5. Decide whether the vendored package should be a root `require`/`lean_lib` or
   only an Adapter dependency.  The draft PR wires the Adapter; the root wiring
   is the part that needs maintainer approval because it changes the proof
   import surface and Jenkins trusted-source rules.
