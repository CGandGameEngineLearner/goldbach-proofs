# Goldbach cut 5ed010ec101a91b7d25c15f1

This source bundle accompanies task `L-goldbach-cut-5ed010ec101a91b7d25c15f1`, whose assigned module is `Conjectures.Cuts.Task5ed010ec101a91b7d25c15f1`. The replay entrypoint is [`src/GbCheckAssignedRelaxedClosure.lean`](src/GbCheckAssignedRelaxedClosure.lean). Its theorem `matchedAssignedRelaxedFrozenGoal` proves the frozen integral inequality in the literal statement immediately above it.

## Proof route

1. `GoldbachLongBoundPrefixClosure.actual_relaxed_small_common_prefix` establishes the bound for the small common-conductor prefix.
2. `GoldbachLongBoundPrefixClosure.actual_relaxed_long_energy` combines the long-range energy estimates.
3. `GoldbachRelaxedFrozenReceiver.frozen_goal_of_relaxed_long_energy` converts the energy estimates into the frozen integral inequality.
4. `matchedAssignedRelaxedFrozenGoal` checks the assembled theorem at the literal frozen type. The existing native replay reported `[propext, Classical.choice, Quot.sound]` for this theorem. [Native replay output](native-endpoint.txt)

## Reproduce from source

Use Git, Elan, Node.js 22 or later, and either `unzip` or BSD `tar`. From this directory, run:

```sh
node scripts/vendor.mjs
node scripts/verify.mjs
lake exe cache get
lake env node scripts/verify.mjs --build
```

The first command extracts 194 sources from the pinned public GitHub archives and verifies their SHA-256 digests. The second checks all 483 source digests, the frozen statement digest, and the recorded build order. Lake fetches the pinned Mathlib dependencies and cache. The final command verifies the Lean version and Git dependency revisions, rebuilds each bundled module with one Lean thread in a fresh object directory, and checks the exact three axioms at the endpoint. The Lean version is 4.36.0 and the Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. See [the dependency lock](lake-manifest.json) and [the source manifest](sources.json).

The bundled entrypoint was rechecked with Lean 4.36.0 and the existing checked module artifacts. The native command exited with code 0. The clean 483-module source rebuild remains to be run. The four entries marked `source-search` in `sources.json` have matched module names and available native artifacts. Their source-to-artifact hashes were absent from the native audit and the build manifest. Their declarations were outside the exact theorem's declaration closure.

The Goldbach automated submission limit is one Lean file of at most 2 MiB. This package supplies the modular proof for human review.

## Sources and licenses

- This bundle carries 289 local source files. The manifest records their origin, SHA-256 digest, and direct imports, along with the fetch locations of the pinned upstream sources. The copied sources retain the notices present in those files. The `local-openai-math-port` and `local-rellich-port` origins identify local sources and compatibility changes used with Lean 4.36.0.
- The 14 Goldbach community modules were verified against the public registry at Goldbach commit `a5cc6260477844cab00157f8cb5349312714a9d2`. [Source repository](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/a5cc6260477844cab00157f8cb5349312714a9d2) · [License](LICENSES/goldbach-proofs.txt)
- The OpenAI Math sources and compatibility changes use OpenAI Math commit `3344da59991ed94f9ba711217b29c1d760badfa6` as their base. [Source repository](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6) · [License](LICENSES/openai-math.txt)
- The Rellich–Kondrachov sources and compatibility changes use commit `70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23`. [Source repository](https://github.com/abenenson/rellich-kondrachov/tree/70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23) · [License](LICENSES/rellich-kondrachov.txt)
