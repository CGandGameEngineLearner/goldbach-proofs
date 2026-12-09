# Replaying the signed-residue and seventeen-point occupancy lemmas

`Erdos963AdjacentClasses.lean` imports only `ShortRelationTransfer`. It proves that seven points of residue $r\\bmod16$ and the specified affine quadruples from the hexagon of residue $3r\\bmod16$ contain an actual six-element mathlib `AddDissociated` finset. The theorem `adjacent_six_finset` encodes the seven first-class points by their minimum and six distinct positive gaps. The same file proves `adjacent_progressions` for the four specified triple pairs in the common-step six- and seven-term progressions. The final theorems `seventeen_profiles` and `adjacent_splits` verify the seven cyclic occupancy profiles and three possible binary splits under the numerical inequalities established in the mathematical proof.

Place the two implementation modules and the audit file in `research/reference-proofs/erdos-963/`. From `lean/` in the repository with its pinned Lean 4.36.0 and Mathlib, run the three files in dependency order. The temporary directory receives only the generated `.olean` files.

```sh
proof_objects=$(mktemp -d)
lake env sh -eu -c '
  out=$1
  refs=../research/reference-proofs/erdos-963
  export LEAN_PATH="$out:$LEAN_PATH"
  for name in ShortRelationTransfer Erdos963AdjacentClasses AuditErdos963AdjacentClasses
  do
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$refs" \
      -o "$out/$name.olean" "$refs/$name.lean"
  done
' sh "$proof_objects"
```

`AuditErdos963AdjacentClasses.lean` imports the bundled module on its own. It checks the exact cardinality-six `AddDissociated` conclusion, exercises the concrete progressions starting at 1 and 3 with step 16, tests the $(0,3,7,7)$ occupancy pattern, and prints the axioms of ten exported lemmas. The independent proof of the global seventeen-odd theorem also uses the binary splitting, common-three-sum, and reverse-direction six-versus-seven arguments in the companion mathematical notes.

| Source | SHA-256 |
| --- | --- |
| `ShortRelationTransfer.lean` | `3050a770f389c89cb33ed4478de9a6100cb487ddd908b0d234f56316c983721a` |
| `Erdos963AdjacentClasses.lean` | `99c0db50fc2416ddb98cd7fa85811389658e1453d21c575c1abb4118618395f7` |
| `AuditErdos963AdjacentClasses.lean` | `90c2c3feed950e6bb656dee2614c21db19c0afeaa4f3d98eccec3380a988a2d2` |
