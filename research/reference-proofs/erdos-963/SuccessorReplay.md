# Replaying the successor bounds for Erdős 963

The input `Classes W S Z r` consists of finite integer sets, with (S,Z\subseteq W), and stipulates that (W) contains no six-element `AddDissociated` subset. Its base class has residue (r\pmod {16}) and its successor has residue (3r\pmod {16}), with (r) a unit modulo 16.

- `successor_value` proves that one opposite representative (y\equiv9r\pmod {16}) confines every successor (z) to the four triple sums of any affinely dissociated base quadruple (D), or to (-\sum D-y). `single_opposite_card_le_four` deduces the bound four as soon as there are five base points.
- `successors_are_common` puts every successor in the common-triple intersection of the base class when there are at least two opposite representatives. At five base points this gives at most three successors. At six or more it forces the successor class to be empty.
- `exists_binary_successor_partition` starts with any base class (A) with at least two points. It constructs two nonempty disjoint fibers (X,Y) with union (A), and a disjoint partition (Z=U\cup V) of the successor class with (U\subseteq K(X)), (V\subseteq K(Y)). The larger fiber is named (X). When both fibers have at least five points, (|Z|\le 3\mathbf 1_{|X|=5}+3\mathbf 1_{|Y|=5}).

`IntegerBinaryFibers.lean` supplies the partition without any dissociation hypothesis. For (u\in A), take the nonzero gcd (g) of all differences (x-u). At least one quotient ((x-u)/g) is odd. Thus the residues (u,u+g\pmod {2g}) partition (A) into two nonempty classes. In the successor theorem, the two coarse residue classes first force the sum of the five base coefficients plus three times the successor coefficient to vanish. Reduction modulo (2g) then confines any successor outside (3u+g\pmod {2g}) to the common triple sums of the first fiber. Interchanging the two fibers handles all remaining successors.

For a clean replay, place these files with the reference proofs in `research/reference-proofs/erdos-963/`. Start in the repository's `lean/` directory with the pinned Lean 4.36.0 and Mathlib. The final audit restates the results on the original finite sets and prints their axioms.

```sh
proof_objects=$(mktemp -d)
lake env sh -eu -c '
  out=$1
  refs=../research/reference-proofs/erdos-963
  export LEAN_PATH="$out:$LEAN_PATH"
  for name in ShortRelationTransfer Erdos963AdjacentClasses CommonTripleIntersections \
    IntegerBinaryFibers SuccessorRepresentation SingleOppositeBound \
    Erdos963SuccessorBounds AuditErdos963SuccessorBounds
  do
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$refs" \
      -o "$out/$name.olean" "$refs/$name.lean"
  done
' sh "$proof_objects"
```

| Source | SHA-256 |
| --- | --- |
| `IntegerBinaryFibers.lean` | `4f00ebd1c8601b99c0e90693e06d2c1a8d04c4aa90b5d437309e1892cfaa639d` |
| `SuccessorRepresentation.lean` | `8ed6b7cd81151075a602596cce5a2b8eb12eb8a0695f1c21565b6bd5b5646e7e` |
| `Erdos963SuccessorBounds.lean` | `0517fb9cda3f2771db9ba0dfad045bf2e9a2e389cde72fd55d7c37062c371e6c` |
| `AuditErdos963SuccessorBounds.lean` | `f33375b9036c66f542399d90e7e28475450a0a3532e8519c8ed90df9d6c29c52` |
