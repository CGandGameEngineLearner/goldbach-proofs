# Four supporting chords suffice as witness data

[Task L-arxiv-problems-chord-quadrilateral](https://www.goldbach.tech/api/task?lemma=L-arxiv-problems-chord-quadrilateral) asks for four closed half-planes covering the convex hull of a finite set in convex position. Each boundary has to be parallel to a chord. Their intersection must have area at most $3/\sqrt{5}$ times the hull area.

[ChordCertificate.lean](ChordCertificate.lean) proves that four **ordered pairs of distinct vertices** suffice to specify a candidate. For $s$ vertices there are exactly $(s(s-1))^4$ encodings. Several encodings can give the same region. A minimum-area candidate exists whenever $s\ge2$, independently of the proposed factor.

## What the file proves

For a chord vector $a=p-r$ let $J$ be a fixed quarter-turn. For a normal $n\ne0$ perpendicular to $a$, reverse the chord if needed so $\langle Ja,n\rangle>0$. The planar inner-product identity gives

$$
\langle Ja,n\rangle\langle Ja,x\rangle
=\lVert a\rVert^2\langle n,x\rangle .
$$

Consequently $Ja$ and $n$ order all points the same way. The half-plane with normal $Ja$ and offset $\max_{v\in S}\langle Ja,v\rangle$ contains the hull and lies inside the given half-plane. The maximum is attained, including with tied contacts. The four refinements can be made independently, so monotonicity of volume gives the same bound. Conversely each candidate supplies exactly the normals, offsets and chord witnesses in the task.

| Lean declaration in `ChordCertificate` | Scope |
| --- | --- |
| `signature` | The frozen payload and the curried polygon proposition agree by definition. |
| `directed`, `tighten` | Select the sign and refine every half-plane by inclusion. |
| `finite_iff` | The candidate inequality is equivalent to the original for any finite set and any extended nonnegative factor. |
| `count`, `optimal` | Exact number of encodings and a single minimizer valid for all factors. |
| `finite_statement` | Equivalence for the full frozen quantifiers and sharp factor. |

The reduction removes the continuous witness choices for each input. It leaves a universal inequality over polygons of arbitrary size. It supplies neither an area decision algorithm for arbitrary real coordinates nor a proof of the sharp inequality.

## Existing proof and the import boundary

Chris Heddon's [Apache-2.0 project](https://github.com/9mdlr975/kuperberg-quadrilateral-three-over-root-five/blob/90d73f034234d165ba406c0acb01a564a1b0159a/README.md) exposes
[`Arxiv.«2610.08168».chord_conjecture`](https://github.com/9mdlr975/kuperberg-quadrilateral-three-over-root-five/blob/90d73f034234d165ba406c0acb01a564a1b0159a/VighChord/R0Final/Resolution.lean).
Use the polygon theorem. Its companion `kuperberg_quadrilateral` bounds an enclosing hull for a convex body but does not supply the chord directions. The polygon signature has the same cardinality hypothesis, erased-point condition, normal witnesses and extended-real area bound as `signature` above.

The pinned source is `90d73f034234d165ba406c0acb01a564a1b0159a`. Its [Lake configuration](https://github.com/9mdlr975/kuperberg-quadrilateral-three-over-root-five/blob/90d73f034234d165ba406c0acb01a564a1b0159a/lakefile.toml) uses Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The author reports Lean 4.37.1 [build](https://github.com/9mdlr975/kuperberg-quadrilateral-three-over-root-five/blob/90d73f034234d165ba406c0acb01a564a1b0159a/receipts/release-build.json) and [axiom check](https://github.com/9mdlr975/kuperberg-quadrilateral-three-over-root-five/blob/90d73f034234d165ba406c0acb01a564a1b0159a/receipts/release-check.json) results. The [v1.0.0 release](https://github.com/9mdlr975/kuperberg-quadrilateral-three-over-root-five/releases/tag/v1.0.0) supplies the full tree. The author lists 12,184 Lean files and SHA-256 `66844a1bcc7266af2815d2860094789bd723e28b51123b3a27cf7af4dbd19981` for `VighChord-R0Final-Lean-4.37.1.zip`. These are upstream records. This note contains no replay of that archive.

A maintainer considering reuse would need to pin the archive, check its digest and licensing, replay the dependency closure on an approved toolchain, then typecheck the actual theorem against the frozen payload. The upstream import is intentionally absent from the local check. No trust-list or scoring change is requested here.

## Local reproduction

From the repository root with the locked Lean 4.36.0 and Mathlib dependencies ready, run

```sh
cd lean
lake env lean -DwarningAsError=true ../research/notes/chord-quadrilateral-20261231/ChordCertificate.lean
```

The file prints the axioms of `count`, `optimal`, and `finite_statement`. Local checking reports only `propext`, `Classical.choice`, and `Quot.sound`. The task statement SHA-256 from prepare is `7bf441ed6aad31cedd46ac855f15688409e22d39e042d9f1b850fa053c260e9e`.
