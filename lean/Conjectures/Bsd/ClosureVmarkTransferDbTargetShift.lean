import Conjectures.Bsd.ClosureLowerSweetSpotV1

/-!
# `DBTestTarget` shift transform under a target `detP` / span identification

`DBTestTarget r s` is the real-valued target
`(r.A.restr s).detP * r.B.mass * r.c * diagFrac r.B (hmatSpan r.A s r.v) ...`.
Replacing the matrix `A` by `B + A` and the axis set by `t`, the target splits
multiplicatively as `(B.restr (t \ s)).detP * DBTestTarget d s` as soon as:

* the target `detP` factors as `((B + A).restr t).detP = (B.restr (t \ s)).detP * (A.restr s).detP`,
* the Hermitian span agrees: `hmatSpan (B + A) t v = hmatSpan A s v`.

Everything else (`Box` data `B.mass`, `c`, `diagFrac` inputs) is unchanged by the
record update `{d with A := B + d.A}`, so the claim is pure arithmetic rewriting.

Source: `goldbach-proofs` task `L-bsd-closure-vmark-transfer-db-target-shift`
supporting the `db` half of `Full.pad priceBound` in
`L-bsd-closure-vmark-transfer-lift`.
-/

theorem Conjectures.Bsd.ClosureVmarkTransferDbTargetShift :
    ∀ {E : Conjectures.Bsd.SeedEcTower.Curve} {s t : Finset ℕ}
      {B : Conjectures.Bsd.SeedC03.HMat ℕ}
      (d : Conjectures.Bsd.RadcomMegaC04C06.DBTest E),
      ((B + d.A).restr t).detP = (B.restr (t \ s)).detP * (d.A.restr s).detP →
      Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + d.A) t d.v =
        Conjectures.Bsd.RadcomMegaC04C06.hmatSpan d.A s d.v →
      Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget {d with A := B + d.A} t =
        (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget d s := by
  intro E s t B d hdet hspan
  show ((B + d.A).restr t).detP * d.B.mass * d.c *
      Conjectures.Bsd.RadcomMegaC04C06.diagFrac d.B
        (Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + d.A) t d.v)
        d.c d.u d.t d.anchors d.d =
    (B.restr (t \ s)).detP * ((d.A.restr s).detP * d.B.mass * d.c *
      Conjectures.Bsd.RadcomMegaC04C06.diagFrac d.B
        (Conjectures.Bsd.RadcomMegaC04C06.hmatSpan d.A s d.v)
        d.c d.u d.t d.anchors d.d)
  rw [hspan, hdet]
  ring
