import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferPrtestValidShift : (∀ {E : Conjectures.Bsd.SeedEcTower.Curve} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ} {r : Conjectures.Bsd.RadcomMegaC04C06.PRTest E}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal B → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → (B + A).PosDefOn t) → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + A) t v = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A s v) → Conjectures.Bsd.RadcomMegaC04C06.PRTestValid r s → Conjectures.Bsd.RadcomMegaC04C06.PRTestValid (match r with | Conjectures.Bsd.RadcomMegaC04C06.PRTest.grid g => Conjectures.Bsd.RadcomMegaC04C06.PRTest.grid {g with A := B + g.A} | Conjectures.Bsd.RadcomMegaC04C06.PRTest.db d => Conjectures.Bsd.RadcomMegaC04C06.PRTest.db {d with A := B + d.A}) t) := by
  intro E s t B r hst hB hBdiag hpd hspan hr
  have addvalid : ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid (B + A) := by
    intro A hA
    refine ⟨⟨fun i j nz => ?_, fun i j nz => ?_⟩,
      fun i j => add_mem (hB.2 i j) (hA.2 i j)⟩
    · by_cases e : B i j = 0
      · have : A i j ≠ 0 := by
          intro e'; apply nz; simp [e, e']
        exact hst (hA.1.1 this)
      · exact (Finset.mem_sdiff.mp (hB.1.1 e)).1
    · by_cases e : B i j = 0
      · have : A i j ≠ 0 := by
          intro e'; apply nz; simp [e, e']
        exact hst (hA.1.2 this)
      · exact (Finset.mem_sdiff.mp (hB.1.2 e)).1
  have rowmono : ∀ {v : Conjectures.Bsd.SeedC03.QRow ℕ}, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v →
      Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v := by
    intro v hv
    cases hv with
    | axis hi => exact .axis (hst hi)
    | pair hi hj hne hz => exact .pair (hst hi) (hst hj) hne hz
  cases r with
  | grid g =>
    refine ⟨addvalid hr.valid, hpd hr.valid hr.pd,
      fun i hi => rowmono (hr.row i hi), ?_, hr.pos⟩
    rcases hr.shape with hcard | ⟨hdiag, f, hmaps, hinj, heq⟩
    · exact Or.inl hcard
    · refine Or.inr ⟨?_, f, ?_, hinj, heq⟩
      · intro i j hij
        show B i j + g.A i j = 0
        rw [hBdiag hij, hdiag hij, add_zero]
      · intro i hi
        exact Finset.mem_coe.mpr (hst (Finset.mem_coe.mp (hmaps hi)))
  | db d =>
    refine ⟨addvalid hr.valid, hpd hr.valid hr.pd, rowmono hr.row,
      hr.pos, hr.rat, ?_, hr.allowed⟩
    show Conjectures.Bsd.RadcomMegaC04C06.DiagValid d.B (Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + d.A) t d.v) d.c d.u d.t
      d.anchors d.d
    rw [hspan hr.valid hr.pd hr.row]
    exact hr.diag
