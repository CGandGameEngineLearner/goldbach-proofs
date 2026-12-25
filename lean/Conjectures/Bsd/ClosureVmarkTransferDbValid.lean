import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferDbValid : (∀ {E : Conjectures.Bsd.SeedEcTower.Curve} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ} {r : Conjectures.Bsd.RadcomMegaC04C06.DBTest E}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → (B + A).PosDefOn t) → Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + r.A) t r.v = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan r.A s r.v → Conjectures.Bsd.RadcomMegaC04C06.DBTestValid r s → Conjectures.Bsd.RadcomMegaC04C06.DBTestValid {r with A := B + r.A} t) := by
  intro E s t B r hst hB hpd hspan hr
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
  refine ⟨addvalid hr.valid, hpd hr.valid hr.pd, rowmono hr.row,
    hr.pos, hr.rat, ?_, hr.allowed⟩
  show Conjectures.Bsd.RadcomMegaC04C06.DiagValid r.B (Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + r.A) t r.v) r.c r.u r.t
    r.anchors r.d
  rw [hspan]
  exact hr.diag
