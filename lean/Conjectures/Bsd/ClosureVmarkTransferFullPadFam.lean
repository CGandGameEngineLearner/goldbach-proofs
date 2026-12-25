import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferFullPadFam : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal B → Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws q t 1 → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → (B + A).PosDefOn t) → ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal A → (∀ i ∈ s, Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + A) t (Conjectures.Bsd.SeedC03.QMat.unitRow i) = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A s (Conjectures.Bsd.SeedC03.QMat.unitRow i)) → ∀ (Bx : Conjectures.Bsd.SeedC04.Box) (w : ℝ), Conjectures.Bsd.RadcomMegaC04C06.IsFanFam ⊥ (Conjectures.Bsd.RadcomMegaC04C06.pktGS (q.shift B) A Bx w).full s (fun i => Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A s (Conjectures.Bsd.SeedC03.QMat.unitRow i)) (fun i => Conjectures.Bsd.RadcomMegaC04C06.pktAxes (q.shift B) A i Bx w)) := by
  intro W _ P _ E q s t B hst hB hBdiag h hpd A hA hpdA hdiag hspan Bx w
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
  have diagadd : Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal (B + A) := by
    intro i j hij
    show B i j + A i j = 0
    rw [hBdiag hij, hdiag hij, add_zero]
  have hf := h.fam (addvalid hA) (hpd hA hpdA) diagadd Bx w
  refine ⟨hf.le, fun hi => ?_, fun hi hj hne => ?_⟩
  · rw [← hspan _ (Finset.mem_coe.mp hi)]
    exact hf.fan (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hi)))
  · rw [← hspan _ (Finset.mem_coe.mp hi)]
    exact hf.stable (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hi)))
      (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hj))) hne
