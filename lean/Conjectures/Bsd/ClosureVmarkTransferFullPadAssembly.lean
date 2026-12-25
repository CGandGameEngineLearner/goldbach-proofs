import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferFullPadAssembly : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {K : ℝ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q t 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws (q.shift B) s ((B.restr (t \ s)).detP) → Conjectures.Bsd.RadcomMegaC04C06.pktPriceBound (q.shift B) s ((B.restr (t \ s)).detP) K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull (q.shift B) s ((B.restr (t \ s)).detP) K) := by
  intro W _ P _ E q s t K B hst hB h hlaws hpb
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
  exact ⟨⟨hlaws, fun hA hv => h.reg (addvalid hA) (rowmono hv)⟩,
    h.K_nonneg, hpb⟩
