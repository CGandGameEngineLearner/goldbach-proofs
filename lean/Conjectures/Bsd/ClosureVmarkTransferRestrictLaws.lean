import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferRestrictLaws : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ}, s ⊆ t → Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws q t 1 → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → A.PosDefOn t) → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A t v = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A s v) → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → (A.restr t).detP = (A.restr s).detP) → Conjectures.Bsd.RadcomMegaC04C06.PacketRFLaws q s 1) := by
  intro W _ P _ E q s t hst h hpd hspan hdet
  letI : (Conjectures.Bsd.RadcomC06Faithful.R W P).Length := (Conjectures.Bsd.RadcomC06Faithful.rpack W P).length
  have validmono : ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid A := by
    intro A hA
    exact ⟨⟨fun i j nz => hst (hA.1.1 nz), fun i j nz => hst (hA.1.2 nz)⟩,
      hA.2⟩
  have rowmono : ∀ {v : Conjectures.Bsd.SeedC03.QRow ℕ}, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v →
      Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v := by
    intro v hv
    cases hv with
    | axis hi => exact .axis (hst hi)
    | pair hi hj hne hz => exact .pair (hst hi) (hst hj) hne hz
  have stepmono : ∀ {p : Conjectures.Bsd.SeedC04.Wall ℤ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Step p →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Step p := by
    intro p hp
    exact ⟨⟨fun i j nz => hst (hp.ray.1 nz), hp.ray.2.1, hp.ray.2.2⟩,
      hp.scalar, hp.nonneg⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro A p hA hp
      exact h.wall.laws.on (validmono hA) (stepmono hp)
    · intro A p hA hp ht
      exact h.wall.laws.zero (validmono hA) (stepmono hp) ht
    · intro A p q' hA hp hq hsame
      exact h.wall.laws.add (validmono hA) (stepmono hp) (stepmono hq) hsame
    · intro A p q' hA hp hq
      exact h.wall.laws.comm (validmono hA) (stepmono hp) (stepmono hq)
    · intro A p q' hA hp hq halt hfull
      exact h.wall.cover (validmono hA) (stepmono hp) (stepmono hq) halt hfull
    · intro A hA
      simpa only [hdet hA] using h.wall.rk (validmono hA)
  · intro A v hA hv Bx w g b
    exact h.le (validmono hA) (rowmono hv) Bx w g b
  · intro A v hA hpdA hv
    rw [← hspan hA hpdA hv]
    exact h.packet (validmono hA) (hpd hA hpdA) (rowmono hv)
  · intro A v p hA hp hv Bx w g b
    exact h.map_wall (validmono hA) (stepmono hp) (rowmono hv) Bx w g b
  · intro A v τ hA hpdA hv hτ hτ0 hle Bx w g
    rw [← hspan hA hpdA hv] at hle ⊢
    exact h.inf (validmono hA) (hpd hA hpdA) (rowmono hv) hτ hτ0 hle Bx w g
  · intro A v τ hA hpdA hv hτ hτ0 hle p d hp hd Bx w g
    rw [← hspan hA hpdA hv] at hle ⊢
    exact h.inf_spec (validmono hA) (hpd hA hpdA) (rowmono hv) hτ hτ0 hle
      hp hd Bx w g
  · intro A hA hpdA hdiag Bx w
    have hf := h.fam (validmono hA) (hpd hA hpdA) hdiag Bx w
    refine ⟨hf.le, fun hi => ?_, fun hi hj hne => ?_⟩
    · rw [← hspan hA hpdA (.axis (Finset.mem_coe.mp hi))]
      exact hf.fan (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hi)))
    · rw [← hspan hA hpdA (.axis (Finset.mem_coe.mp hi))]
      exact hf.stable (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hi)))
        (Finset.mem_coe.mpr (hst (Finset.mem_coe.mp hj))) hne
  · intro A i j z hA hpdA hdiag hi hj hne hz Bx w g g' b b' hb hb'
    exact h.pair (validmono hA) (hpd hA hpdA) hdiag (hst hi) (hst hj)
      hne hz Bx w g g' hb hb'
