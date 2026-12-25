import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferWallShift : ∀ {C : Conjectures.Bsd.SeedC03.Sheet} {J : Type} {W : Conjectures.Bsd.SeedC04.WallRep C J} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid B → W.Laws (Conjectures.Bsd.SeedC04.WallDom.rat t) → W.Cover (Conjectures.Bsd.SeedC04.WallDom.rat t) → (W.shift B).Laws (Conjectures.Bsd.SeedC04.WallDom.rat s) ∧ (W.shift B).Cover (Conjectures.Bsd.SeedC04.WallDom.rat s) := by
  intro C J W s t B st hB hL hC
  have validBA : ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ},
      (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid (B + A) := by
    intro A hA
    have hit : ∀ (i j : ℕ), (B + A).mat i j ≠ 0 → A.mat i j ≠ 0 ∨ B.mat i j ≠ 0 := by
      intro i j e
      by_contra! z
      change B.mat i j + A.mat i j ≠ 0 at e
      simp [z.1, z.2] at e
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j e
      rcases hit i j e with ha | hb
      · exact st (hA.1.1 ha)
      · exact Finset.sdiff_subset (hB.1.1 hb)
    · intro i j e
      rcases hit i j e with ha | hb
      · exact st (hA.1.2 ha)
      · exact Finset.sdiff_subset (hB.1.2 hb)
    · intro i j
      exact add_mem (hB.2 i j) (hA.2 i j)
  have stepBig : ∀ {p : Conjectures.Bsd.SeedC04.Wall J},
      (Conjectures.Bsd.SeedC04.WallDom.rat s).Step p →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Step p := by
    intro p hp
    exact ⟨⟨fun i j e => st (hp.ray.1 e), hp.ray.2⟩, hp.scalar, hp.nonneg⟩
  constructor
  · constructor
    · intro A p hA hp
      simpa only [Conjectures.Bsd.SeedC04.WallRep.shift, add_assoc] using
        hL.on (validBA hA) (stepBig hp)
    · intro A p hA hp hz
      simpa only [Conjectures.Bsd.SeedC04.WallRep.shift] using
        hL.zero (validBA hA) (stepBig hp) hz
    · intro A p q hA hp hq hpq
      simpa only [Conjectures.Bsd.SeedC04.WallRep.shift, add_assoc] using
        hL.add (validBA hA) (stepBig hp) (stepBig hq) hpq
    · intro A p q hA hp hq
      simpa only [Conjectures.Bsd.SeedC04.WallRep.shift, add_assoc] using
        hL.comm (validBA hA) (stepBig hp) (stepBig hq)
  · intro A p q hA hp hq hAlt hne
    simpa only [Conjectures.Bsd.SeedC04.WallRep.shift, add_assoc] using
      hC (validBA hA) (stepBig hp) (stepBig hq) hAlt hne
