import Mathlib

theorem Conjectures.GeneralizedRamanujan.WildTraceAverage : (by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G] (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (σ : G →* RingAut K) [DistribMulAction G V], (∀ (g : G) (a : K) (x : V), g • (a • x) = σ g a • (g • x)) → ∀ (a : K) (c : G → V), (∑ g, σ g a) = 1 → (∀ g h, c (g*h)=c g + g • (c h)) → let v := ∑ g, σ g a • c g; ∀ h, c h = v - h • v) := by
  intro G _ _ K _ V _ _ σ _ hσ a c ha hc v h
  apply eq_sub_iff_add_eq.mpr
  change c h + h • (∑ g, σ g a • c g) = ∑ g, σ g a • c g
  rw [Finset.smul_sum]
  calc
    _ = ∑ g, σ (h*g) a • c (h*g) := by
      have ht : (∑ g, σ (h*g) a) = 1 :=
        (Equiv.sum_comp (Equiv.mulLeft h) (fun g => σ g a)).trans ha
      simp_rw [hc h, smul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ht, one_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      rw [hσ, map_mul]
      rfl
    _ = _ := Equiv.sum_comp (Equiv.mulLeft h) (fun g => σ g a • c g)
