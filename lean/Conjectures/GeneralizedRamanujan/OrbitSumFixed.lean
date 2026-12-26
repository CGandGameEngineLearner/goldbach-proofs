import Mathlib

theorem Conjectures.GeneralizedRamanujan.OrbitSumFixed : (by
  classical
  exact ∀ (G : Type) [Group G] (I : Type) [Fintype I] [MulAction G I] (V : Type) [AddCommGroup V] [DistribMulAction G V] (a : I → V), (∀ (g : G) i, a (g • i)=g • a i) → ∀ (i : I) (h : G), h • (∑ j ∈ (MulAction.orbit G i).toFinset, a j)=∑ j ∈ (MulAction.orbit G i).toFinset, a j) := by
  classical
  intro G _ I _ _ V _ _ a ha i h
  rw [Finset.smul_sum]
  refine Finset.sum_bij (fun j _ => h • j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Set.mem_toFinset] at hj ⊢
    obtain ⟨g, rfl⟩ := hj
    exact ⟨h * g, mul_smul h g i⟩
  · intro j₁ _ j₂ _ heq
    have := congrArg (h⁻¹ • ·) heq
    simpa [inv_smul_smul] using this
  · intro j hj
    refine ⟨h⁻¹ • j, ?_, smul_inv_smul h j⟩
    rw [Set.mem_toFinset] at hj ⊢
    obtain ⟨g, rfl⟩ := hj
    exact ⟨h⁻¹ * g, mul_smul h⁻¹ g i⟩
  · intro j _
    exact (ha h j).symm
