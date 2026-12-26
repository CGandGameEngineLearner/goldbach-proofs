import Mathlib

/-- Vol.4 S5 / C3 generic temperedness (manuscript 04-temperedness/paper.md#L242):
the simultaneous generalized-eigencondition solution space at the two legs
`(A, a)` and `(B, b)` (of orders `m`, `n`), namely
`ker ((A - a·1)^m) ⊓ ker ((B - b·1)^n)`, is invariant under every
translation difference `T - z·1` where `T` commutes with both `A` and `B`.
No semisimplicity of the two legs is assumed. -/
theorem Conjectures.GeneralizedRamanujan.TwoLegSpace : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (A B : Module.End ℂ V) (a b : ℂ) (m n : ℕ), ∃ U : Submodule ℂ V, (∀ v, (v ∈ U ↔ ((A-a • 1)^m) v=0 ∧ ((B-b • 1)^n) v=0)) ∧ ∀ T : Module.End ℂ V, Commute T A → Commute T B → ∀ z : ℂ, ∀ v ∈ U, (T-z • 1) v ∈ U) := by
  classical
  intro V _ _ A B a b m n
  -- every operator commutes with the scalars `c • 1`
  have hscalar : ∀ (T : Module.End ℂ V) (c : ℂ), Commute T (c • 1) := by
    intro T c
    show T * (c • 1) = (c • 1) * T
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
  -- one-leg preservation of the generalized kernel
  have aux : ∀ (f T : Module.End ℂ V), Commute T f → ∀ (z : ℂ) (w : V),
      f w = 0 → f ((T - z • 1) w) = 0 := by
    intro f T hf z w hw
    have h1 : f * (T - z • 1) = T * f - z • f := by
      rw [mul_sub, hf.symm.eq, Algebra.mul_smul_comm, mul_one]
    calc f ((T - z • 1) w) = (f * (T - z • 1)) w := rfl
      _ = (T * f - z • f) w := by rw [h1]
      _ = 0 := by
        simp [LinearMap.sub_apply, LinearMap.smul_apply, hw]
  refine ⟨LinearMap.ker ((A - a • 1) ^ m) ⊓ LinearMap.ker ((B - b • 1) ^ n), ?_, ?_⟩
  · intro v
    simp [Submodule.mem_inf, LinearMap.mem_ker]
  · intro T hTA hTB z v hv
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hv ⊢
    exact ⟨aux _ T ((hTA.sub_right (hscalar T a)).pow_right m) z v hv.1,
      aux _ T ((hTB.sub_right (hscalar T b)).pow_right n) z v hv.2⟩
