import Mathlib

/- Manuscript: EDGE-Public papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L242
   (Volume 4, S5: shifting along a direction of positive slope, preserving the value of a
   functional vanishing on the direction; used for the C3 generic temperedness step). -/

theorem Conjectures.GeneralizedRamanujan.LeviConeShift : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (I : Type) [Fintype I] (r : I → V →ₗ[ℝ] ℝ) (l : V →ₗ[ℝ] ℝ) (v u : V), (∀ i, 0 < r i u) → l u=0 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (∀ i, 0 < r i (v+(n:ℝ) • u)) ∧ l (v+(n:ℝ) • u)=l v) := by
  classical
  intro V _ _ I _ r l v u hu hl
  have hstep : ∀ i : I, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < r i (v + (n : ℝ) • u) := by
    intro i
    have hi : 0 < r i u := hu i
    obtain ⟨N, hN⟩ := exists_nat_gt (-(r i v) / (r i u))
    refine ⟨N, fun n hn => ?_⟩
    have hnr : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgt : -(r i v) / (r i u) < (n : ℝ) := lt_of_lt_of_le hN hnr
    have hmul : -(r i v) < (n : ℝ) * r i u := by
      rw [div_lt_iff₀ hi] at hgt
      linarith
    have hmap : r i (v + (n : ℝ) • u) = r i v + (n : ℝ) * r i u := by
      rw [map_add, map_smul, smul_eq_mul]
    rw [hmap]
    linarith
  choose Nf hNf using hstep
  refine ⟨Finset.univ.sup Nf, ?_⟩
  intro n hn
  constructor
  · intro i
    exact hNf i n (le_trans (Finset.le_sup (Finset.mem_univ i)) hn)
  · rw [map_add, map_smul, hl, smul_zero, add_zero]
