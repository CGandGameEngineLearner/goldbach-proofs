import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V037

/- The projective coefficient estimate uses the Vieta inequality of
MerelAllDimensions.M026 and primitive normalization of M028 (Goldbach archive,
closure 6577758da27c, adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Alpöge et al., Copyright 2026 Anthropic, PBC, Apache-2.0). We keep the exact archimedean
factor 2 per conjugate and never replace the absolute height by a relative bound. -/
open Polynomial NumberField Module Real

namespace SharpRootBox

theorem vieta {K : Type} [Field K] [NumberField K] (x : K) (m : ℕ) :
    absLogHeight (fun j : Fin m => (minpoly ℚ x).coeff j) ≤
      (finrank ℚ K : ℝ) * (log 2 + absLogHeight₁ x) := by
  classical
  let T := (minpoly ℚ x).aroots (AlgebraicClosure ℚ)
  have splitting : (∏ y : T, (X - C y.1)) =
      (minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ)) := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic
      ((minpoly.monic (IsIntegral.of_finite ℚ x)).map _)]
    exact congrArg Multiset.prod (T.map_univ (fun y => X - C y))
  have same (r : T) : absLogHeight₁ r.1 = absLogHeight₁ x := by
    have hr : r.1 ∈ (minpoly ℚ x).rootSet (AlgebraicClosure ℚ) :=
      mem_rootSet.mpr (mem_aroots.mp (Multiset.coe_mem (x := r)))
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hr
    obtain ⟨σ,hσ⟩ := hr
    rw [← hσ]
    exact absLogHeight₁_map σ x
  apply le_trans (absLogHeight_le_affineAbsLogHeight _)
  apply le_trans (b := ((minpoly ℚ x).natDegree : ℝ) * (log 2 + absLogHeight₁ x))
  · have h := affineAbsLogHeight_coeff_prod_X_sub_C_le (N := m) fun r : T => r.1
    rw [splitting] at h
    simp only [coeff_map, affineAbsLogHeight_map, same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_add] at h
    simpa [T, IsAlgClosed.card_roots_eq_natDegree] using h
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast minpoly.natDegree_le x)
      (add_nonneg (log_nonneg (by norm_num)) (absLogHeight₁_nonneg _))

end SharpRootBox

theorem Conjectures.CenterManuscripts.HighHeightAnnihilator : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let roots := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) => ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree ≤ n ∧ (∀ j, (f.coeff j).natAbs ≤ n) ∧ Polynomial.aeval x f = 0; ∀ (K : Type) [Field K] [NumberField K] (x : K) (b : ℤ), NumberField.absLogHeight₁ x ≤ (b : ℝ) → let d := Module.finrank ℚ K; let L := max 1 b.toNat; roots x (2^d * 3^(d*L))) := by
  classical
  intro A P pol valid val Z roots K _ _ x b hx d L
  obtain ⟨f, hf, hdeg, c, hc, he⟩ :=
    exists_isPrimitive_eq_C_mul (minpoly.ne_zero_of_finite ℚ x)
  have hd : f.natDegree ≤ d := hdeg.trans_le (minpoly.natDegree_le x)
  refine ⟨f,hf.ne_zero,hd.trans ?_,?_,?_⟩
  · exact (Nat.lt_two_pow_self (n := d)).le.trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  · intro i
    have hcf (j : ℕ) : (minpoly ℚ x).coeff j = c * (f.coeff j : ℚ) := by simp [he]
    have hL : absLogHeight₁ x ≤ L := hx.trans (by exact_mod_cast
      (show b ≤ (L : ℤ) by omega))
    rify
    calc
      _ ≤ exp (absLogHeight fun j : Fin (f.natDegree + 1) => (minpoly ℚ x).coeff j) := by
        simpa only [hcf,absLogHeight_const_mul _ hc] using hf.abs_coeff_le_exp_absLogHeight i
      _ ≤ exp ((d : ℝ) * (log 2 + L)) :=
        exp_le_exp.mpr ((SharpRootBox.vieta x _).trans
          (mul_le_mul_of_nonneg_left (by gcongr) (by positivity)))
      _ = (2 : ℝ)^d * exp 1 ^ (d*L) := by
        rw [mul_add, exp_add, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2),
          ← exp_nat_mul, mul_one, Nat.cast_mul]
      _ ≤ _ := by gcongr; linarith [exp_one_lt_d9]
  · simpa [he, hc, -algebraMap_int_eq] using minpoly.aeval ℚ x
