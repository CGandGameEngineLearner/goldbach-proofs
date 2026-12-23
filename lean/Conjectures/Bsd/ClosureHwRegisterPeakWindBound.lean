import Conjectures.Goldbach.BsdClosureExportArithTests

/-!
Reference: openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), OAI/NumberTheory/RankCircuits/Assembly/Register.lean:24--85.
The finite register estimate is proved by the pointwise inequality
(j+4)^2 ≤ (j+16)(j+1) for nonnegative j and the sum of consecutive integers.
-/

open Finset

theorem Conjectures.Bsd.ClosureHwRegisterPeakWindBound : (∀ (N : ℕ), 1 ≤ N → Finset.sum (Finset.univ : Finset (Fin N)) (fun j : Fin N => (((j.val : ℝ) + 4) / (N : ℝ)) ^ 2 / ((j.val : ℝ) + 1)) ≤ (((N : ℝ) + 1) / (2 * (N : ℝ))) * (1 + 30 / (N : ℝ))) := by
  intro N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum (n : ℕ) : (∑ j ∈ range n, ((j:ℝ)+16)) =
      (n:ℝ)*((n:ℝ)+1)/2 + 15*(n:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  calc
    _ ≤ ∑ j : Fin N, ((j.val:ℝ)+16)/(N:ℝ)^2 := by
      apply sum_le_sum
      intro j _
      have hj : (0:ℝ) ≤ j.val := by positivity
      have h : ((j.val:ℝ)+4)^2 / ((j.val:ℝ)+1) ≤ (j.val:ℝ)+16 := by
        apply (div_le_iff₀ (by positivity : (0:ℝ)<(j.val:ℝ)+1)).mpr
        nlinarith
      calc
        _ = (((j.val:ℝ)+4)^2/((j.val:ℝ)+1))/(N:ℝ)^2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
    _ = (((N:ℝ)*((N:ℝ)+1)/2 + 15*(N:ℝ))/(N:ℝ)^2) := by
      rw [← sum_div, Fin.sum_univ_eq_sum_range (fun j : ℕ => (j:ℝ)+16), hsum]
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : (0:ℝ)<(N:ℝ)^2)).mpr
      field_simp
      nlinarith
