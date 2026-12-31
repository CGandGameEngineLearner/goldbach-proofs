import Conjectures.Goldbach.EstermannAlmostAllPolylog

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
-- From our earlier estimate using EstermannAlmostAllPolylog (registry seed contribution).
-- Based on WindowBessel.ExceptionalCoefficients in the approved community
-- proof EstermannAlmostAllPolylog (registry seed contribution). Retain all
-- diagonal terms for a quantitative bound instead of assuming vanishing.
open Finset Filter MeasureTheory
open scoped Topology BigOperators Classical
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc BulkCircle
noncomputable section
namespace LongE

private noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma phase_add (u v : ℝ) : E (u + v) = E u * E v := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourier_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, E ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [E]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : E ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold E c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private theorem total (w : ℕ → ℝ) (n Y : ℕ) :
    (∫ t in (0 : ℝ)..1, (∑ k ∈ Finset.range (Y+1), (w k : ℂ)*E ((k : ℝ)*t))^2 *
        E (-(n:ℝ)*t)) =
      ∑ k ∈ Finset.range (Y+1), ∑ j ∈ Finset.range (Y+1),
        (w k : ℂ) * (w j : ℂ) * (if (k : ℤ)+j-n = 0 then 1 else 0) := by
  let I := Finset.range (Y+1)
  let term := fun (k j : ℕ) (t : ℝ) =>
    ((w k : ℂ) * (w j : ℂ)) * E (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by dsimp [term, E]; fun_prop
  have hpoint (t : ℝ) : (∑ k ∈ I, (w k : ℂ) * E ((k : ℝ) * t)) ^ 2 * E (-(n : ℝ) * t) =
      ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      phase_add, phase_add]
    ring
  change (∫ t in (0:ℝ)..1, (∑ k ∈ I, (w k : ℂ) * E ((k : ℝ) * t))^2 * E (-(n:ℝ)*t)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [term, intervalIntegral.integral_const_mul, fourier_mode]

theorem small {x L D n : ℕ} (hux : L+D+1≤x) (win : ∀ k : ℕ, L<k → k≤L+D+1 → k∈band x) :
    (∫ t in (0:ℝ)..1, integrand L D n t).re ≤ rep x n := by
  have full : (∫ t in (0:ℝ)..1, integrand L D n t) =
      ∑ k ∈ Finset.range (x+1), ∑ j ∈ Finset.range (x+1),
        (ww L D k : ℂ) * (ww L D j : ℂ) * (if (k:ℤ)+j-n = 0 then 1 else 0) := by
    unfold integrand
    simp_rw [as_mask _ _ _ hux]
    exact total (ww L D) n x
  rw [full,Complex.re_sum,rep,band,filter_filter,sum_filter]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_eq_single (n-k)]
  · by_cases hs : k + (n-k) = n
    · have ht : (k:ℤ)+(n-k:ℕ)-n = 0 := by omega
      rw [ite_eq_left ht,mul_one,← Complex.ofReal_mul,Complex.ofReal_re]
      by_cases h1 : L < k ∧ k ≤ L+D+1
      · by_cases h2 : L < n-k ∧ n-k ≤ L+D+1
        · have hk := mem_filter.mp (win k h1.1 h1.2)
          have hj := win (n-k) h2.1 h2.2
          rw [ww,ite_eq_left h1,ww,ite_eq_left h2]
          rw [ite_eq_left ⟨hk.2,hj,by omega⟩]
        · simp only [ww,ite_eq_right h2,mul_zero]
          split
          · exact mul_nonneg (pw_nonneg _) (pw_nonneg _)
          · exact le_rfl
      · simp only [ww,ite_eq_right h1,zero_mul]
        split
        · exact mul_nonneg (pw_nonneg _) (pw_nonneg _)
        · exact le_rfl
    · rw [ite_eq_right (by omega : (k:ℤ)+(n-k:ℕ)-n ≠ 0),mul_zero,Complex.zero_re]
      split
      · exact mul_nonneg (pw_nonneg _) (pw_nonneg _)
      · exact le_rfl
  · intro j _ hj
    rw [ite_eq_right (by omega : (k:ℤ)+j-n ≠ 0),mul_zero]
  · intro hj
    have h : ww L D (n-k) = 0 := by
      unfold ww
      apply ite_eq_right
      rw [Finset.mem_range] at hj
      omega
    simp [h]

end LongE
