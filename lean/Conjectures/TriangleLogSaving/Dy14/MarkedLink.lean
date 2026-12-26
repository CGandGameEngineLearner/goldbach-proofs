import Conjectures.TriangleLogSaving.Dy14.WindowMean
import Conjectures.TriangleLogSaving.Dy14.Scale
import Conjectures.TriangleLogSaving.Dy14.Vaughan
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorElementary
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorPrimeAP

/-! Transferring the convolution decomposition to the reflected prime
    average. Stability identifies the coefficient on the central interval.
    The proper prime powers are bounded before removing the marks. -/

namespace TriangleDensity
open Finset Filter KcSieveInterior
noncomputable section

variable {N v : ℕ} {s e : ℝ} {f : ℕ → ℝ}

theorem test_outside (hv : v ∉ central N) : testWeight e N f v = 0 := by
  exact ite_eq_right (fun h => hv (mem_Icc.mpr h))

theorem test_on_interval (hN : Dyadic N) (hv : v ∈ central N)
    (hA : AGood zeta e N bands) (hf : Stable N f) :
    testWeight e N f v = ((marks e N (N - v) * f (N - v) : ℝ) : ℂ) := by
  have hpos := (central_range hN (central_reflect hN hv)).1
  have heq (a : ℕ) (ha : a ∈ (Aset e N bands).filter (fun a => a ∣ N - v)) :
      (f ((N - v) / a) : ℂ) = (f (N - v) : ℂ) := by
    obtain ⟨ha, had⟩ := mem_filter.mp ha
    have he := Nat.mul_div_cancel' had
    have hn : 1 ≤ (N - v) / a := Nat.div_pos (Nat.le_of_dvd hpos had) (Aset_pos ha)
    have h := hf a ((N - v) / a) (Aset_pos ha) hn (he.le.trans (Nat.sub_le _ _))
      (Aset_squarefree ha) (Aset_card_primeFactors ha) (hA.pf_hi a ha)
    rw [he] at h
    rw [h]
  rw [testWeight, Fc, ite_eq_left (mem_Icc.mp hv), Gf_eq, Finset.sum_congr rfl heq,
    Finset.sum_const, nsmul_eq_mul, marks]
  push_cast
  ring

theorem bound_marks (hA : AGood zeta e N bands) (n : ℕ) :
    |marks e N n| ≤ (2 : ℝ) ^ bands * (N : ℝ) ^ (1 / 100 : ℝ) := by
  have hv : 0 < (1 / 2 : ℝ) ^ bands := by positivity
  have hV := hv.trans_le hA.V_lo
  unfold marks
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (N : ℝ) ^ (1 / 100 : ℝ) / (1 / 2 : ℝ) ^ bands :=
        div_le_div₀ (by positivity) ((Nat.cast_le.mpr (card_filter_le _ _)).trans hA.card_le)
          hv hA.V_lo
    _ = _ := by
      rw [div_eq_mul_inv, ← inv_pow, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, mul_comm]

theorem bound_test (hN : Dyadic N) (hA : AGood zeta e N bands)
    (hf : Stable N f) (hb : ∀ n, |f n| ≤ 1) (v : ℕ) :
    ‖testWeight e N f v‖ ≤ (2 : ℝ) ^ bands * (N : ℝ) ^ (1 / 100 : ℝ) := by
  by_cases hv : v ∈ central N
  · rw [test_on_interval hN hv hA hf, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (bound_marks hA _)
  rw [test_outside hv, norm_zero]
  positivity

theorem test_vaughan (hN : Dyadic N) (hs' : s ≤ 1 / 4000)
    (hsize : (N : ℝ) ^ (1 / 2 : ℝ) < eta * (N : ℝ)) (e : ℝ) (f : ℕ → ℝ) :
    Phi zeta N (testWeight e N f) = first s N (testWeight e N f) -
      second s N (testWeight e N f) + third s N (testWeight e N f) := by
  have hn : 1 ≤ N := by have := hN.large; omega
  apply vaughan hs' N hn
  intro v hv
  have hc : v ∈ central N := by
    by_contra h
    exact hv (test_outside h)
  have hle := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (N : ℝ) by exact_mod_cast hn)
    (show s ≤ 1 / 2 by linarith)
  exact ⟨(hle.trans_lt hsize).trans_le (central_lower hc),
    Nat.cast_le.mpr (central_range hN hc).2.le⟩

def mangoldtTest (e : ℝ) (N : ℕ) (f : ℕ → ℝ) (v : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rz (zz zeta N) v * testWeight e N f v

theorem marked_prime_sum (hN : Dyadic N) (hA : AGood zeta e N bands)
    (hf : Stable N f) (hz : zz zeta N < eta * (N : ℝ)) :
    (∑ v ∈ ResidueTable.primes (Icc 1 N), mangoldtTest e N f v) =
    ((∑ v ∈ ResidueTable.primes (central N),
      Real.log (v : ℝ) * (marks e N (N - v) * f (N - v)) : ℝ) : ℂ) := by
  have hsub : ResidueTable.primes (central N) ⊆ ResidueTable.primes (Icc 1 N) := by
    refine filter_subset_filter _ fun v hv => ?_
    exact mem_Icc.mpr ⟨(central_range hN hv).1, (central_range hN hv).2.le⟩
  have hout (v : ℕ) (hv : v ∈ ResidueTable.primes (Icc 1 N))
      (h : v ∉ ResidueTable.primes (central N)) : mangoldtTest e N f v = 0 := by
    have h' : v ∉ central N := fun h' => h (mem_filter.mpr ⟨h', (mem_filter.mp hv).2⟩)
    rw [mangoldtTest, test_outside h', mul_zero]
  rw [← sum_subset hsub hout, Complex.ofReal_sum]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv, hp⟩ := mem_filter.mp hv
  rw [mangoldtTest, test_on_interval hN hv hA hf, link_Rz_eq,
    link_rz_prime _ _ hp (hz.trans_le (central_lower hv)),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Complex.ofReal_one, mul_one]
  exact (Complex.ofReal_mul _ _).symm

theorem marked_power_error (hN : Dyadic N) (hA : AGood zeta e N bands)
    (hf : Stable N f) (hb : ∀ n, |f n| ≤ 1) :
    ‖∑ v ∈ ResidueTable.nonprimes (Icc 1 N), mangoldtTest e N f v‖ ≤
      (4 * (2 : ℝ) ^ bands) * (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 100) * lg N := by
  let B := (2 : ℝ) ^ bands * (N : ℝ) ^ (1 / 100 : ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have h2 : 2 ≤ N := by have := hN.large; omega
  have hbnd (v : ℕ) : ‖mangoldtTest e N f v‖ ≤ ArithmeticFunction.vonMangoldt v * B := by
    have hv : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
    rw [mangoldtTest, link_Rz_eq, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hv, abs_of_nonneg (link_rz_nonneg _ _)]
    exact mul_le_mul (mul_le_of_le_one_right hv (link_rz_le_one _ _))
      (bound_test hN hA hf hb v) (norm_nonneg _) hv
  calc
    _ ≤ ∑ v ∈ ResidueTable.nonprimes (Icc 1 N), ‖mangoldtTest e N f v‖ :=
      norm_sum_le _ _
    _ ≤ ∑ v ∈ ResidueTable.nonprimes (Icc 1 N), ArithmeticFunction.vonMangoldt v * B :=
      sum_le_sum fun v _ => hbnd v
    _ ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * B := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (vonMangoldt_nonprime_sum N h2) hB
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hN.pos]
      unfold B lg
      ring

theorem marked_link (hN : Dyadic N) (hA : AGood zeta e N bands)
    (hf : Stable N f) (hb : ∀ n, |f n| ≤ 1) (hz : zz zeta N < eta * (N : ℝ)) :
    |mean N (fun n => marks e N n * f n)| ≤
      (‖Phi zeta N (testWeight e N f)‖ +
        (4 * (2 : ℝ) ^ bands) * (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 100) * lg N) / (N : ℝ) := by
  have hphi : Phi zeta N (testWeight e N f) =
      (∑ v ∈ ResidueTable.primes (Icc 1 N), mangoldtTest e N f v) +
      ∑ v ∈ ResidueTable.nonprimes (Icc 1 N), mangoldtTest e N f v := by
    rw [← sum_union (ResidueTable.disjoint_parts _), ResidueTable.split_primes]
    rfl
  have hp := eq_sub_of_add_eq hphi.symm
  rw [marked_prime_sum hN hA hf hz] at hp
  rw [mean_primes, abs_div, abs_of_pos hN.pos, ← Real.norm_eq_abs, ← Complex.norm_real, hp]
  apply div_le_div_of_nonneg_right _ hN.pos.le
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (marked_power_error hN hA hf hb))

end
end TriangleDensity
