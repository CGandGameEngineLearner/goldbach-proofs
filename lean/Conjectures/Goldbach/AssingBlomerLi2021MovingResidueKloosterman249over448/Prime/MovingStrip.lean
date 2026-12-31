import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Rough
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from BfiBoxSep in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped BigOperators Classical

noncomputable section

private theorem rpow_10_2_le_12 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ 10 * v ^ 2 ≤ u ^ 12 + v ^ 12 := by
  rcases le_total u v with h | h
  · have h1 : u ^ 10 * v ^ 2 ≤ v ^ 10 * v ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu h 10) (by positivity)
    have h2 : v ^ 10 * v ^ 2 = v ^ 12 := by ring
    linarith [pow_nonneg hu 12]
  · have h1 : u ^ 10 * v ^ 2 ≤ u ^ 10 * u ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h 2) (by positivity)
    have h2 : u ^ 10 * u ^ 2 = u ^ 12 := by ring
    linarith [pow_nonneg hv 12]

private theorem sum_le_sqrt_card_mul_sqrt_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, (f i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h1 := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg hf), Real.sqrt_mul (Nat.cast_nonneg s.card)] at h1
  exact h1

set_option maxHeartbeats 900000 in
/-- Pure log-power thin AP strip bound for divisor-bounded functions (`‖F n‖ ≤ τ(n)^5`),
using sum-swap + Cauchy–Schwarz + `sum_divisors_card_pow_le` (ZERO `X^η` loss). -/
theorem moving_ap_strip {a : ℤ} {X Q L R : ℕ}
    (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X) (hL : 1 ≤ L) (hLR : L ≤ R) (hRX : R ≤ X)
    {ε : ℝ} (hx : Real.exp 1000000 ≤ (X:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/100)
    (ha : (a.natAbs:ℝ) ≤ (X:ℝ)^(1+ε/10000))
    {F : ℕ → ℂ} {w : ℕ → ℝ}
    (hf : ∀ n : ℕ, (n:ℤ) = a → F n = 0)
    (hFsupp : ∀ n, n ∉ Finset.Icc L R → F n = 0)
    (hFnorm : ∀ n ∈ Finset.Icc L R, ‖F n‖ ≤ (n.divisors.card : ℝ) ^ 5)
    (hw : ∀ d, |w d| ≤ 1) :
    ‖∑ d' ∈ (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (w d' : ℂ) * centeredErrZ a X d' F‖ ≤
      6 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt ((X : ℕ) : ℝ) *
        (1 + Real.log ((X : ℕ) : ℝ)) ^ 2048 := by
  let M_a : ℕ := X
  have hMa1 : 1 ≤ M_a := by dsimp only [M_a]; omega
  have hX_le_Ma : X ≤ M_a := by dsimp only [M_a]; omega
  have hlogMa_nn : 0 ≤ Real.log (M_a : ℝ) := Real.log_nonneg (by exact_mod_cast hMa1)
  have h1logMa : 1 ≤ 1 + Real.log (M_a : ℝ) := by linarith
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (M_a : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hX_le_Ma)
  -- Step 1: Split `centeredErrZ` into progression sum + main-term sum and apply triangle inequality.
  let S_d := (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs)
  have htri : ‖∑ d' ∈ S_d, (w d' : ℂ) * centeredErrZ a X d' F‖ ≤
      (∑ d' ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
        ‖F n‖) +
      (∑ d' ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d' : ℝ)) *
        (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5) := by
    have hpt : ∀ d' ∈ S_d,
        ‖(w d' : ℂ) * centeredErrZ a X d' F‖ ≤
          (∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
            ‖F n‖) +
          ((1 : ℝ) / (Nat.totient d' : ℝ)) * (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5) := by
      intro d' hd'
      have hd1 : 1 ≤ d' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hw d') (norm_nonneg _)).trans ?_
      rw [one_mul]; unfold centeredErrZ
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · have heq : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))), F n =
            ∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))), F n := by
          symm
          refine Finset.sum_subset_zero_on_sdiff ?_ (fun n hn => hFsupp n (fun hLR' => ?_)) (fun _ _ => rfl)
          · intro n hn
            have h1 := Finset.mem_filter.mp hn
            have hI := Finset.mem_Icc.mp h1.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1.2⟩
          · exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨hLR', (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2⟩)
        rw [heq]
        exact norm_sum_le _ _
      · rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm, ← one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have heq : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d'), F n =
            ∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => Nat.Coprime n d'), F n := by
          symm
          refine Finset.sum_subset_zero_on_sdiff ?_ (fun n hn => hFsupp n (fun hLR' => ?_)) (fun _ _ => rfl)
          · intro n hn
            have h1 := Finset.mem_filter.mp hn
            have hI := Finset.mem_Icc.mp h1.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1.2⟩
          · exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨hLR', (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2⟩)
        rw [heq]
        exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => hFnorm n (Finset.mem_filter.mp hn).1).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))
    calc ‖∑ d' ∈ S_d, (w d' : ℂ) * centeredErrZ a X d' F‖
        ≤ ∑ d' ∈ S_d, ‖(w d' : ℂ) * centeredErrZ a X d' F‖ := norm_sum_le _ _
      _ ≤ ∑ d' ∈ S_d, ((∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
            ‖F n‖) +
            ((1 : ℝ) / (Nat.totient d' : ℝ)) * (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5)) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ d' ∈ Finset.Icc 1 Q, ((∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
            ‖F n‖) +
            ((1 : ℝ) / (Nat.totient d' : ℝ)) * (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (by
            exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]
  -- Step 2: Bound progression double sum by swapping `d'` and `n`, then Cauchy–Schwarz.
  have hProg : ∑ d' ∈ Finset.Icc 1 Q,
        ∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
          ‖F n‖ ≤
      2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) *
        (1 + Real.log (M_a : ℝ)) ^ 2048 := by
    have hswap : ∑ d' ∈ Finset.Icc 1 Q,
          ∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
            ‖F n‖ ≤
        ∑ n ∈ Finset.Icc L R,
          (n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases heq : (n:ℤ) = a
      · simp [hf n heq]; positivity
      have hna_ne : ((n:ℤ)-a).natAbs ≠ 0 := by omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul (hFnorm n hn) ?_ (by positivity) (by positivity)
      have hsub : (Finset.Icc 1 Q).filter (fun d' : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))) ⊆
          (((n : ℤ) - a).natAbs).divisors := by
        intro d' hd'
        have hdvdZ : (d' : ℤ) ∣ ((n : ℤ) - a) := (Finset.mem_filter.mp hd').2
        exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvdZ), hna_ne⟩
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hcs := sum_le_sqrt_card_mul_sqrt_sq (Finset.Icc L R)
      (fun n => (n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ)))
      (fun _ _ => by positivity)
    have hcardLR : (Finset.Icc L R).card = R - L + 1 := by rw [Nat.card_Icc]; omega
    rw [hcardLR] at hcs
    have hsq_bound : ∑ n ∈ Finset.Icc L R,
          ((n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ))) ^ 2 ≤
        2 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
      have h1 : ∑ n ∈ Finset.Icc L R,
            ((n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ))) ^ 2 ≤
          (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 12) +
          (∑ n ∈ Finset.Icc L R, (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        have heq : ((n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ))) ^ 2 =
            (n.divisors.card : ℝ) ^ 10 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 2 := by ring
        rw [heq]; exact rpow_10_2_le_12 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h2 : ∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 12 ≤
          (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
        have hsub : Finset.Icc L R ⊆ Finset.Icc 1 M_a := fun n hn =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
            by have := (Finset.mem_Icc.mp hn).2; dsimp only [M_a]; omega⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (by simpa [show (2 : ℕ) ^ 12 = 4096 by norm_num] using sum_divisors_card_pow_le 12 M_a hMa1)
      have h3 : ∑ n ∈ Finset.Icc L R, (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12 ≤
          (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
        have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
        have hXlo : (X:ℝ)^(1-ε/10000) ≤ (X:ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [he] : 1-ε/10000 ≤ 1)).trans_eq (Real.rpow_one _)
        exact Shift.upper hx he' ha hXlo (by omega) le_rfl le_rfl
          (p:=12) (by decide) (by decide) (Finset.Icc_subset_Icc hL hRX)
      exact h1.trans (by
        calc _ ≤ (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 + (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
              exact add_le_add h2 h3
          _ = 2 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
              rw [← two_mul, mul_assoc])
    have hsqrt_sq : Real.sqrt (∑ n ∈ Finset.Icc L R,
          ((n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ))) ^ 2) ≤
        2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
      calc _ ≤ Real.sqrt (2 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096) := Real.sqrt_le_sqrt hsq_bound
        _ = Real.sqrt (2 * (M_a : ℝ)) * Real.sqrt (((1 + Real.log (M_a : ℝ)) ^ 2048) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul]
        _ = Real.sqrt 2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
        _ ≤ 2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
            have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            gcongr
    calc ∑ d' ∈ Finset.Icc 1 Q, _
        ≤ Real.sqrt ((R - L + 1 : ℕ) : ℝ) *
            (2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048) :=
          hswap.trans (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_sq (Real.sqrt_nonneg _)))
      _ = 2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) *
            (1 + Real.log (M_a : ℝ)) ^ 2048 :=
          (fun P : ℝ => by ring : ∀ P : ℝ, Real.sqrt ((R - L + 1 : ℕ) : ℝ) * (2 * Real.sqrt (M_a : ℝ) * P) =
            2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P) _
  -- Step 3: Bound main-term sum via `sum_inv_totient_le` and Cauchy–Schwarz.
  have hMain : (∑ d' ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d' : ℝ)) *
        (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5) ≤
      Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
    have hphi : ∑ d' ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d' : ℝ) ≤ (1 + Real.log (M_a : ℝ)) ^ 2 := by
      refine (sum_inv_totient_le hQ).trans ?_
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
      have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (M_a : ℝ) :=
        Real.log_le_log (by exact_mod_cast hQ) (by exact_mod_cast hQX.trans hX_le_Ma)
      exact pow_le_pow_left₀ (by linarith only [hlogQ_nn]) (by linarith only [hlogQ_le]) 2
    have hcs := sum_le_sqrt_card_mul_sqrt_sq (Finset.Icc L R)
      (fun n => (n.divisors.card : ℝ) ^ 5) (fun _ _ => by positivity)
    have hcardLR : (Finset.Icc L R).card = R - L + 1 := by rw [Nat.card_Icc]; omega
    rw [hcardLR] at hcs
    have hsq10 : ∑ n ∈ Finset.Icc L R, ((n.divisors.card : ℝ) ^ 5) ^ 2 ≤
        (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 1024 := by
      have hsub : Finset.Icc L R ⊆ Finset.Icc 1 M_a := fun n hn =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
          by have := (Finset.mem_Icc.mp hn).2; dsimp only [M_a]; omega⟩
      calc ∑ n ∈ Finset.Icc L R, ((n.divisors.card : ℝ) ^ 5) ^ 2
          = ∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 10 :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ n ∈ Finset.Icc 1 M_a, (n.divisors.card : ℝ) ^ 10 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 1024 := by
            simpa [show (2 : ℕ) ^ 10 = 1024 by norm_num] using sum_divisors_card_pow_le 10 M_a hMa1
    have hsqrt10 : Real.sqrt (∑ n ∈ Finset.Icc L R, ((n.divisors.card : ℝ) ^ 5) ^ 2) ≤
        Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 512 := by
      calc _ ≤ Real.sqrt ((M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 1024) := Real.sqrt_le_sqrt hsq10
        _ = Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 512 := by
            rw [Real.sqrt_mul (Nat.cast_nonneg M_a), show (1024 : ℕ) = 512 * 2 by norm_num,
              pow_mul, Real.sqrt_sq (by positivity)]
    have hpow_le : (1 + Real.log (M_a : ℝ)) ^ 514 ≤ (1 + Real.log (M_a : ℝ)) ^ 2048 :=
      pow_le_pow_right₀ h1logMa (by norm_num)
    calc (∑ d' ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d' : ℝ)) *
          (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5)
        ≤ (1 + Real.log (M_a : ℝ)) ^ 2 *
            (Real.sqrt ((R - L + 1 : ℕ) : ℝ) * (Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 512)) :=
          mul_le_mul hphi (hcs.trans (mul_le_mul_of_nonneg_left hsqrt10 (Real.sqrt_nonneg _)))
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 514 := by
          rw [show (514 : ℕ) = 2 + 512 by norm_num, pow_add]
          exact (fun P Q : ℝ => by ring : ∀ P Q : ℝ,
            P * (Real.sqrt ((R - L + 1 : ℕ) : ℝ) * (Real.sqrt (M_a : ℝ) * Q)) =
            Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (P * Q)) _ _
      _ ≤ Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by gcongr
  have hcomb : 2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 +
      Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 ≤
      6 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 :=
    (fun (P : ℝ) (hP : 0 ≤ P) => by
      have hnn : 0 ≤ Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P := by positivity
      linarith only [hnn, show 2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P +
        Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P =
        3 * (Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P) by ring,
        show 6 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P =
        6 * (Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P) by ring] :
      ∀ P : ℝ, 0 ≤ P →
        2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P +
        Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P ≤
        6 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P) _ (by positivity)
  exact htri.trans ((add_le_add hProg hMain).trans hcomb)

end
end Bfi47
