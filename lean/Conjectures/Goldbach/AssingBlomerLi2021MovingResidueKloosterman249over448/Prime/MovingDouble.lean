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

set_option maxHeartbeats 1300000 in
/-- Pure log-power thin 2-fold modulus shell bound for `U ≤ d * r ≤ V` (`V ≤ 2 * U ≤ 2 * X`)
and `‖F n‖ ≤ τ(n)^5` (ZERO `X^η` loss). -/
theorem moving_double_shell {a : ℤ} {X U V : ℕ}
    (hX : 2 ≤ X) (hU : 1 ≤ U) (hUV : U ≤ V) (hV2U : V ≤ 2 * U) (hVX : V ≤ X)
    {ε : ℝ} (hx : Real.exp 1000000 ≤ (X:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/100)
    (ha : (a.natAbs:ℝ) ≤ (X:ℝ)^(1+ε/10000))
    {F : ℕ → ℂ} (hF : ∀ n ∈ Finset.Icc 1 X, ‖F n‖ ≤ (n.divisors.card : ℝ) ^ 5)
    (hf : ∀ n : ℕ, (n:ℤ) = a → F n = 0)
    {S_dbl : Finset (ℕ × ℕ)} (hS : ∀ p ∈ S_dbl, p.1 * p.2 ∈ Finset.Icc U V)
    {γd γr : ℕ → ℝ} (hd : ∀ d, |γd d| ≤ 1) (hr : ∀ r, |γr r| ≤ 1) :
    ‖∑ p ∈ S_dbl, (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F‖ ≤
      16 * (((V - U + 1 : ℕ) : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4) * ((X : ℕ) : ℝ) *
        (1 + Real.log ((X : ℕ) : ℝ)) ^ 2060 +
      (V : ℝ) * ((1:ℕ) : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 := by
  let M_a : ℕ := X
  have hMa1 : 1 ≤ M_a := by dsimp only [M_a]; omega
  have hX_le_Ma : X ≤ M_a := by dsimp only [M_a]; omega
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hlogMa_nn : 0 ≤ Real.log (M_a : ℝ) := Real.log_nonneg (by exact_mod_cast hMa1)
  have h1logMa : 1 ≤ 1 + Real.log (M_a : ℝ) := by linarith
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (M_a : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hX_le_Ma)
  have hlogV_le : Real.log (V : ℝ) ≤ Real.log (M_a : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < V)) (by exact_mod_cast hVX.trans hX_le_Ma)
  -- Step 1: Group by fiber `q = p.1 * p.2 ∈ Icc U V` (each fiber has card ≤ τ(q)).
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S_dbl) (t := Finset.Icc U V)
    (g := fun p : ℕ × ℕ => p.1 * p.2)
    (f := fun p : ℕ × ℕ => (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F) hS
  rw [← hfib]
  have hcard_fib : ∀ q ∈ Finset.Icc U V,
      ((S_dbl.filter (fun p => p.1 * p.2 = q)).card : ℝ) ≤ (q.divisors.card : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := hU.trans (Finset.mem_Icc.mp hq).1
    have hinj : Set.InjOn Prod.fst ((S_dbl.filter (fun p => p.1 * p.2 = q) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hfst
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hp1_pos : 0 < p₁.1 := by
        by_contra h0
        have hp0 : p₁.1 = 0 := by omega
        rw [hp0, zero_mul] at h1; omega
      exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [h1, ← h2, hfst]))
    have hsub : (S_dbl.filter (fun p => p.1 * p.2 = q)).image Prod.fst ⊆ q.divisors := by
      intro d hd'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd'
      exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
    exact_mod_cast ((Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub))
  have hgroup : ‖∑ q ∈ Finset.Icc U V, ∑ p ∈ S_dbl.filter (fun p => p.1 * p.2 = q),
        (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F‖ ≤
      ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) * ‖centeredErrZ a X q F‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    calc ‖∑ p ∈ S_dbl.filter (fun p => p.1 * p.2 = q), _‖
        ≤ ∑ p ∈ S_dbl.filter (fun p => p.1 * p.2 = q),
            ‖(γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S_dbl.filter (fun p => p.1 * p.2 = q), ‖centeredErrZ a X q F‖ := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          have hg1 : |γd p.1| * |γr p.2| ≤ 1 :=
            (mul_le_mul (hd p.1) (hr p.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact (mul_le_mul_of_nonneg_right hg1 (norm_nonneg _)).trans_eq (one_mul _)
      _ = ((S_dbl.filter (fun p => p.1 * p.2 = q)).card : ℝ) * ‖centeredErrZ a X q F‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q.divisors.card : ℝ) * ‖centeredErrZ a X q F‖ :=
          mul_le_mul_of_nonneg_right (hcard_fib q hq) (norm_nonneg _)
  -- Step 2: Bound `∑_{q ∈ Icc U V} τ(q)^2` via Cauchy–Schwarz + `sum_divisors_card_pow_le 4`.
  have htau2_UV : ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2 ≤
      2 * Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
    have hcs := sum_le_sqrt_card_mul_sqrt_sq (Finset.Icc U V)
      (fun q => (q.divisors.card : ℝ) ^ 2) (fun _ _ => by positivity)
    have hcard : (Finset.Icc U V).card = V - U + 1 := by rw [Nat.card_Icc]; omega
    rw [hcard] at hcs
    have h4 : ∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2) ^ 2 ≤
        2 * (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 16 := by
      have hsub : Finset.Icc U V ⊆ Finset.Icc 1 V := fun q hq =>
        Finset.mem_Icc.mpr ⟨hU.trans (Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2⟩
      have hV_le : (V : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast hV2U
      have hV1 : 1 ≤ V := hU.trans hUV
      have hlogV_nn : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV1)
      calc ∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2) ^ 2
          = ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ q ∈ Finset.Icc 1 V, (q.divisors.card : ℝ) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (V : ℝ) * (1 + Real.log (V : ℝ)) ^ 16 := by
            simpa [show (2 : ℕ) ^ 4 = 16 by decide] using sum_divisors_card_pow_le 4 V hV1
        _ ≤ (2 * (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 16 :=
            mul_le_mul hV_le (pow_le_pow_left₀ (by linarith) (by linarith) 16) (by positivity) (by positivity)
    have hsqrt4 : Real.sqrt (∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2) ^ 2) ≤
        2 * Real.sqrt (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
      calc _ ≤ Real.sqrt (2 * (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 16) := Real.sqrt_le_sqrt h4
        _ = Real.sqrt 2 * Real.sqrt (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (16 : ℕ) = 8 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
        _ ≤ 2 * Real.sqrt (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
            have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            gcongr
    calc ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2
        ≤ Real.sqrt ((V - U + 1 : ℕ) : ℝ) * (2 * Real.sqrt (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsqrt4 (Real.sqrt_nonneg _))
      _ = 2 * Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  -- Ratio `r := (V - U + 1) / U ≤ 2`, so `r^(1/2) ≤ 2 * r^(1/4)`.
  let ratio : ℝ := ((V - U + 1 : ℕ) : ℝ) / (U : ℝ)
  have hratio_nn : 0 ≤ ratio := by dsimp only [ratio]; positivity
  have hratio_le2 : ratio ≤ 2 := by
    dsimp only [ratio]
    rw [div_le_iff₀ hU_pos]
    exact_mod_cast (by omega : V - U + 1 ≤ 2 * U)
  have hsqrt_ratio_le : Real.sqrt ratio ≤ 2 * ratio ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    have hsplit : ratio ^ ((1 : ℝ) / 2) = ratio ^ ((1 : ℝ) / 4) * ratio ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add' hratio_nn (by norm_num)]; congr 1; norm_num
    have hr14 : ratio ^ ((1 : ℝ) / 4) ≤ 2 := by
      calc ratio ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hratio_nn hratio_le2 (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [hsplit]; nlinarith [Real.rpow_nonneg hratio_nn ((1 : ℝ) / 4)]
  -- Step 3: Split `centeredErrZ a X q F` into `n ≠ a` progression, `n = a` progression, and main term.
  have hsplit_q : ∀ q ∈ Finset.Icc U V,
      (q.divisors.card : ℝ) * ‖centeredErrZ a X q F‖ ≤
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
          (q.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ 5) +
        (q.divisors.card : ℝ) * ((1:ℕ) : ℝ) ^ 5 +
        ((q.divisors.card : ℝ) ^ 2 / (U : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5) := by
    intro q hq
    have hq1 : 1 ≤ q := hU.trans (Finset.mem_Icc.mp hq).1
    have hqU : (U : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hinv_phi : (1 : ℝ) / (Nat.totient q : ℝ) ≤ (q.divisors.card : ℝ) / (U : ℝ) := by
      calc (1 : ℝ) / (Nat.totient q : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
            rw [div_le_div_iff₀ hphi_pos (by positivity : (0 : ℝ) < (q : ℝ)), one_mul]
            exact_mod_cast OAI.LargePrimeGaps.nat_le_card_divisors_mul_totient q
        _ ≤ (q.divisors.card : ℝ) / (U : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hU_pos hqU
    unfold centeredErrZ
    have h1 := norm_sub_le
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), F n)
      ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), F n) / (Nat.totient q : ℂ))
    have hProg_q : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), F n‖ ≤
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
          (n.divisors.card : ℝ) ^ 5) + ((1:ℕ) : ℝ) ^ 5 := by
      have hpart : (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) =
          (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))) ∪
          (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      have hdisj_p : Disjoint
          ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))))
          ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∧ ((q : ℤ) ∣ ((n : ℤ) - a)))) := by
        rw [Finset.disjoint_left]; intro n h1' h2'
        exact (Finset.mem_filter.mp h1').2.1 (Finset.mem_filter.mp h2').2.1
      rw [hpart, Finset.sum_union hdisj_p]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => hF n (Finset.mem_filter.mp hn).1)
      · rw [Finset.sum_eq_zero (fun n hn => hf n (Finset.mem_filter.mp hn).2.1),norm_zero]
        positivity
    have hMain_q : ‖(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), F n) / (Nat.totient q : ℂ)‖ ≤
        ((q.divisors.card : ℝ) / (U : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5) := by
      rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm, ← one_div]
      refine mul_le_mul hinv_phi ?_ (norm_nonneg _) (by positivity)
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => hF n (Finset.mem_filter.mp hn).1).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))
    calc (q.divisors.card : ℝ) * ‖centeredErrZ a X q F‖
        ≤ (q.divisors.card : ℝ) * (((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
            (n.divisors.card : ℝ) ^ 5) + ((1:ℕ) : ℝ) ^ 5) +
            ((q.divisors.card : ℝ) / (U : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_left (h1.trans (add_le_add hProg_q hMain_q)) (Nat.cast_nonneg _)
      _ = _ := by rw [mul_add, mul_add, Finset.mul_sum]; ring
  -- Step 4: Bound Piece A (main term), Piece B (`n = a`), and Piece C (`n ≠ a` via Cauchy–Schwarz on sigma).
  have hPieceA : (∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2 / (U : ℝ)) *
        (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5)) ≤
      4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by
    have hsum5 : ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5 ≤
        (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 32 := by
      have h5a : ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 32 := by
        simpa [show (2 : ℕ) ^ 5 = 32 by decide] using sum_divisors_card_pow_le 5 X (by omega)
      refine h5a.trans ?_
      exact mul_le_mul (by exact_mod_cast hX_le_Ma)
        (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ))])
          (by linarith) 32) (by positivity) (by positivity)
    have hrew : ∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2 / (U : ℝ)) *
          (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5) =
        ((∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2) / (U : ℝ)) *
          (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5) := by
      rw [← Finset.sum_mul, Finset.sum_div]
    rw [hrew]
    have hdiv_tau2 : (∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2) / (U : ℝ) ≤
        2 * Real.sqrt ratio * (1 + Real.log (M_a : ℝ)) ^ 8 := by
      have hsq_eq : Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) / (U : ℝ) = Real.sqrt ratio := by
        dsimp only [ratio]
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _), mul_div_assoc]
        have h1 : Real.sqrt (U : ℝ) / (U : ℝ) = 1 / Real.sqrt (U : ℝ) := by
          have hspos : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr hU_pos
          rw [div_eq_div_iff hU_pos.ne' hspos.ne', one_mul, Real.mul_self_sqrt hU_pos.le]
        rw [h1]; ring
      calc (∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2) / (U : ℝ)
          ≤ (2 * Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 8) / (U : ℝ) :=
            div_le_div_of_nonneg_right htau2_UV hU_pos.le
        _ = 2 * (Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) / (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 8 := by ring
        _ = 2 * Real.sqrt ratio * (1 + Real.log (M_a : ℝ)) ^ 8 := by rw [hsq_eq]
    have hpow_le : (1 + Real.log (M_a : ℝ)) ^ 40 ≤ (1 + Real.log (M_a : ℝ)) ^ 2060 :=
      pow_le_pow_right₀ h1logMa (by norm_num)
    calc ((∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2) / (U : ℝ)) *
          (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5)
        ≤ (2 * (2 * ratio ^ ((1 : ℝ) / 4)) * (1 + Real.log (M_a : ℝ)) ^ 8) *
            ((M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 32) :=
          mul_le_mul (hdiv_tau2.trans (by gcongr)) hsum5 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 40 := by ring
      _ ≤ 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by gcongr
  have hPieceB : ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) * ((1:ℕ) : ℝ) ^ 5 ≤
      (V : ℝ) * ((1:ℕ) : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 := by
    rw [← Finset.sum_mul]
    have hsub : Finset.Icc U V ⊆ Finset.Icc 1 V := fun q hq =>
      Finset.mem_Icc.mpr ⟨hU.trans (Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2⟩
    have hV1 : 1 ≤ V := hU.trans hUV
    have hsum1 : ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ≤ (V : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 := by
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans
        (by simpa [show (2 : ℕ) ^ 1 = 2 by decide] using sum_divisors_card_pow_le 1 V hV1)
      have hlogV_X : Real.log (V : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hV1) (by exact_mod_cast hVX)
      have hlogV_nn : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV1)
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (Nat.cast_nonneg V))
    calc (∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ)) * ((1:ℕ) : ℝ) ^ 5
        ≤ ((V : ℝ) * (1 + Real.log (X : ℝ)) ^ 2) * ((1:ℕ) : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right hsum1 (by positivity)
      _ = (V : ℝ) * ((1:ℕ) : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 := by ring
  have hPieceC : ∑ q ∈ Finset.Icc U V,
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
          (q.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ 5 ≤
      12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by
    let S_nz : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.Icc U V).sigma fun q =>
        (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a)))
    have hsig : ∑ q ∈ Finset.Icc U V,
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
            (q.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ 5 =
        ∑ x ∈ S_nz, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) ^ 5 := by
      dsimp only [S_nz]; rw [Finset.sum_sigma]
    rw [hsig]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_nz
      (fun x => (x.1.divisors.card : ℝ)) (fun x => (x.2.divisors.card : ℝ) ^ 5)
    have hcs_sqrt : ∑ x ∈ S_nz, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) ^ 5 ≤
        Real.sqrt (∑ x ∈ S_nz, (x.1.divisors.card : ℝ) ^ 2) *
        Real.sqrt (∑ x ∈ S_nz, ((x.2.divisors.card : ℝ) ^ 5) ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity)] at h1
      exact h1
    -- Factor 1: `∑_{(q, n) ∈ S_nz} τ(q)^2 ≤ 4 * √ratio * M_a * (1 + log M_a)^8`.
    have hF1 : ∑ x ∈ S_nz, (x.1.divisors.card : ℝ) ^ 2 ≤
        4 * Real.sqrt ratio * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
      dsimp only [S_nz]; rw [Finset.sum_sigma]
      have h1 : ∑ q ∈ Finset.Icc U V,
            ∑ _n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
              (q.divisors.card : ℝ) ^ 2 ≤
          (2 * (X : ℝ) / (U : ℝ)) * ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := hU.trans (Finset.mem_Icc.mp hq).1
        have hqU : U ≤ q := (Finset.mem_Icc.mp hq).1
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))) ⊆
            (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) :=
          fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.2⟩
        have hcard : ((Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card ≤ X / q + 1 := by
          have := card_Icc_filter_int_dvd_le 1 X q a hq1
          exact this.trans (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
        have hUX : (U : ℝ) ≤ (X : ℝ) := by exact_mod_cast hUV.trans hVX
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        calc (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ)
            ≤ ((X / q + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans hcard
          _ ≤ (X : ℝ) / (q : ℝ) + 1 := by
              push_cast
              have hdiv := (le_div_iff₀ hq_pos).mpr (by exact_mod_cast Nat.div_mul_le_self X q :
                ((X / q : ℕ) : ℝ) * (q : ℝ) ≤ (X : ℝ))
              linarith only [hdiv]
          _ ≤ (X : ℝ) / (U : ℝ) + (X : ℝ) / (U : ℝ) := by
              have h1' : (X : ℝ) / (q : ℝ) ≤ (X : ℝ) / (U : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg X) hU_pos (by exact_mod_cast hqU)
              have h2' : (1 : ℝ) ≤ (X : ℝ) / (U : ℝ) := (one_le_div hU_pos).mpr hUX
              linarith only [h1', h2']
          _ = 2 * (X : ℝ) / (U : ℝ) := by ring
      have hsq_eq : Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) / (U : ℝ) = Real.sqrt ratio := by
        dsimp only [ratio]
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _), mul_div_assoc]
        have hspos : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr hU_pos
        have h1' : Real.sqrt (U : ℝ) / (U : ℝ) = 1 / Real.sqrt (U : ℝ) := by
          rw [div_eq_div_iff hU_pos.ne' hspos.ne', one_mul, Real.mul_self_sqrt hU_pos.le]
        rw [h1']; ring
      calc ∑ q ∈ Finset.Icc U V, _
          ≤ (2 * (X : ℝ) / (U : ℝ)) *
              (2 * Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 8) :=
            h1.trans (mul_le_mul_of_nonneg_left htau2_UV (by positivity))
        _ = 4 * (Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) / (U : ℝ)) * (X : ℝ) *
              (1 + Real.log (M_a : ℝ)) ^ 8 := by ring
        _ = 4 * Real.sqrt ratio * (X : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by rw [hsq_eq]
        _ ≤ 4 * Real.sqrt ratio * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
            gcongr
    -- Factor 2: `∑_{(q, n) ∈ S_nz} τ(n)^{10} ≤ 4 * M_a * (1 + log M_a)^4096`.
    have hF2 : ∑ x ∈ S_nz, ((x.2.divisors.card : ℝ) ^ 5) ^ 2 ≤
        4 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
      have hswap : ∑ x ∈ S_nz, ((x.2.divisors.card : ℝ) ^ 5) ^ 2 ≤
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
            (n.divisors.card : ℝ) ^ 10 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) := by
        dsimp only [S_nz]; rw [Finset.sum_sigma]
        have hrew : ∀ q ∈ Finset.Icc U V,
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
              ((n.divisors.card : ℝ) ^ 5) ^ 2 =
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
              if ((q : ℤ) ∣ ((n : ℤ) - a)) then (n.divisors.card : ℝ) ^ 10 else 0 := by
          intro q _
          have hfilt : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))) =
              ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) := by
            ext n; simp only [Finset.mem_filter]; tauto
          rw [hfilt, Finset.sum_filter]
          exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_le_sum fun n hn => ?_
        have hna : (n : ℤ) ≠ a := (Finset.mem_filter.mp hn).2
        have hna_ne : ((n : ℤ) - a).natAbs ≠ 0 := by omega
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : (Finset.Icc U V).filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) ⊆
            (((n : ℤ) - a).natAbs).divisors := by
          intro q hq'
          exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Finset.mem_filter.mp hq').2), hna_ne⟩
        exact Nat.cast_le.mpr (Finset.card_le_card hsub)
      have h12 : ∀ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          (n.divisors.card : ℝ) ^ 10 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ≤
            (n.divisors.card : ℝ) ^ 12 + (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12 := by
        intro n hn
        have hna : (n : ℤ) ≠ a := (Finset.mem_filter.mp hn).2
        have ht1 : (1 : ℝ) ≤ ((((n : ℤ) - a).natAbs).divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        have hv12 : ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ≤
            ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 2 := by nlinarith only [ht1]
        exact (mul_le_mul_of_nonneg_left hv12 (by positivity)).trans
          (rpow_10_2_le_12 (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hsum_left : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a), (n.divisors.card : ℝ) ^ 12 ≤
          (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
        have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a) ⊆ Finset.Icc 1 M_a := fun n hn =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
            ((Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans hX_le_Ma⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (by simpa [show (2 : ℕ) ^ 12 = 4096 by norm_num] using sum_divisors_card_pow_le 12 M_a hMa1)
      have hsum_right : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
            (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12 ≤
          2 * ((M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096) := by
        have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
        have hXlo : (X:ℝ)^(1-ε/10000) ≤ (X:ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [he] : 1-ε/10000 ≤ 1)).trans_eq (Real.rpow_one _)
        have hv := Shift.upper hx he' ha hXlo (by omega) le_rfl le_rfl
          (p:=12) (by decide) (by decide) (Finset.filter_subset (fun n : ℕ => (n:ℤ) ≠ a) (Finset.Icc 1 X))
        exact hv.trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
      calc ∑ x ∈ S_nz, ((x.2.divisors.card : ℝ) ^ 5) ^ 2
          ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
              ((n.divisors.card : ℝ) ^ 12 + (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12) :=
            hswap.trans (Finset.sum_le_sum h12)
        _ = (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a), (n.divisors.card : ℝ) ^ 12) +
            (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
              (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12) := Finset.sum_add_distrib
        _ ≤ 4 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
            have hnn : 0 ≤ (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by positivity
            have h34 : (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 +
                2 * ((M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096) ≤
                4 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
              rw [mul_assoc 4]
              exact (fun (x : ℝ) (hx : 0 ≤ x) => show x + 2 * x ≤ 4 * x by linarith only [hx]) _ hnn
            exact (add_le_add hsum_left hsum_right).trans h34
    have hsqrtF1 : Real.sqrt (∑ x ∈ S_nz, (x.1.divisors.card : ℝ) ^ 2) ≤
        2 * ratio ^ ((1 : ℝ) / 4) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4 := by
      calc _ ≤ Real.sqrt (4 * Real.sqrt ratio * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8) :=
            Real.sqrt_le_sqrt hF1
        _ = Real.sqrt 4 * Real.sqrt (Real.sqrt ratio) * Real.sqrt (M_a : ℝ) *
              Real.sqrt (((1 + Real.log (M_a : ℝ)) ^ 4) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (8 : ℕ) = 4 * 2 by decide, pow_mul]
        _ = 2 * ratio ^ ((1 : ℝ) / 4) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hratio_nn]
            norm_num
    have hsqrtF2 : Real.sqrt (∑ x ∈ S_nz, ((x.2.divisors.card : ℝ) ^ 5) ^ 2) ≤
        2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
      calc _ ≤ Real.sqrt (4 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096) := Real.sqrt_le_sqrt hF2
        _ = Real.sqrt 4 * Real.sqrt (M_a : ℝ) * Real.sqrt (((1 + Real.log (M_a : ℝ)) ^ 2048) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul]
        _ = 2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)]
    have hpow_le : (1 + Real.log (M_a : ℝ)) ^ 2052 ≤ (1 + Real.log (M_a : ℝ)) ^ 2060 :=
      pow_le_pow_right₀ h1logMa (by norm_num)
    calc ∑ x ∈ S_nz, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) ^ 5
        ≤ (2 * ratio ^ ((1 : ℝ) / 4) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4) *
            (2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048) :=
          hcs_sqrt.trans (mul_le_mul hsqrtF1 hsqrtF2 (Real.sqrt_nonneg _) (by positivity))
      _ = 4 * ratio ^ ((1 : ℝ) / 4) * (Real.sqrt (M_a : ℝ) * Real.sqrt (M_a : ℝ)) *
            (1 + Real.log (M_a : ℝ)) ^ 2052 := by
          rw [show (2052 : ℕ) = 4 + 2048 by norm_num, pow_add]
          exact (fun P Q : ℝ => by ring : ∀ P Q : ℝ,
            (2 * ratio ^ ((1 : ℝ) / 4) * Real.sqrt (M_a : ℝ) * P) * (2 * Real.sqrt (M_a : ℝ) * Q) =
            4 * ratio ^ ((1 : ℝ) / 4) * (Real.sqrt (M_a : ℝ) * Real.sqrt (M_a : ℝ)) * (P * Q)) _ _
      _ = 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2052 := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg M_a)]
      _ ≤ 12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by
          calc 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2052
              ≤ 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by gcongr
            _ ≤ 12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by
                have hnn' : 0 ≤ ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by positivity
                calc 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060
                    = 4 * (ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060) := by
                        simp only [mul_assoc]
                  _ ≤ 12 * (ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060) :=
                      mul_le_mul_of_nonneg_right (by norm_num) hnn'
                  _ = 12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by
                        simp only [mul_assoc]
  have hsum_split : ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) * ‖centeredErrZ a X q F‖ ≤
      (∑ q ∈ Finset.Icc U V,
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
          (q.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ 5) +
      (∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) * ((1:ℕ) : ℝ) ^ 5) +
      (∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2 / (U : ℝ)) *
        (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hsplit_q
  have hcomb16 : 12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 +
      (V : ℝ) * ((1:ℕ) : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 +
      4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 =
      16 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 +
      (V : ℝ) * ((1:ℕ) : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 :=
    (fun P : ℝ => by ring : ∀ P : ℝ,
      12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * P +
      (V : ℝ) * ((1:ℕ) : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 +
      4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * P =
      16 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * P +
      (V : ℝ) * ((1:ℕ) : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2) _
  exact hgroup.trans (hsum_split.trans ((add_le_add (add_le_add hPieceC hPieceB) hPieceA).trans_eq hcomb16))

end
end Bfi47
