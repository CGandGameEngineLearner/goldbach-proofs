import Conjectures.TriangleLogSaving.Bh03.Base

noncomputable section
open scoped Classical Topology
open Set MeasureTheory Filter Asymptotics

namespace BH26
variable {P : ℕ → Bool} {θ C : ℝ}

theorem sc_count_sum (hθ : θ < 1/4) (hr : Regular P θ C) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (count P k : ℝ)) =O[atTop]
      (fun n => (n:ℝ)^(1:ℝ)) := by
  apply IsBigO.of_bound (C+1)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 := (le_abs_self _).trans (hr.2.2.1 (n:ℝ) hn')
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hn'
    (show θ ≤ 1 by linarith only [hθ])) hr.2.1.le
  rw [total, Nat.floor_natCast] at h1
  rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n),
    Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))]
  linarith only [h1,h2]

theorem sc_sum (hθ : θ < 1/4) (hr : Regular P θ C) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (count P n : ℂ)) s := by
  simpa only [Complex.ofReal_natCast] using
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (sc_count_sum hθ hr)
      (fun n => Nat.cast_nonneg (count P n)) zero_le_one hs

theorem sc_F (hθ : θ < 1/4) (hr : Regular P θ C) {s : ℂ} (hs : 1 < s.re) :
    F P s = (s-1)*LSeries (fun n => (count P n : ℂ)) s := by
  have hneg : (-s).re < -1 := by rw [Complex.neg_re]; exact neg_lt_neg hs
  have hne : s-1 ≠ 0 := sub_ne_zero.mpr
    (fun he => by rw [he, Complex.one_re] at hs; exact lt_irrefl _ hs)
  have hc : IntegrableOn (fun x : ℝ => (x:ℂ)^(-s)) (Ici (1:ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_cpow_of_lt hneg zero_lt_one
  have hI : (∫ x : ℝ in Ici (1:ℝ), (x:ℂ)^(-s)) = (1:ℂ)/(s-1) := by
    rw [integral_Ici_eq_integral_Ioi, integral_Ioi_cpow_of_lt hneg zero_lt_one,
      Complex.ofReal_one, Complex.one_cpow, show -s+1 = -(s-1) by ring, neg_div_neg_eq]
  have he := LSeries_eq_mul_integral_of_nonneg (fun n => (count P n : ℝ))
    zero_le_one hs (sc_count_sum hθ hr) (fun n => Nat.cast_nonneg _)
  simp only [Complex.ofReal_natCast] at he
  have hj := (hr.2.2.2 s (by linarith only [hs,hθ])).1
  have hL : LSeries (fun n => (count P n : ℂ)) s =
      s*((∫ x in Ici (1:ℝ), J P s x) + 1/(s-1)) := by
    rw [he, ← hI, ← integral_add hj hc, integral_Ici_eq_integral_Ioi]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    have hp : (x:ℂ)*(x:ℂ)^(-s-1) = (x:ℂ)^(-s) := by
      calc
        _ = (x:ℂ)^(1:ℂ)*(x:ℂ)^(-s-1) := by rw [Complex.cpow_one]
        _ = _ := by rw [← Complex.cpow_add _ _ hn, show (1:ℂ)+(-s-1) = -s from by ring]
    simp only [J, total, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_natCast,
      sub_mul, hp, sub_add_cancel, show -(s+1)=-s-1 by ring]
  rw [F,hL]
  field_simp
  ring

private theorem sc_lim {f : ℕ → ℂ} (hf : LSeriesSummable f 2) :
    Tendsto (LSeries f) (comap Complex.re atTop) (𝓝 (f 1)) := by
  let g : ℕ → ℂ := fun n => if n = 1 then f 1 else 0
  have hsum : ∑' n : ℕ, g n = f 1 := by simp [g]
  have htop : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  rw [← hsum]
  apply tendsto_tsum_of_dominated_convergence
    (f := fun s : ℂ => LSeries.term f s) hf.norm
  · intro n
    by_cases h0 : n = 0
    · simp [h0, g]
      exact tendsto_const_nhds
    by_cases h1 : n = 1
    · simp [h1, g, LSeries.term]
      exact tendsto_const_nhds
    have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    rw [show g n = 0 by simp [g, h1], tendsto_zero_iff_norm_tendsto_zero]
    simp only [LSeries.norm_term_eq, h0, ite_false]
    exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop_of_base_gt_one _ hn).comp htop)
  · filter_upwards [htop.eventually (eventually_ge_atTop (2:ℂ).re)] with s hs
    exact LSeries.norm_term_le_of_re_le_re f hs

theorem sc_lower (hθ : θ < 1/4) (hr : Regular P θ C) (h1 : count P 1 = 1) :
    ∀ᶠ s : ℂ in comap Complex.re atTop, 1 ≤ ‖F P s‖ := by
  have ht := sc_lim (sc_sum hθ hr (s:=2) (by norm_num))
  rw [h1,Nat.cast_one] at ht
  have hu := ht.norm.eventually (lt_mem_nhds (show (1:ℝ)/2 < ‖(1:ℂ)‖ by norm_num))
  have htop : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  filter_upwards [hu, htop.eventually (eventually_ge_atTop (3:ℝ))] with s hs h3
  have h2 : 2 ≤ ‖s-1‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.one_re]
    linarith only [h3]
  rw [sc_F hθ hr (show 1 < s.re by linarith only [h3]), norm_mul]
  exact le_trans (show (1:ℝ) ≤ 2*(1/2) by norm_num)
    (mul_le_mul h2 hs.le (by norm_num) (norm_nonneg _))

theorem sc_growth (hr : Regular P θ C) {r : ℝ} (h : θ < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, r ≤ s.re → ‖F P s‖ ≤ K * (1 + ‖s‖)^2 := by
  let B : ℝ := ∫ x in Ici (1:ℝ), C * x^(θ-r-1)
  have hC := hr.2.1.le
  have hB : 0 ≤ B := by
    apply setIntegral_nonneg measurableSet_Ici
    intro x hx
    exact mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans hx) _)
  refine ⟨1+B, by positivity, ?_⟩
  intro s hs
  have hb : ‖∫ x in Ici (1:ℝ), J P s x‖ ≤ B := by
    have hi : IntegrableOn (fun x => C * x^(θ-r-1)) (Ici (1:ℝ)) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt
        (show θ-r-1 < -1 by linarith only [h]) zero_lt_one).const_mul _
    apply norm_integral_le_of_norm_le hi
    apply (ae_restrict_iff' measurableSet_Ici).mpr
    refine Eventually.of_forall fun x hx => ?_
    have hx' : 0 < x := zero_lt_one.trans_le hx
    rw [J, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.sub_re, Complex.neg_re, Complex.one_re,
      show θ-r-1 = θ+(-r-1) by ring, Real.rpow_add hx', ← mul_assoc]
    exact mul_le_mul (hr.2.2.1 x hx)
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hs]))
      (Real.rpow_nonneg hx'.le _) (mul_nonneg hC (Real.rpow_nonneg hx'.le _))
  have h₁ : ‖s-1‖ ≤ 1 + ‖s‖ := by
    simpa only [norm_one, add_comm] using norm_sub_le s (1:ℂ)
  have h₂ : ‖s‖ ≤ 1 + ‖s‖ := le_add_of_nonneg_left zero_le_one
  have h₃ : ‖s‖ ≤ (1 + ‖s‖)^2 := by nlinarith [norm_nonneg s]
  rw [F, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add h₃ ?_)
  rw [norm_mul, norm_mul, mul_comm B, sq]
  exact mul_le_mul (mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity)) hb
    (norm_nonneg _) (by positivity)

end BH26
