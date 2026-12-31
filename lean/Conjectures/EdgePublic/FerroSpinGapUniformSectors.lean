import Conjectures.EdgePublic.FerroSpinGapUniformSectors.Large

open scoped BigOperators Real ComplexConjugate Matrix

namespace FerroSpinGap

lemma E₀_upper_large {l p : ℕ} (hl : 10 ^ 9 ≤ l) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (hplarge : (l + 3) ^ 11 < p ^ 4) :
    E₀ l p ≤ gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * (1 + 200 / R l) := by
  have hR_ge : (10 : ℝ) ^ 9 ≤ R l := by unfold R; exact_mod_cast (by omega : 10 ^ 9 ≤ l + 3)
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hμ_pos : 0 < lgμ := by unfold lgμ; positivity
  have hBmeas := lg_Bmeas l p
  have hg_int := lg_g_int l p
  have hh_int := lg_h_int l p
  have hbox_ae := lg_box_ae
  have hsin_nn := lg_sin_nn
  have hnorm_vS := @lg_norm_vS l p hl hp1 hp2
  have hE_vS := @lg_E_vS l p hl hp1 hp2
  have hg_norm_le := @lg_hg_norm_le l p hl hp1 hp2
  have hh_norm_le := @lg_hh_norm_le l p hl hp1 hp2
  have hB_bounds := @lg_B_bounds l p hl hp1 hp2 hplarge
  have htail_small := @lg_tail_small l hl
  have hIg_vol := lg_Ig_vol l p hp2
  have hIh_vol := lg_Ih_vol l p hp2
  have hIgB_lo := @lg_IgB_lo l p hl hp1 hp2 hplarge
  have hgtail := lg_tail_bound l p (lggSlice l p) hg_norm_le (lg_cont_gSlice l p)
  have hIg_split : (hopfInt (lggSlice l p)).re = lgμ * lgIgB l p + lgμ * ∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * (lggSlice l p q.1 q.2.1 q.2.2).re ∂lgvol3 := by
    rw [hIg_vol, ← mul_add]; unfold lgIgB; rw [MeasureTheory.integral_add_compl hBmeas hg_int]
  have hgtail' : |lgμ * ∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * (lggSlice l p q.1 q.2.1 q.2.2).re ∂lgvol3| ≤ lgtailB l := by
    rwa [abs_mul, abs_of_pos hμ_pos]
  have htail_half : lgtailB l ≤ (1 / 2000) * (1 / (R l ^ 4 * Real.sqrt (R l))) :=
    le_trans htail_small (by nlinarith [show (1 / R l : ℝ) ≤ 1 by rw [div_le_one hRpos]; linarith,
      show (0 : ℝ) ≤ (1 / 2000) * (1 / (R l ^ 4 * Real.sqrt (R l))) by positivity])
  have hIg_lo : (1 / 2000) * (1 / (R l ^ 4 * Real.sqrt (R l))) ≤ (hopfInt (lggSlice l p)).re := by
    rw [hIg_split]; linarith [(abs_le.mp hgtail').1]
  have hIg_pos : 0 < (hopfInt (lggSlice l p)).re := lt_of_lt_of_le (by positivity) hIg_lo
  have hIgB_le_2 : lgμ * lgIgB l p ≤ 2 * (hopfInt (lggSlice l p)).re := by
    rw [hIg_split]; linarith [(abs_le.mp hgtail').1, hIg_lo, htail_half]
  have htail_Ig : lgtailB l ≤ (1 / R l) * (hopfInt (lggSlice l p)).re :=
    le_trans htail_small (mul_le_mul_of_nonneg_left hIg_lo (by positivity))
  have hhk_le : ∀ k : ZMod (l + 3), (hopfInt (fun α β γ => lghSlice l p α β γ k)).re ≤
      (1 + 200 / R l) * (hopfInt (lggSlice l p)).re := by
    intro k
    have hhtail := lg_tail_bound l p (fun α β γ => lghSlice l p α β γ k) (fun α β γ => hh_norm_le α β γ k)
      (lg_cont_hSlice l p k)
    have hhtail' : |lgμ * ∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * (lghSlice l p q.1 q.2.1 q.2.2 k).re ∂lgvol3| ≤ lgtailB l := by
      rwa [abs_mul, abs_of_pos hμ_pos]
    have hIh_split : (hopfInt (fun α β γ => lghSlice l p α β γ k)).re =
        lgμ * (∫ q in lgBset l p, Real.sin (2 * q.1) * (lghSlice l p q.1 q.2.1 q.2.2 k).re ∂lgvol3) +
        lgμ * ∫ q in (lgBset l p)ᶜ, Real.sin (2 * q.1) * (lghSlice l p q.1 q.2.1 q.2.2 k).re ∂lgvol3 := by
      rw [hIh_vol k, ← mul_add, MeasureTheory.integral_add_compl hBmeas (hh_int k)]
    have hBdiff : ∫ q in lgBset l p, Real.sin (2 * q.1) * (lghSlice l p q.1 q.2.1 q.2.2 k).re ∂lgvol3 - lgIgB l p ≤
        (80 / R l) * lgIgB l p := by
      unfold lgIgB
      rw [← MeasureTheory.integral_sub (hh_int k).integrableOn hg_int.integrableOn,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono_ae ((hh_int k).sub hg_int).integrableOn
        (hg_int.const_mul _).integrableOn ?_
      filter_upwards [MeasureTheory.ae_restrict_of_ae hbox_ae,
        MeasureTheory.ae_restrict_mem hBmeas] with q hbox hq
      have hbd := (hB_bounds q.1 (Set.Ioc_subset_Icc_self hbox.1) q.2.1 (Set.Ioc_subset_Icc_self hbox.2.1) q.2.2 hq).2 k
      have hsn := hsin_nn q hbox
      calc Real.sin (2 * q.1) * (lghSlice l p q.1 q.2.1 q.2.2 k).re - Real.sin (2 * q.1) * (lggSlice l p q.1 q.2.1 q.2.2).re
          = Real.sin (2 * q.1) * ((lghSlice l p q.1 q.2.1 q.2.2 k).re - (lggSlice l p q.1 q.2.1 q.2.2).re) := by ring
        _ ≤ Real.sin (2 * q.1) * ((80 / R l) * (lggSlice l p q.1 q.2.1 q.2.2).re) := mul_le_mul_of_nonneg_left hbd hsn
        _ = (80 / R l) * (Real.sin (2 * q.1) * (lggSlice l p q.1 q.2.1 q.2.2).re) := by ring
    have hsub : (hopfInt (fun α β γ => lghSlice l p α β γ k)).re - (hopfInt (lggSlice l p)).re ≤
        (80 / R l) * (lgμ * lgIgB l p) + 2 * lgtailB l := by
      rw [hIh_split, hIg_split]
      have hmul := mul_le_mul_of_nonneg_left hBdiff hμ_pos.le
      linarith [(abs_le.mp hhtail').2, (abs_le.mp hgtail').1, hmul]
    have h1 := mul_le_mul_of_nonneg_left hIgB_le_2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 80) hRpos.le)
    have hcomb : 80 / R l * (2 * (hopfInt (lggSlice l p)).re) + 2 * (1 / R l * (hopfInt (lggSlice l p)).re) =
        162 / R l * (hopfInt (lggSlice l p)).re := by ring
    have h200 : 162 / R l * (hopfInt (lggSlice l p)).re ≤ 200 / R l * (hopfInt (lggSlice l p)).re :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hRpos.le) hIg_pos.le
    linarith [hsub, h1, htail_Ig, hcomb, h200]
  -- Apply E₀_le_complex_rayleigh to lgvS l p!
  let vSec : HSec l p → ℂ := fun A => lgvS l p A.1
  have hvS_norm : ∑ A : HSec l p, ‖vSec A‖ ^ 2 = (cinner (lgvS l p) (lgvS l p)).re := by
    have : cinner (lgvS l p) (lgvS l p) = ∑ A : HSec l p, ((‖vSec A‖ ^ 2 : ℝ) : ℂ) := by
      unfold cinner
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun A : Finset (X l) => A.card = p)) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩)
          (fun A _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl)
      · intro A _ hnot
        have hne : A.card ≠ p := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [lgvS, projS_supp hp2 (lgΩ l p) A hne]
    rw [this, Complex.re_sum]
    apply Finset.sum_congr rfl; intro A _; rw [Complex.ofReal_re]
  have hvS_ne : vSec ≠ 0 := by
    intro h0
    have := hvS_norm
    rw [h0] at this; simp at this
    rw [hnorm_vS] at this
    have : (0 : ℝ) < ((lgS2 l p + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hvS_E : (1 / 4 : ℝ) * ∑ e : E l, ∑ A : HSec l p,
      ‖vSec (permAction (Equiv.swap e.1 (tip e)) A) - vSec A‖ ^ 2 = (cinner (lgvS l p) (HState l (lgvS l p))).re := by
    have h1 : cinner (lgvS l p) (HState l (lgvS l p)) = (1 / 2 : ℂ) * ∑ e : E l,
        ∑ A : HSec l p, star (vSec A) * (vSec A - vSec (permAction (Equiv.swap e.1 (tip e)) A)) := by
      unfold cinner HState
      simp_rw [Finset.mul_sum, mul_left_comm (star _) (1 / 2 : ℂ), ← Finset.mul_sum]
      apply congrArg ((1 / 2 : ℂ) * ·)
      trans ∑ A : Finset (X l), ∑ e : E l, star (lgvS l p A) * (lgvS l p A - swapState e.1 (tip e) (lgvS l p) A)
      · apply Finset.sum_congr rfl; intro A _; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun A : Finset (X l) => A.card = p)) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩)
          (fun _ _ => rfl)
      · intro A _ hnot
        have hne : A.card ≠ p := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [lgvS, projS_supp hp2 (lgΩ l p) A hne]
    rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
    rw [show (1 / 4 : ℝ) * ∑ e : E l, ∑ A : HSec l p, ‖vSec (permAction (Equiv.swap e.1 (tip e)) A) - vSec A‖ ^ 2 =
        (1 / 2 : ℝ) * ∑ e : E l, (1 / 2 : ℝ) * ∑ A : HSec l p, ‖vSec (permAction (Equiv.swap e.1 (tip e)) A) - vSec A‖ ^ 2 by
      rw [← Finset.mul_sum]; ring]
    apply congrArg ((1 / 2 : ℝ) * ·)
    apply Finset.sum_congr rfl; intro e _
    set σ := Equiv.swap e.1 (tip e)
    rw [Complex.re_sum]
    have hsq_eq : ∑ A : HSec l p, ‖vSec (permAction σ A)‖ ^ 2 = ∑ A : HSec l p, ‖vSec A‖ ^ 2 :=
      Fintype.sum_equiv (permAction σ) _ _ (fun _ => rfl)
    have hdiff_sq : ∀ A : HSec l p, ‖vSec (permAction σ A) - vSec A‖ ^ 2 =
        ‖vSec (permAction σ A)‖ ^ 2 + ‖vSec A‖ ^ 2 - 2 * (star (vSec A) * vSec (permAction σ A)).re := fun A => by
      set a := vSec A; set b := vSec (permAction σ A)
      have h1 : (b - a).re ^ 2 + (b - a).im ^ 2 = ‖b - a‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2 : b.re ^ 2 + b.im ^ 2 = ‖b‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h3 : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [Complex.sub_re, Complex.sub_im] at h1
      have h4 : (star a * b).re = a.re * b.re + a.im * b.im := by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      linarith only [h1, h2, h3, h4, show (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 =
        (b.re ^ 2 + b.im ^ 2) + (a.re ^ 2 + a.im ^ 2) - 2 * (a.re * b.re + a.im * b.im) by ring]
    have hterm_re : ∀ A : HSec l p, (star (vSec A) * (vSec A - vSec (permAction σ A))).re =
        ‖vSec A‖ ^ 2 - (star (vSec A) * vSec (permAction σ A)).re := fun A => by
      rw [mul_sub, Complex.sub_re, ← Complex.normSq_eq_norm_sq, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    simp_rw [hterm_re, hdiff_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq_eq]
    ring
  have hray := E₀_le_complex_rayleigh hp2 vSec hvS_ne (fun q hq B => by
    subst hq
    have hk := projS_ker hp2 (lgΩ l (q + 1)) B.1 B.2
    refine Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_compl.mpr x.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, Finset.mem_compl.mp hx⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl) |>.trans hk)
  rw [hvS_norm, hvS_E, hnorm_vS, hE_vS] at hray
  have hsum_hk : (1 / R l) * ∑ k : ZMod (l + 3), (hopfInt (fun α β γ => lghSlice l p α β γ k)).re ≤
      (1 + 200 / R l) * (hopfInt (lggSlice l p)).re := by
    calc (1 / R l) * ∑ k : ZMod (l + 3), (hopfInt (fun α β γ => lghSlice l p α β γ k)).re
        ≤ (1 / R l) * ∑ _k : ZMod (l + 3), ((1 + 200 / R l) * (hopfInt (lggSlice l p)).re) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hhk_le k) (by positivity)
      _ = (1 + 200 / R l) * (hopfInt (lggSlice l p)).re := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
              show ((l + 3 : ℕ) : ℝ) = R l by unfold R; push_cast; ring]
            field_simp
  have hfac_pos : 0 < ((lgS2 l p + 1 : ℕ) : ℝ) * (hopfInt (lggSlice l p)).re :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hIg_pos
  have hE_le : E₀ l p * (((lgS2 l p + 1 : ℕ) : ℝ) * (hopfInt (lggSlice l p)).re) ≤
      (gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * (1 + 200 / R l)) * (((lgS2 l p + 1 : ℕ) : ℝ) * (hopfInt (lggSlice l p)).re) := by
    have hcoeff_nn : 0 ≤ gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((lgS2 l p + 1 : ℕ) : ℝ) := by
      have h2p : (2 * p : ℝ) ≤ V l := by exact_mod_cast hp2
      have hsub : 0 ≤ 1 - (p : ℝ) / V l := by rw [sub_nonneg, div_le_one hVpos]; linarith only [h2p, Nat.cast_nonneg (α := ℝ) p]
      exact mul_nonneg (mul_nonneg (mul_nonneg (gap_pos l).le (Nat.cast_nonneg _)) hsub) (Nat.cast_nonneg _)
    calc E₀ l p * (((lgS2 l p + 1 : ℕ) : ℝ) * (hopfInt (lggSlice l p)).re)
        ≤ gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((lgS2 l p + 1 : ℕ) : ℝ) *
            ((1 / R l) * ∑ k : ZMod (l + 3), (hopfInt (fun α β γ => lghSlice l p α β γ k)).re) := by linarith
      _ ≤ gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((lgS2 l p + 1 : ℕ) : ℝ) *
            ((1 + 200 / R l) * (hopfInt (lggSlice l p)).re) :=
            mul_le_mul_of_nonneg_left hsum_hk hcoeff_nn
      _ = _ := by ring
  exact le_of_mul_le_mul_right hE_le hfac_pos
private lemma final_upper_small_bound {ε : ℝ} (hε : 0 < ε) {l p L1 : ℕ}
    (hL1_10 : 10 ^ 9 ≤ L1) (hceil : Nat.ceil ((400 / ε) ^ 2) + Nat.ceil (400 / ε) ≤ L1)
    (hl : l ≥ L1) (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ V l)
    (hsmall : p ^ 4 ≤ (l + 3) ^ 11) :
    E₀ l p / (gap l * (p : ℝ) * (1 - (p : ℝ) / V l)) ≤ 1 + ε := by
  have hR_ge : (10 : ℝ) ^ 9 ≤ R l := by unfold R; exact_mod_cast (by omega : 10 ^ 9 ≤ l + 3)
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hgap : 0 < gap l := gap_pos l
  have hdenom_pos : 0 < gap l * (p : ℝ) * (1 - (p : ℝ) / V l) := by
    have h2p : (2 * p : ℝ) ≤ V l := by exact_mod_cast hp2
    have h1 : (p : ℝ) / V l ≤ 1 / 2 := by rw [div_le_iff₀ hVpos]; linarith
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    exact mul_pos (mul_pos hgap hp_pos) (by linarith)
  have hRl_ge : (L1 : ℝ) ≤ R l := by unfold R; exact_mod_cast (by omega : L1 ≤ l + 3)
  have hceil1 : Nat.ceil ((400 / ε) ^ 2) ≤ L1 := by omega
  have hceil2 : Nat.ceil (400 / ε) ≤ L1 := by omega
  have hR400 : 400 / ε ≤ R l := by
    have hc : ((Nat.ceil (400 / ε) : ℕ) : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hceil2
    linarith [Nat.le_ceil (400 / ε)]
  have hsqrt_ge : 400 / ε ≤ Real.sqrt (R l) := by
    have hc : ((Nat.ceil ((400 / ε) ^ 2) : ℕ) : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hceil1
    have hsq : (400 / ε) ^ 2 ≤ R l := by linarith [Nat.le_ceil ((400 / ε) ^ 2)]
    have := Real.sq_sqrt hRpos.le
    nlinarith [Real.sqrt_nonneg (R l), show 0 < 400 / ε by positivity]
  rw [div_le_iff₀ hdenom_pos]
  have hu := E₀_upper_small hp1 hp2
  set η : ℝ := ((p : ℝ) * ((p : ℝ) - 1)) / (((V l : ℝ) - 1) * ((V l : ℝ) - 2 * p + 2))
  have hη_le : η ≤ 4 / Real.sqrt (R l) := by
    have hVeq := V_eq_R_pow l
    have hpV4 : ((p : ℝ) / V l) ^ 4 ≤ 1 / R l := by
      rw [div_pow, hVeq, show (R l ^ 3) ^ 4 = R l ^ 12 by ring, div_le_div_iff₀ (by positivity) hRpos]
      have hcast : ((p ^ 4 : ℕ) : ℝ) ≤ (((l + 3) ^ 11 : ℕ) : ℝ) := by exact_mod_cast hsmall
      have hR11 : (p : ℝ) ^ 4 ≤ R l ^ 11 := by
        push_cast at hcast; simpa only [R] using hcast
      calc (p : ℝ) ^ 4 * R l ≤ R l ^ 11 * R l := mul_le_mul_of_nonneg_right hR11 hRpos.le
        _ = 1 * R l ^ 12 := by ring
    have hpV2 : ((p : ℝ) / V l) ^ 2 ≤ 1 / Real.sqrt (R l) := by
      have hsq : (((p : ℝ) / V l) ^ 2) ^ 2 ≤ (1 / Real.sqrt (R l)) ^ 2 := by
        rw [← pow_mul, show (2 * 2 : ℕ) = 4 by norm_num, one_div_pow, Real.sq_sqrt hRpos.le]; exact hpV4
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hV_ge27 : (27 : ℝ) ≤ V l := by exact_mod_cast V_ge_27 l
    have h2p_half : (2 * p : ℝ) ≤ V l / 2 := by
      have hpV : ((p : ℝ) / V l) ^ 2 ≤ 1 / 16 := by
        have hsqrt16 : (16 : ℝ) ≤ Real.sqrt (R l) := by
          have := Real.sq_sqrt hRpos.le; nlinarith only [this, hR_ge, Real.sqrt_nonneg (R l)]
        exact le_trans hpV2 (one_div_le_one_div_of_le (by norm_num) hsqrt16)
      have hle4 : (p : ℝ) / V l ≤ 1 / 4 := by
        have hnn : 0 ≤ (p : ℝ) / V l := div_nonneg (Nat.cast_nonneg p) hVpos.le
        nlinarith only [hpV, hnn]
      rw [div_le_iff₀ hVpos] at hle4; linarith only [hle4]
    have hden : (V l : ℝ) ^ 2 / 4 ≤ ((V l : ℝ) - 1) * ((V l : ℝ) - 2 * p + 2) := by
      nlinarith only [hV_ge27, h2p_half]
    have hnum : (p : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 2 := by
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p; nlinarith only [hp0]
    calc η ≤ (p : ℝ) ^ 2 / ((V l : ℝ) ^ 2 / 4) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 4 * ((p : ℝ) / V l) ^ 2 := by field_simp
      _ ≤ 4 * (1 / Real.sqrt (R l)) := by linarith only [hpV2]
      _ = 4 / Real.sqrt (R l) := by ring
  have hη_small : η ≤ min (1 / 2) (ε / 4) := by
    refine le_min ?_ ?_
    · have hsqrt8 : 8 ≤ Real.sqrt (R l) := by
        have := Real.sq_sqrt hRpos.le; nlinarith only [this, hR_ge, Real.sqrt_nonneg (R l)]
      calc η ≤ 4 / Real.sqrt (R l) := hη_le
        _ ≤ 4 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt8
        _ = 1 / 2 := by norm_num
    · calc η ≤ 4 / Real.sqrt (R l) := hη_le
        _ ≤ 4 / (400 / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
        _ = ε / 100 := by field_simp; ring
        _ ≤ ε / 4 := by linarith only [hε]
  have hV_fac : (V l : ℝ) / ((V l : ℝ) - 1) ≤ 1 + 2 / R l := by
    have hVeq := V_eq_R_pow l
    have hR10 : (10 : ℝ) ≤ R l := by linarith only [hR_ge]
    have hR2_100 : (100 : ℝ) ≤ R l ^ 2 := by nlinarith only [hR10]
    have hV10 : (10 : ℝ) ≤ V l := by rw [hVeq]; nlinarith only [hR10, hR2_100]
    have hV1_pos : (0 : ℝ) < (V l : ℝ) - 1 := by linarith only [hV10]
    rw [div_le_iff₀ hV1_pos]
    have hRV : R l ≤ V l := by rw [hVeq]; nlinarith only [hR10, hR2_100]
    have hcmp : 1 + 2 / V l ≤ 1 + 2 / R l := by
      linarith only [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hRpos hRV]
    have h1 : (1 + 2 / V l) * ((V l : ℝ) - 1) = (V l : ℝ) + 1 - 2 / V l := by field_simp; ring
    have h2 : (2 : ℝ) / (V l : ℝ) ≤ 1 := (div_le_one hVpos).mpr (by linarith only [hV10])
    have h3 : (1 + 2 / V l) * ((V l : ℝ) - 1) ≤ (1 + 2 / R l) * ((V l : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hcmp hV1_pos.le
    linarith only [h1, h2, h3]
  have hR2 : 2 / R l ≤ ε / 4 := by
    calc 2 / R l ≤ 2 / (400 / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hR400
      _ = ε / 200 := by field_simp; ring
      _ ≤ ε / 4 := by linarith only [hε]
  have hrat : (V l : ℝ) / ((V l : ℝ) - 1) ≤ (1 + ε) * (1 - η) := by
    have hη1 : η ≤ 1 / 2 := le_trans hη_small (min_le_left _ _)
    have hη2 : η ≤ ε / 4 := le_trans hη_small (min_le_right _ _)
    by_cases hε1 : ε ≤ 1
    · have h1 : 1 + 2 / R l ≤ 1 + ε / 4 := by linarith only [hR2]
      have h2 : (1 + ε / 4) ≤ (1 + ε) * (1 - ε / 4) := by nlinarith only [hε, hε1]
      have h3 : (1 + ε) * (1 - ε / 4) ≤ (1 + ε) * (1 - η) :=
        mul_le_mul_of_nonneg_left (by linarith only [hη2]) (by linarith only [hε])
      linarith only [hV_fac, h1, h2, h3]
    · have hη4 : η ≤ 1 / 4 := by
        have hsqrt16 : (16 : ℝ) ≤ Real.sqrt (R l) := by
          have := Real.sq_sqrt hRpos.le; nlinarith only [this, hR_ge, Real.sqrt_nonneg (R l)]
        calc η ≤ 4 / Real.sqrt (R l) := hη_le
          _ ≤ 4 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt16
          _ = 1 / 4 := by norm_num
      have hV1 : (V l : ℝ) / ((V l : ℝ) - 1) ≤ 5 / 4 := by
        have hR10 : (10 : ℝ) ≤ R l := by linarith only [hR_ge]
        have hR2_100 : (100 : ℝ) ≤ R l ^ 2 := by nlinarith only [hR10]
        have hV10 : (10 : ℝ) ≤ V l := by rw [V_eq_R_pow]; nlinarith only [hR10, hR2_100]
        rw [div_le_iff₀ (by linarith only [hV10])]; linarith only [hV10]
      nlinarith only [hε1, hη4, hV1]
  have h1mη_pos : 0 < 1 - η := by linarith [le_trans hη_small (min_le_left _ _)]
  have hmul : E₀ l p * (1 - η) ≤ ((1 + ε) * (gap l * (p : ℝ) * (1 - (p : ℝ) / V l))) * (1 - η) := by
    calc E₀ l p * (1 - η)
        ≤ gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((V l : ℝ) / ((V l : ℝ) - 1)) := hu
      _ ≤ gap l * (p : ℝ) * (1 - (p : ℝ) / V l) * ((1 + ε) * (1 - η)) :=
            mul_le_mul_of_nonneg_left hrat hdenom_pos.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right hmul h1mη_pos

lemma final_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L, ∀ p : ℕ, 1 ≤ p → 2 * p ≤ V l →
      |E₀ l p / (gap l * (p : ℝ) * (1 - (p : ℝ) / V l)) - 1| ≤ ε := by
  intro ε hε
  obtain ⟨C, hCpos, hlb⟩ := exists_lower_bound_const
  let L1 : ℕ := max (10 ^ 9) (Nat.ceil ((2 * C / ε) ^ 4) + Nat.ceil ((400 / ε) ^ 2) + Nat.ceil (400 / ε) + 100)
  refine ⟨L1, fun l hl p hp1 hp2 => ?_⟩
  have hR_ge : (10 : ℝ) ^ 9 ≤ R l := by unfold R; exact_mod_cast (by omega : 10 ^ 9 ≤ l + 3)
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hgap : 0 < gap l := gap_pos l
  have hdenom_pos : 0 < gap l * (p : ℝ) * (1 - (p : ℝ) / V l) := by
    have h2p : (2 * p : ℝ) ≤ V l := by exact_mod_cast hp2
    have h1 : (p : ℝ) / V l ≤ 1 / 2 := by rw [div_le_iff₀ hVpos]; linarith
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    exact mul_pos (mul_pos hgap hp_pos) (by linarith)
  have hRl_ge : (L1 : ℝ) ≤ R l := by unfold R; exact_mod_cast (by omega : L1 ≤ l + 3)
  have hlow_err : C * R l ^ (-(4 : ℝ) / 13) ≤ ε := by
    have h1 : (2 * C / ε) ^ 4 ≤ R l := by
      have hc : ((Nat.ceil ((2 * C / ε) ^ 4) : ℕ) : ℝ) ≤ (L1 : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 * C / ε) ^ 4) ≤ L1)
      linarith [Nat.le_ceil ((2 * C / ε) ^ 4)]
    have hpow : R l ^ (-(4 : ℝ) / 13) ≤ (2 * C / ε)⁻¹ := by
      have hpos : 0 < 2 * C / ε := by positivity
      have hle : (2 * C / ε) ^ (4 : ℝ) ≤ R l := by exact_mod_cast h1
      have h14 : 2 * C / ε ≤ R l ^ ((1 : ℝ) / 4) := by
        have := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [← Real.rpow_mul hpos.le, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
      have h13 : R l ^ ((1 : ℝ) / 4) ≤ R l ^ ((4 : ℝ) / 13) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [show -(4 : ℝ) / 13 = -((4 : ℝ) / 13) by ring, Real.rpow_neg hRpos.le]
      exact inv_anti₀ hpos (le_trans h14 h13)
    calc C * R l ^ (-(4 : ℝ) / 13)
        ≤ C * (2 * C / ε)⁻¹ := mul_le_mul_of_nonneg_left hpow hCpos.le
      _ = ε / 2 := by field_simp
      _ ≤ ε := by linarith
  have hlo : 1 - ε ≤ E₀ l p / (gap l * (p : ℝ) * (1 - (p : ℝ) / V l)) := by
    rw [le_div_iff₀ hdenom_pos]
    have h := hlb l p hp1 hp2
    have h1 : 1 - ε ≤ 1 - C * R l ^ (-(4 : ℝ) / 13) := by linarith
    nlinarith
  have hhi : E₀ l p / (gap l * (p : ℝ) * (1 - (p : ℝ) / V l)) ≤ 1 + ε := by
    by_cases hsmall : p ^ 4 ≤ (l + 3) ^ 11
    · exact final_upper_small_bound hε (by omega : 10 ^ 9 ≤ L1) (by omega) hl hp1 hp2 hsmall
    · push Not at hsmall
      rw [div_le_iff₀ hdenom_pos]
      have hu := E₀_upper_large (by omega : 10 ^ 9 ≤ l) hp1 hp2 hsmall
      have hR400 : 400 / ε ≤ R l := by
        have hc : ((Nat.ceil (400 / ε) : ℕ) : ℝ) ≤ (L1 : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (400 / ε) ≤ L1)
        linarith [Nat.le_ceil (400 / ε)]
      have h200 : 200 / R l ≤ ε := by
        calc 200 / R l ≤ 200 / (400 / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hR400
          _ = ε / 2 := by field_simp; ring
          _ ≤ ε := by linarith
      nlinarith
  rw [abs_le]; constructor <;> linarith

end FerroSpinGap

theorem Conjectures.EdgePublic.FerroSpinGapUniformSectors : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let fix := fun {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) =>
 (((Finset.univ.powersetCard p).filter (fun A : Finset (X l) => A.image σ = A)).card:ℝ)
let W := fun l t p => bg l t (fix p)-(if p = 0 then 0 else bg l t (fix (p-1)))
let pr := fun l t p => ((V l:ℝ)-2*p+1)*W l t p/Z l t

∃ E₀ : ℕ → ℕ → ℝ,
 (∀ l p : ℕ, 2*p ≤ V l →
 Filter.Tendsto (fun t : ℝ => -Real.log (W l t p)/t) Filter.atTop (nhds (E₀ l p))) ∧
 ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L, ∀ p : ℕ, 1 ≤ p → 2*p ≤ V l →
 |E₀ l p/(gap l*(p:ℝ)*(1-(p:ℝ)/V l))-1| ≤ ε)) := by
  classical
  exact ⟨FerroSpinGap.E₀, FerroSpinGap.E₀_tendsto, FerroSpinGap.final_asymptotic⟩
