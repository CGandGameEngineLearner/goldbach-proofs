import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

noncomputable section
namespace Bh02Proof
open Complex Filter Topology MeasureTheory Set Finset

private def B1 (u : ℝ) : ℝ := Int.fract u - 1 / 2
private def B2 (u : ℝ) : ℝ := (Int.fract u ^ 2 - Int.fract u + 1 / 6) / 2

private lemma abs_B2_le (u : ℝ) : |B2 u| ≤ 1 / 12 := by
  have h0 : 0 ≤ Int.fract u := Int.fract_nonneg u
  have h1 : Int.fract u ≤ 1 := (Int.fract_lt_one u).le
  unfold B2
  rw [abs_le]
  constructor <;> nlinarith

private lemma B2_periodic : Function.Periodic B2 1 := by
  intro u
  unfold B2
  rw [Int.fract_add_one]

private lemma B2_continuous : Continuous B2 := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hi : Int.fract u = 0
  · have hfloor : (⌊u⌋ : ℝ) = u := by
      have := Int.fract_add_floor u
      linarith
    have hcont_r : ContinuousWithinAt B2 (Ici u) u := by
      have hsub : ∀ x ∈ Ico u (u + 1), B2 x = ((x - u) ^ 2 - (x - u) + 1 / 6) / 2 := by
        intro x hx
        have hf : ⌊x⌋ = ⌊u⌋ := by
          rw [Int.floor_eq_iff]
          rw [hfloor]
          exact ⟨hx.1, hx.2⟩
        unfold B2 Int.fract
        rw [hf, hfloor]
      have hc : ContinuousWithinAt (fun x : ℝ => ((x - u) ^ 2 - (x - u) + 1 / 6) / 2) (Ici u) u :=
        (by fun_prop : Continuous _).continuousWithinAt
      have hev : B2 =ᶠ[𝓝[≥] u] fun x => ((x - u) ^ 2 - (x - u) + 1 / 6) / 2 := by
        filter_upwards [Ico_mem_nhdsGE (by linarith : u < u + 1)] with x hx
        exact hsub x hx
      exact hc.congr_of_eventuallyEq hev (by simp [B2, hi])
    have hcont_l : ContinuousWithinAt B2 (Iic u) u := by
      have hsub : ∀ x ∈ Ico (u - 1) u, B2 x = ((x - (u - 1)) ^ 2 - (x - (u - 1)) + 1 / 6) / 2 := by
        intro x hx
        have hf : (⌊x⌋ : ℝ) = u - 1 := by
          have : ⌊x⌋ = ⌊u⌋ - 1 := by
            rw [Int.floor_eq_iff]; push_cast; rw [hfloor]; exact ⟨hx.1, by linarith [hx.2]⟩
          rw [this]; push_cast; rw [hfloor]
        unfold B2 Int.fract
        rw [hf]
      have hc : ContinuousWithinAt (fun x : ℝ => ((x - (u - 1)) ^ 2 - (x - (u - 1)) + 1 / 6) / 2) (Iic u) u :=
        (by fun_prop : Continuous _).continuousWithinAt
      have hev : B2 =ᶠ[𝓝[≤] u] fun x => ((x - (u - 1)) ^ 2 - (x - (u - 1)) + 1 / 6) / 2 := by
        filter_upwards [Ioc_mem_nhdsLE (by linarith : u - 1 < u)] with x hx
        by_cases hxu : x = u
        · subst hxu; simp [B2, hi]
        · exact hsub x ⟨hx.1.le, lt_of_le_of_ne hx.2 hxu⟩
      exact hc.congr_of_eventuallyEq hev (by simp [B2, hi])
    exact continuousAt_iff_continuous_left'_right'.mpr
      ⟨hcont_l.mono Iio_subset_Iic_self, hcont_r.mono Ioi_subset_Ici_self⟩
  · have hpos : 0 < Int.fract u := lt_of_le_of_ne (Int.fract_nonneg u) (Ne.symm hi)
    have hlt : Int.fract u < 1 := Int.fract_lt_one u
    have hev : ∀ᶠ x in 𝓝 u, ⌊x⌋ = ⌊u⌋ := by
      have ha : (⌊u⌋ : ℝ) < u := by linarith [Int.fract_add_floor u]
      have hb : u < (⌊u⌋ : ℝ) + 1 := by linarith [Int.fract_add_floor u]
      filter_upwards [Ioo_mem_nhds ha hb] with x hx
      exact Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩
    have hc : ContinuousAt (fun x : ℝ => ((x - (⌊u⌋ : ℝ)) ^ 2 - (x - (⌊u⌋ : ℝ)) + 1 / 6) / 2) u :=
      (by fun_prop : Continuous _).continuousAt
    exact hc.congr (hev.mono fun x hx => by unfold B2 Int.fract; rw [hx])

private lemma B2_fourier_eq (u : ℝ) :
    (B2 u : ℂ) = ∑' k : ℤ, (if k = 0 then (0 : ℂ) else (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2)⁻¹) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc 1 0 (fun x => (B2 x : ℂ)),
      AddCircle.liftIoc_zero_continuous
        (by simp [show B2 0 = B2 1 by simpa using (B2_periodic 0).symm])
        (Complex.continuous_ofReal.comp B2_continuous).continuousOn⟩
  have hg_val : ∀ x : ℝ, g (x : AddCircle (1 : ℝ)) = (B2 x : ℂ) := by
    intro x
    let y : ℝ := if Int.fract x = 0 then 1 else Int.fract x
    have hy_mem : y ∈ Set.Ioc (0 : ℝ) 1 := by
      dsimp only [y]
      split_ifs with h0
      · exact ⟨by norm_num, le_rfl⟩
      · exact ⟨lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h0), (Int.fract_lt_one x).le⟩
    have hy_coe : (y : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      dsimp only [y]
      split_ifs with h0
      · refine ⟨⌊x⌋ - 1, ?_⟩
        rw [zsmul_eq_mul, mul_one]; push_cast
        linarith [Int.fract_add_floor x]
      · refine ⟨⌊x⌋, ?_⟩
        rw [zsmul_eq_mul, mul_one]
        linarith [Int.fract_add_floor x]
    have hBy : B2 y = B2 x := by
      dsimp only [y]
      split_ifs with h0
      · simp [B2, h0]
      · unfold B2; rw [Int.fract_fract]
    change AddCircle.liftIoc 1 0 (fun z => (B2 z : ℂ)) (x : AddCircle (1 : ℝ)) = (B2 x : ℂ)
    rw [← hy_coe, AddCircle.liftIoc_zero_coe_apply hy_mem, hBy]
  have hcoeff : ∀ k : ℤ, fourierCoeff g k =
      if k = 0 then (0 : ℂ) else (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2)⁻¹ := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral g k 0]
    simp only [one_div, inv_one, one_smul, zero_add]
    have hrew : (∫ x in (0 : ℝ)..1, fourier (-k) (x : AddCircle (1 : ℝ)) • g (x : AddCircle (1 : ℝ))) =
        ∫ x in (0 : ℝ)..1, (((x ^ 2 - x + 1 / 6) / 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rw [smul_eq_mul, hg_val, mul_comm, fourier_coe_apply]
      have hb2_eq : B2 x = (x ^ 2 - x + 1 / 6) / 2 := by
        by_cases hx1 : x = 1
        · subst hx1; simp [B2]
        · have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
          simp [B2, hf]
      rw [hb2_eq]
      congr 2; push_cast; ring
    rw [hrew]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [intervalIntegral.integral_ofReal]
      have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y : ℝ => y ^ 3 / 6 - y ^ 2 / 4 + y / 12) ((x ^ 2 - x + 1 / 6) / 2) x := by
        intro x _
        have h := (((hasDerivAt_pow 3 x).div_const 6).sub ((hasDerivAt_pow 2 x).div_const 4)).add
          ((hasDerivAt_id x).div_const 12)
        exact h.congr_deriv (by ring)
      have hc0 : Continuous (fun x : ℝ => (x ^ 2 - x + 1 / 6) / 2) :=
        (((continuous_pow 2).sub continuous_id).add continuous_const).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc0.intervalIntegrable _ _)]
      norm_num
    · simp only [hk, ↓reduceIte]
      set ω : ℂ := -2 * Real.pi * Complex.I * (k : ℂ)
      have hω_ne : ω ≠ 0 := by
        have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        simp [ω, Real.pi_ne_zero, Complex.I_ne_zero, hk']
      have hω_sq : ω ^ 2 = -(4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
        simp only [ω]; ring_nf; rw [Complex.I_sq]; ring
      let F : ℝ → ℂ := fun x =>
        ((((x ^ 2 - x + 1 / 6) / 2 : ℝ) : ℂ) / ω -
          (((x - 1 / 2 : ℝ) : ℂ) / ω ^ 2) +
          (1 : ℂ) / ω ^ 3) * Complex.exp (ω * (x : ℂ))
      have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F ((((x ^ 2 - x + 1 / 6) / 2 : ℝ) : ℂ) * Complex.exp (ω * (x : ℂ))) x := by
        intro x _
        have he : HasDerivAt (fun y : ℝ => Complex.exp (ω * (y : ℂ))) (ω * Complex.exp (ω * (x : ℂ))) x :=
          (((hasDerivAt_id x).ofReal_comp.const_mul ω).cexp).congr_deriv (by simp [mul_comm])
        have hp : HasDerivAt (fun y : ℝ =>
            (((y ^ 2 - y + 1 / 6) / 2 : ℝ) : ℂ) / ω -
              (((y - 1 / 2 : ℝ) : ℂ) / ω ^ 2) + (1 : ℂ) / ω ^ 3)
            ((((x - 1 / 2 : ℝ) : ℂ) / ω) - (1 : ℂ) / ω ^ 2) x := by
          have h1 : HasDerivAt (fun y : ℝ => (y ^ 2 - y + 1 / 6) / 2) (x - 1 / 2) x :=
            (((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).add_const _).div_const 2 |>.congr_deriv (by ring)
          have h2 : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const _
          exact ((h1.ofReal_comp.div_const ω).sub (h2.ofReal_comp.div_const (ω ^ 2))).add_const _
        exact (hp.mul he).congr_deriv (by field_simp [hω_ne]; ring)
      have hc1 : Continuous (fun x : ℝ =>
          (((x ^ 2 - x + 1 / 6) / 2 : ℝ) : ℂ) * Complex.exp (ω * (x : ℂ))) :=
        (Complex.continuous_ofReal.comp ((((continuous_pow 2).sub continuous_id).add continuous_const).div_const 2)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc1.intervalIntegrable _ _)]
      have he1 : Complex.exp ω = 1 := by
        rw [show ω = (-k : ℤ) * (2 * Real.pi * Complex.I) by simp [ω]; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-k)
      simp only [F, Complex.ofReal_one, Complex.ofReal_zero, mul_one, he1, mul_zero, Complex.exp_zero]
      have hdiff :
          ((((1 : ℝ) ^ 2 - 1 + 1 / 6) / 2 : ℝ) : ℂ) / ω - (((1 : ℝ) - 1 / 2 : ℝ) : ℂ) / ω ^ 2 +
            1 / ω ^ 3 -
          (((((0 : ℝ) ^ 2 - 0 + 1 / 6) / 2 : ℝ) : ℂ) / ω - (((0 : ℝ) - 1 / 2 : ℝ) : ℂ) / ω ^ 2 +
            1 / ω ^ 3) = -1 / ω ^ 2 := by
        norm_num; ring
      rw [hdiff, hω_sq]
      field_simp [Real.pi_ne_zero, Int.cast_ne_zero.mpr hk]
  have hsumm : Summable (fourierCoeff g) := by
    rw [show fourierCoeff g = fun k : ℤ => if k = 0 then (0 : ℂ) else (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2)⁻¹
      from funext hcoeff]
    have hpos : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
    have hz : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else (4 * Real.pi ^ 2 * (k : ℝ) ^ 2)⁻¹) := by
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
      · refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
          (hpos.mul_left (4 * Real.pi ^ 2)⁻¹)
        split_ifs
        · positivity
        · rw [Int.cast_natCast, mul_inv]
      · refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
          (hpos.mul_left (4 * Real.pi ^ 2)⁻¹)
        split_ifs
        · positivity
        · rw [Int.cast_neg, Int.cast_natCast, neg_sq, mul_inv]
    refine Summable.of_norm_bounded hz fun k => ?_
    split_ifs
    · simp
    · simp only [norm_inv, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast, sq_abs]
      exact le_rfl
  have hhs := has_pointwise_sum_fourier_series_of_summable hsumm (u : AddCircle (1 : ℝ))
  rw [hg_val] at hhs
  have heq := hhs.tsum_eq.symm
  rw [heq]
  refine tsum_congr fun k => ?_
  rw [smul_eq_mul, hcoeff, fourier_coe_apply]
  congr 2; push_cast; ring

private lemma osc_tail_bound {σ₁ t : ℝ} (hσlo : -1 / 4 < σ₁) (hσhi : σ₁ < 0)
    {M : ℕ} (hM : 1 ≤ M) (ht : |t| ≤ Real.pi * (M : ℝ)) {k : ℤ} (hk : k ≠ 0) :
    ‖∫ u in Ioi (M : ℝ), Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
      (u : ℂ) ^ (-(((σ₁ : ℂ) + (t : ℂ) * Complex.I) + 2))‖ ≤
    4 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hpi : 0 < Real.pi := Real.pi_pos
  let φ : ℝ → ℝ := fun u => 2 * Real.pi * (k : ℝ) * u - t * Real.log u
  let φ' : ℝ → ℝ := fun u => 2 * Real.pi * (k : ℝ) - t / u
  let φ'' : ℝ → ℝ := fun u => t / u ^ 2
  have hφ'_ge : ∀ u : ℝ, (M : ℝ) ≤ u → Real.pi * |(k : ℝ)| ≤ |φ' u| := by
    intro u hu
    have htu : |t / u| ≤ Real.pi * |(k : ℝ)| := by
      rw [abs_div, abs_of_pos (hM0.trans_le hu)]
      calc |t| / u ≤ |t| / (M : ℝ) := div_le_div_of_nonneg_left (abs_nonneg t) hM0 hu
        _ ≤ Real.pi * (M : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right ht hM0.le
        _ = Real.pi := by field_simp
        _ ≤ Real.pi * |(k : ℝ)| := le_mul_of_one_le_right hpi.le hk_abs
    have hrev := abs_sub_abs_le_abs_sub (2 * Real.pi * (k : ℝ)) (t / u)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi] at hrev
    dsimp only [φ']; linarith
  have hφ'_ne : ∀ u : ℝ, (M : ℝ) ≤ u → φ' u ≠ 0 := fun u hu h0 => by
    have := hφ'_ge u hu; rw [h0, abs_zero] at this; nlinarith
  have hφ''_le : ∀ u : ℝ, (M : ℝ) ≤ u → |φ'' u| ≤ Real.pi / u := by
    intro u hu
    have hu0 : 0 < u := hM0.trans_le hu
    dsimp only [φ'']
    rw [abs_div, abs_of_pos (sq_pos_of_pos hu0), sq, ← div_div]
    refine div_le_div_of_nonneg_right ?_ hu0.le
    calc |t| / u ≤ |t| / (M : ℝ) := div_le_div_of_nonneg_left (abs_nonneg t) hM0 hu
      _ ≤ Real.pi * (M : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right ht hM0.le
      _ = Real.pi := by field_simp
  let G : ℝ → ℂ := fun u => Complex.exp ((φ u : ℝ) * Complex.I) *
    (((u ^ (-σ₁ - 2) / φ' u : ℝ) : ℂ) / Complex.I)
  let H : ℝ → ℂ := fun u => Complex.exp ((φ u : ℝ) * Complex.I) *
    ((((-σ₁ - 2) * u ^ (-σ₁ - 3) / φ' u - u ^ (-σ₁ - 2) * φ'' u / (φ' u) ^ 2 : ℝ) : ℂ) / Complex.I)
  have hrew : ∀ u : ℝ, (M : ℝ) ≤ u →
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
        (u : ℂ) ^ (-(((σ₁ : ℂ) + (t : ℂ) * Complex.I) + 2)) =
      Complex.exp ((φ u : ℝ) * Complex.I) * ((u ^ (-σ₁ - 2) : ℝ) : ℂ) := by
    intro u hu
    have hu0 : 0 < u := hM0.trans_le hu
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne'),
      ← Complex.ofReal_log hu0.le, ← Complex.exp_add,
      Real.rpow_def_of_pos hu0, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp only [φ]; push_cast; ring
  have hderiv : ∀ u : ℝ, (M : ℝ) ≤ u →
      HasDerivAt G (Complex.exp ((φ u : ℝ) * Complex.I) * ((u ^ (-σ₁ - 2) : ℝ) : ℂ) + H u) u := by
    intro u hu
    have hu0 : 0 < u := hM0.trans_le hu
    have hfne : φ' u ≠ 0 := hφ'_ne u hu
    have hdφ : HasDerivAt φ (φ' u) u := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (k : ℝ) * x) (2 * Real.pi * (k : ℝ)) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * (k : ℝ))
      have h2 : HasDerivAt (fun x : ℝ => t * Real.log x) (t * u⁻¹) u :=
        (Real.hasDerivAt_log hu0.ne').const_mul t
      exact (h1.sub h2).congr_deriv (by dsimp only [φ']; rw [div_eq_mul_inv])
    have hdφ' : HasDerivAt φ' (φ'' u) u := by
      have h1 : HasDerivAt (fun x : ℝ => t / x) (-t / u ^ 2) u := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_inv hu0.ne').const_mul t)
      exact ((hasDerivAt_const u (2 * Real.pi * (k : ℝ))).sub h1).congr_deriv (by
        dsimp only [φ'']; rw [zero_sub, neg_div, neg_neg])
    have hdp : HasDerivAt (fun x : ℝ => x ^ (-σ₁ - 2)) ((-σ₁ - 2) * u ^ (-σ₁ - 3)) u := by
      have := Real.hasDerivAt_rpow_const (x := u) (p := -σ₁ - 2) (Or.inl hu0.ne')
      exact this.congr_deriv (by ring_nf)
    have hdg : HasDerivAt (fun x : ℝ => x ^ (-σ₁ - 2) / φ' x)
        ((-σ₁ - 2) * u ^ (-σ₁ - 3) / φ' u - u ^ (-σ₁ - 2) * φ'' u / (φ' u) ^ 2) u := by
      exact (hdp.div hdφ' hfne).congr_deriv (by field_simp [hfne])
    have hde : HasDerivAt (fun x : ℝ => Complex.exp ((φ x : ℝ) * Complex.I))
        ((φ' u : ℂ) * Complex.I * Complex.exp ((φ u : ℝ) * Complex.I)) u :=
      (((hdφ.ofReal_comp).mul_const Complex.I).cexp).congr_deriv (by ring)
    have hprod := hde.mul (hdg.ofReal_comp.div_const Complex.I)
    refine hprod.congr_deriv ?_
    dsimp only [H]
    have hfneC : (φ' u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfne
    have hIinv : (Complex.I : ℂ)⁻¹ = -Complex.I := Complex.inv_I
    rw [div_eq_mul_inv, div_eq_mul_inv, hIinv]
    push_cast
    field_simp [hfneC]
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    ring
  have hH_le : ∀ u : ℝ, (M : ℝ) ≤ u →
      ‖H u‖ ≤ 3 * u ^ (-σ₁ - 3) / (Real.pi * |(k : ℝ)|) := by
    intro u hu
    have hu0 : 0 < u := hM0.trans_le hu
    have hfg := hφ'_ge u hu
    have hfpos : 0 < Real.pi * |(k : ℝ)| := by positivity
    dsimp only [H]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, Complex.norm_I, div_one,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 : |(-σ₁ - 2) * u ^ (-σ₁ - 3) / φ' u| ≤ 2 * u ^ (-σ₁ - 3) / (Real.pi * |(k : ℝ)|) := by
      rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
      have hcoef : |-σ₁ - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hcoef (Real.rpow_pos_of_pos hu0 _).le) hfpos hfg
    have h2 : |u ^ (-σ₁ - 2) * φ'' u / (φ' u) ^ 2| ≤ u ^ (-σ₁ - 3) / (Real.pi * |(k : ℝ)|) := by
      rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _), abs_pow]
      have hpow_eq : u ^ (-σ₁ - 2) * (Real.pi / u) = Real.pi * u ^ (-σ₁ - 3) := by
        rw [show -σ₁ - 3 = (-σ₁ - 2) + (-1) by ring, Real.rpow_add hu0, Real.rpow_neg_one]; ring
      have hnum : u ^ (-σ₁ - 2) * |φ'' u| ≤ Real.pi * u ^ (-σ₁ - 3) :=
        (mul_le_mul_of_nonneg_left (hφ''_le u hu) (Real.rpow_pos_of_pos hu0 _).le).trans_eq hpow_eq
      have hden : (Real.pi * |(k : ℝ)|) ^ 2 ≤ |φ' u| ^ 2 :=
        pow_le_pow_left₀ hfpos.le hfg 2
      have hstep := div_le_div₀ (by positivity) hnum (pow_pos hfpos 2) hden
      refine hstep.trans ?_
      rw [sq, show Real.pi * |(k : ℝ)| * (Real.pi * |(k : ℝ)|) =
        Real.pi * (|(k : ℝ)| * (Real.pi * |(k : ℝ)|)) by ring,
        mul_div_mul_left _ _ hpi.ne']
      calc u ^ (-σ₁ - 3) / (|(k : ℝ)| * (Real.pi * |(k : ℝ)|))
          ≤ u ^ (-σ₁ - 3) / (1 * (Real.pi * |(k : ℝ)|)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hk_abs hfpos.le)
        _ = u ^ (-σ₁ - 3) / (Real.pi * |(k : ℝ)|) := by rw [one_mul]
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hbound_R : ∀ R : ℝ, (M : ℝ) ≤ R →
      ‖∫ u in (M : ℝ)..R, Complex.exp ((φ u : ℝ) * Complex.I) * ((u ^ (-σ₁ - 2) : ℝ) : ℂ)‖ ≤
        (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) +
        R ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) +
        3 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) := by
    intro R hR
    have hcontH : ContinuousOn H (uIcc (M : ℝ) R) := by
      rw [uIcc_of_le hR]
      intro u hu
      have hu0 : 0 < u := hM0.trans_le hu.1
      have hfne : φ' u ≠ 0 := hφ'_ne u hu.1
      have hcφ : ContinuousAt φ u := by
        dsimp only [φ]
        exact (continuous_const.mul continuous_id).continuousAt.sub
          (continuousAt_const.mul (Real.continuousAt_log hu0.ne'))
      have hcφ' : ContinuousAt φ' u := by
        dsimp only [φ']
        exact continuousAt_const.sub (continuousAt_const.div continuousAt_id hu0.ne')
      have hcφ'' : ContinuousAt φ'' u := by
        dsimp only [φ'']
        exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0.ne')
      have hcp1 : ContinuousAt (fun x : ℝ => x ^ (-σ₁ - 2)) u :=
        Real.continuousAt_rpow_const _ _ (Or.inl hu0.ne')
      have hcp2 : ContinuousAt (fun x : ℝ => x ^ (-σ₁ - 3)) u :=
        Real.continuousAt_rpow_const _ _ (Or.inl hu0.ne')
      have hinner : ContinuousAt (fun x : ℝ =>
          (-σ₁ - 2) * x ^ (-σ₁ - 3) / φ' x - x ^ (-σ₁ - 2) * φ'' x / (φ' x) ^ 2) u :=
        ((continuousAt_const.mul hcp2).div hcφ' hfne).sub
          ((hcp1.mul hcφ'').div (hcφ'.pow 2) (pow_ne_zero 2 hfne))
      exact ((Complex.continuous_exp.continuousAt.comp (hcφ.ofReal.mul continuousAt_const)).mul
        (hinner.ofReal.div_const Complex.I)).continuousWithinAt
    have hcontF : ContinuousOn
        (fun u : ℝ => Complex.exp ((φ u : ℝ) * Complex.I) * ((u ^ (-σ₁ - 2) : ℝ) : ℂ))
        (uIcc (M : ℝ) R) := by
      rw [uIcc_of_le hR]
      intro u hu
      have hu0 : 0 < u := hM0.trans_le hu.1
      have hcφ : ContinuousAt φ u :=
        (continuous_const.mul continuous_id).continuousAt.sub
          (continuousAt_const.mul (Real.continuousAt_log hu0.ne'))
      exact ((Complex.continuous_exp.continuousAt.comp (hcφ.ofReal.mul continuousAt_const)).mul
        (Real.continuousAt_rpow_const _ _ (Or.inl hu0.ne')).ofReal).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hderiv u (by rw [uIcc_of_le hR] at hu; exact hu.1))
      ((hcontF.add hcontH).intervalIntegrable)
    rw [intervalIntegral.integral_add hcontF.intervalIntegrable hcontH.intervalIntegrable] at hftc
    have heq : (∫ u in (M : ℝ)..R, Complex.exp ((φ u : ℝ) * Complex.I) * ((u ^ (-σ₁ - 2) : ℝ) : ℂ)) =
        G R - G M - ∫ u in (M : ℝ)..R, H u := by linear_combination hftc
    have hG_le : ∀ u : ℝ, (M : ℝ) ≤ u → ‖G u‖ ≤ u ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) := by
      intro u hu
      have hu0 : 0 < u := hM0.trans_le hu
      dsimp only [G]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, Complex.norm_I, div_one,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
      exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hu0 _).le (by positivity) (hφ'_ge u hu)
    have hHint : ‖∫ u in (M : ℝ)..R, H u‖ ≤ 3 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hR).trans ?_
      have hdom : ContinuousOn (fun u : ℝ => 3 * u ^ (-σ₁ - 3) / (Real.pi * |(k : ℝ)|)) (uIcc (M : ℝ) R) := by
        rw [uIcc_of_le hR]
        intro u hu
        exact ((continuousAt_const.mul (Real.continuousAt_rpow_const _ _
          (Or.inl (hM0.trans_le hu.1).ne'))).div_const _).continuousWithinAt
      calc (∫ u in (M : ℝ)..R, ‖H u‖)
          ≤ ∫ u in (M : ℝ)..R, 3 * u ^ (-σ₁ - 3) / (Real.pi * |(k : ℝ)|) :=
            intervalIntegral.integral_mono_on hR hcontH.norm.intervalIntegrable
              hdom.intervalIntegrable fun u hu => hH_le u hu.1
        _ = (3 / (Real.pi * |(k : ℝ)|)) * ∫ u in (M : ℝ)..R, u ^ (-σ₁ - 3) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u _ => by ring
        _ = (3 / (Real.pi * |(k : ℝ)|)) *
              ((R ^ (-σ₁ - 2) - (M : ℝ) ^ (-σ₁ - 2)) / (-σ₁ - 2)) := by
            rw [integral_rpow (Or.inr ⟨by linarith, fun h => by
              rw [Set.uIcc_of_le hR] at h; linarith [h.1]⟩),
              show (-σ₁ - 3 : ℝ) + 1 = -σ₁ - 2 by ring]
        _ ≤ (3 / (Real.pi * |(k : ℝ)|)) * ((M : ℝ) ^ (-σ₁ - 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hposR : 0 ≤ R ^ (-σ₁ - 2) := Real.rpow_nonneg (hM0.le.trans hR) _
            have hposM : 0 ≤ (M : ℝ) ^ (-σ₁ - 2) := by positivity
            have hpos_d : 0 < σ₁ + 2 := by linarith
            have heq_d : (R ^ (-σ₁ - 2) - (M : ℝ) ^ (-σ₁ - 2)) / (-σ₁ - 2) =
                ((M : ℝ) ^ (-σ₁ - 2) - R ^ (-σ₁ - 2)) / (σ₁ + 2) := by
              rw [show -σ₁ - 2 = -(σ₁ + 2) by ring, div_neg]; ring
            rw [heq_d, div_le_iff₀ hpos_d]
            have : (M : ℝ) ^ (-σ₁ - 2) * 1 ≤ (M : ℝ) ^ (-σ₁ - 2) * (σ₁ + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hposM
            linarith
        _ = 3 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) := by ring
    rw [heq]
    calc ‖G R - G M - ∫ u in (M : ℝ)..R, H u‖
        ≤ ‖G R - G M‖ + ‖∫ u in (M : ℝ)..R, H u‖ := norm_sub_le _ _
      _ ≤ ‖G R‖ + ‖G M‖ + ‖∫ u in (M : ℝ)..R, H u‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ R ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) +
            (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) +
            3 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) := by
          exact add_le_add (add_le_add (hG_le R hR) (hG_le M le_rfl)) hHint
      _ = _ := by ring
  have hint : IntegrableOn (fun u : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
        (u : ℂ) ^ (-(((σ₁ : ℂ) + (t : ℂ) * Complex.I) + 2))) (Ioi (M : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -σ₁ - 2 < -1) hM0).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hu0 : 0 < u := hM0.trans hu
      exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt.mul
        (continuousAt_ofReal_cpow_const _ _ (Or.inr hu0.ne'))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hM0.trans hu
      rw [hrew u hu.le, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
  have htend1 : Tendsto (fun R : ℝ =>
      ‖∫ u in (M : ℝ)..R, Complex.exp ((φ u : ℝ) * Complex.I) * ((u ^ (-σ₁ - 2) : ℝ) : ℂ)‖)
      atTop (𝓝 ‖∫ u in Ioi (M : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
          (u : ℂ) ^ (-(((σ₁ : ℂ) + (t : ℂ) * Complex.I) + 2))‖) := by
    have h := intervalIntegral_tendsto_integral_Ioi (M : ℝ) hint tendsto_id
    have hev : (fun R : ℝ => ‖∫ u in (M : ℝ)..R,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
          (u : ℂ) ^ (-(((σ₁ : ℂ) + (t : ℂ) * Complex.I) + 2))‖) =ᶠ[atTop]
      fun R : ℝ => ‖∫ u in (M : ℝ)..R, Complex.exp ((φ u : ℝ) * Complex.I) * ((u ^ (-σ₁ - 2) : ℝ) : ℂ)‖ := by
      filter_upwards [eventually_ge_atTop (M : ℝ)] with R hR
      refine congrArg norm (intervalIntegral.integral_congr fun u hu => ?_)
      rw [Set.uIcc_of_le hR] at hu
      exact hrew u hu.1
    exact h.norm.congr' hev
  have htend2 : Tendsto (fun R : ℝ =>
      (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) +
      R ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) +
      3 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|))
      atTop (𝓝 (4 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|))) := by
    have hr := (tendsto_rpow_neg_atTop (by linarith : 0 < σ₁ + 2)).div_const (Real.pi * |(k : ℝ)|)
    have hr' : Tendsto (fun R : ℝ => R ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|)) atTop (𝓝 0) := by
      rw [zero_div] at hr; exact hr.congr fun R => by congr 2; ring
    have hsum := ((tendsto_const_nhds (x := (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|))).add hr').add
      (tendsto_const_nhds (x := 3 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|)))
    have heq : (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) + 0 +
        3 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) =
        4 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|) := by ring
    rwa [heq] at hsum
  exact le_of_tendsto_of_tendsto htend1 htend2 (eventually_atTop.mpr ⟨M, hbound_R⟩)

private lemma hasDerivAt_ofReal_cpow_aux {u : ℝ} (hu : 0 < u) (p : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ p) (p * (u : ℂ) ^ (p - 1)) u := by
  have heq : (fun x : ℝ => (x : ℂ) ^ p) =ᶠ[𝓝 u] fun x : ℝ => Complex.exp (p * (Real.log x : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le, mul_comm]
  have hd : HasDerivAt (fun x : ℝ => Complex.exp (p * (Real.log x : ℂ)))
      (Complex.exp (p * (Real.log u : ℂ)) * (p * ((u⁻¹ : ℝ) : ℂ))) u :=
    (Complex.hasDerivAt_exp _).comp u (((Real.hasDerivAt_log hu.ne').ofReal_comp).const_mul p)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log hu.le, Complex.ofReal_inv]
  rw [show ((Real.log u : ℝ) : ℂ) * (p - 1) = p * ((Real.log u : ℝ) : ℂ) + (-((Real.log u : ℝ) : ℂ)) by ring,
    Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hu]
  ring

private lemma euler_maclaurin_second_order {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) -
      (N : ℂ) ^ (1 - s) / (1 - s) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
      (1 / 12 : ℂ) * s * (N : ℂ) ^ (-s - 1) -
      s * (s + 1) * ∫ u in Ioi (N : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have hunit : ∀ (n : ℕ), 1 ≤ n → ∀ z : ℂ, z ≠ 1 →
      (∫ u in (n : ℝ)..(n + 1 : ℕ), (u : ℂ) ^ (-z)) =
        (((n + 1 : ℕ) : ℂ) ^ (-z) + (n : ℂ) ^ (-z)) / 2 +
        (z / 12) * (((n + 1 : ℕ) : ℂ) ^ (-z - 1) - (n : ℂ) ^ (-z - 1)) +
        z * (z + 1) * ∫ u in (n : ℝ)..(n + 1 : ℕ), (B2 u : ℂ) * (u : ℂ) ^ (-z - 2) := by
    intro n hn z _
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hstep1 : (∫ u in (n : ℝ)..(n + 1 : ℕ), (u : ℂ) ^ (-z)) =
        (((n + 1 : ℕ) : ℂ) ^ (-z) + (n : ℂ) ^ (-z)) / 2 +
        z * ∫ u in (n : ℝ)..(n + 1 : ℕ), ((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) := by
      let F1 : ℝ → ℂ := fun u => ((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z)
      have hF1 : ∀ u ∈ Set.uIcc (n : ℝ) (n + 1 : ℕ),
          HasDerivAt F1 ((u : ℂ) ^ (-z) -
            z * (((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1))) u := by
        intro u hu
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at hu
        have hu0 : 0 < u := hn0.trans_le hu.1
        have h1 : HasDerivAt (fun x : ℝ => ((x - (n : ℝ) - 1 / 2 : ℝ) : ℂ)) 1 u :=
          (((hasDerivAt_id u).sub_const _).sub_const _).ofReal_comp
        have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-z)) ((-z) * (u : ℂ) ^ (-z - 1)) u :=
          hasDerivAt_ofReal_cpow_aux hu0 (-z)
        exact (h1.mul h2).congr_deriv (by ring)
      have hc1 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-z)) (Set.uIcc (n : ℝ) (n + 1 : ℕ)) := by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)]
        intro u hu
        exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (hn0.trans_le hu.1).ne')).continuousWithinAt
      have hc2 : ContinuousOn (fun u : ℝ => ((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1))
          (Set.uIcc (n : ℝ) (n + 1 : ℕ)) := by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)]
        intro u hu
        exact ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).sub continuous_const)).continuousAt.mul
          (continuousAt_ofReal_cpow_const _ _ (Or.inr (hn0.trans_le hu.1).ne'))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF1
        (hc1.sub (continuousOn_const.mul hc2)).intervalIntegrable
      have hsub_int : (∫ u in (n : ℝ)..(n + 1 : ℕ),
            ((u : ℂ) ^ (-z) - z * (((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)))) =
          (∫ u in (n : ℝ)..(n + 1 : ℕ), (u : ℂ) ^ (-z)) -
          z * ∫ u in (n : ℝ)..(n + 1 : ℕ), ((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) := by
        rw [intervalIntegral.integral_sub hc1.intervalIntegrable (hc2.const_mul z).intervalIntegrable,
          intervalIntegral.integral_const_mul]
      rw [hsub_int] at hftc
      have hb : F1 (n + 1 : ℕ) - F1 n = (((n + 1 : ℕ) : ℂ) ^ (-z) + (n : ℂ) ^ (-z)) / 2 := by
        dsimp only [F1]; push_cast; ring
      rw [hb] at hftc
      linear_combination hftc
    have hstep2 : (∫ u in (n : ℝ)..(n + 1 : ℕ), ((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)) =
        (1 / 12 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ (-z - 1) - (n : ℂ) ^ (-z - 1)) +
        (z + 1) * ∫ u in (n : ℝ)..(n + 1 : ℕ), (B2 u : ℂ) * (u : ℂ) ^ (-z - 2) := by
      let b2 : ℝ → ℝ := fun u => ((u - (n : ℝ)) ^ 2 - (u - (n : ℝ)) + 1 / 6) / 2
      let F2 : ℝ → ℂ := fun u => (b2 u : ℂ) * (u : ℂ) ^ (-z - 1)
      have hF2 : ∀ u ∈ Set.uIcc (n : ℝ) (n + 1 : ℕ),
          HasDerivAt F2 (((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) -
            (z + 1) * ((b2 u : ℂ) * (u : ℂ) ^ (-z - 2))) u := by
        intro u hu
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at hu
        have hu0 : 0 < u := hn0.trans_le hu.1
        have h1 : HasDerivAt (fun x : ℝ => (b2 x : ℂ)) (((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ)) u := by
          have hb1 : HasDerivAt (fun x : ℝ => x - (n : ℝ)) 1 u := (hasDerivAt_id u).sub_const _
          have hb2 : HasDerivAt b2 (u - (n : ℝ) - 1 / 2) u :=
            (((hb1.pow 2).sub hb1).add_const (1 / 6 : ℝ)).div_const 2 |>.congr_deriv (by ring)
          exact hb2.ofReal_comp
        have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-z - 1)) ((-z - 1) * (u : ℂ) ^ (-z - 2)) u :=
          (hasDerivAt_ofReal_cpow_aux hu0 (-z - 1)).congr_deriv (by ring_nf)
        exact (h1.mul h2).congr_deriv (by ring)
      have hc1 : ContinuousOn (fun u : ℝ => ((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1))
          (Set.uIcc (n : ℝ) (n + 1 : ℕ)) := by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)]
        intro u hu
        exact ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).sub continuous_const)).continuousAt.mul
          (continuousAt_ofReal_cpow_const _ _ (Or.inr (hn0.trans_le hu.1).ne'))).continuousWithinAt
      have hc2 : ContinuousOn (fun u : ℝ => (b2 u : ℂ) * (u : ℂ) ^ (-z - 2))
          (Set.uIcc (n : ℝ) (n + 1 : ℕ)) := by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)]
        intro u hu
        have hcb2 : Continuous b2 :=
          ((((continuous_id.sub continuous_const).pow 2).sub (continuous_id.sub continuous_const)).add continuous_const).div_const 2
        exact ((Complex.continuous_ofReal.comp hcb2).continuousAt.mul
          (continuousAt_ofReal_cpow_const _ _ (Or.inr (hn0.trans_le hu.1).ne'))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF2
        (hc1.sub (continuousOn_const.mul hc2)).intervalIntegrable
      have hsub_int : (∫ u in (n : ℝ)..(n + 1 : ℕ),
            (((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) -
              (z + 1) * ((b2 u : ℂ) * (u : ℂ) ^ (-z - 2)))) =
          (∫ u in (n : ℝ)..(n + 1 : ℕ), ((u - (n : ℝ) - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)) -
          (z + 1) * ∫ u in (n : ℝ)..(n + 1 : ℕ), (b2 u : ℂ) * (u : ℂ) ^ (-z - 2) := by
        rw [intervalIntegral.integral_sub hc1.intervalIntegrable (hc2.const_mul (z + 1)).intervalIntegrable,
          intervalIntegral.integral_const_mul]
      rw [hsub_int] at hftc
      have hb : F2 (n + 1 : ℕ) - F2 n =
          (1 / 12 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ (-z - 1) - (n : ℂ) ^ (-z - 1)) := by
        dsimp only [F2, b2]; push_cast; ring
      rw [hb] at hftc
      have hB2_eq : (∫ u in (n : ℝ)..(n + 1 : ℕ), (b2 u : ℂ) * (u : ℂ) ^ (-z - 2)) =
          ∫ u in (n : ℝ)..(n + 1 : ℕ), (B2 u : ℂ) * (u : ℂ) ^ (-z - 2) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
        simp only [Set.uIoc_of_le (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ (n + 1 : ℕ))] at hu
        by_cases h1 : u = (n + 1 : ℕ)
        · subst h1; simp [b2, B2]
        · have hmem : u ∈ Set.Ico (n : ℝ) (n + 1 : ℕ) := ⟨hu.1.le, lt_of_le_of_ne hu.2 h1⟩
          have hf : Int.fract u = u - (n : ℝ) := by
            unfold Int.fract
            have : ⌊u⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ⟨by simpa using hmem.1, by push_cast at hmem; simpa using hmem.2⟩
            rw [this]; push_cast; rfl
          simp [b2, B2, hf]
      rw [hB2_eq] at hftc
      linear_combination hftc
    rw [hstep1, hstep2]
    ring
  have hfinite : ∀ (K : ℕ), N ≤ K → ∀ z : ℂ, z ≠ 1 →
      (∑ m ∈ Finset.Icc (N + 1) K, (m : ℂ) ^ (-z)) -
        ((K : ℂ) ^ (1 - z) - (N : ℂ) ^ (1 - z)) / (1 - z) =
      ((K : ℂ) ^ (-z) - (N : ℂ) ^ (-z)) / 2 -
        (z / 12) * ((K : ℂ) ^ (-z - 1) - (N : ℂ) ^ (-z - 1)) -
        z * (z + 1) * ∫ u in (N : ℝ)..(K : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-z - 2) := by
    intro K hNK z hz1
    induction K with
    | zero => omega
    | succ K ih =>
      rcases eq_or_lt_of_le hNK with heq | hlt
      · subst heq; simp
      · have ih' := ih (by omega)
        have hK1 : 1 ≤ K := by omega
        have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
        have hunitK := hunit K hK1 z hz1
        have hintK : (∫ u in (K : ℝ)..(K + 1 : ℕ), (u : ℂ) ^ (-z)) =
            (((K + 1 : ℕ) : ℂ) ^ (1 - z) - (K : ℂ) ^ (1 - z)) / (1 - z) := by
          have hF : ∀ u ∈ Set.uIcc (K : ℝ) (K + 1 : ℕ),
              HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - z) / (1 - z)) ((u : ℂ) ^ (-z)) u := by
            intro u hu
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ K)] at hu
            have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
            exact ((hasDerivAt_ofReal_cpow_aux (hK0.trans_le hu.1) (1 - z)).div_const _).congr_deriv
              (by field_simp [h1z]; ring_nf)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
            refine ContinuousOn.intervalIntegrable fun u hu => ?_
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ K)] at hu
            exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (hK0.trans_le hu.1).ne')).continuousWithinAt)]
          push_cast; ring
        have hIcc : Finset.Icc (N + 1) (K + 1) = insert (K + 1) (Finset.Icc (N + 1) K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : K + 1 ∉ Finset.Icc (N + 1) K := by simp
        have hadd : (∫ u in (N : ℝ)..(K + 1 : ℕ), (B2 u : ℂ) * (u : ℂ) ^ (-z - 2)) =
            (∫ u in (N : ℝ)..(K : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-z - 2)) +
            (∫ u in (K : ℝ)..(K + 1 : ℕ), (B2 u : ℂ) * (u : ℂ) ^ (-z - 2)) := by
          refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
          · refine ContinuousOn.intervalIntegrable fun u hu => ?_
            rw [Set.uIcc_of_le (by exact_mod_cast (by omega : N ≤ K))] at hu
            exact ((Complex.continuous_ofReal.comp B2_continuous).continuousAt.mul
              (continuousAt_ofReal_cpow_const _ _
                (Or.inr ((by exact_mod_cast hN : (0 : ℝ) < N).trans_le hu.1).ne'))).continuousWithinAt
          · refine ContinuousOn.intervalIntegrable fun u hu => ?_
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ K)] at hu
            exact ((Complex.continuous_ofReal.comp B2_continuous).continuousAt.mul
              (continuousAt_ofReal_cpow_const _ _ (Or.inr (hK0.trans_le hu.1).ne'))).continuousWithinAt
        rw [hIcc, Finset.sum_insert hnotmem, hadd]
        push_cast at hunitK hintK ih' ⊢
        linear_combination ih' + hintK - hunitK
  let U : Set ℂ := {z : ℂ | -1 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
    exact h1.inter h2
  have hU_conn : IsPreconnected U := by
    let Q1 : Set ℂ := {z : ℂ | -1 < z.re ∧ 0 < z.im}
    let Q2 : Set ℂ := {z : ℂ | -1 < z.re ∧ z.im < 0}
    let Q3 : Set ℂ := {z : ℂ | -1 < z.re ∧ z.re < 1}
    let Q4 : Set ℂ := {z : ℂ | 1 < z.re}
    have hc1 : IsPreconnected Q1 :=
      ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hc2 : IsPreconnected Q2 :=
      ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have hc3 : IsPreconnected Q3 :=
      ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)).isPreconnected
    have hc4 : IsPreconnected Q4 := (convex_halfSpace_re_gt 1).isPreconnected
    have h13 : IsPreconnected (Q1 ∪ Q3) :=
      hc1.union (Complex.I : ℂ) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ hc3
    have h132 : IsPreconnected ((Q1 ∪ Q3) ∪ Q2) :=
      h13.union (-Complex.I : ℂ) (Or.inr ⟨by simp, by simp⟩) ⟨by simp, by simp⟩ hc2
    have h1324 : IsPreconnected (((Q1 ∪ Q3) ∪ Q2) ∪ Q4) :=
      h132.union (2 + Complex.I : ℂ) (Or.inl (Or.inl ⟨by norm_num, by norm_num⟩))
        (show (1 : ℝ) < (2 + Complex.I : ℂ).re by norm_num) hc4
    have heq : (((Q1 ∪ Q3) ∪ Q2) ∪ Q4) = U := by
      ext z
      simp only [Set.mem_union, Set.mem_ofPred_eq, Q1, Q2, Q3, Q4, U]
      constructor
      · rintro (((⟨h, hi⟩ | ⟨h, hlt⟩) | ⟨h, hi⟩) | h)
        · exact ⟨h, fun hz => by subst hz; simp at hi⟩
        · exact ⟨h, fun hz => by subst hz; simp at hlt⟩
        · exact ⟨h, fun hz => by subst hz; simp at hi⟩
        · exact ⟨by linarith, fun hz => by subst hz; simp at h⟩
      · rintro ⟨hre, hne⟩
        rcases lt_trichotomy z.re 1 with hlt | heqr | hgt
        · exact Or.inl (Or.inl (Or.inr ⟨hre, hlt⟩))
        · rcases lt_trichotomy z.im 0 with hi | hie | hi
          · exact Or.inl (Or.inr ⟨hre, hi⟩)
          · exfalso; exact hne (Complex.ext heqr hie)
          · exact Or.inl (Or.inl (Or.inl ⟨hre, hi⟩))
        · exact Or.inr hgt
    exact heq ▸ h1324
  let RHS : ℂ → ℂ := fun z => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z) -
    (N : ℂ) ^ (1 - z) / (1 - z) - (1 / 2 : ℂ) * (N : ℂ) ^ (-z) +
    (1 / 12 : ℂ) * z * (N : ℂ) ^ (-z - 1) -
    z * (z + 1) * ∫ u in Ioi (N : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-z - 2)
  have hEq_gt : ∀ z : ℂ, 1 < z.re → riemannZeta z = RHS z := by
    intro z hz
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz; linarith
    have hs_summ : Summable (fun n : ℕ => 1 / (n : ℂ) ^ z) :=
      Complex.summable_one_div_nat_cpow.mpr hz
    have ht_sum : Tendsto (fun K : ℕ => ∑ m ∈ Finset.Icc (N + 1) K, (m : ℂ) ^ (-z))
        atTop (𝓝 (riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z))) := by
      have hz_eq := zeta_eq_tsum_one_div_nat_cpow hz
      have hts := hs_summ.hasSum.tendsto_sum_nat
      have hsub : ∀ K : ℕ, N ≤ K →
          (∑ m ∈ Finset.Icc (N + 1) K, (m : ℂ) ^ (-z)) =
          (∑ m ∈ Finset.range (K + 1), 1 / (m : ℂ) ^ z) -
          ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z) := by
        intro K hNK
        have hpart : Finset.range (K + 1) = insert 0 (Finset.Icc 1 N ∪ Finset.Icc (N + 1) K) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
        rw [hpart, Finset.sum_insert (by simp),
          Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => by
            simp only [Finset.mem_Icc] at h1 h2; omega)]
        have h0 : 1 / ((0 : ℕ) : ℂ) ^ z = 0 := by
          rw [Nat.cast_zero, Complex.zero_cpow (fun h => by rw [h, Complex.zero_re] at hz; linarith), div_zero]
        rw [h0, zero_add]
        have heq1 : (∑ x ∈ Finset.Icc 1 N, 1 / (x : ℂ) ^ z) = ∑ x ∈ Finset.Icc 1 N, (x : ℂ) ^ (-z) :=
          Finset.sum_congr rfl fun x _ => by rw [one_div, Complex.cpow_neg]
        have heq2 : (∑ x ∈ Finset.Icc (N + 1) K, 1 / (x : ℂ) ^ z) =
            ∑ x ∈ Finset.Icc (N + 1) K, (x : ℂ) ^ (-z) :=
          Finset.sum_congr rfl fun x _ => by rw [one_div, Complex.cpow_neg]
        rw [heq1, heq2]; ring
      rw [hz_eq]
      exact ((hts.comp (tendsto_add_atTop_nat 1)).sub_const _).congr'
        (eventually_atTop.mpr ⟨N, fun K hK => (hsub K hK).symm⟩)
    have hpow_zero : ∀ w : ℂ, w.re < 0 → Tendsto (fun K : ℕ => (K : ℂ) ^ w) atTop (𝓝 0) := by
      intro w hw
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      exact ((tendsto_rpow_neg_atTop (by linarith : 0 < -w.re)).comp
        tendsto_natCast_atTop_atTop).congr' (by
          filter_upwards [eventually_ge_atTop 1] with K hK
          rw [Function.comp_apply, Complex.norm_natCast_cpow_of_pos hK, neg_neg])
    have ht_lhs := ht_sum.sub (((hpow_zero (1 - z) (by simp; linarith)).sub_const ((N : ℂ) ^ (1 - z))).div_const (1 - z))
    have ht_int : Tendsto (fun K : ℕ => ∫ u in (N : ℝ)..(K : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-z - 2))
        atTop (𝓝 (∫ u in Ioi (N : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-z - 2))) := by
      have hint : IntegrableOn (fun u : ℝ => (B2 u : ℂ) * (u : ℂ) ^ (-z - 2)) (Ioi (N : ℝ)) := by
        refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 2 < -1) hN0).const_mul (1 / 12)).mono' ?_ ?_
        · exact ((Complex.continuous_ofReal.comp B2_continuous).continuousOn.mul fun u hu =>
            (continuousAt_ofReal_cpow_const _ _ (Or.inr (hN0.trans hu).ne')).continuousWithinAt).aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : 0 < u := hN0.trans hu
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos hu0]
          simpa using mul_le_mul_of_nonneg_right (abs_B2_le u) (Real.rpow_nonneg hu0.le _)
      exact intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_natCast_atTop_atTop
    have ht_rhs := (((((hpow_zero (-z) (by simp; linarith)).sub_const ((N : ℂ) ^ (-z))).div_const 2).sub
      (((hpow_zero (-z - 1) (by simp; linarith)).sub_const ((N : ℂ) ^ (-z - 1))).const_mul (z / 12))).sub
      (ht_int.const_mul (z * (z + 1))))
    have heq := tendsto_nhds_unique ht_lhs
      (ht_rhs.congr' (eventually_atTop.mpr ⟨N, fun K hK => (hfinite K hK z hz1).symm⟩))
    dsimp only [RHS]
    linear_combination heq
  have hRHS_an : AnalyticOnNhd ℂ RHS U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro z hz
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hI_diff : DifferentiableAt ℂ
        (fun w : ℂ => ∫ u in Ioi (N : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-w - 2)) z := by
      let δ : ℝ := (z.re + 1) / 2
      have hδ : 0 < δ := by unfold δ; linarith [hz.1]
      have hball := Metric.ball_mem_nhds z hδ
      have hbound : ∀ w ∈ Metric.ball z δ, ∀ u ∈ Ioi (N : ℝ),
          ‖deriv (fun x : ℂ => (B2 u : ℂ) * (u : ℂ) ^ (-x - 2)) w‖ ≤
            (1 / 12) * Real.log u * u ^ (-(-1 + δ) - 2) := by
        intro w hw u hu
        have hu0 : 0 < u := hN0.trans hu
        have hwre : -1 + δ < w.re := by
          rw [Metric.mem_ball, dist_eq_norm] at hw
          have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm (w - z)) hw
          rw [Complex.sub_re] at h1
          have h2 := (abs_lt.mp h1).1
          unfold δ at h2 ⊢; linarith
        have hd : HasDerivAt (fun x : ℂ => (B2 u : ℂ) * (u : ℂ) ^ (-x - 2))
            ((B2 u : ℂ) * (-(u : ℂ) ^ (-w - 2) * Complex.log (u : ℂ))) w := by
          have h1 : HasDerivAt (fun x : ℂ => -x - 2) (-1) w :=
            (hasDerivAt_id w).neg.sub_const 2
          have h2 : HasDerivAt (fun x : ℂ => (u : ℂ) ^ (-x - 2))
              ((u : ℂ) ^ (-w - 2) * Complex.log (u : ℂ) * (-1)) w :=
            HasDerivAt.const_cpow h1 (Or.inl (Complex.ofReal_ne_zero.mpr hu0.ne'))
          exact (h2.const_mul (B2 u : ℂ)).congr_deriv (by ring)
        have hu1 : (1 : ℝ) ≤ u := (by exact_mod_cast hN : (1 : ℝ) ≤ N).trans (le_of_lt hu)
        rw [hd.deriv, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hu0, ← Complex.ofReal_log hu0.le,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu1)]
        have hpow_le : u ^ (-w - 2).re ≤ u ^ (-(-1 + δ) - 2) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by
            have : (-w - 2).re = -w.re - 2 := by simp
            linarith)
        calc |B2 u| * (u ^ (-w - 2).re * Real.log u)
            ≤ (1 / 12) * (u ^ (-(-1 + δ) - 2) * Real.log u) :=
              mul_le_mul (abs_B2_le u)
                (mul_le_mul_of_nonneg_right hpow_le (Real.log_nonneg hu1))
                (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.log_nonneg hu1)) (by norm_num)
          _ = (1 / 12) * Real.log u * u ^ (-(-1 + δ) - 2) := by ring
      have hdom_int : IntegrableOn (fun u : ℝ => (1 / 12) * Real.log u * u ^ (-(-1 + δ) - 2))
          (Ioi (N : ℝ)) := by
        have h1 : IntegrableOn (fun u : ℝ => u ^ (-1 - δ / 2)) (Ioi (N : ℝ)) :=
          integrableOn_Ioi_rpow_of_lt (by linarith) hN0
        refine (h1.const_mul ((1 / 12) * (2 / δ))).mono' ?_ ?_
        · exact (ContinuousOn.aestronglyMeasurable (fun u hu => by
            have hu0 : 0 < u := hN0.trans hu
            exact ((continuousAt_const.mul (Real.continuousAt_log hu0.ne')).mul
              (Real.continuousAt_rpow_const _ _ (Or.inl hu0.ne'))).continuousWithinAt)
            measurableSet_Ioi)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu1 : 1 ≤ u := (by exact_mod_cast hN : (1 : ℝ) ≤ N).trans hu.le
          have hu0 : 0 < u := by linarith
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hu1))
            (Real.rpow_nonneg hu0.le _))]
          have hlog : Real.log u ≤ u ^ (δ / 2) / (δ / 2) :=
            Real.log_le_rpow_div hu0.le (by linarith)
          calc (1 / 12) * Real.log u * u ^ (-(-1 + δ) - 2)
              ≤ (1 / 12) * (u ^ (δ / 2) / (δ / 2)) * u ^ (-(-1 + δ) - 2) := by gcongr
            _ = (1 / 12) * (2 / δ) * (u ^ (δ / 2) * u ^ (-1 - δ)) := by
                rw [show -(-1 + δ) - 2 = -1 - δ by ring]; ring
            _ = (1 / 12) * (2 / δ) * u ^ (-1 - δ / 2) := by
                rw [← Real.rpow_add hu0]; congr 2; ring
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (N : ℝ)))
        (F' := fun w u => (B2 u : ℂ) * (-(u : ℂ) ^ (-w - 2) * Complex.log (u : ℂ)))
        hball
        (Eventually.of_forall fun w => ((Complex.continuous_ofReal.comp B2_continuous).continuousOn.mul fun u hu =>
          (continuousAt_ofReal_cpow_const _ _ (Or.inr (hN0.trans hu).ne')).continuousWithinAt).aestronglyMeasurable measurableSet_Ioi)
        (by
          refine ((integrableOn_Ioi_rpow_of_lt (by linarith [hz.1] : -z.re - 2 < -1) hN0).const_mul (1 / 12)).mono' ?_ ?_
          · exact ((Complex.continuous_ofReal.comp B2_continuous).continuousOn.mul fun u hu =>
              (continuousAt_ofReal_cpow_const _ _ (Or.inr (hN0.trans hu).ne')).continuousWithinAt).aestronglyMeasurable measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 < u := hN0.trans hu
            change ‖(B2 u : ℂ) * (u : ℂ) ^ (-z - 2)‖ ≤ 1 / 12 * u ^ (-z.re - 2)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
            simpa using mul_le_mul_of_nonneg_right (abs_B2_le u) (Real.rpow_nonneg hu0.le _))
        (by
          refine (ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi)
          have hu0 : 0 < u := hN0.trans hu
          exact ((Complex.continuous_ofReal.comp B2_continuous).continuousAt.mul
            (((continuousAt_ofReal_cpow_const _ _ (Or.inr hu0.ne')).neg).mul
              (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu0.ne') |>.congr
                (by filter_upwards [Ioi_mem_nhds hu0] with v hv; exact Complex.ofReal_log hv.le)))).continuousWithinAt)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
          have hu0 : 0 < u := hN0.trans hu
          have hd : deriv (fun x : ℂ => (B2 u : ℂ) * (u : ℂ) ^ (-x - 2)) w =
              (B2 u : ℂ) * (-(u : ℂ) ^ (-w - 2) * Complex.log (u : ℂ)) := by
            have h1 : HasDerivAt (fun x : ℂ => -x - 2) (-1) w := (hasDerivAt_id w).neg.sub_const 2
            exact ((HasDerivAt.const_cpow h1 (Or.inl (Complex.ofReal_ne_zero.mpr hu0.ne'))).const_mul (B2 u : ℂ)).congr_deriv (by ring) |>.deriv
          rw [← hd]; exact hbound w hw u hu)
        hdom_int
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w _
          have hu0 : 0 < u := hN0.trans hu
          have h1 : HasDerivAt (fun x : ℂ => -x - 2) (-1) w := (hasDerivAt_id w).neg.sub_const 2
          exact ((HasDerivAt.const_cpow h1 (Or.inl (Complex.ofReal_ne_zero.mpr hu0.ne'))).const_mul (B2 u : ℂ)).congr_deriv (by ring))).2.differentiableAt
    have hsum_d : DifferentiableAt ℂ (fun w : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) z := by
      refine DifferentiableAt.fun_sum fun n hn => ?_
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      exact differentiableAt_id.neg.const_cpow (Or.inl hn0)
    have h1_d : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (1 - w) / (1 - w)) z :=
      ((differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id).const_cpow (Or.inl hNC)).div
        (differentiableAt_const 1 |>.sub differentiableAt_id) (sub_ne_zero.mpr (Ne.symm hz.2))
    have h2_d : DifferentiableAt ℂ (fun w : ℂ => (1 / 2 : ℂ) * (N : ℂ) ^ (-w)) z :=
      (differentiableAt_id.neg.const_cpow (Or.inl hNC)).const_mul _
    have h3_d : DifferentiableAt ℂ (fun w : ℂ => (1 / 12 : ℂ) * w * (N : ℂ) ^ (-w - 1)) z :=
      (differentiableAt_id.const_mul _).mul
        ((differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl hNC))
    exact (((hsum_d.sub h1_d).sub h2_d).add h3_d |>.sub
      ((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul hI_diff)).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz.2).differentiableWithinAt) hU_open
  have hEv : riemannZeta =ᶠ[𝓝 (2 : ℂ)] RHS := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)] with z hz
    exact hEq_gt z hz
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hU_conn
    ⟨by norm_num, by intro h; have := congrArg Complex.re h; norm_num at this⟩ hEv ⟨hs, hs1⟩

theorem euler_maclaurin_zeta_approx {σ₁ : ℝ} (hσlo : -1 / 4 < σ₁) (hσhi : σ₁ < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, |t| ≤ Real.pi * (M : ℝ) →
      ‖(∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-((σ₁ : ℂ) + (t : ℂ) * Complex.I))) -
        (M : ℂ) ^ (1 - ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) / (1 - ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) -
        riemannZeta ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (M : ℝ) ^ (-σ₁) := by
  refine ⟨10, by norm_num, fun M hM t ht => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set s : ℂ := (σ₁ : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = σ₁ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hsre] at this; linarith
  have hem := euler_maclaurin_second_order hM (by linarith) hs1
  have hdiff : (∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-s)) - (M : ℂ) ^ (1 - s) / (1 - s) - riemannZeta s =
      (1 / 2 : ℂ) * (M : ℂ) ^ (-s) - (1 / 12 : ℂ) * s * (M : ℂ) ^ (-s - 1) +
        s * (s + 1) * ∫ u in Ioi (M : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-s - 2) := by
    linear_combination -hem
  rw [hdiff]
  have h1 : ‖(1 / 2 : ℂ) * (M : ℂ) ^ (-s)‖ ≤ (M : ℝ) ^ (-σ₁) := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hM]
    simp only [Complex.neg_re, hsre, one_div, norm_inv, Complex.norm_ofNat]
    have : 0 ≤ (M : ℝ) ^ (-σ₁) := by positivity
    linarith
  have hs_le : ‖s‖ ≤ 5 * (M : ℝ) := by
    calc ‖s‖ ≤ |σ₁| + |t| := by simpa [hsre, hsim] using Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 1 + Real.pi * (M : ℝ) := add_le_add (by rw [abs_le]; constructor <;> linarith) ht
      _ ≤ (M : ℝ) + 4 * (M : ℝ) := add_le_add hM1 (mul_le_mul_of_nonneg_right Real.pi_le_four hM0.le)
      _ = 5 * (M : ℝ) := by ring
  have hs1_le : ‖s + 1‖ ≤ 5 * (M : ℝ) := by
    calc ‖s + 1‖ ≤ |σ₁ + 1| + |t| := by simpa [hsre, hsim] using Complex.norm_le_abs_re_add_abs_im (s + 1)
      _ ≤ 1 + Real.pi * (M : ℝ) := add_le_add (by rw [abs_le]; constructor <;> linarith) ht
      _ ≤ (M : ℝ) + 4 * (M : ℝ) := add_le_add hM1 (mul_le_mul_of_nonneg_right Real.pi_le_four hM0.le)
      _ = 5 * (M : ℝ) := by ring
  have h2 : ‖(1 / 12 : ℂ) * s * (M : ℂ) ^ (-s - 1)‖ ≤ (M : ℝ) ^ (-σ₁) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hM]
    have hpow : (M : ℝ) * (M : ℝ) ^ (-σ₁ - 1) = (M : ℝ) ^ (-σ₁) := by
      rw [show -σ₁ - 1 = (-σ₁) + (-1) by ring, Real.rpow_add hM0, Real.rpow_neg_one]; field_simp
    have hnorm12 : ‖(1 / 12 : ℂ)‖ = 1 / 12 := by norm_num
    rw [hnorm12, show (-s - 1).re = -σ₁ - 1 by simp [hsre]]
    calc (1 / 12) * ‖s‖ * (M : ℝ) ^ (-σ₁ - 1)
        ≤ (1 / 12) * (5 * (M : ℝ)) * (M : ℝ) ^ (-σ₁ - 1) := by gcongr
      _ = (5 / 12) * ((M : ℝ) * (M : ℝ) ^ (-σ₁ - 1)) := by ring
      _ = (5 / 12) * (M : ℝ) ^ (-σ₁) := by rw [hpow]
      _ ≤ (M : ℝ) ^ (-σ₁) := by linarith [show 0 ≤ (M : ℝ) ^ (-σ₁) by positivity]
  have hint_le : ‖∫ u in Ioi (M : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-s - 2)‖ ≤
      (4 / Real.pi ^ 3) * (M : ℝ) ^ (-σ₁ - 2) := by
    let coeff : ℤ → ℂ := fun k => if k = 0 then 0 else (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2)⁻¹
    let F : ℤ → ℝ → ℂ := fun k u =>
      coeff k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * (u : ℂ) ^ (-s - 2)
    have hF_int : ∀ k : ℤ, IntegrableOn (F k) (Ioi (M : ℝ)) := by
      intro k
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -σ₁ - 2 < -1) hM0).const_mul ‖coeff k‖).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
        have hu0 : 0 < u := hM0.trans hu
        exact ((continuousAt_const.mul (by fun_prop)).mul
          (continuousAt_ofReal_cpow_const _ _ (Or.inr hu0.ne'))).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hM0.trans hu
        dsimp only [F]
        rw [norm_mul, norm_mul, show ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))‖ = 1 by
          have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) = ((2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I], mul_one,
          Complex.norm_cpow_eq_rpow_re_of_pos hu0, show (-s - 2).re = -σ₁ - 2 by simp [hsre]]
    have hF_norm_summ : Summable (fun k : ℤ => ∫ u in Ioi (M : ℝ), ‖F k u‖) := by
      have hconst := (integrableOn_Ioi_rpow_of_lt (by linarith : -σ₁ - 2 < -1) hM0)
      have hc_summ : Summable (fun k : ℤ => ‖coeff k‖) := by
        have hpos : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
        refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
        · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
            (hpos.mul_left (4 * Real.pi ^ 2)⁻¹)
          dsimp only [coeff]; split_ifs
          · simp; positivity
          · simp only [norm_inv, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos Real.pi_pos, Int.cast_natCast]
            have : (‖(n : ℂ)‖ ^ 2) = (n : ℝ) ^ 2 := by rw [Complex.norm_natCast]
            rw [this, mul_inv]
        · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
            (hpos.mul_left (4 * Real.pi ^ 2)⁻¹)
          dsimp only [coeff]; split_ifs
          · simp; positivity
          · simp only [norm_inv, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos Real.pi_pos, Int.cast_neg, Int.cast_natCast, norm_neg]
            have : (‖(n : ℂ)‖ ^ 2) = (n : ℝ) ^ 2 := by rw [Complex.norm_natCast]
            rw [this, mul_inv]
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
        (hc_summ.mul_right (∫ u in Ioi (M : ℝ), u ^ (-σ₁ - 2)))
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hF_int k).norm (hconst.const_mul _) measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 < u := hM0.trans hu
      dsimp only [F]
      rw [norm_mul, norm_mul, show ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))‖ = 1 by
        have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) = ((2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I], mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hu0, show (-s - 2).re = -σ₁ - 2 by simp [hsre]]
    have hhs := hasSum_integral_of_summable_integral_norm hF_int hF_norm_summ
    have hIntEq : (∫ u in Ioi (M : ℝ), ∑' k : ℤ, F k u) =
        ∫ u in Ioi (M : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-s - 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [B2_fourier_eq u, ← tsum_mul_right]
    rw [hIntEq] at hhs
    rw [← hhs.tsum_eq]
    have hsum_k : Summable (fun k : ℤ =>
        if k = 0 then (0 : ℝ) else (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|(k : ℝ)| ^ 2)⁻¹) := by
      have hpos : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
      · refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun n => ?_)
          (hpos.mul_left ((Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2)))
        split_ifs
        · positivity
        · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      · refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun n => ?_)
          (hpos.mul_left ((Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2)))
        split_ifs
        · positivity
        · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have hterm_le : ∀ k : ℤ, ‖∫ u in Ioi (M : ℝ), F k u‖ ≤
        if k = 0 then 0 else (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|(k : ℝ)| ^ 2)⁻¹ := by
      intro k
      by_cases hk : k = 0
      · subst hk; simp [F, coeff]
      · simp only [hk, ↓reduceIte, F, coeff, mul_assoc, integral_const_mul, norm_mul]
        have hosc := osc_tail_bound hσlo hσhi hM ht hk
        have hrew_s : -s - 2 = -(s + 2) := by ring
        rw [hrew_s]
        have hc : ‖(4 * ((Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2))⁻¹‖ =
            (4 * Real.pi ^ 2 * |(k : ℝ)| ^ 2)⁻¹ := by
          simp [norm_inv, norm_pow, abs_of_pos Real.pi_pos, mul_assoc]
        rw [hc]
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        calc (4 * Real.pi ^ 2 * |(k : ℝ)| ^ 2)⁻¹ *
              ‖∫ u in Ioi (M : ℝ), Complex.exp (2 * ((Real.pi : ℂ) * (Complex.I * ((k : ℂ) * (u : ℂ))))) *
                (u : ℂ) ^ (-(s + 2))‖
            ≤ (4 * Real.pi ^ 2 * |(k : ℝ)| ^ 2)⁻¹ *
                (4 * (M : ℝ) ^ (-σ₁ - 2) / (Real.pi * |(k : ℝ)|)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa [mul_assoc, s] using hosc
          _ = (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|(k : ℝ)| ^ 2)⁻¹ * |(k : ℝ)|⁻¹ := by
              field_simp [Real.pi_ne_zero]
          _ ≤ (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|(k : ℝ)| ^ 2)⁻¹ * 1 := by
              refine mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hk1) (by positivity)
          _ = (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|(k : ℝ)| ^ 2)⁻¹ := mul_one _
          _ = (Real.pi ^ 3)⁻¹ * ((M : ℝ) ^ (-σ₁ - 2) * (|(k : ℝ)| ^ 2)⁻¹) := mul_assoc _ _ _
    refine (norm_tsum_le_tsum_norm (hsum_k.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)).trans ?_
    refine ((hsum_k.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le).tsum_le_tsum hterm_le hsum_k).trans ?_
    have hsum_val : (∑' k : ℤ, if k = 0 then (0 : ℝ) else
          (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|(k : ℝ)| ^ 2)⁻¹) ≤
        4 * (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) := by
      have hpos : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
      have hz2 : (∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹) ≤ 2 := by
        have hstep := hpos.tsum_eq_zero_add
        simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          inv_zero, zero_add] at hstep
        have hstep2 := ((summable_nat_add_iff 1).mpr hpos).tsum_eq_zero_add
        simp only [Nat.cast_add, Nat.cast_one, zero_add, one_pow, inv_one] at hstep2
        rw [hstep]
        push_cast
        rw [hstep2]
        have htail : (∑' n : ℕ, (((n + 1 : ℕ) + 1 : ℝ) ^ 2)⁻¹) ≤ 1 := by
          have heq_t : (fun n : ℕ => (((n + 1 : ℕ) + 1 : ℝ) ^ 2)⁻¹) =
              fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by ext n; push_cast; ring
          rw [heq_t]
          refine ((summable_nat_add_iff 2).mpr hpos).tsum_le_of_sum_range_le fun K => ?_
          have htele : ∀ K : ℕ,
              (∑ n ∈ Finset.range K, (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 1 - ((K + 1 : ℕ) : ℝ)⁻¹ := by
            intro K
            induction K with
            | zero => simp
            | succ K ih =>
              rw [Finset.sum_range_succ]
              have hK1 : (0 : ℝ) < (K + 1 : ℕ) := by positivity
              have hK2 : (0 : ℝ) < (K + 2 : ℕ) := by positivity
              have hle1 : (((K + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ - ((K + 2 : ℕ) : ℝ)⁻¹ := by
                have heq : ((K + 1 : ℕ) : ℝ)⁻¹ - ((K + 2 : ℕ) : ℝ)⁻¹ =
                    (((K + 1 : ℕ) : ℝ) * ((K + 2 : ℕ) : ℝ))⁻¹ := by
                  field_simp [hK1.ne', hK2.ne']; push_cast; ring
                rw [heq]
                refine inv_anti₀ (by positivity) ?_
                have : ((K + 1 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (K + 1)
                nlinarith
              linarith
          exact (htele K).trans (by linarith [show (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ)⁻¹ by positivity])
        push_cast at htail; linarith
      have hsp := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => if k = 0 then (0 : ℝ) else
          (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|(k : ℝ)| ^ 2)⁻¹)
        (summable_int_iff_summable_nat_and_neg.mp hsum_k).1
        ((summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hsum_k).2)
      rw [hsp]
      have h1 : (∑' n : ℕ, if (n : ℤ) = 0 then (0 : ℝ) else
            (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|((n : ℤ) : ℝ)| ^ 2)⁻¹) ≤
          (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * 2 := by
        have hle_pt : ∀ n : ℕ, (if (n : ℤ) = 0 then (0 : ℝ) else
            (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|((n : ℤ) : ℝ)| ^ 2)⁻¹) ≤
            (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * ((n : ℝ) ^ 2)⁻¹ := fun n => by
          by_cases hn : n = 0
          · subst hn; simp
          · simp [hn]
        have hls := Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          hle_pt (hpos.mul_left ((Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2)))
        calc _ ≤ ∑' n : ℕ, (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * ((n : ℝ) ^ 2)⁻¹ :=
              Summable.tsum_le_tsum hle_pt hls (hpos.mul_left _)
          _ = (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ := tsum_mul_left
          _ ≤ (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * 2 :=
              mul_le_mul_of_nonneg_left hz2 (by positivity)
      have h2 : (∑' n : ℕ, if (-(n + 1 : ℤ)) = 0 then (0 : ℝ) else
            (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|((-(n + 1 : ℤ)) : ℝ)| ^ 2)⁻¹) ≤
          (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * 2 := by
        have hle_pt : ∀ n : ℕ, (if (-(n + 1 : ℤ)) = 0 then (0 : ℝ) else
            (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (|((-(n + 1 : ℤ)) : ℝ)| ^ 2)⁻¹) ≤
            (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun n => by
          have hne : (-(n + 1 : ℤ)) ≠ 0 := by omega
          rw [ite_eq_right hne]
          have hsq : |((-(n + 1 : ℤ)) : ℝ)| ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
            rw [sq_abs]; push_cast; ring
          rw [hsq]
        have hls := Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          hle_pt (((summable_nat_add_iff 1).mpr hpos).mul_left ((Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2)))
        calc _ ≤ ∑' n : ℕ, (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
              Summable.tsum_le_tsum hle_pt hls (((summable_nat_add_iff 1).mpr hpos).mul_left _)
          _ = (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
          _ ≤ (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * (∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hst := hpos.tsum_eq_zero_add
              simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                inv_zero, zero_add] at hst
              exact le_of_eq hst.symm
          _ ≤ (Real.pi ^ 3)⁻¹ * (M : ℝ) ^ (-σ₁ - 2) * 2 :=
              mul_le_mul_of_nonneg_left hz2 (by positivity)
      exact (add_le_add h1 h2).trans_eq (by ring)
    exact hsum_val.trans_eq (by ring)
  have h3 : ‖s * (s + 1) * ∫ u in Ioi (M : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-s - 2)‖ ≤
      8 * (M : ℝ) ^ (-σ₁) := by
    rw [norm_mul, norm_mul]
    have hpow : (M : ℝ) ^ 2 * (M : ℝ) ^ (-σ₁ - 2) = (M : ℝ) ^ (-σ₁) := by
      rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hM0]; congr 1; push_cast; ring
    have hpi3 : (25 : ℝ) * (4 / Real.pi ^ 3) ≤ 8 := by
      have hp : (3 : ℝ) ^ 3 ≤ Real.pi ^ 3 := pow_le_pow_left₀ (by norm_num) (le_of_lt Real.pi_gt_three) 3
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ‖s‖ * ‖s + 1‖ * ‖∫ u in Ioi (M : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-s - 2)‖
        ≤ (5 * (M : ℝ)) * (5 * (M : ℝ)) * ((4 / Real.pi ^ 3) * (M : ℝ) ^ (-σ₁ - 2)) := by gcongr
      _ = (25 * (4 / Real.pi ^ 3)) * ((M : ℝ) ^ 2 * (M : ℝ) ^ (-σ₁ - 2)) := by ring
      _ = (25 * (4 / Real.pi ^ 3)) * (M : ℝ) ^ (-σ₁) := by rw [hpow]
      _ ≤ 8 * (M : ℝ) ^ (-σ₁) := mul_le_mul_of_nonneg_right hpi3 (by positivity)
  calc ‖(1 / 2 : ℂ) * (M : ℂ) ^ (-s) - (1 / 12 : ℂ) * s * (M : ℂ) ^ (-s - 1) +
        s * (s + 1) * ∫ u in Ioi (M : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-s - 2)‖
      ≤ ‖(1 / 2 : ℂ) * (M : ℂ) ^ (-s) - (1 / 12 : ℂ) * s * (M : ℂ) ^ (-s - 1)‖ +
          ‖s * (s + 1) * ∫ u in Ioi (M : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-s - 2)‖ := norm_add_le _ _
    _ ≤ ‖(1 / 2 : ℂ) * (M : ℂ) ^ (-s)‖ + ‖(1 / 12 : ℂ) * s * (M : ℂ) ^ (-s - 1)‖ +
          ‖s * (s + 1) * ∫ u in Ioi (M : ℝ), (B2 u : ℂ) * (u : ℂ) ^ (-s - 2)‖ :=
        by exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ 10 * (M : ℝ) ^ (-σ₁) := by linarith

end Bh02Proof
