import Mathlib
import Conjectures.TriangleLogSaving.Bn02.RHBlock
import Conjectures.TriangleLogSaving.Bn02.Perron
import Conjectures.TriangleLogSaving.Bn02.Perron2
import Conjectures.TriangleLogSaving.Bn02.RHPrimeSum

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

lemma int_finset_sum_c2 {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun v : ℝ => ∑ i ∈ s, f i v) volume ∧
    ∫ v : ℝ, ∑ i ∈ s, f i v = ∑ i ∈ s, ∫ v : ℝ, f i v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ⟨hi_int, hi_eq⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a t)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hi_int, by rw [MeasureTheory.integral_add ha_int hi_int, hi_eq]⟩

/-- Cutoff `D0 = ⌈2000 * N^(1/5 - ε)⌉₊` for the `B_{l,r}` truncation. -/
def D0Blk (K : ℕ) (ε : ℝ) : ℕ := ⌈2000 * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/5 - ε)⌉₊

private lemma sum_one_div_cpow_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    ∑' k : ℕ, (if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-s)) = riemannZeta s := by
  have h1 := zeta_eq_tsum_one_div_nat_cpow hs
  rw [h1]; refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · subst hk; simp [Complex.zero_cpow (show s ≠ 0 by intro h; rw [h] at hs; simp at hs; linarith)]
  · simp [hk, Complex.cpow_neg, one_div]

private lemma integrable_even_Ioi_split {f : ℝ → ℝ} (_hf_cont : Continuous f)
    (hf_even : ∀ t, f (-t) = f t) {T : ℝ} (hT : 0 < T)
    (h1 : IntegrableOn f (Set.Ioc 0 T)) (h2 : IntegrableOn f (Set.Ioi T)) :
    Integrable f ∧ ∫ t : ℝ, f t = 2 * ((∫ t in Set.Ioc 0 T, f t) + (∫ t in Set.Ioi T, f t)) := by
  have hpos : IntegrableOn f (Set.Ioi 0) := by
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T from (Set.Ioc_union_Ioi_eq_Ioi hT.le).symm]
    exact h1.union h2
  have hneg : IntegrableOn f (Set.Iic 0) :=
    (by simpa [Set.preimage, hf_even] using hpos.comp_neg : IntegrableOn f (Set.Iio 0)).congr_set_ae Iio_ae_eq_Iic.symm
  have hall : Integrable f := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by
      ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, true_iff]; exact le_or_gt t 0]
    exact hneg.union hpos
  have hev : ∫ t : ℝ, f t = 2 * ∫ t in Set.Ioi 0, f t := by
    have hsp : ∫ t : ℝ, f t = (∫ t in Set.Iic 0, f t) + (∫ t in Set.Ioi 0, f t) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hneg hpos,
        show Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ by
          ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]; exact le_or_gt t 0,
        setIntegral_univ]
    have hni : ∫ t in Set.Iic 0, f t = ∫ t in Set.Ioi 0, f t := by
      have h := integral_comp_neg_Ioi (0 : ℝ) f
      simpa [hf_even] using h.symm
    linarith
  have hsp2 : ∫ t in Set.Ioi 0, f t = (∫ t in Set.Ioc 0 T, f t) + (∫ t in Set.Ioi T, f t) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2, Set.Ioc_union_Ioi_eq_Ioi hT.le]
  exact ⟨hall, by rw [hev, hsp2]⟩

lemma integral_indicator_tail_rpow {T p : ℝ} (hT : 0 < T) (hp : p < -1) :
    Integrable (Set.indicator {t : ℝ | T < |t|} (fun t => |t| ^ p)) ∧
    ∫ t : ℝ, Set.indicator {t : ℝ | T < |t|} (fun t => |t| ^ p) t = 2 * (-(T ^ (p + 1)) / (p + 1)) := by
  have hm : MeasurableSet {t : ℝ | T < |t|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hpos : IntegrableOn (fun t : ℝ => |t| ^ p) (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt hp hT).congr_fun (fun t ht => by rw [abs_of_pos (lt_trans hT ht)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ => |t| ^ p) (Set.Iio (-T)) := by
    simpa [Set.preimage, abs_neg] using hpos.comp_neg
  have hset : {t : ℝ | T < |t|} = Set.Iio (-T) ∪ Set.Ioi T := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h); exact Or.inr h; exact Or.inl (by linarith)
    · rintro (h | h); exact Or.inr (by linarith); exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) := Set.disjoint_left.mpr fun t h1 h2 => by
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  have hi_on : IntegrableOn (fun t : ℝ => |t| ^ p) {t : ℝ | T < |t|} := by
    rw [hset]; exact hneg.union hpos
  refine ⟨(integrable_indicator_iff hm).mpr hi_on, ?_⟩
  rw [integral_indicator hm, hset, setIntegral_union hdisj measurableSet_Ioi hneg hpos]
  have hval_p : ∫ t in Set.Ioi T, |t| ^ p = -(T ^ (p + 1)) / (p + 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [abs_of_pos (lt_trans hT ht)]),
      integral_Ioi_rpow_of_lt hp hT]
  have hval_n : ∫ t in Set.Iio (-T), |t| ^ p = ∫ t in Set.Ioi T, |t| ^ p := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic]
    simpa [abs_neg] using (integral_comp_neg_Ioi T (fun t : ℝ => |t| ^ p)).symm
  rw [hval_n, hval_p]; ring

/-- Clean bound on `‖riemannZeta s‖` on the vertical line `s.re = 1/2 + δ0`. -/
lemma norm_zeta_line_le (hRH : RiemannHypothesis) {δ0 : ℝ} (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ,
      ‖riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ δ0 := by
  obtain ⟨C0, _, hL⟩ := lindelof_of_rh hRH hδ0 (by linarith) hδ0
  refine ⟨max 1 C0, le_max_left _ _, fun t => ?_⟩
  have h := hL (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_add, add_zero, Complex.ofReal_re] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith [abs_nonneg t]) δ0))

private lemma norm_zeta_vertical_decay {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 35 * |s.im| := by
  have hne1 : s ≠ 1 := fun h => by subst h; simp at ht; linarith
  have hZ := norm_Z_le (by linarith : 1 / 4 ≤ s.re)
  have heq : riemannZeta s = Z s / (s - 1) := by
    simp only [Z, hne1, ↓reduceIte]; field_simp [sub_ne_zero.mpr hne1]
  have hns : 1 + ‖s‖ ≤ (5 / 2 : ℝ) * |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith : 0 < s.re)] at this; linarith
  have hd : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
  rw [heq, norm_div]
  calc ‖Z s‖ / ‖s - 1‖ ≤ (5 * (1 + ‖s‖) ^ 2) / |s.im| :=
        div_le_div₀ (by positivity) hZ (by linarith) hd
    _ ≤ (5 * ((5 / 2 : ℝ) * |s.im|) ^ 2) / |s.im| := by gcongr
    _ = (125 / 4 : ℝ) * |s.im| := by
        have hne : |s.im| ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ 35 * |s.im| := by linarith [abs_nonneg s.im]

/-- Integral decay bound for the `step2` Mellin kernel on `Re s = 1/2 + δ0`. -/
lemma step2_kernel_decay {Δ δ0 : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4) (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) :
    Integrable (fun t : ℝ => (1 + |t|) ^ δ0 / ((1 + Δ * |t|) ^ 2 * (1 + |t|))) ∧
    ∫ t : ℝ, (1 + |t|) ^ δ0 / ((1 + Δ * |t|) ^ 2 * (1 + |t|)) ≤ (8 / δ0) * Δ ^ (-δ0) := by
  let f : ℝ → ℝ := fun t => (1 + |t|) ^ δ0 / ((1 + Δ * |t|) ^ 2 * (1 + |t|))
  have hf_cont : Continuous f :=
    ((continuous_const.add continuous_abs).rpow_const fun t => Or.inl (by change (1:ℝ) + |t| ≠ 0; linarith [abs_nonneg t])).div
      (((continuous_const.add (continuous_const.mul continuous_abs)).pow 2).mul (continuous_const.add continuous_abs))
      fun t => mul_ne_zero (pow_ne_zero 2 (by change (1:ℝ) + Δ * |t| ≠ 0; nlinarith [abs_nonneg t, hΔ0]))
        (by change (1:ℝ) + |t| ≠ 0; linarith [abs_nonneg t])
  have h1_int : IntegrableOn f (Set.Ioc 0 Δ⁻¹) :=
    (hf_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have h2_dom : IntegrableOn (fun t : ℝ => 2 * Δ ^ (-(2 : ℝ)) * t ^ (-(3 : ℝ) + δ0)) (Set.Ioi Δ⁻¹) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(3 : ℝ) + δ0 < -1) (inv_pos.mpr hΔ0)).const_mul _
  have h2_pt : ∀ t ∈ Set.Ioi Δ⁻¹, f t ≤ 2 * Δ ^ (-(2 : ℝ)) * t ^ (-(3 : ℝ) + δ0) := fun t ht => by
    have ht_pos : 0 < t := lt_trans (inv_pos.mpr hΔ0) ht
    have ht_ge1 : 1 ≤ t := (show (1 : ℝ) ≤ 4 by norm_num).trans (((le_inv_comm₀ (by norm_num) hΔ0).mpr (by simpa [one_div] using hΔ1)).trans ht.le)
    dsimp only [f]; rw [abs_of_pos ht_pos]
    have hnum : (1 + t) ^ δ0 ≤ 2 * t ^ δ0 := by
      calc (1 + t) ^ δ0 ≤ (2 * t) ^ δ0 := Real.rpow_le_rpow (by linarith) (by linarith) hδ0.le
        _ = 2 ^ δ0 * t ^ δ0 := Real.mul_rpow (by norm_num) ht_pos.le
        _ ≤ 2 * t ^ δ0 := mul_le_mul_of_nonneg_right
            (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : δ0 ≤ 1))
            (by positivity)
    have hden : Δ ^ 2 * t ^ 3 ≤ (1 + Δ * t) ^ 2 * (1 + t) := by
      calc Δ ^ 2 * t ^ 3 = (Δ * t) ^ 2 * t := by ring
        _ ≤ (1 + Δ * t) ^ 2 * (1 + t) := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by linarith) ht_pos.le (by positivity)
    calc (1 + t) ^ δ0 / ((1 + Δ * t) ^ 2 * (1 + t))
        ≤ (2 * t ^ δ0) / (Δ ^ 2 * t ^ 3) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * Δ ^ (-(2 : ℝ)) * t ^ (-(3 : ℝ) + δ0) := by
          rw [Real.rpow_neg hΔ0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            Real.rpow_add ht_pos, Real.rpow_neg ht_pos.le,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have h2_int : IntegrableOn f (Set.Ioi Δ⁻¹) :=
    h2_dom.mono' hf_cont.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg (by dsimp only [f]; positivity)]; exact h2_pt t ht)
  obtain ⟨hall, heq⟩ := integrable_even_Ioi_split hf_cont (fun t => by simp [f]) (inv_pos.mpr hΔ0) h1_int h2_int
  refine ⟨hall, ?_⟩
  have h1_bd : ∫ t in Set.Ioc 0 Δ⁻¹, f t ≤ (2 / δ0) * Δ ^ (-δ0) := by
    have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) Δ⁻¹, f t ≤ (1 + t) ^ (-1 + δ0) := fun t ht => by
      dsimp only [f]; rw [abs_of_pos ht.1]
      have hd : 1 ≤ (1 + Δ * t) ^ 2 := one_le_pow₀ (by nlinarith [ht.1, hΔ0])
      calc (1 + t) ^ δ0 / ((1 + Δ * t) ^ 2 * (1 + t))
          ≤ (1 + t) ^ δ0 / (1 + t) := div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith [ht.1]) δ0) (by linarith [ht.1]) (by nlinarith [ht.1])
        _ = (1 + t) ^ (-1 + δ0) := by rw [Real.rpow_add (by linarith [ht.1]), Real.rpow_neg_one]; ring
    have hdom_c : ContinuousOn (fun t : ℝ => (1 + t) ^ (-1 + δ0)) (Set.Icc 0 Δ⁻¹) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun t ht => Or.inl (by change (1 : ℝ) + t ≠ 0; linarith [ht.1])
    have hi1 : ∫ t in Set.Ioc 0 Δ⁻¹, f t ≤ ∫ t in (0 : ℝ)..Δ⁻¹, (1 + t) ^ (-1 + δ0) := by
      rw [intervalIntegral.integral_of_le (inv_pos.mpr hΔ0).le]
      exact setIntegral_mono_on h1_int ((hdom_c.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
        measurableSet_Ioc hpt
    have hftc : ∫ t in (0 : ℝ)..Δ⁻¹, (1 + t) ^ (-1 + δ0) = ((1 + Δ⁻¹) ^ δ0 - 1) / δ0 := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := Δ⁻¹)
        (f := fun t : ℝ => (1 + t) ^ δ0 / δ0) (f' := fun t : ℝ => (1 + t) ^ (-1 + δ0))
        (fun t ht => by
          have ht0 : 0 < 1 + t := by rw [Set.uIcc_of_le (inv_pos.mpr hΔ0).le] at ht; linarith [ht.1]
          exact (((hasDerivAt_id t).const_add 1).rpow_const (Or.inl ht0.ne') (p := δ0) |>.div_const δ0).congr_deriv
            (by dsimp only [id_eq]; rw [show δ0 - 1 = -1 + δ0 by ring]; field_simp))
        (hdom_c.intervalIntegrable_of_Icc (inv_pos.mpr hΔ0).le)
      rw [this]; simp [sub_div]
    have hpow : (1 + Δ⁻¹) ^ δ0 ≤ 2 * Δ ^ (-δ0) := by
      have h4 : (4 : ℝ) ≤ Δ⁻¹ := (le_inv_comm₀ (by norm_num) hΔ0).mpr (by simpa [one_div] using hΔ1)
      calc (1 + Δ⁻¹) ^ δ0 ≤ (2 * Δ⁻¹) ^ δ0 := Real.rpow_le_rpow (by positivity) (by linarith) hδ0.le
        _ = 2 ^ δ0 * (Δ⁻¹) ^ δ0 := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * Δ ^ (-δ0) := by
            rw [Real.rpow_neg hΔ0.le, Real.inv_rpow hΔ0.le]
            exact mul_le_mul_of_nonneg_right
              (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : δ0 ≤ 1))
              (by positivity)
    exact hi1.trans (hftc.le.trans (by
      rw [div_eq_mul_inv, show 2 / δ0 * Δ ^ (-δ0) = 2 * Δ ^ (-δ0) * δ0⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr hδ0).le))
  have h2_bd : ∫ t in Set.Ioi Δ⁻¹, f t ≤ 2 * Δ ^ (-δ0) := by
    calc ∫ t in Set.Ioi Δ⁻¹, f t
        ≤ ∫ t in Set.Ioi Δ⁻¹, 2 * Δ ^ (-(2 : ℝ)) * t ^ (-(3 : ℝ) + δ0) :=
          setIntegral_mono_on h2_int h2_dom measurableSet_Ioi h2_pt
      _ = 2 * Δ ^ (-(2 : ℝ)) * (-(Δ⁻¹ ^ (-(2 : ℝ) + δ0)) / (-(2 : ℝ) + δ0)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(3 : ℝ) + δ0 < -1) (inv_pos.mpr hΔ0)]; ring_nf
      _ = (2 / (2 - δ0)) * Δ ^ (-δ0) := by
          rw [Real.inv_rpow hΔ0.le, ← Real.rpow_neg hΔ0.le,
            show -(-(2 : ℝ) + δ0) = 2 - δ0 by ring]
          have h1 : Δ ^ (-(2 : ℝ)) * Δ ^ (2 - δ0) = Δ ^ (-δ0) := by rw [← Real.rpow_add hΔ0]; congr 1; ring
          have h2ne : 2 - δ0 ≠ 0 := by linarith
          calc 2 * Δ ^ (-(2 : ℝ)) * (-(Δ ^ (2 - δ0)) / (-(2 : ℝ) + δ0))
              = (2 / (2 - δ0)) * (Δ ^ (-(2 : ℝ)) * Δ ^ (2 - δ0)) := by
                  rw [show -(2 : ℝ) + δ0 = -(2 - δ0) by ring]
                  field_simp
            _ = _ := by rw [h1]
      _ ≤ 2 * Δ ^ (-δ0) := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith)) (by positivity)
  have h1d : (1 : ℝ) ≤ 1 / δ0 := (le_div_iff₀ hδ0).mpr (by linarith)
  rw [heq]
  have h2d : 2 * Δ ^ (-δ0) ≤ (2 / δ0) * Δ ^ (-δ0) := by
    have := mul_le_mul_of_nonneg_right h1d (show 0 ≤ 2 * Δ ^ (-δ0) by positivity)
    linarith [show 1 / δ0 * (2 * Δ ^ (-δ0)) = (2 / δ0) * Δ ^ (-δ0) by ring]
  have hsum_eq : 2 * ((2 / δ0) * Δ ^ (-δ0) + (2 / δ0) * Δ ^ (-δ0)) = (8 / δ0) * Δ ^ (-δ0) := by ring
  linarith

/-- Integral decay bound for the `boxcar4` smoothing kernel on `Re s = 1/2 + δ0`. -/
lemma boxcar4_kernel_decay {Δ δ0 : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4) (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) :
    Integrable (fun t : ℝ => (1 + |t|) ^ δ0 / (1 + Δ * |t|) ^ 4) ∧
    Δ * ∫ t : ℝ, (1 + |t|) ^ δ0 / (1 + Δ * |t|) ^ 4 ≤ 8 * Δ ^ (-δ0) := by
  let f : ℝ → ℝ := fun t => (1 + |t|) ^ δ0 / (1 + Δ * |t|) ^ 4
  have hf_cont : Continuous f :=
    ((continuous_const.add continuous_abs).rpow_const fun t => Or.inl (by change (1:ℝ) + |t| ≠ 0; linarith [abs_nonneg t])).div
      ((continuous_const.add (continuous_const.mul continuous_abs)).pow 4)
      fun t => pow_ne_zero 4 (by change (1:ℝ) + Δ * |t| ≠ 0; nlinarith [abs_nonneg t, hΔ0])
  have h1_int : IntegrableOn f (Set.Ioc 0 Δ⁻¹) :=
    (hf_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have h2_dom : IntegrableOn (fun t : ℝ => 2 * Δ ^ (-(4 : ℝ)) * t ^ (-(4 : ℝ) + δ0)) (Set.Ioi Δ⁻¹) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(4 : ℝ) + δ0 < -1) (inv_pos.mpr hΔ0)).const_mul _
  have h2_pt : ∀ t ∈ Set.Ioi Δ⁻¹, f t ≤ 2 * Δ ^ (-(4 : ℝ)) * t ^ (-(4 : ℝ) + δ0) := fun t ht => by
    have ht_pos : 0 < t := lt_trans (inv_pos.mpr hΔ0) ht
    have ht_ge1 : 1 ≤ t := (show (1 : ℝ) ≤ 4 by norm_num).trans (((le_inv_comm₀ (by norm_num) hΔ0).mpr (by simpa [one_div] using hΔ1)).trans ht.le)
    dsimp only [f]; rw [abs_of_pos ht_pos]
    have hnum : (1 + t) ^ δ0 ≤ 2 * t ^ δ0 := by
      calc (1 + t) ^ δ0 ≤ (2 * t) ^ δ0 := Real.rpow_le_rpow (by linarith) (by linarith) hδ0.le
        _ = 2 ^ δ0 * t ^ δ0 := Real.mul_rpow (by norm_num) ht_pos.le
        _ ≤ 2 * t ^ δ0 := mul_le_mul_of_nonneg_right
            (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : δ0 ≤ 1))
            (by positivity)
    have hden : Δ ^ 4 * t ^ 4 ≤ (1 + Δ * t) ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    calc (1 + t) ^ δ0 / (1 + Δ * t) ^ 4
        ≤ (2 * t ^ δ0) / (Δ ^ 4 * t ^ 4) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * Δ ^ (-(4 : ℝ)) * t ^ (-(4 : ℝ) + δ0) := by
          rw [Real.rpow_neg hΔ0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            Real.rpow_add ht_pos, Real.rpow_neg ht_pos.le, Real.rpow_natCast]; ring
  have h2_int : IntegrableOn f (Set.Ioi Δ⁻¹) :=
    h2_dom.mono' hf_cont.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg (by dsimp only [f]; positivity)]; exact h2_pt t ht)
  obtain ⟨hall, heq⟩ := integrable_even_Ioi_split hf_cont (fun t => by simp [f]) (inv_pos.mpr hΔ0) h1_int h2_int
  refine ⟨hall, ?_⟩
  have h1_bd : ∫ t in Set.Ioc 0 Δ⁻¹, f t ≤ 2 * Δ⁻¹ * Δ ^ (-δ0) := by
    have h4 : (4 : ℝ) ≤ Δ⁻¹ := (le_inv_comm₀ (by norm_num) hΔ0).mpr (by simpa [one_div] using hΔ1)
    have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) Δ⁻¹, f t ≤ 2 * Δ ^ (-δ0) := fun t ht => by
      dsimp only [f]; rw [abs_of_pos ht.1]
      calc (1 + t) ^ δ0 / (1 + Δ * t) ^ 4
          ≤ (1 + t) ^ δ0 := div_le_self (Real.rpow_nonneg (by linarith [ht.1]) δ0) (one_le_pow₀ (by nlinarith [ht.1, hΔ0]))
        _ ≤ (2 * Δ⁻¹) ^ δ0 := Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) hδ0.le
        _ = 2 ^ δ0 * (Δ⁻¹) ^ δ0 := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * Δ ^ (-δ0) := by
            rw [Real.rpow_neg hΔ0.le, Real.inv_rpow hΔ0.le]
            exact mul_le_mul_of_nonneg_right
              (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : δ0 ≤ 1))
              (by positivity)
    calc ∫ t in Set.Ioc 0 Δ⁻¹, f t
        ≤ ∫ _ in Set.Ioc 0 Δ⁻¹, 2 * Δ ^ (-δ0) :=
          setIntegral_mono_on h1_int (integrableOn_const (by simp)) measurableSet_Ioc hpt
      _ = Δ⁻¹ * (2 * Δ ^ (-δ0)) := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (inv_pos.mpr hΔ0).le]
      _ = _ := by ring
  have h2_bd : ∫ t in Set.Ioi Δ⁻¹, f t ≤ 2 * Δ⁻¹ * Δ ^ (-δ0) := by
    calc ∫ t in Set.Ioi Δ⁻¹, f t
        ≤ ∫ t in Set.Ioi Δ⁻¹, 2 * Δ ^ (-(4 : ℝ)) * t ^ (-(4 : ℝ) + δ0) :=
          setIntegral_mono_on h2_int h2_dom measurableSet_Ioi h2_pt
      _ = 2 * Δ ^ (-(4 : ℝ)) * (-(Δ⁻¹ ^ (-(3 : ℝ) + δ0)) / (-(3 : ℝ) + δ0)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(4 : ℝ) + δ0 < -1) (inv_pos.mpr hΔ0)]; ring_nf
      _ = (2 / (3 - δ0)) * (Δ⁻¹ * Δ ^ (-δ0)) := by
          rw [Real.inv_rpow hΔ0.le, ← Real.rpow_neg hΔ0.le,
            show -(-(3 : ℝ) + δ0) = 3 - δ0 by ring]
          have h1 : Δ ^ (-(4 : ℝ)) * Δ ^ (3 - δ0) = Δ⁻¹ * Δ ^ (-δ0) := by
            rw [← Real.rpow_add hΔ0, ← Real.rpow_neg_one, ← Real.rpow_add hΔ0]; congr 1; ring
          have h3ne : 3 - δ0 ≠ 0 := by linarith
          calc 2 * Δ ^ (-(4 : ℝ)) * (-(Δ ^ (3 - δ0)) / (-(3 : ℝ) + δ0))
              = (2 / (3 - δ0)) * (Δ ^ (-(4 : ℝ)) * Δ ^ (3 - δ0)) := by
                  rw [show -(3 : ℝ) + δ0 = -(3 - δ0) by ring]
                  field_simp
            _ = _ := by rw [h1]
      _ ≤ 2 * (Δ⁻¹ * Δ ^ (-δ0)) := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith)) (by positivity)
      _ = 2 * Δ⁻¹ * Δ ^ (-δ0) := by ring
  rw [heq]; calc Δ * (2 * ((∫ t in Set.Ioc 0 Δ⁻¹, f t) + (∫ t in Set.Ioi Δ⁻¹, f t)))
      ≤ Δ * (2 * (2 * Δ⁻¹ * Δ ^ (-δ0) + 2 * Δ⁻¹ * Δ ^ (-δ0))) := by gcongr
    _ = 8 * Δ ^ (-δ0) := by have : Δ ≠ 0 := hΔ0.ne'; field_simp; ring

/-- Smoothed floor sum `∑_{k ≥ 1} step2 Δ (log u - log k)` via Mellin shift to `Re s = 1/2 + δ0`. -/
lemma step2_floor_mellin_eq (hRH : RiemannHypothesis) {u Δ δ0 : ℝ}
    (hu : 0 < u) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4) (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) :
    ((∑ k ∈ Finset.Icc 1 ⌊u * Real.exp (2 * Δ)⌋₊, step2 Δ (Real.log u - Real.log (k : ℝ)) : ℝ) : ℂ) =
      (B1 Δ 1) ^ 2 * (u : ℂ) +
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        (B1 Δ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
          riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (u : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  let S : ℂ := ∑ k ∈ Finset.Icc 1 ⌊u * Real.exp (2 * Δ)⌋₊, (step2 Δ (Real.log u - Real.log (k : ℝ)) : ℂ)
  rw [Complex.ofReal_sum]; change S = _
  have hS_tsum : S = ∑' k : ℕ, if k = 0 then (0 : ℂ) else (step2 Δ (Real.log u - Real.log (k : ℝ)) : ℂ) := by
    have hsupp : ∀ k : ℕ, k ∉ Finset.Icc 1 ⌊u * Real.exp (2 * Δ)⌋₊ →
        (if k = 0 then (0 : ℂ) else (step2 Δ (Real.log u - Real.log (k : ℝ)) : ℂ)) = 0 := fun k hk => by
      by_cases hk0 : k = 0
      · simp [hk0]
      · rw [ite_eq_right hk0]
        have hgt : ⌊u * Real.exp (2 * Δ)⌋₊ < k := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hk; rcases hk with h | h <;> omega
        have hk_ge : u * Real.exp (2 * Δ) ≤ (k : ℝ) := (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hgt)
        have hlog : Real.log u - Real.log (k : ℝ) ≤ -2 * Δ := by
          have := Real.log_le_log (by positivity : 0 < u * Real.exp (2 * Δ)) hk_ge
          rw [Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp] at this; linarith
        simp [step2_eq_zero_of_le hΔ0 hlog]
    rw [tsum_eq_sum hsupp]
    exact Finset.sum_congr rfl fun k hk => by have := (Finset.mem_Icc.mp hk).1; simp [show k ≠ 0 by omega]
  let g : ℂ → ℂ := fun s => (B1 Δ s) ^ 2 * riemannZeta s * (u : ℂ) ^ s / s
  have hS_int : S = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    let F : ℕ → ℝ → ℂ := fun k t =>
      (if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
        ((B1 Δ ((2 : ℂ) + (t : ℂ) * Complex.I)) ^ 2 * (u : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
          ((2 : ℂ) + (t : ℂ) * Complex.I))
    have hterm : ∀ k : ℕ,
        (if k = 0 then (0 : ℂ) else (step2 Δ (Real.log u - Real.log (k : ℝ)) : ℂ)) =
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F k t := fun k => by
      by_cases hk0 : k = 0
      · subst hk0; simp [F]
      · rw [ite_eq_right hk0]
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hst := step2_eq_vertical_int hΔ0 (c := 2) (by norm_num) (w := Real.log u - Real.log (k : ℝ))
        rw [hst]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [F]; rw [ite_eq_right hk0]; set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
        have hpow : Complex.exp (s * ((Real.log u - Real.log (k : ℝ) : ℝ) : ℂ)) =
            (k : ℂ) ^ (-s) * (u : ℂ) ^ s := by
          have hlu : Complex.log (u : ℂ) = ((Real.log u : ℝ) : ℂ) := (Complex.ofReal_log hu.le).symm
          have hlk : Complex.log (k : ℂ) = ((Real.log (k : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast k, ← Complex.ofReal_log hk_pos.le]
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hk0),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
            ← Complex.exp_add, hlu, hlk]
          congr 1; rw [Complex.ofReal_sub]; ring
        rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
        change (B1 Δ s) ^ 2 / s * Complex.exp (s * ((Real.log u - Real.log (k : ℝ) : ℝ) : ℂ)) = _
        rw [hpow]; ring
    have hker_int : Integrable (fun t : ℝ => 72 / (1 + Δ * |t|) ^ 2 / (1 + |t|)) :=
      (integrable_inv_one_add_abs_sq.const_mul (72 / Δ)).mono'
        ((continuous_const.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2)
          fun t => pow_ne_zero 2 (by change (1:ℝ) + Δ * |t| ≠ 0; nlinarith [abs_nonneg t, hΔ0])).div
          (continuous_const.add continuous_abs) fun t => by change (1:ℝ) + |t| ≠ 0; linarith [abs_nonneg t]).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (by positivity)]
          have hsq : Δ * (1 + |t|) ≤ (1 + Δ * |t|) ^ 2 := by nlinarith [abs_nonneg t, hΔ0, hΔ1]
          calc 72 / (1 + Δ * |t|) ^ 2 / (1 + |t|) ≤ 72 / (Δ * (1 + |t|)) / (1 + |t|) := by gcongr
            _ = (72 / Δ) * (1 / (1 + |t|) ^ 2) := by
                have hΔne : Δ ≠ 0 := hΔ0.ne'
                have h1tne : 1 + |t| ≠ 0 := by linarith [abs_nonneg t]
                field_simp)
    have hsum_k : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity)
        (fun k => by by_cases hk0 : k = 0 <;> simp [hk0])
    have hF_bd : ∀ k t, ‖F k t‖ ≤
        (if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))) * u ^ 2 * (72 / (1 + Δ * |t|) ^ 2 / (1 + |t|)) := fun k t => by
      dsimp only [F]; by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]; set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
        have hb1 := norm_B1_div_bound hΔ0 (σ := 2) (by rw [abs_of_pos (by norm_num)]; linarith) (t := t)
        rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hb1
        have hpow2 : ‖B1 Δ s‖ ^ 2 ≤ 36 / (1 + Δ * |t|) ^ 2 := by
          calc ‖B1 Δ s‖ ^ 2 ≤ (6 / (1 + Δ * |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
            _ = 36 / (1 + Δ * |t|) ^ 2 := by rw [div_pow]; norm_num
        have hsinv : 1 / ‖s‖ ≤ 2 / (1 + |t|) := by
          have hr : 2 ≤ ‖s‖ := by have := Complex.abs_re_le_norm s; simp [s] at this; linarith
          have hi : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
          rw [div_le_div_iff₀ (by linarith) (by linarith [abs_nonneg t])]; linarith
        rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk0),
          Complex.norm_cpow_eq_rpow_re_of_pos hu, show (-s).re = -2 by simp [s],
          show s.re = 2 by simp [s], Real.rpow_two]
        calc (k : ℝ) ^ (-(2 : ℝ)) * (‖B1 Δ s‖ ^ 2 * u ^ 2 / ‖s‖)
            = (k : ℝ) ^ (-(2 : ℝ)) * u ^ 2 * (‖B1 Δ s‖ ^ 2 * (1 / ‖s‖)) := by ring
          _ ≤ (k : ℝ) ^ (-(2 : ℝ)) * u ^ 2 * ((36 / (1 + Δ * |t|) ^ 2) * (2 / (1 + |t|))) := by gcongr
          _ = _ := by ring
    have hF_meas : ∀ k, AEStronglyMeasurable (F k) volume := fun k => by
      dsimp only [F]
      have hlin : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hB : Continuous (fun t : ℝ => (B1 Δ ((2 : ℂ) + (t : ℂ) * Complex.I)) ^ 2) := by
        refine Continuous.pow ?_ 2; rw [continuous_iff_continuousAt]; intro t
        exact ContinuousAt.comp (g := B1 Δ) (B1_analyticAt hΔ0 _).continuousAt hlin.continuousAt
      have hS := (hB.mul (hlin.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne')))).div
        hlin fun t h0 => by have := congrArg Complex.re h0; simp at this
      have hK : Continuous (fun t : ℝ => if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) := by
        by_cases hk0 : k = 0
        · simp [hk0]; exact continuous_const
        · simp only [hk0, ↓reduceIte]; exact hlin.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hk0))
      exact (hK.mul hS).aestronglyMeasurable
    have hF_int : ∀ k, Integrable (F k) volume := fun k =>
      (hker_int.const_mul _).mono' (hF_meas k) (Filter.Eventually.of_forall (hF_bd k))
    have hF_sum : ∑' k, ∫⁻ t, ‖F k t‖ₑ ≠ ⊤ := by
      let C_k : ℕ → ℝ := fun k =>
        (if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))) * (u ^ 2 * ∫ t : ℝ, 72 / (1 + Δ * |t|) ^ 2 / (1 + |t|))
      have hC_nn : ∀ k, 0 ≤ C_k k := fun k =>
        mul_nonneg (by split_ifs <;> positivity) (mul_nonneg (sq_nonneg u) (integral_nonneg fun _ => by positivity))
      have hle : ∀ k, ∫⁻ t, ‖F k t‖ₑ ≤ ENNReal.ofReal (C_k k) := fun k => by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ t : ℝ, ‖F k t‖
            ≤ ∫ t : ℝ, ((if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))) * u ^ 2) *
                (72 / (1 + Δ * |t|) ^ 2 / (1 + |t|)) :=
              integral_mono (hF_int k).norm (hker_int.const_mul _) (hF_bd k)
          _ = C_k k := by dsimp only [C_k]; rw [integral_const_mul]; ring
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' k, C_k k)) ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_tsum_of_nonneg hC_nn (hsum_k.mul_right _)]; exact tsum_le_tsum hle
    have hswap := MeasureTheory.integral_tsum hF_meas hF_sum
    rw [hS_tsum, show (fun k : ℕ => if k = 0 then (0 : ℂ) else (step2 Δ (Real.log u - Real.log (k : ℝ)) : ℂ)) =
      fun k => (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F k t from funext hterm, tsum_mul_left, ← hswap]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [F, g]; rw [tsum_mul_right, sum_one_div_cpow_eq_zeta (by simp : 1 < ((2 : ℂ) + (t : ℂ) * Complex.I).re)]
    ring
  let f_b : ℂ → ℂ := fun s => (B1 Δ s) ^ 2 * Z s * (u : ℂ) ^ s / s
  let g_c : ℂ → ℂ := fun s => (if s = 1 then deriv f_b 1 else (f_b s - f_b 1) / (s - 1)) + f_b 1 / (s - 1)
  have hgc_eq : ∀ s : ℂ, s ≠ 1 → g_c s = g s := fun s hs => by
    dsimp only [g_c, g, f_b]; rw [ite_eq_right hs]
    rw [show Z s = (s - 1) * riemannZeta s by simp [Z, hs]]; field_simp [sub_ne_zero.mpr hs]; ring
  have hfb_diff : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ f_b s := fun s hs =>
    ((((B1_analyticAt hΔ0 s).differentiableAt.pow 2).mul (Z_analyticAt hs).differentiableAt).mul
      ((differentiableAt_const (u : ℂ)).cpow differentiableAt_id (Or.inl (by simpa using hu)))).div
      differentiableAt_id (fun h0 => by rw [h0] at hs; simp at hs)
  have hshift := vertical_shift_rect (f := g_c) (σ1 := 1 / 2 + δ0) (σ2 := 2)
    (by linarith) 1 (f_b 1) (by simp; linarith) (by simp)
    (fun s h1 _ hs1 => DifferentiableAt.congr_of_eventuallyEq
      (((((B1_analyticAt hΔ0 s).differentiableAt.pow 2).mul (differentiableAt_riemannZeta hs1)).mul
        ((differentiableAt_const (u : ℂ)).cpow differentiableAt_id (Or.inl (by simpa using hu)))).div
        differentiableAt_id (fun h0 => by change s = 0 at h0; rw [h0] at h1; simp at h1; linarith))
      (by filter_upwards [eventually_ne_nhds hs1] with w hw; exact hgc_eq w hw))
    (by
      have hfun : (fun s : ℂ => g_c s - f_b 1 / (s - 1)) =
          fun s => if s = 1 then deriv f_b 1 else (f_b s - f_b 1) / (s - 1) := by ext s; dsimp only [g_c]; ring
      rw [hfun, ContinuousAt, ite_eq_left rfl]
      have hlim : Tendsto (fun s : ℂ => (f_b s - f_b 1) / (s - 1)) (𝓝[≠] 1) (𝓝 (deriv f_b 1)) :=
        (hfb_diff 1 (by norm_num)).hasDerivAt.tendsto_slope.congr fun s => by simp [slope_def_field]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      rcases Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε with ⟨r, hr, hr'⟩
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr] with s hs
      by_cases hs1 : s = 1; · subst hs1; simp [hε]
      · rw [ite_eq_right hs1]; exact hr' hs1 (Metric.mem_ball.mp hs))
    (C := (6 / Δ) ^ 2 * 35 * max 1 (u ^ 2)) (T0 := 2) (by positivity) (by simp)
    (fun s h1 h2 ht => by
      rw [hgc_eq s (fun h0 => by subst h0; simp at ht; linarith)]; dsimp only [g]
      have hb1 := norm_B1_div_bound hΔ0 (σ := s.re) (by rw [abs_of_pos (by linarith)]; nlinarith) (t := s.im)
      rw [show ((s.re : ℝ) : ℂ) + (s.im : ℂ) * Complex.I = s from Complex.re_add_im s] at hb1
      have hpow2 : ‖B1 Δ s‖ ^ 2 ≤ (6 / Δ) ^ 2 / s.im ^ 2 := by
        calc ‖B1 Δ s‖ ^ 2 ≤ (6 / (1 + Δ * |s.im|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
          _ ≤ (6 / (Δ * |s.im|)) ^ 2 := pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) 2
          _ = (6 / Δ) ^ 2 / s.im ^ 2 := by rw [div_pow, div_pow, mul_pow, sq_abs, div_div]
      have hz := norm_zeta_vertical_decay (by linarith) h2 ht
      have hu_bd : u ^ s.re ≤ max 1 (u ^ 2) := by
        by_cases h1u : 1 ≤ u
        · exact (Real.rpow_le_rpow_of_exponent_le h1u h2).trans (by rw [Real.rpow_two]; exact le_max_right _ _)
        · push Not at h1u; exact (Real.rpow_le_one hu.le h1u.le (by linarith)).trans (le_max_left _ _)
      have hsinv : 1 / ‖s‖ ≤ 1 / |s.im| := one_div_le_one_div_of_le (by linarith) (Complex.abs_im_le_norm s)
      rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hu]
      calc ‖B1 Δ s‖ ^ 2 * ‖riemannZeta s‖ * u ^ s.re / ‖s‖
          = ‖B1 Δ s‖ ^ 2 * ‖riemannZeta s‖ * u ^ s.re * (1 / ‖s‖) := by ring
        _ ≤ ((6 / Δ) ^ 2 / s.im ^ 2) * (35 * |s.im|) * max 1 (u ^ 2) * (1 / |s.im|) := by gcongr
        _ = (6 / Δ) ^ 2 * 35 * max 1 (u ^ 2) / s.im ^ 2 := by
            have hne : |s.im| ≠ 0 := by linarith
            field_simp)
  have h1 : (∫ t : ℝ, g_c ((2 : ℂ) + (t : ℂ) * Complex.I)) = ∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * Complex.I) :=
    integral_congr_ae (Filter.Eventually.of_forall fun t => hgc_eq _ (fun h0 => by have := congrArg Complex.re h0; simp at this))
  have h2 : (∫ t : ℝ, g_c (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
    integral_congr_ae (Filter.Eventually.of_forall fun t => hgc_eq _ (fun h0 => by have := congrArg Complex.re h0; simp at this; linarith))
  have hdiff := hshift.2.2; rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, h1, h2] at hdiff
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hS_int, show (∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * Complex.I)) =
    2 * (Real.pi : ℂ) * f_b 1 + ∫ t : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) by
    linear_combination hdiff, mul_add,
    show (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) * f_b 1) = f_b 1 by field_simp]
  dsimp only [g, f_b]; simp [Z]

/-- Smoothed density sum `∑_{k ≥ 1} boxcar4 Δ (log u - log k)` via Mellin shift to `Re s = 1/2 + δ0`. -/
lemma boxcar4_mellin_eq (hRH : RiemannHypothesis) {u Δ δ0 : ℝ}
    (hu : 0 < u) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4) (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) :
    ((∑ k ∈ Finset.Icc 1 ⌊u * Real.exp (4 * Δ)⌋₊, boxcar4 Δ (Real.log u - Real.log (k : ℝ)) : ℝ) : ℂ) =
      (B1 Δ 1) ^ 4 * (u : ℂ) +
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        (B1 Δ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
          riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (u : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  let S : ℂ := ∑ k ∈ Finset.Icc 1 ⌊u * Real.exp (4 * Δ)⌋₊, (boxcar4 Δ (Real.log u - Real.log (k : ℝ)) : ℂ)
  rw [Complex.ofReal_sum]; change S = _
  have hS_tsum : S = ∑' k : ℕ, if k = 0 then (0 : ℂ) else (boxcar4 Δ (Real.log u - Real.log (k : ℝ)) : ℂ) := by
    have hsupp : ∀ k : ℕ, k ∉ Finset.Icc 1 ⌊u * Real.exp (4 * Δ)⌋₊ →
        (if k = 0 then (0 : ℂ) else (boxcar4 Δ (Real.log u - Real.log (k : ℝ)) : ℂ)) = 0 := fun k hk => by
      by_cases hk0 : k = 0
      · simp [hk0]
      · rw [ite_eq_right hk0]
        have hgt : ⌊u * Real.exp (4 * Δ)⌋₊ < k := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hk; rcases hk with h | h <;> omega
        have hk_ge : u * Real.exp (4 * Δ) ≤ (k : ℝ) := (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hgt)
        have hlog : Real.log u - Real.log (k : ℝ) ≤ -4 * Δ := by
          have := Real.log_le_log (by positivity : 0 < u * Real.exp (4 * Δ)) hk_ge
          rw [Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp] at this; linarith
        simp [boxcar4_eq_zero_of_le hΔ0 hlog]
    rw [tsum_eq_sum hsupp]
    exact Finset.sum_congr rfl fun k hk => by have := (Finset.mem_Icc.mp hk).1; simp [show k ≠ 0 by omega]
  let g : ℂ → ℂ := fun s => (B1 Δ s) ^ 4 * riemannZeta s * (u : ℂ) ^ s
  have hS_int : S = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    let F : ℕ → ℝ → ℂ := fun k t =>
      (if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
        ((B1 Δ ((2 : ℂ) + (t : ℂ) * Complex.I)) ^ 4 * (u : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I))
    have hterm : ∀ k : ℕ,
        (if k = 0 then (0 : ℂ) else (boxcar4 Δ (Real.log u - Real.log (k : ℝ)) : ℂ)) =
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F k t := fun k => by
      by_cases hk0 : k = 0
      · subst hk0; simp [F]
      · rw [ite_eq_right hk0]
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hbc := boxcar4_eq_vertical_int hΔ0 (c := 2) (w := Real.log (k : ℝ) - Real.log u)
        rw [show Real.log (k : ℝ) - Real.log u = -(Real.log u - Real.log (k : ℝ)) by ring, boxcar4_even] at hbc
        rw [hbc]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [F]; rw [ite_eq_right hk0]; set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
        have hpow : Complex.exp (-s * ((-(Real.log u - Real.log (k : ℝ)) : ℝ) : ℂ)) =
            (k : ℂ) ^ (-s) * (u : ℂ) ^ s := by
          have hlu : Complex.log (u : ℂ) = ((Real.log u : ℝ) : ℂ) := (Complex.ofReal_log hu.le).symm
          have hlk : Complex.log (k : ℂ) = ((Real.log (k : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast k, ← Complex.ofReal_log hk_pos.le]
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hk0),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
            ← Complex.exp_add, hlu, hlk]
          congr 1; rw [Complex.ofReal_neg, Complex.ofReal_sub]; ring
        rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
        change (B1 Δ s) ^ 4 * Complex.exp (-s * ((-(Real.log u - Real.log (k : ℝ)) : ℝ) : ℂ)) = _
        rw [hpow]; ring
    have hker_int : Integrable (fun t : ℝ => (6 / (1 + Δ * |t|)) ^ 4) := by
      refine ((int_decay_box_plain hΔ0 hΔ1).1.const_mul (2 * 6 ^ 4)).mono'
        (Continuous.pow (continuous_const.div (continuous_const.add (continuous_const.mul continuous_abs))
          fun t => by change (1:ℝ) + Δ * |t| ≠ 0; nlinarith [abs_nonneg t, hΔ0]) 4).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (by positivity)]
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
            linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
              Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |t| by linarith [abs_nonneg t])]
          have hnn : (0:ℝ) ≤ 6 ^ 4 / (1 + Δ * |t|) ^ 4 := by positivity
          rw [div_pow]
          calc (6:ℝ)^4 / (1 + Δ * |t|)^4 = 1 * _ := (one_mul _).symm
            _ ≤ (2 * Real.log (2 + |t|)) * _ := mul_le_mul_of_nonneg_right (by linarith) hnn
            _ = _ := by ring)
    have hsum_k : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity)
        (fun k => by by_cases hk0 : k = 0 <;> simp [hk0])
    have hF_bd : ∀ k t, ‖F k t‖ ≤
        (if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))) * u ^ 2 * (6 / (1 + Δ * |t|)) ^ 4 := fun k t => by
      dsimp only [F]; by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]; set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
        have hb1 := norm_B1_div_bound hΔ0 (σ := 2) (by rw [abs_of_pos (by norm_num)]; linarith) (t := t)
        rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hb1
        have hpow4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk0),
          Complex.norm_cpow_eq_rpow_re_of_pos hu, show (-s).re = -2 by simp [s],
          show s.re = 2 by simp [s], Real.rpow_two]
        calc (k : ℝ) ^ (-(2 : ℝ)) * (‖B1 Δ s‖ ^ 4 * u ^ 2)
            ≤ (k : ℝ) ^ (-(2 : ℝ)) * ((6 / (1 + Δ * |t|)) ^ 4 * u ^ 2) := by gcongr
          _ = _ := by ring
    have hF_meas : ∀ k, AEStronglyMeasurable (F k) volume := fun k => by
      dsimp only [F]
      have hlin : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hB : Continuous (fun t : ℝ => (B1 Δ ((2 : ℂ) + (t : ℂ) * Complex.I)) ^ 4) := by
        refine Continuous.pow ?_ 4; rw [continuous_iff_continuousAt]; intro t
        exact ContinuousAt.comp (g := B1 Δ) (B1_analyticAt hΔ0 _).continuousAt hlin.continuousAt
      have hK : Continuous (fun t : ℝ => if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) := by
        by_cases hk0 : k = 0
        · simp [hk0]; exact continuous_const
        · simp only [hk0, ↓reduceIte]; exact hlin.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hk0))
      exact (hK.mul (hB.mul (hlin.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))))).aestronglyMeasurable
    have hF_int : ∀ k, Integrable (F k) volume := fun k =>
      (hker_int.const_mul _).mono' (hF_meas k) (Filter.Eventually.of_forall (hF_bd k))
    have hF_sum : ∑' k, ∫⁻ t, ‖F k t‖ₑ ≠ ⊤ := by
      let C_k : ℕ → ℝ := fun k =>
        (if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))) * (u ^ 2 * ∫ t : ℝ, (6 / (1 + Δ * |t|)) ^ 4)
      have hC_nn : ∀ k, 0 ≤ C_k k := fun k =>
        mul_nonneg (by split_ifs <;> positivity) (mul_nonneg (sq_nonneg u) (integral_nonneg fun _ => by positivity))
      have hle : ∀ k, ∫⁻ t, ‖F k t‖ₑ ≤ ENNReal.ofReal (C_k k) := fun k => by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ t : ℝ, ‖F k t‖
            ≤ ∫ t : ℝ, ((if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))) * u ^ 2) * (6 / (1 + Δ * |t|)) ^ 4 :=
              integral_mono (hF_int k).norm (hker_int.const_mul _) (hF_bd k)
          _ = C_k k := by dsimp only [C_k]; rw [integral_const_mul]; ring
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' k, C_k k)) ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_tsum_of_nonneg hC_nn (hsum_k.mul_right _)]; exact tsum_le_tsum hle
    have hswap := MeasureTheory.integral_tsum hF_meas hF_sum
    rw [hS_tsum, show (fun k : ℕ => if k = 0 then (0 : ℂ) else (boxcar4 Δ (Real.log u - Real.log (k : ℝ)) : ℂ)) =
      fun k => (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F k t from funext hterm, tsum_mul_left, ← hswap]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [F, g]; rw [tsum_mul_right, sum_one_div_cpow_eq_zeta (by simp : 1 < ((2 : ℂ) + (t : ℂ) * Complex.I).re)]
    ring
  let f_b : ℂ → ℂ := fun s => (B1 Δ s) ^ 4 * Z s * (u : ℂ) ^ s
  let g_c : ℂ → ℂ := fun s => (if s = 1 then deriv f_b 1 else (f_b s - f_b 1) / (s - 1)) + f_b 1 / (s - 1)
  have hgc_eq : ∀ s : ℂ, s ≠ 1 → g_c s = g s := fun s hs => by
    dsimp only [g_c, g, f_b]; rw [ite_eq_right hs]
    rw [show Z s = (s - 1) * riemannZeta s by simp [Z, hs]]; field_simp [sub_ne_zero.mpr hs]; ring
  have hfb_diff : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ f_b s := fun s hs =>
    (((B1_analyticAt hΔ0 s).differentiableAt.pow 4).mul (Z_analyticAt hs).differentiableAt).mul
      ((differentiableAt_const (u : ℂ)).cpow differentiableAt_id (Or.inl (by simpa using hu)))
  have hshift := vertical_shift_rect (f := g_c) (σ1 := 1 / 2 + δ0) (σ2 := 2)
    (by linarith) 1 (f_b 1) (by simp; linarith) (by simp)
    (fun s _ _ hs1 => DifferentiableAt.congr_of_eventuallyEq
      ((((B1_analyticAt hΔ0 s).differentiableAt.pow 4).mul (differentiableAt_riemannZeta hs1)).mul
        ((differentiableAt_const (u : ℂ)).cpow differentiableAt_id (Or.inl (by simpa using hu))))
      (by filter_upwards [eventually_ne_nhds hs1] with w hw; exact hgc_eq w hw))
    (by
      have hfun : (fun s : ℂ => g_c s - f_b 1 / (s - 1)) =
          fun s => if s = 1 then deriv f_b 1 else (f_b s - f_b 1) / (s - 1) := by ext s; dsimp only [g_c]; ring
      rw [hfun, ContinuousAt, ite_eq_left rfl]
      have hlim : Tendsto (fun s : ℂ => (f_b s - f_b 1) / (s - 1)) (𝓝[≠] 1) (𝓝 (deriv f_b 1)) :=
        (hfb_diff 1 (by norm_num)).hasDerivAt.tendsto_slope.congr fun s => by simp [slope_def_field]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      rcases Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε with ⟨r, hr, hr'⟩
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr] with s hs
      by_cases hs1 : s = 1; · subst hs1; simp [hε]
      · rw [ite_eq_right hs1]; exact hr' hs1 (Metric.mem_ball.mp hs))
    (C := (6 / Δ) ^ 4 * 35 * max 1 (u ^ 2)) (T0 := 2) (by positivity) (by simp)
    (fun s h1 h2 ht => by
      rw [hgc_eq s (fun h0 => by subst h0; simp at ht; linarith)]; dsimp only [g]
      have hb1 := norm_B1_div_bound hΔ0 (σ := s.re) (by rw [abs_of_pos (by linarith)]; nlinarith) (t := s.im)
      rw [show ((s.re : ℝ) : ℂ) + (s.im : ℂ) * Complex.I = s from Complex.re_add_im s] at hb1
      have hpow4 : ‖B1 Δ s‖ ^ 4 ≤ (6 / Δ) ^ 4 / |s.im| ^ 4 := by
        calc ‖B1 Δ s‖ ^ 4 ≤ (6 / (1 + Δ * |s.im|)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
          _ ≤ (6 / (Δ * |s.im|)) ^ 4 := pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) 4
          _ = (6 / Δ) ^ 4 / |s.im| ^ 4 := by rw [div_pow, div_pow, mul_pow, div_div]
      have hz := norm_zeta_vertical_decay (by linarith) h2 ht
      have hu_bd : u ^ s.re ≤ max 1 (u ^ 2) := by
        by_cases h1u : 1 ≤ u
        · exact (Real.rpow_le_rpow_of_exponent_le h1u h2).trans (by rw [Real.rpow_two]; exact le_max_right _ _)
        · push Not at h1u; exact (Real.rpow_le_one hu.le h1u.le (by linarith)).trans (le_max_left _ _)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hu]
      calc ‖B1 Δ s‖ ^ 4 * ‖riemannZeta s‖ * u ^ s.re
          ≤ ((6 / Δ) ^ 4 / |s.im| ^ 4) * (35 * |s.im|) * max 1 (u ^ 2) := by gcongr
        _ = (6 / Δ) ^ 4 * 35 * max 1 (u ^ 2) / (|s.im| * s.im ^ 2) := by
            have h4 : |s.im| ^ 4 = |s.im| * |s.im| * s.im ^ 2 := by
              rw [← sq_abs s.im]
              ring
            have hne : |s.im| ≠ 0 := by linarith
            rw [h4]
            field_simp
        _ ≤ (6 / Δ) ^ 4 * 35 * max 1 (u ^ 2) / s.im ^ 2 :=
            div_le_div_of_nonneg_left (by positivity)
              (by have : 1 ≤ s.im ^ 2 := by rw [← sq_abs]; nlinarith
                  linarith)
              (by nlinarith [sq_nonneg s.im]))
  have h1 : (∫ t : ℝ, g_c ((2 : ℂ) + (t : ℂ) * Complex.I)) = ∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * Complex.I) :=
    integral_congr_ae (Filter.Eventually.of_forall fun t => hgc_eq _ (fun h0 => by have := congrArg Complex.re h0; simp at this))
  have h2 : (∫ t : ℝ, g_c (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
    integral_congr_ae (Filter.Eventually.of_forall fun t => hgc_eq _ (fun h0 => by have := congrArg Complex.re h0; simp at this; linarith))
  have hdiff := hshift.2.2; rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, h1, h2] at hdiff
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hS_int, show (∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * Complex.I)) =
    2 * (Real.pi : ℂ) * f_b 1 + ∫ t : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) by
    linear_combination hdiff, mul_add,
    show (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) * f_b 1) = f_b 1 by field_simp]
  dsimp only [g, f_b]; simp [Z]

/-- Elementary comparison between `⌊u⌋₊` and the smoothed `step2` sum. -/
lemma abs_floor_sub_step2_sum_le {u Δ : ℝ} (hu : 0 < u) (hΔ0 : 0 < Δ) :
    |(∑ k ∈ Finset.Icc 1 ⌊u * Real.exp (2 * Δ)⌋₊, step2 Δ (Real.log u - Real.log (k : ℝ))) - (⌊u⌋₊ : ℝ)| ≤
      12 * Δ * ∑ k ∈ Finset.Icc 1 ⌊u * Real.exp (4 * Δ)⌋₊, boxcar4 Δ (Real.log u - Real.log (k : ℝ)) := by
  have hsub2 : Finset.Icc 1 ⌊u * Real.exp (2 * Δ)⌋₊ ⊆ Finset.Icc 1 ⌊u * Real.exp (4 * Δ)⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hu.le))
  set U := Finset.Icc 1 ⌊u * Real.exp (4 * Δ)⌋₊
  have hfl : (⌊u⌋₊ : ℝ) = ∑ k ∈ U, if (k : ℝ) ≤ u then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    have heq : U.filter (fun k : ℕ => (k : ℝ) ≤ u) = Finset.Icc 1 ⌊u⌋₊ := by
      ext k; simp only [U, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨⟨hk1, _⟩, hku⟩; exact ⟨hk1, Nat.le_floor hku⟩
      · intro ⟨hk1, hku⟩
        have hku' : (k : ℝ) ≤ u := (by exact_mod_cast hku : (k : ℝ) ≤ ⌊u⌋₊).trans (Nat.floor_le hu.le)
        exact ⟨⟨hk1, hku.trans (Nat.floor_mono (le_mul_of_one_le_right hu.le (Real.one_le_exp (by linarith))))⟩, hku'⟩
    rw [heq, Nat.card_Icc]; simp
  have hst : ∑ k ∈ Finset.Icc 1 ⌊u * Real.exp (2 * Δ)⌋₊, step2 Δ (Real.log u - Real.log (k : ℝ)) =
      ∑ k ∈ U, step2 Δ (Real.log u - Real.log (k : ℝ)) :=
    Finset.sum_subset hsub2 fun k hk hnm => by
      have hgt : ⌊u * Real.exp (2 * Δ)⌋₊ < k := by
        have hk1 := (Finset.mem_Icc.mp hk).1
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnm; rcases hnm with h | h <;> omega
      have hk_ge : u * Real.exp (2 * Δ) ≤ (k : ℝ) := (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hgt)
      have hlog : Real.log u - Real.log (k : ℝ) ≤ -2 * Δ := by
        have := Real.log_le_log (by positivity : 0 < u * Real.exp (2 * Δ)) hk_ge
        rw [Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp] at this; linarith
      exact step2_eq_zero_of_le hΔ0 hlog
  rw [hst, hfl, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hsb := step2_bounds hΔ0 (Real.log u - Real.log (k : ℝ))
  by_cases hclose : |Real.log (k : ℝ) - Real.log u| ≤ 2 * Δ
  · have h1 : |step2 Δ (Real.log u - Real.log (k : ℝ)) - if (k : ℝ) ≤ u then 1 else 0| ≤ 1 := by
      split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hbc := boxcar4_indicator_le (σ0 := 2 * Δ) (w := Real.log (k : ℝ) - Real.log u) (by linarith)
    rw [ite_eq_left hclose, show 2 * Δ / 2 = Δ by ring,
      show Real.log (k : ℝ) - Real.log u = -(Real.log u - Real.log (k : ℝ)) by ring, boxcar4_even] at hbc
    exact h1.trans (hbc.trans_eq (by ring))
  · push Not at hclose
    have hzero : step2 Δ (Real.log u - Real.log (k : ℝ)) - (if (k : ℝ) ≤ u then 1 else 0) = 0 := by
      rcases lt_abs.mp hclose with h | h
      · have hgt : u < (k : ℝ) := by
          have := Real.exp_lt_exp.mpr (by linarith : Real.log u < Real.log (k : ℝ))
          rwa [Real.exp_log hu, Real.exp_log hk_pos] at this
        rw [step2_eq_zero_of_le hΔ0 (by linarith), ite_eq_right (not_le.mpr hgt), sub_self]
      · have hle : (k : ℝ) ≤ u := by
          have := Real.exp_le_exp.mpr (by linarith : Real.log (k : ℝ) ≤ Real.log u)
          rwa [Real.exp_log hk_pos, Real.exp_log hu] at this
        rw [step2_eq_one_of_ge hΔ0 (by linarith), ite_eq_left hle, sub_self]
    rw [hzero, abs_zero]; exact mul_nonneg (by positivity) (boxcar4_nonneg hΔ0 _)

/-- Variance sum bound over the block. -/
lemma blk_var_sum_le (hRH : RiemannHypothesis) {K : ℕ} {ε σ : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) (hσ : 0 ≤ σ) :
    ∑ e : BlkIdx K, (qBlk K ε e) ^ 2 * (mBlk K e : ℝ) ^ (-2 * σ) ≤
      45 * (Real.log (9 * ((K ^ 2 : ℕ) : ℝ))) ^ 2 * ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/5 - 2 * ε - 2 * σ) := by
  have hb := aBox_bounds hK
  have hqb := q_bounds hRH hK hε0 hε1
  have hbb := blk_basic_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hlog9 : 1 ≤ Real.log (9 * N) := by linarith [hb.hlogN, Real.log_le_log hb.hN_pos (by linarith [hb.hN_pos] : N ≤ 9 * N)]
  have hqmax : ∀ e : BlkIdx K, qBlk K ε e ≤ 15 * q00Blk K ε * (Real.log (9 * N)) ^ 2 := fun e => by
    cases e with
    | inl ab =>
      have := hqb.hq0_pt ab
      have : 0 ≤ q00Blk K ε * (Real.log (9 * N)) ^ 2 := by unfold q00Blk; positivity
      linarith
    | inr p =>
      have hp1 := hqb.hq1_pt p; have hsq : Real.log (9 * N) ≤ (Real.log (9 * N)) ^ 2 := by nlinarith
      have hq0nn : 0 ≤ q00Blk K ε := by unfold q00Blk; positivity
      calc _ ≤ 15 * q00Blk K ε * Real.log (9 * N) := hp1
        _ ≤ 15 * q00Blk K ε * (Real.log (9 * N)) ^ 2 := by gcongr
  calc ∑ e : BlkIdx K, (qBlk K ε e) ^ 2 * (mBlk K e : ℝ) ^ (-2 * σ)
      ≤ ∑ e : BlkIdx K, qBlk K ε e * (15 * q00Blk K ε * (Real.log (9 * N)) ^ 2 * N ^ (-2 * σ)) := by
        refine Finset.sum_le_sum fun e _ => ?_; rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hqmax e)
          (Real.rpow_le_rpow_of_nonpos hb.hN_pos (hbb.1 e).1 (by linarith)) (by positivity)
          (by unfold q00Blk; positivity)) (hqb.hq01 e).1
    _ = (∑ e : BlkIdx K, qBlk K ε e) * (15 * q00Blk K ε * (Real.log (9 * N)) ^ 2 * N ^ (-2 * σ)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (3 * N ^ ((2:ℝ)/5 - ε)) * (15 * N ^ (-(3:ℝ)/5 - ε) * (Real.log (9 * N)) ^ 2 * N ^ (-2 * σ)) := by
        have hs := hqb.hsum_all.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
        have hq00 := hqb.hq00_le
        have hq0nn : 0 ≤ q00Blk K ε := by unfold q00Blk; positivity
        have : 0 ≤ (Real.log (9 * N)) ^ 2 * N ^ (-2 * σ) := by positivity
        gcongr
    _ = 45 * (Real.log (9 * N)) ^ 2 * N ^ (-(1:ℝ)/5 - 2 * ε - 2 * σ) := by
        have : N ^ ((2:ℝ)/5 - ε) * N ^ (-(3:ℝ)/5 - ε) * N ^ (-2 * σ) = N ^ (-(1:ℝ)/5 - 2 * ε - 2 * σ) := by
          rw [← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos]; congr 1; ring
        linear_combination 45 * (Real.log (9 * N)) ^ 2 * this


end BN02
end
