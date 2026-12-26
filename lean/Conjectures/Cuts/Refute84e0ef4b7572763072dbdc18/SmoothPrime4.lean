import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SmoothPrime3

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

lemma boxcar4_zero_val {a : ℝ} (ha : 0 < a) : boxcar4 a 0 = 1 / (3 * a) := by
  unfold boxcar4 posPow
  rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by linarith), ite_eq_right (by linarith)]
  field_simp; ring

lemma boxcar4_at_two_mul {a : ℝ} (ha : 0 < a) : boxcar4 a (2 * a) = 1 / (12 * a) := by
  unfold boxcar4 posPow
  rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith),
    ite_eq_right (by linarith), ite_eq_right (by linarith)]
  field_simp; ring

lemma boxcar4_le_inv_three_mul {a w : ℝ} (ha : 0 < a) : boxcar4 a w ≤ 1 / (3 * a) := by
  have hev : boxcar4 a |w| = boxcar4 a w := by
    rcases le_or_gt 0 w with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, boxcar4_even]
  rw [← hev, ← boxcar4_zero_val ha]
  exact boxcar4_anti_nonneg ha (w1 := 0) (w2 := |w|) le_rfl (abs_nonneg w)

lemma boxcar4_indicator_le {σ0 w : ℝ} (hσ0 : 0 < σ0) :
    (if |w| ≤ σ0 then (1 : ℝ) else 0) ≤ 6 * σ0 * boxcar4 (σ0 / 2) w := by
  have ha : 0 < σ0 / 2 := by linarith
  by_cases hw : |w| ≤ σ0
  · rw [ite_eq_left hw]
    have hanti := boxcar4_anti_nonneg ha (w1 := |w|) (w2 := σ0) (abs_nonneg w) hw
    have hev : boxcar4 (σ0 / 2) |w| = boxcar4 (σ0 / 2) w := by
      rcases le_or_gt 0 w with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, boxcar4_even]
    have hval : boxcar4 (σ0 / 2) σ0 = 1 / (12 * (σ0 / 2)) := by
      have h := boxcar4_at_two_mul ha
      rwa [show 2 * (σ0 / 2) = σ0 by ring] at h
    rw [hev, hval] at hanti
    have h6 : 6 * σ0 * (1 / (12 * (σ0 / 2))) = 1 := by field_simp; ring
    have := mul_le_mul_of_nonneg_left hanti (show 0 ≤ 6 * σ0 by positivity)
    linarith
  · rw [ite_eq_right hw]
    exact mul_nonneg (by positivity) (boxcar4_nonneg ha w)

lemma int_decay_box_plain {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) :
    Integrable (fun t : ℝ => Real.log (2 + |t|) / (1 + a * |t|) ^ 4) ∧
    ∫ t : ℝ, Real.log (2 + |t|) / (1 + a * |t|) ^ 4 ≤ 8 * a⁻¹ * Real.log (2 + a⁻¹) := by
  set L := Real.log (2 + a⁻¹)
  have hL1 : (1 : ℝ) ≤ L := by
    have h6 : (6 : ℝ) ≤ 2 + a⁻¹ := by
      have : (4 : ℝ) ≤ a⁻¹ := (le_inv_comm₀ (by norm_num) ha0).mpr (by linarith)
      linarith
    have he : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
    exact (show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm).trans_le
      (Real.log_le_log (Real.exp_pos 1) (he.trans h6))
  let g : ℝ → ℝ := fun t => (L + 2 * Real.sqrt (a * |t|)) / (1 + a * |t|) ^ 4
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t => by simp [g]
  have hioi_one_add : ∀ p : ℝ, p < -1 →
      IntegrableOn (fun y : ℝ => (1 + y) ^ p) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), (1 + y) ^ p = -(1 / (p + 1)) := fun p hp => by
    have h1 : Integrable ((Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ p)) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hp one_pos)
    have heq : (fun y : ℝ => (Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ p) (1 + y)) =
        (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => (1 + y) ^ p) := by
      ext y; by_cases hy : 0 < y
      · simp [Set.indicator, hy, show 1 < 1 + y by linarith]
      · simp [Set.indicator, hy, show ¬(1 < 1 + y) by linarith]
    have h2 : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => (1 + y) ^ p)) := by
      rw [← heq]; exact h1.comp_add_left 1
    refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp h2, ?_⟩
    rw [← integral_indicator measurableSet_Ioi, ← heq,
      integral_add_left_eq_self ((Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ p)) 1,
      integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt hp one_pos]
    simp [div_eq_mul_inv]
  have hi_a : ∀ p : ℝ, p < -1 → IntegrableOn (fun t : ℝ => (1 + a * t) ^ p) (Set.Ioi 0) := fun p hp => by
    have h1 : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => (1 + y) ^ p)) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (hioi_one_add p hp).1
    have heq : (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => (1 + y) ^ p) (a * t)) =
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ => (1 + a * t) ^ p) := by
      ext t; by_cases ht : 0 < t
      · simp [Set.indicator, ht, mul_pos ha0 ht]
      · simp [Set.indicator, ht, show ¬(0 < a * t) by nlinarith]
    exact (integrable_indicator_iff measurableSet_Ioi).mp (by rw [← heq]; exact h1.comp_mul_left' ha0.ne')
  have hdom_pos : IntegrableOn (fun t : ℝ =>
      L * (1 + a * t) ^ (-(4:ℝ)) + 2 * (1 + a * t) ^ (-(7:ℝ)/2)) (Set.Ioi 0) :=
    ((hi_a _ (by norm_num)).const_mul L).add ((hi_a _ (by norm_num)).const_mul 2)
  have hg_pt : ∀ t : ℝ, 0 < t → g t ≤ L * (1 + a * t) ^ (-(4:ℝ)) + 2 * (1 + a * t) ^ (-(7:ℝ)/2) :=
    fun t ht => by
      dsimp only [g]; rw [abs_of_pos ht]
      set u := 1 + a * t
      have hu1 : 1 ≤ u := by linarith [mul_pos ha0 ht]
      have hsq : Real.sqrt (a * t) ≤ u ^ ((1:ℝ)/2) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
      have p1 : u ^ (-(4:ℝ)) = 1 / u ^ 4 := by rw [Real.rpow_neg (by linarith), one_div]; norm_cast
      have p2 : u ^ (-(7:ℝ)/2) = u ^ ((1:ℝ)/2) / u ^ 4 := by
        rw [show (-(7:ℝ)/2 : ℝ) = (1:ℝ)/2 - 4 by ring, Real.rpow_sub (by linarith)]; norm_cast
      rw [p1, p2]
      calc (L + 2 * Real.sqrt (a * t)) / u ^ 4
          ≤ (L + 2 * u ^ ((1:ℝ)/2)) / u ^ 4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_abs)))).div
      ((continuous_const.add (continuous_const.mul continuous_abs)).pow 4)
      fun t => pow_ne_zero 4 (by nlinarith [abs_nonneg t, ha0])
  have hg_pos : IntegrableOn g (Set.Ioi 0) :=
    hdom_pos.mono' hg_cont.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (by positivity))]
      exact hg_pt t ht)
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by
      ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, true_iff]; exact le_or_gt t 0]
    exact IntegrableOn.union
      ((by simpa [Set.preimage, hg_even] using hg_pos.comp_neg : IntegrableOn g (Set.Iio 0)).congr_set_ae Iio_ae_eq_Iic.symm)
      hg_pos
  have hf_le : ∀ t : ℝ, Real.log (2 + |t|) / (1 + a * |t|) ^ 4 ≤ g t := fun t =>
    div_le_div_of_nonneg_right (log_two_add_le_log_add_sqrt ha0 (abs_nonneg t)) (by positivity)
  have hf_cont : Continuous (fun t : ℝ => Real.log (2 + |t|) / (1 + a * |t|) ^ 4) :=
    (Continuous.log (continuous_const.add continuous_abs) fun t => by
      change (2 : ℝ) + |t| ≠ 0; linarith [abs_nonneg t]).div
      ((continuous_const.add (continuous_const.mul continuous_abs)).pow 4)
      fun t => pow_ne_zero 4 (by nlinarith [abs_nonneg t, ha0])
  have hf_int : Integrable (fun t : ℝ => Real.log (2 + |t|) / (1 + a * |t|) ^ 4) :=
    hg_int.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity))]
      exact hf_le t)
  refine ⟨hf_int, ?_⟩
  have hval : ∀ p : ℝ, p < -1 → ∫ t in Set.Ioi (0 : ℝ), (1 + a * t) ^ p = a⁻¹ / (-p - 1) := fun p hp => by
    have h1 := integral_comp_mul_left_Ioi (fun y : ℝ => (1 + y) ^ p) 0 ha0
    simp only [mul_zero, smul_eq_mul] at h1
    rw [h1, (hioi_one_add p hp).2]
    have hp1 : p + 1 ≠ 0 := by linarith
    have hp2 : -p - 1 ≠ 0 := by linarith
    field_simp; ring
  have hpos_bd : ∫ t in Set.Ioi (0 : ℝ), g t ≤ 4 * a⁻¹ * L := by
    calc _ ≤ ∫ t in Set.Ioi (0 : ℝ), (L * (1 + a * t) ^ (-(4:ℝ)) + 2 * (1 + a * t) ^ (-(7:ℝ)/2)) :=
          setIntegral_mono_on hg_pos hdom_pos measurableSet_Ioi hg_pt
      _ = L * (a⁻¹ / 3) + 2 * (a⁻¹ / (5 / 2)) := by
          rw [integral_add ((hi_a _ (by norm_num)).const_mul L) ((hi_a _ (by norm_num)).const_mul 2),
            integral_const_mul, integral_const_mul, hval _ (by norm_num), hval _ (by norm_num)]
          norm_num
      _ ≤ 4 * a⁻¹ * L := by nlinarith [inv_pos.mpr ha0]
  have h_even : ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi 0, g t := by
    have hsplit : ∫ t : ℝ, g t = (∫ t in Set.Iic 0, g t) + (∫ t in Set.Ioi 0, g t) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hneg : ∫ t in Set.Iic 0, g t = ∫ t in Set.Ioi 0, g t := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm,
        ← integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_neg_eq_self ((Set.Iio (0 : ℝ)).indicator g) volume]
      have heq : (fun t : ℝ => (Set.Iio (0 : ℝ)).indicator g (-t)) = (Set.Ioi (0 : ℝ)).indicator g := by
        ext t; by_cases ht : 0 < t
        · simp [Set.indicator, ht, show -t < 0 by linarith, hg_even t]
        · simp [Set.indicator, ht, show ¬(-t < 0) by linarith]
      rw [heq, integral_indicator measurableSet_Ioi]
    linarith
  calc _ ≤ ∫ t : ℝ, g t := integral_mono hf_int hg_int hf_le
    _ = 2 * ∫ t in Set.Ioi 0, g t := h_even
    _ ≤ 8 * a⁻¹ * L := by linarith

lemma primeSum_one_approx (hRH : RiemannHypothesis) {L : ℕ} (hL : 10 ^ 80 ≤ L) :
    |(primeSum L (2 * L) 1).re - Real.log 2| ≤ 1 / 20 := by
  have hLR : (10 ^ 80 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have h := primeSum_approx_explicit hRH (by omega : 10000 ≤ L) (δ0 := 1 / 4) (by norm_num) (by norm_num)
    (s := 1) (by norm_num) (by norm_num)
  have hm_eq : mainTerm L (2 * L) ((L : ℝ) ^ (-(1:ℝ)/2)) 1 = ((Real.log 2 : ℝ) : ℂ) := by
    unfold mainTerm intervalPow
    simp only [sub_self, B1_zero, one_pow, one_mul, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
    congr 1; congr 1; field_simp
  dsimp only at h
  rw [hm_eq] at h
  have hre : |(primeSum L (2 * L) 1).re - Real.log 2| ≤
      ‖primeSum L (2 * L) 1 - ((Real.log 2 : ℝ) : ℂ)‖ := by
    have : (primeSum L (2 * L) 1 - ((Real.log 2 : ℝ) : ℂ)).re = (primeSum L (2 * L) 1).re - Real.log 2 := by
      rw [Complex.sub_re, Complex.ofReal_re]
    rw [← this]; exact Complex.abs_re_le_norm _
  have hlog_sq : (Real.log (8 * (L : ℝ))) ^ 2 ≤ 10000 * (L : ℝ) ^ ((1:ℝ)/32) := by
    have heq : Real.log (8 * (L : ℝ)) = 64 * Real.log ((8 * (L : ℝ)) ^ ((1:ℝ)/64)) := by
      rw [Real.log_rpow (by linarith)]; ring
    have hl : Real.log ((8 * (L : ℝ)) ^ ((1:ℝ)/64)) ≤ (8 * (L : ℝ)) ^ ((1:ℝ)/64) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < (8 * (L : ℝ)) ^ ((1:ℝ)/64) by positivity)]
    have h1 : Real.log (8 * (L : ℝ)) ≤ 64 * (8 * (L : ℝ)) ^ ((1:ℝ)/64) := by rw [heq]; linarith
    have h2 : (Real.log (8 * (L : ℝ))) ^ 2 ≤ 4096 * (8 * (L : ℝ)) ^ ((1:ℝ)/32) := by
      calc (Real.log (8 * (L : ℝ))) ^ 2 ≤ (64 * (8 * (L : ℝ)) ^ ((1:ℝ)/64)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 2
        _ = 4096 * ((8 * (L : ℝ)) ^ ((1:ℝ)/64)) ^ 2 := by ring
        _ = 4096 * (8 * (L : ℝ)) ^ ((1:ℝ)/32) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
    have h8 : (8 : ℝ) ^ ((1:ℝ)/32) ≤ 2 := by
      have hp : (8 : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ) := by norm_num
      have hr := Real.rpow_le_rpow (by norm_num) hp (by norm_num : (0:ℝ) ≤ 1/32)
      rw [← Real.rpow_natCast _ 32, ← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
    rw [Real.mul_rpow (by norm_num) hLpos.le] at h2
    have h3 : (L : ℝ) ^ ((1:ℝ)/32) ≥ 0 := Real.rpow_nonneg hLpos.le _
    have h4 : 8 ^ ((1:ℝ)/32) * (L : ℝ) ^ ((1:ℝ)/32) ≤ 2 * (L : ℝ) ^ ((1:ℝ)/32) :=
      mul_le_mul_of_nonneg_right h8 h3
    linarith
  have hL_pow : (L : ℝ) ^ (-(7:ℝ)/32) ≤ (10 : ℝ) ^ (-(17 : ℝ)) := by
    have h1 : (10 : ℝ) ^ (17 : ℝ) ≤ (L : ℝ) ^ ((7:ℝ)/32) := by
      have hp : (10 : ℝ) ^ (17 * 32 : ℕ) ≤ (L : ℝ) ^ (7 : ℕ) := by
        have h1' : (10 : ℝ) ^ (17 * 32 : ℕ) ≤ (10 : ℝ) ^ (80 * 7 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
        exact h1'.trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hLR 7)
      have hr := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0:ℝ) ≤ 1/32)
      rw [← Real.rpow_natCast _ (17 * 32), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast _ 7, ← Real.rpow_mul hLpos.le] at hr
      norm_num at hr
      exact (by norm_num : (10 : ℝ) ^ (17 : ℝ) = 100000000000000000).le.trans hr
    rw [show (-(7:ℝ)/32 : ℝ) = -((7:ℝ)/32) by ring, Real.rpow_neg hLpos.le,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 10)]
    exact inv_anti₀ (by positivity) h1
  exact hre.trans (h.trans (by
    simp only [Complex.one_re, Complex.one_im, abs_zero, add_zero]
    have hlog_ge : (1 : ℝ) ≤ Real.log (8 * (L : ℝ)) := by
      have he : Real.exp 1 ≤ 8 * (L : ℝ) := by linarith [Real.exp_one_lt_d9]
      exact (show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm).trans_le
        (Real.log_le_log (Real.exp_pos 1) he)
    have hlog2 : Real.log 2 ≤ Real.log (8 * (L : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    have h1 : 4 * 10 ^ 7 / (1 / 4 : ℝ) ^ 2 * (L : ℝ) ^ ((1:ℝ)/2 + 1/4 - 1) *
        Real.log (8 * (L : ℝ)) * (Real.log 2 + Real.log (8 * (L : ℝ))) ≤
        1280000000 * (L : ℝ) ^ (-(1:ℝ)/4) * (Real.log (8 * (L : ℝ))) ^ 2 := by
      rw [show ((1:ℝ)/2 + 1/4 - 1 : ℝ) = -(1:ℝ)/4 by norm_num,
          show (4 * 10 ^ 7 : ℝ) / (1 / 4 : ℝ) ^ 2 = 640000000 by norm_num]
      calc 640000000 * (L : ℝ) ^ (-(1:ℝ)/4) * Real.log (8 * (L : ℝ)) * (Real.log 2 + Real.log (8 * (L : ℝ)))
          ≤ 640000000 * (L : ℝ) ^ (-(1:ℝ)/4) * Real.log (8 * (L : ℝ)) * (2 * Real.log (8 * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1280000000 * (L : ℝ) ^ (-(1:ℝ)/4) * (Real.log (8 * (L : ℝ))) ^ 2 := by ring
    have h2 : (L : ℝ) ^ (-(1:ℝ)/4) * (L : ℝ) ^ ((1:ℝ)/32) = (L : ℝ) ^ (-(7:ℝ)/32) := by
      rw [← Real.rpow_add hLpos]; norm_num
    have h3 : 4 * 10 ^ 7 / (1 / 4 : ℝ) ^ 2 * (L : ℝ) ^ ((1:ℝ)/2 + 1/4 - 1) *
        Real.log (8 * (L : ℝ)) * (Real.log 2 + Real.log (8 * (L : ℝ))) ≤ 1 / 20 := by
      have h10 : (10 : ℝ) ^ (-(17 : ℝ)) = ((10 : ℝ) ^ (17 : ℕ))⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hLp : (L : ℝ) ^ (-(7:ℝ)/32) ≤ ((10 : ℝ) ^ (17 : ℕ))⁻¹ := hL_pow.trans_eq h10
      calc _ ≤ 1280000000 * (L : ℝ) ^ (-(1:ℝ)/4) * (10000 * (L : ℝ) ^ ((1:ℝ)/32)) :=
              h1.trans (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
        _ = 12800000000000 * (L : ℝ) ^ (-(7:ℝ)/32) := by linear_combination 12800000000000 * h2
        _ ≤ 12800000000000 * ((10 : ℝ) ^ (17 : ℕ))⁻¹ := mul_le_mul_of_nonneg_left hLp (by norm_num)
        _ ≤ 1 / 20 := by norm_num
    exact h3))

set_option maxHeartbeats 1200000 in
lemma boxcar4_prime_sum_close (hRH : RiemannHypothesis) {L U : ℕ} {a u : ℝ}
    (hL : 10000 ≤ L) (hLU : L < U) (hUL : (U : ℝ) ≤ 8 * (L : ℝ))
    (ha0 : 0 < a) (ha1 : a ≤ 1 / 4)
    (hu_lo : (L : ℝ) * Real.exp (4 * a) ≤ u)
    (hu_hi : u ≤ (U : ℝ) * Real.exp (-4 * a)) :
    |(∑ p ∈ (Finset.Ico L U).filter Nat.Prime, (Real.log p / (p : ℝ)) * boxcar4 a (Real.log p - Real.log u)) - 1| ≤
      (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + a⁻¹) * u ^ (-(1:ℝ)/2) / a +
        512 * (L : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L : ℝ))) ^ 2 / (3 * a) := by
  have hLR : (10000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hUpos : (0 : ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  have hu_ge_L : (L : ℝ) ≤ u := by
    have : 1 ≤ Real.exp (4 * a) := Real.one_le_exp (by linarith)
    nlinarith
  have hu_pos : 0 < u := by linarith
  have hlog_u_ge : (9 : ℝ) ≤ Real.log u := by
    have he9 : Real.exp 9 ≤ 10000 := by
      have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; calc (Real.exp 1) ^ 9 ≤ (2.72 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 9
        _ ≤ 10000 := by norm_num
    exact (show (9:ℝ) = Real.log (Real.exp 9) from (Real.log_exp 9).symm).trans_le
      (Real.log_le_log (Real.exp_pos 9) (he9.trans (by linarith)))
  set δ : ℝ := 1 / Real.log u
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by
    rw [show δ = (Real.log u)⁻¹ by simp [δ], inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  let S_Λ : ℝ := ∑ m ∈ Finset.Ico L U, (ArithmeticFunction.vonMangoldt m / (m : ℝ)) *
    boxcar4 a (Real.log m - Real.log u)
  let S_p : ℝ := ∑ p ∈ (Finset.Ico L U).filter Nat.Prime,
    (Real.log p / (p : ℝ)) * boxcar4 a (Real.log p - Real.log u)
  have hdiff_pp : |S_Λ - S_p| ≤ 512 * (L : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L : ℝ))) ^ 2 / (3 * a) := by
    have heq_p : S_p = ∑ m ∈ Finset.Ico L U,
        if m.Prime then (ArithmeticFunction.vonMangoldt m / (m : ℝ)) * boxcar4 a (Real.log m - Real.log u) else 0 := by
      unfold S_p; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hp : m.Prime
      · rw [ite_eq_left hp, ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · rw [ite_eq_right hp, ite_eq_right hp]
    have hsub_eq : S_Λ - S_p = ∑ m ∈ (Finset.Ico L U).filter (fun m => ¬m.Prime),
        (ArithmeticFunction.vonMangoldt m / (m : ℝ)) * boxcar4 a (Real.log m - Real.log u) := by
      unfold S_Λ; rw [heq_p, ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => by by_cases hp : m.Prime <;> simp [hp]
    rw [hsub_eq, abs_of_nonneg (Finset.sum_nonneg fun m _ =>
      mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg m)) (boxcar4_nonneg ha0 _))]
    have hsub : (Finset.Ico L U).filter (fun m : ℕ => ¬m.Prime) ⊆
        (Finset.Icc 1 ⌊(U : ℝ)⌋₊).filter (fun m : ℕ => (L : ℝ) ≤ (m : ℝ) ∧ ¬m.Prime) := fun m hm => by
      have ⟨hI, hnp⟩ := Finset.mem_filter.mp hm
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hI
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (by exact_mod_cast h2.le)⟩,
         by exact_mod_cast h1, hnp⟩
    have hpp := primePower_sum_bound (L := (L : ℝ)) (U := (U : ℝ)) (σ := 1)
      (by linarith) hUL (by norm_num) (by norm_num)
    rw [show (1 / 2 - 1 : ℝ) = -(1:ℝ)/2 by norm_num] at hpp
    calc ∑ m ∈ (Finset.Ico L U).filter (fun m : ℕ => ¬m.Prime),
            (ArithmeticFunction.vonMangoldt m / (m : ℝ)) * boxcar4 a (Real.log m - Real.log u)
        ≤ ∑ m ∈ (Finset.Ico L U).filter (fun m : ℕ => ¬m.Prime),
            (ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-(1:ℝ))) * (1 / (3 * a)) :=
          Finset.sum_le_sum fun m _ => by
            rw [Real.rpow_neg_one, ← div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (boxcar4_le_inv_three_mul ha0)
              (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg m))
      _ ≤ ∑ m ∈ (Finset.Icc 1 ⌊(U : ℝ)⌋₊).filter (fun m : ℕ => (L : ℝ) ≤ (m : ℝ) ∧ ¬m.Prime),
            (ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-(1:ℝ))) * (1 / (3 * a)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
            mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_nonneg (Nat.cast_nonneg m) _)) (by positivity)
      _ = (∑ m ∈ (Finset.Icc 1 ⌊(U : ℝ)⌋₊).filter (fun m : ℕ => (L : ℝ) ≤ (m : ℝ) ∧ ¬m.Prime),
            ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-(1:ℝ))) / (3 * a) := by
          rw [← Finset.sum_mul, mul_one_div]
      _ ≤ 512 * (L : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L : ℝ))) ^ 2 / (3 * a) :=
          div_le_div_of_nonneg_right hpp (by positivity)
  have hS_tsum : (S_Λ : ℂ) = ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) *
      ((boxcar4 a (Real.log m - Real.log u) : ℝ) : ℂ) := by
    have hsupp : ∀ m : ℕ, m ∉ Finset.Ico L U →
        (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) *
          ((boxcar4 a (Real.log m - Real.log u) : ℝ) : ℂ) = 0 := fun m hm => by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
        rcases hm with hlt | hge
        · have hmL : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlt.le
          have hw : Real.log m - Real.log u ≤ -4 * a := by
            have h1 := Real.log_le_log (by positivity : (0:ℝ) < (L : ℝ) * Real.exp (4 * a)) hu_lo
            rw [Real.log_mul hLpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
            have h2 := Real.log_le_log hm_pos hmL
            linarith
          rw [boxcar4_eq_zero_of_le ha0 hw]; simp
        · have hmU : (U : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
          have hw : 4 * a ≤ Real.log m - Real.log u := by
            have := Real.log_le_log hu_pos hu_hi
            rw [Real.log_mul hUpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith [Real.log_le_log hUpos hmU]
          rw [boxcar4_eq_zero_of_ge ha0 hw]; simp
    rw [tsum_eq_sum hsupp]; unfold S_Λ; push_cast; rfl
  let g : ℂ → ℂ := fun z => (B1 a z) ^ 4 * (u : ℂ) ^ z * (-(deriv Z (1 + z) / Z (1 + z)) + 1 / z)
  have hS_int : (S_Λ : ℂ) = (1 / (2 * Real.pi)) * ∫ t : ℝ, g ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [hS_tsum]
    have hterm : ∀ m : ℕ, 1 ≤ m →
        (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) *
          ((boxcar4 a (Real.log m - Real.log u) : ℝ) : ℂ) =
        (1 / (2 * Real.pi)) * ∫ t : ℝ,
          LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 + (t : ℂ) * Complex.I) m *
          (B1 a ((1 : ℂ) + (t : ℂ) * Complex.I)) ^ 4 * (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := fun m hm => by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hm0 : m ≠ 0 := by omega
      rw [boxcar4_eq_vertical_int (c := 1) ha0, ← mul_assoc, mul_comm _ (1 / (2 * Real.pi : ℂ)), mul_assoc,
        ← integral_const_mul]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [LSeries.term_of_ne_zero hm0, Complex.ofReal_one]
      set z : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
      have hpow : Complex.exp (-z * ((Real.log m - Real.log u : ℝ) : ℂ)) =
          (u : ℂ) ^ z * ((m : ℂ) ^ z)⁻¹ := by
        have hlog_u : Complex.log (u : ℂ) = ((Real.log u : ℝ) : ℂ) := (Complex.ofReal_log hu_pos.le).symm
        have hlog_m : Complex.log (m : ℂ) = ((Real.log (m : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast m, ← Complex.ofReal_log hm_pos.le]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm0),
          ← Complex.exp_neg, ← Complex.exp_add, hlog_u, hlog_m]
        congr 1; push_cast; ring
      have hsplit : (m : ℂ) ^ (2 + (t : ℂ) * Complex.I) = (m : ℂ) * (m : ℂ) ^ z := by
        rw [show (2 : ℂ) + (t : ℂ) * Complex.I = 1 + z by dsimp only [z]; ring,
          Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hm0), Complex.cpow_one]
      rw [hpow, hsplit]; ring
    have hsum_L : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
    let F : ℕ → ℝ → ℂ := fun m t =>
      LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 + (t : ℂ) * Complex.I) m *
      (B1 a ((1 : ℂ) + (t : ℂ) * Complex.I)) ^ 4 * (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)
    have hB_cont : Continuous (fun t : ℝ => (6 / (1 + a * |t|)) ^ 4) :=
      Continuous.pow (continuous_const.div
        (continuous_const.add (continuous_const.mul continuous_abs))
        fun t => by change (1 : ℝ) + a * |t| ≠ 0; nlinarith [abs_nonneg t, ha0]) 4
    have hB_int : Integrable (fun t : ℝ => (6 / (1 + a * |t|)) ^ 4) := by
      have := (int_decay_box_plain ha0 ha1).1
      refine (this.const_mul (2 * 6 ^ 4)).mono' hB_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
        linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num),
          Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ 2 + |t| by linarith [abs_nonneg t])]
      have hnn : (0 : ℝ) ≤ 6 ^ 4 / (1 + a * |t|) ^ 4 := by positivity
      rw [div_pow]
      calc (6 : ℝ) ^ 4 / (1 + a * |t|) ^ 4
          = 1 * (6 ^ 4 / (1 + a * |t|) ^ 4) := (one_mul _).symm
        _ ≤ (2 * Real.log (2 + |t|)) * (6 ^ 4 / (1 + a * |t|) ^ 4) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = 2 * 6 ^ 4 * (Real.log (2 + |t|) / (1 + a * |t|) ^ 4) := by ring
    have hF_bd : ∀ m t, ‖F m t‖ ≤
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 m‖ * u *
          (6 / (1 + a * |t|)) ^ 4 := fun m t => by
      dsimp only [F]
      by_cases hm0 : m = 0
      · subst hm0; simp [LSeries.term]
      · rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
          show ((1 : ℂ) + (t : ℂ) * Complex.I).re = 1 by simp, Real.rpow_one]
        have hlt_eq : ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 + (t : ℂ) * Complex.I) m‖ =
            ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 m‖ := by
          rw [LSeries.term_of_ne_zero hm0, LSeries.term_of_ne_zero hm0, norm_div, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm0),
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm0)]; simp
        rw [hlt_eq]
        have hb1_0 := norm_B1_div_bound ha0 (σ := 1) (by simp; linarith) (t := t)
        rw [Complex.ofReal_one] at hb1_0
        have hb1 := pow_le_pow_left₀ (norm_nonneg _) hb1_0 4
        calc _ ≤ ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 m‖ *
              (6 / (1 + a * |t|)) ^ 4 * u := by gcongr
          _ = _ := by ring
    have hF_meas : ∀ m, AEStronglyMeasurable (F m) volume := fun m => by
      dsimp only [F]
      have hlin : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hB1c : Continuous (fun t : ℝ => (B1 a ((1 : ℂ) + (t : ℂ) * Complex.I)) ^ 4) := by
        refine Continuous.pow ?_ 4
        rw [continuous_iff_continuousAt]; intro t
        exact ContinuousAt.comp (g := B1 a) (f := fun v : ℝ => (1 : ℂ) + (v : ℂ) * Complex.I)
          (B1_analyticAt ha0 _).continuousAt hlin.continuousAt
      have hUc : Continuous (fun t : ℝ => (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) :=
        Continuous.const_cpow hlin (Or.inl (Complex.ofReal_ne_zero.mpr hu_pos.ne'))
      have hT : Continuous (fun t : ℝ =>
          LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 + (t : ℂ) * Complex.I) m) := by
        by_cases hm0 : m = 0
        · subst hm0; simpa [LSeries.term] using continuous_const
        · simp_rw [LSeries.term_of_ne_zero hm0]
          refine continuous_const.div ?_ fun t h0 => by
            have := (Complex.cpow_eq_zero_iff _ _).mp h0; exact absurd (by exact_mod_cast this.1) hm0
          exact Continuous.const_cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
            (Or.inl (Nat.cast_ne_zero.mpr hm0))
      exact ((hT.mul hB1c).mul hUc).aestronglyMeasurable
    have hF_int : ∀ m, Integrable (F m) volume := fun m =>
      (hB_int.const_mul _).mono' (hF_meas m) (Filter.Eventually.of_forall (hF_bd m))
    have hF_sum : ∑' m, ∫⁻ t, ‖F m t‖ₑ ≠ ⊤ := by
      let C_m : ℕ → ℝ := fun m =>
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 m‖ *
          (u * ∫ t : ℝ, (6 / (1 + a * |t|)) ^ 4)
      have hC_nn : ∀ m, 0 ≤ C_m m := fun m =>
        mul_nonneg (norm_nonneg _) (mul_nonneg hu_pos.le (integral_nonneg fun _ => by positivity))
      have hC_sum : Summable C_m := hsum_L.norm.mul_right _
      have hle : ∀ m, ∫⁻ t, ‖F m t‖ₑ ≤ ENNReal.ofReal (C_m m) := fun m => by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int m)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ t : ℝ, ‖F m t‖
            ≤ ∫ t : ℝ, (‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 m‖ * u) *
                (6 / (1 + a * |t|)) ^ 4 :=
              integral_mono (hF_int m).norm (hB_int.const_mul _) (hF_bd m)
          _ = C_m m := by dsimp only [C_m]; rw [integral_const_mul]; ring
      have hsum_le : ∑' m, ∫⁻ t, ‖F m t‖ₑ ≤ ENNReal.ofReal (∑' m, C_m m) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hC_nn hC_sum]
        exact tsum_le_tsum hle
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
    have hswap : ∫ t : ℝ, ∑' m : ℕ, F m t = ∑' m : ℕ, ∫ t : ℝ, F m t :=
      MeasureTheory.integral_tsum hF_meas hF_sum
    have hcongr_m : (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) *
        ((boxcar4 a (Real.log m - Real.log u) : ℝ) : ℂ)) =
        fun m => (1 / (2 * Real.pi)) * ∫ t : ℝ, F m t := by
      ext m; by_cases hm0 : m = 0
      · subst hm0; simp [F, LSeries.term]
      · exact hterm m (Nat.pos_of_ne_zero hm0)
    rw [hcongr_m, tsum_mul_left, ← hswap]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    have hpull : ∑' m : ℕ, F m t =
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 + (t : ℂ) * Complex.I) *
        (B1 a ((1 : ℂ) + (t : ℂ) * Complex.I)) ^ 4 * (u : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) := by
      dsimp only [F]; rw [tsum_mul_right, tsum_mul_right]; rfl
    have hre_gt : 1 < (2 + (t : ℂ) * Complex.I).re := by simp
    have hne1 : (2 + (t : ℂ) * Complex.I) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this
    rw [hpull, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre_gt,
        neg_div, logDeriv_zeta_eq hne1 (Z_ne_zero_of_rh hRH (by simp; norm_num))]
    dsimp only [g]
    rw [show (1 : ℂ) + ((1 : ℂ) + (t : ℂ) * Complex.I) = 2 + (t : ℂ) * Complex.I by ring,
        show (2 : ℂ) + (t : ℂ) * Complex.I - 1 = (1 : ℂ) + (t : ℂ) * Complex.I by ring]
    ring
  let f_b : ℂ → ℂ := fun z => (B1 a z) ^ 4 * (u : ℂ) ^ z
  let g_c : ℂ → ℂ := fun z =>
    f_b z * (-(deriv Z (1 + z) / Z (1 + z))) +
    (if z = 0 then deriv f_b 0 else (f_b z - 1) / z) + 1 / z
  have hgc_eq : ∀ z : ℂ, z ≠ 0 → g_c z = g z := fun z hz => by
    dsimp only [g_c, g, f_b]; rw [ite_eq_right hz]; ring
  have hshift := vertical_shift_rect (f := g_c) (σ1 := -1/2 + δ) (σ2 := 1)
    (by linarith) 0 1 (by simp; linarith) (by simp)
    (fun z h1 h2 hz0 => by
      have heq : g_c =ᶠ[𝓝 z] g := by
        filter_upwards [eventually_ne_nhds hz0] with w hw; exact hgc_eq w hw
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
      have hre_lo : 1 / 2 + δ ≤ (1 + z).re := by simp; linarith
      have hZa := Z_analyticAt (s := 1 + z) (by linarith)
      have hZne := Z_ne_zero_of_rh hRH (s := 1 + z) (by linarith)
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => deriv Z (1 + w) / Z (1 + w)) z :=
        ((hZa.deriv.differentiableAt.comp z (differentiableAt_const 1 |>.add differentiableAt_id)).div
          (hZa.differentiableAt.comp z (differentiableAt_const 1 |>.add differentiableAt_id)) hZne)
      exact ((((B1_analyticAt ha0 z).differentiableAt.pow 4).mul
        ((differentiableAt_const (u : ℂ)).cpow differentiableAt_id (Or.inl (by simpa using hu_pos)))).mul
        (hd1.neg.add (differentiableAt_const 1 |>.div differentiableAt_id hz0))))
    (by
      have hfun : (fun z : ℂ => g_c z - 1 / (z - 0)) = fun z =>
          f_b z * (-(deriv Z (1 + z) / Z (1 + z))) +
          (if z = 0 then deriv f_b 0 else (f_b z - 1) / z) := by
        ext z; dsimp only [g_c]; rw [sub_zero]; ring
      rw [hfun]
      have hZa1 : AnalyticAt ℂ Z (1 + 0) := Z_analyticAt (by simp)
      have hZne1 : Z (1 + 0) ≠ 0 := Z_ne_zero_of_rh hRH (by simp; norm_num)
      have hdiff0 : DifferentiableAt ℂ f_b 0 :=
        ((B1_analyticAt ha0 0).differentiableAt.pow 4).mul
          ((differentiableAt_const (u : ℂ)).cpow differentiableAt_id (Or.inl (by simpa using hu_pos)))
      have hcont_add : ContinuousAt (fun w : ℂ => (1 : ℂ) + w) 0 :=
        (continuous_const.add continuous_id).continuousAt
      have h1 : ContinuousAt (fun z : ℂ => f_b z * (-(deriv Z (1 + z) / Z (1 + z)))) 0 :=
        hdiff0.continuousAt.mul
          (((hZa1.deriv.continuousAt.comp hcont_add).div
            (hZa1.continuousAt.comp hcont_add) hZne1).neg)
      have h2 : ContinuousAt (fun z : ℂ => if z = 0 then deriv f_b 0 else (f_b z - 1) / z) 0 := by
        have hlim : Tendsto (fun z : ℂ => (f_b z - 1) / z) (𝓝[≠] 0) (𝓝 (deriv f_b 0)) := by
          simpa [f_b, slope_def_field, B1_zero, Complex.cpow_zero, div_eq_inv_mul] using
            hdiff0.hasDerivAt.tendsto_slope_zero
        rw [ContinuousAt, ite_eq_left rfl]
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        rcases Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε with ⟨r, hr, hr'⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
        by_cases hz0 : z = 0
        · subst hz0; simp [hε]
        · rw [ite_eq_right hz0]; exact hr' hz0 (Metric.mem_ball.mp hz)
      exact h1.add h2)
    (C := (6 / a) ^ 4 * u * (6000 / δ ^ 2)) (T0 := 1) (by positivity) (by simp)
    (fun z h1 h2 ht => by
      have hz0 : z ≠ 0 := fun h0 => by subst h0; simp at ht; linarith
      rw [hgc_eq z hz0]
      dsimp only [g]; rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre_abs : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hb1 : ‖B1 a z‖ ≤ 6 / (1 + a * |z.im|) := by
        have := norm_B1_div_bound ha0 (σ := z.re) (by nlinarith) (t := z.im)
        rwa [show ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z from Complex.re_add_im z] at this
      have hpow4 : ‖B1 a z‖ ^ 4 ≤ (6 / a) ^ 4 / |z.im| ^ 4 := by
        calc ‖B1 a z‖ ^ 4 ≤ (6 / (1 + a * |z.im|)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
          _ ≤ (6 / (a * |z.im|)) ^ 4 := pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) 4
          _ = (6 / a) ^ 4 / |z.im| ^ 4 := by rw [div_pow, div_pow, mul_pow, div_div]
      have hu_bd : u ^ z.re ≤ u := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ u) h2
      have hld := logDeriv_Z_bound_of_rh hRH hδ0 (by linarith : δ ≤ 1/2)
        (s := 1 + z) (by simp; linarith) (by simp; linarith)
      have hld_im : (1 + z).im = z.im := by simp
      rw [hld_im] at hld
      have hlog_sq : Real.log (2 + |z.im|) ≤ 4 * z.im ^ 2 := by
        have h2' : Real.log (2 + |z.im|) ≤ 2 * Real.sqrt (2 * |z.im|) := by
          exact (Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith : 2 + |z.im| ≤ 1 + 2 * |z.im|)).trans
            (log_one_add_le_two_sqrt (by positivity))
        have hsq : Real.sqrt (2 * |z.im|) ≤ 2 * |z.im| := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
        have hzz : |z.im| ≤ z.im ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      have hz_inv : ‖(1 : ℂ) / z‖ ≤ 1 := by
        rw [norm_div, norm_one]; exact div_le_one_of_le₀ (ht.trans (Complex.abs_im_le_norm z)) (norm_nonneg z)
      have hmid : ‖-(deriv Z (1 + z) / Z (1 + z)) + 1 / z‖ ≤ (6000 / δ ^ 2) * z.im ^ 2 := by
        have h1' : ‖-(deriv Z (1 + z) / Z (1 + z)) + 1 / z‖ ≤
            (1200 / δ ^ 2) * Real.log (2 + |z.im|) + 1 :=
          (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hld hz_inv)
        have h1d : (1 : ℝ) ≤ 1200 / δ ^ 2 * z.im ^ 2 := by
          have : 1 ≤ z.im ^ 2 := by rw [← sq_abs]; nlinarith
          have : 1 ≤ 1200 / δ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hlog_sq (by positivity : (0 : ℝ) ≤ 1200 / δ ^ 2)
        have hcomb : 1200 / δ ^ 2 * (4 * z.im ^ 2) + 1200 / δ ^ 2 * z.im ^ 2 = 6000 / δ ^ 2 * z.im ^ 2 := by ring
        linarith
      calc ‖B1 a z‖ ^ 4 * u ^ z.re * ‖-(deriv Z (1 + z) / Z (1 + z)) + 1 / z‖
          ≤ ((6 / a) ^ 4 / |z.im| ^ 4) * u * ((6000 / δ ^ 2) * z.im ^ 2) := by gcongr
        _ = (6 / a) ^ 4 * u * (6000 / δ ^ 2) / z.im ^ 2 := by
            have h4 : |z.im| ^ 4 = z.im ^ 2 * z.im ^ 2 := by
              rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]; ring
            have hz2 : z.im ^ 2 ≠ 0 := by
              have : 1 ≤ z.im ^ 2 := by rw [← sq_abs]; nlinarith
              linarith
            rw [h4]; field_simp)
  have herr_line : ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g (((-1/2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + a⁻¹) * u ^ (-(1:ℝ)/2) / a := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hpt : ∀ t : ℝ, ‖g (((-1/2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (1296 * 3 * (1210 / δ ^ 2) * u ^ (-(1:ℝ)/2)) *
          (Real.log (2 + |t|) / (1 + a * |t|) ^ 4) := fun t => by
      dsimp only [g]; set z : ℂ := ((-1/2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hre : z.re = -1 / 2 + δ := by simp [z]
      have him : z.im = t := by simp [z]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hre]
      have hu_eq : u ^ (-1 / 2 + δ) ≤ 3 * u ^ (-(1:ℝ)/2) := by
        rw [show (-1 / 2 + δ : ℝ) = -(1:ℝ)/2 + δ by ring, Real.rpow_add hu_pos,
          show δ = (Real.log u)⁻¹ by simp [δ],
          show u ^ (Real.log u)⁻¹ = Real.exp 1 by
            rw [Real.rpow_def_of_pos hu_pos, mul_inv_cancel₀ (by linarith)]]
        nlinarith [Real.exp_one_lt_d9, Real.rpow_pos_of_pos hu_pos (-(1:ℝ)/2)]
      have hb1 := norm_B1_div_bound ha0 (σ := -1/2 + δ) (t := t)
        (by rw [abs_of_neg (by linarith)]; nlinarith)
      have hpow4 : ‖B1 a z‖ ^ 4 ≤ 1296 / (1 + a * |t|) ^ 4 := by
        calc ‖B1 a z‖ ^ 4 ≤ (6 / (1 + a * |t|)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
          _ = 1296 / (1 + a * |t|) ^ 4 := by rw [div_pow]; norm_num
      have hld := logDeriv_Z_bound_of_rh hRH hδ0 (by linarith : δ ≤ 1/2)
        (s := 1 + z) (by simp [hre]; linarith) (by simp [hre]; linarith)
      rw [show (1 + z).im = t by simp [him]] at hld
      have hz_inv : ‖(1 : ℂ) / z‖ ≤ 4 := by
        rw [norm_div, norm_one]; have h1 : 1 / 4 ≤ ‖z‖ := by
          have := Complex.abs_re_le_norm z; rw [hre, abs_of_neg (by linarith)] at this; linarith
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
        linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
          Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |t| by linarith [abs_nonneg t])]
      have hδ_le : (1 : ℝ) ≤ 1 / δ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      have hmid : ‖-(deriv Z (1 + z) / Z (1 + z)) + 1 / z‖ ≤ (1210 / δ ^ 2) * Real.log (2 + |t|) := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
        have h4 : (4 : ℝ) ≤ (10 / δ ^ 2) * Real.log (2 + |t|) := by
          have := mul_le_mul hδ_le hlog_ge (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)
          have heq : 10 / δ ^ 2 * Real.log (2 + |t|) = 10 * (1 / δ ^ 2 * Real.log (2 + |t|)) := by ring
          linarith
        have hcomb : 1200 / δ ^ 2 * Real.log (2 + |t|) + 10 / δ ^ 2 * Real.log (2 + |t|) =
            1210 / δ ^ 2 * Real.log (2 + |t|) := by ring
        linarith [add_le_add hld hz_inv]
      calc _ ≤ (1296 / (1 + a * |t|) ^ 4) * (3 * u ^ (-(1:ℝ)/2)) *
              ((1210 / δ ^ 2) * Real.log (2 + |t|)) := by gcongr
        _ = (1296 * 3 * (1210 / δ ^ 2) * u ^ (-(1:ℝ)/2)) *
              (Real.log (2 + |t|) / (1 + a * |t|) ^ 4) := by ring
    have ⟨hd_int, hd_bd⟩ := int_decay_box_plain ha0 ha1
    have hnorm_le := (MeasureTheory.norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hd_int.const_mul _) (Filter.Eventually.of_forall hpt))
    rw [integral_const_mul] at hnorm_le
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have hnorm_bd : ‖∫ t : ℝ, g (((-1/2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (1296 * 3 * (1210 / δ ^ 2) * u ^ (-(1:ℝ)/2)) * (8 * a⁻¹ * Real.log (2 + a⁻¹)) :=
      hnorm_le.trans (mul_le_mul_of_nonneg_left hd_bd (by positivity))
    calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, g (((-1/2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 1 / 6 * ((1296 * 3 * (1210 / δ ^ 2) * u ^ (-(1:ℝ)/2)) * (8 * a⁻¹ * Real.log (2 + a⁻¹))) :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) (by linarith)) hnorm_bd (norm_nonneg _) (by norm_num)
      _ = 6272640 * (Real.log u) ^ 2 * Real.log (2 + a⁻¹) * u ^ (-(1:ℝ)/2) / a := by
          have : 1 / δ ^ 2 = (Real.log u) ^ 2 := by simp [δ]
          rw [div_eq_mul_inv (1210 : ℝ), show (δ ^ 2)⁻¹ = 1 / δ ^ 2 by ring, this]; ring
      _ ≤ (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + a⁻¹) * u ^ (-(1:ℝ)/2) / a := by
          have hnn : 0 ≤ (Real.log u) ^ 2 * Real.log (2 + a⁻¹) * u ^ (-(1:ℝ)/2) / a := by
            have : 0 ≤ Real.log (2 + a⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr ha0])
            positivity
          calc _ = 6272640 * ((Real.log u) ^ 2 * Real.log (2 + a⁻¹) * u ^ (-(1:ℝ)/2) / a) := by ring
            _ ≤ (7 * 10 ^ 6 : ℝ) * ((Real.log u) ^ 2 * Real.log (2 + a⁻¹) * u ^ (-(1:ℝ)/2) / a) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have hS_eq : (S_Λ : ℂ) = 1 + (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, g (((-1/2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    have h1 : (∫ t : ℝ, g_c ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ, g ((1 : ℂ) + (t : ℂ) * Complex.I) :=
      integral_congr_ae (Filter.Eventually.of_forall fun t =>
        hgc_eq _ (fun h0 => by have := congrArg Complex.re h0; simp at this))
    have h2 : (∫ t : ℝ, g_c (((-1/2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ, g (((-1/2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      integral_congr_ae (Filter.Eventually.of_forall fun t =>
        hgc_eq _ (fun h0 => by have := congrArg Complex.re h0; simp at this; linarith))
    have hdiff := hshift.2.2
    rw [Complex.ofReal_one] at hdiff
    rw [h1, h2] at hdiff
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [hS_int]
    have heq : (∫ t : ℝ, g ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        2 * Real.pi * 1 + ∫ t : ℝ, g (((-1/2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      linear_combination hdiff
    rw [heq, mul_add, mul_one, show (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ)) = 1 by field_simp]
  have hdiff_line : |S_Λ - 1| ≤
      (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + a⁻¹) * u ^ (-(1:ℝ)/2) / a := by
    have : (S_Λ - 1 : ℝ) = ((S_Λ : ℂ) - 1).re := by simp
    rw [this]; refine (Complex.abs_re_le_norm _).trans ?_
    rw [hS_eq, add_sub_cancel_left]; exact herr_line
  calc |S_p - 1| ≤ |S_Λ - S_p| + |S_Λ - 1| := by
        have := abs_add_le (S_p - S_Λ) (S_Λ - 1)
        rw [show (S_p - S_Λ) + (S_Λ - 1) = S_p - 1 by ring, abs_sub_comm S_p S_Λ] at this
        exact this
    _ ≤ 512 * (L : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L : ℝ))) ^ 2 / (3 * a) +
        (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + a⁻¹) * u ^ (-(1:ℝ)/2) / a :=
        by exact add_le_add hdiff_pp hdiff_line
    _ = _ := add_comm _ _

lemma short_interval_prime_bound (hRH : RiemannHypothesis) {L U : ℕ} {σ0 u : ℝ}
    (hL : 10000 ≤ L) (hLU : L < U) (hUL : (U : ℝ) ≤ 8 * (L : ℝ))
    (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 2)
    (hu_lo : (L : ℝ) * Real.exp (2 * σ0) ≤ u)
    (hu_hi : u ≤ (U : ℝ) * Real.exp (-2 * σ0))
    (hsmall : (7 * 10 ^ 6 : ℝ) * (Real.log u) ^ 2 * Real.log (2 + (σ0 / 2)⁻¹) * u ^ (-(1:ℝ)/2) / (σ0 / 2) +
      512 * (L : ℝ) ^ (-(1:ℝ)/2) * (Real.log (8 * (L : ℝ))) ^ 2 / (3 * (σ0 / 2)) ≤ 1 / 20) :
    ∑ p ∈ (Finset.Ico L U).filter Nat.Prime,
      (if |Real.log p - Real.log u| ≤ σ0 then Real.log p / (p : ℝ) else 0) ≤ 7 * σ0 := by
  have hb := (boxcar4_prime_sum_close hRH hL hLU hUL (a := σ0 / 2) (by linarith) (by linarith)
    (by convert hu_lo using 3; ring) (by convert hu_hi using 3; ring)).trans hsmall
  have hsum_le : ∑ p ∈ (Finset.Ico L U).filter Nat.Prime,
      (if |Real.log p - Real.log u| ≤ σ0 then Real.log p / (p : ℝ) else 0) ≤
      6 * σ0 * ∑ p ∈ (Finset.Ico L U).filter Nat.Prime,
        (Real.log p / (p : ℝ)) * boxcar4 (σ0 / 2) (Real.log p - Real.log u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hlp : 0 ≤ Real.log p / (p : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (Nat.cast_nonneg p)
    calc (if |Real.log p - Real.log u| ≤ σ0 then Real.log p / (p : ℝ) else 0)
        = (Real.log p / (p : ℝ)) * (if |Real.log p - Real.log u| ≤ σ0 then 1 else 0) := by split_ifs <;> ring
      _ ≤ (Real.log p / (p : ℝ)) * (6 * σ0 * boxcar4 (σ0 / 2) (Real.log p - Real.log u)) :=
          mul_le_mul_of_nonneg_left (boxcar4_indicator_le hσ0) hlp
      _ = _ := by ring
  nlinarith [(abs_le.mp hb).2, hσ0]

end BH04
end
