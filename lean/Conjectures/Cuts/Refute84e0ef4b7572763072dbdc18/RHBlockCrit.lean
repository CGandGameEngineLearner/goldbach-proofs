import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron2
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHPrimeSum

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

private lemma int_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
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

set_option maxHeartbeats 800000 in
private lemma mellin_inner_boxcar4 {a : ℝ} (ha0 : 0 < a) (ha_14 : a ≤ 1 / 4)
    (Qa Qb : Finset ℕ) (hQa : ∀ x ∈ Qa, x.Prime) (hQb : ∀ x ∈ Qb, x.Prime)
    {s : ℂ} (hs_lo : 0 ≤ s.re) (hs_hi : s.re ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    let Sa : ℂ → ℂ := fun w => ∑ x ∈ Qa, ((Real.log (x : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-w)
    let Sb : ℂ → ℂ := fun w => ∑ x ∈ Qb, ((Real.log (x : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-w)
    let F_b : ℂ → ℂ := fun z => (B1 a (z - 1 - s)) ^ 4 * Sa (s + 1 - z) * Sb (s + 1 - z)
    ((∑ x ∈ Qa, ∑ y ∈ Qb, Real.log (x : ℝ) * Real.log (y : ℝ) *
        boxcar4 a (Real.log (m : ℝ) - Real.log ((x * y : ℕ) : ℝ)) : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
        F_b ((2 : ℂ) + (v : ℂ) * Complex.I) * ((m : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I - 1 - s))⁻¹ := by
  intro Sa Sb F_b
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hB_int : Integrable (fun v : ℝ => (6 / (1 + a * |v - s.im|)) ^ 4) := by
    have h1 := (int_decay_box_plain ha0 ha_14).1.comp_sub_right s.im
    refine (h1.const_mul (2 * 6 ^ 4)).mono'
      (Continuous.pow (continuous_const.div
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs))
        fun v => by change (1:ℝ) + a * |v - s.im| ≠ 0; nlinarith [abs_nonneg (v - s.im), ha0]) 4).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (by positivity)]
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + |v - s.im|) := by
          linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
            Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |v - s.im| by linarith [abs_nonneg (v - s.im)])]
        have hnn : (0:ℝ) ≤ 6 ^ 4 / (1 + a * |v - s.im|) ^ 4 := by positivity
        rw [div_pow]
        calc (6:ℝ)^4 / (1 + a * |v - s.im|)^4 = 1 * _ := (one_mul _).symm
          _ ≤ (2 * Real.log (2 + |v - s.im|)) * _ := mul_le_mul_of_nonneg_right (by linarith) hnn
          _ = _ := by ring)
  let G : ℕ → ℕ → ℝ → ℂ := fun x y v =>
    (B1 a ((2 : ℂ) + (v : ℂ) * Complex.I - 1 - s)) ^ 4 *
    (((Real.log (x : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1 - ((2 : ℂ) + (v : ℂ) * Complex.I)))) *
    (((Real.log (y : ℝ) : ℝ) : ℂ) * (y : ℂ) ^ (-(s + 1 - ((2 : ℂ) + (v : ℂ) * Complex.I)))) *
    ((m : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I - 1 - s))⁻¹
  have hterm : ∀ x ∈ Qa, ∀ y ∈ Qb,
      ((Real.log (x : ℝ) * Real.log (y : ℝ) *
        boxcar4 a (Real.log (m : ℝ) - Real.log ((x * y : ℕ) : ℝ)) : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, G x y v := fun x hx y hy => by
    have hx_pos : 0 < x := (hQa x hx).pos
    have hy_pos : 0 < y := (hQb y hy).pos
    have hbc := boxcar4_eq_vertical_int (a := a) (c := 1 - s.re)
      (w := Real.log (m : ℝ) - Real.log ((x * y : ℕ) : ℝ)) ha0
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hbc,
      ← integral_sub_right_eq_self (fun u : ℝ =>
        (B1 a (((1 - s.re : ℝ) : ℂ) + (u : ℂ) * Complex.I)) ^ 4 *
          Complex.exp (-(((1 - s.re : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
            ((Real.log (m : ℝ) - Real.log ((x * y : ℕ) : ℝ) : ℝ) : ℂ))) s.im,
      ← mul_assoc, mul_comm _ (1 / (2 * Real.pi : ℂ)), mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [G]; set z : ℂ := (2 : ℂ) + (v : ℂ) * Complex.I
    have hw_eq : ((1 - s.re : ℝ) : ℂ) + ((v - s.im : ℝ) : ℂ) * Complex.I = z - 1 - s := by
      apply Complex.ext
      · simp [z]; norm_num
      · simp [z]
    rw [hw_eq]
    have hlog_x : Complex.log (x : ℂ) = ((Real.log (x : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast x, ← Complex.ofReal_log (by exact_mod_cast hx_pos.le)]
    have hlog_y : Complex.log (y : ℂ) = ((Real.log (y : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast y, ← Complex.ofReal_log (by exact_mod_cast hy_pos.le)]
    have hlog_m : Complex.log (m : ℂ) = ((Real.log (m : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast m, ← Complex.ofReal_log hm_pos.le]
    have hpow : Complex.exp (-(z - 1 - s) * ((Real.log (m : ℝ) - Real.log ((x * y : ℕ) : ℝ) : ℝ) : ℂ)) =
        (x : ℂ) ^ (-(s + 1 - z)) * (y : ℂ) ^ (-(s + 1 - z)) * ((m : ℂ) ^ (z - 1 - s))⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hx_pos.ne'),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hy_pos.ne'),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm0),
        ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, hlog_x, hlog_y, hlog_m]
      congr 1
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hx_pos.ne') (by exact_mod_cast hy_pos.ne'),
        Complex.ofReal_sub, Complex.ofReal_add]; ring
    rw [hpow]; ring
  have hint : ∀ x ∈ Qa, ∀ y ∈ Qb, Integrable (G x y) := fun x hx y hy => by
    have hx_pos : 0 < x := (hQa x hx).pos
    have hy_pos : 0 < y := (hQb y hy).pos
    have hlin : Continuous (fun v : ℝ => (2 : ℂ) + (v : ℂ) * Complex.I - 1 - s) :=
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).sub continuous_const
    have hlin2 : Continuous (fun v : ℝ => -(s + 1 - ((2 : ℂ) + (v : ℂ) * Complex.I))) :=
      (continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).neg
    have hB1c : Continuous (fun v : ℝ => (B1 a ((2 : ℂ) + (v : ℂ) * Complex.I - 1 - s)) ^ 4) := by
      refine Continuous.pow ?_ 4; rw [continuous_iff_continuousAt]; intro v
      exact ContinuousAt.comp (g := B1 a) (B1_analyticAt ha0 _).continuousAt hlin.continuousAt
    have hcont : Continuous (G x y) :=
      (((hB1c.mul (continuous_const.mul (hlin2.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hx_pos.ne'))))).mul
        (continuous_const.mul (hlin2.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hy_pos.ne'))))).mul
        ((hlin.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hm0))).inv₀ fun v =>
          Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hm0))))
    refine (hB_int.const_mul (Real.log (x : ℝ) * (x : ℝ) ^ (1 - s.re) *
      Real.log (y : ℝ) * (y : ℝ) ^ (1 - s.re) * (m : ℝ) ^ (-(1 - s.re)))).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [G]; set z : ℂ := (2 : ℂ) + (v : ℂ) * Complex.I
    have hb1 := norm_B1_div_bound ha0 (σ := 1 - s.re) (by rw [abs_of_nonneg (by linarith)]; nlinarith) (t := v - s.im)
    rw [show ((1 - s.re : ℝ) : ℂ) + ((v - s.im : ℝ) : ℂ) * Complex.I = z - 1 - s by
      apply Complex.ext
      · simp [z]; norm_num
      · simp [z]] at hb1
    have hpow4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ x by exact_mod_cast (hQa x hx).one_lt.le)),
      Real.norm_of_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ y by exact_mod_cast (hQb y hy).one_lt.le)),
      Complex.norm_natCast_cpow_of_pos hx_pos, Complex.norm_natCast_cpow_of_pos hy_pos,
      Complex.norm_natCast_cpow_of_pos hm,
      show (-(s + 1 - z)).re = 1 - s.re by simp [z]; ring,
      show (z - 1 - s).re = 1 - s.re by simp [z]; ring, ← Real.rpow_neg hm_pos.le]
    calc _ ≤ (6 / (1 + a * |v - s.im|)) ^ 4 * (Real.log x * (x : ℝ) ^ (1 - s.re)) *
            (Real.log y * (y : ℝ) ^ (1 - s.re)) * (m : ℝ) ^ (-(1 - s.re)) := by gcongr
      _ = _ := by ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun x hx => by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun y hy => hterm x hx y hy]]
  simp_rw [← Finset.mul_sum]; congr 1
  have h1 := (int_finset_sum_c Qa (fun x v => ∑ y ∈ Qb, G x y v)
    fun x hx => (int_finset_sum_c Qb (G x) fun y hy => hint x hx y hy).1).2
  have h2 : ∑ x ∈ Qa, ∑ y ∈ Qb, ∫ v : ℝ, G x y v = ∑ x ∈ Qa, ∫ v : ℝ, ∑ y ∈ Qb, G x y v :=
    Finset.sum_congr rfl fun x hx => (int_finset_sum_c Qb (G x) fun y hy => hint x hx y hy).2.symm
  rw [h2, ← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only [F_b, Sa, Sb, G]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

lemma norm_B1_pow4_sub_one_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) {z : ℂ}
    (hzre : a * |z.re| ≤ 1) :
    ‖(B1 a z) ^ 4 - 1‖ ≤ 1300 * min 1 (a ^ 2 * ‖z‖ ^ 2) := by
  have hb1 : ‖B1 a z‖ ≤ 6 := by
    have h := norm_B1_div_bound ha0 hzre (t := z.im)
    rw [show ((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I = z from Complex.re_add_im z] at h
    exact h.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg ha0.le (abs_nonneg z.im)]))
  by_cases hsm : a * ‖z‖ ≤ 1
  · have hsub := norm_B1_sub_one_le ha0 hsm
    have hfac : (B1 a z) ^ 4 - 1 = (B1 a z - 1) * (1 + B1 a z + (B1 a z) ^ 2 + (B1 a z) ^ 3) := by ring
    have hbd : ‖1 + B1 a z + (B1 a z) ^ 2 + (B1 a z) ^ 3‖ ≤ 259 := by
      have h1 := norm_add_le (1 + B1 a z + (B1 a z) ^ 2) ((B1 a z) ^ 3)
      have h2 := norm_add_le (1 + B1 a z) ((B1 a z) ^ 2)
      have h3 := norm_add_le (1 : ℂ) (B1 a z)
      rw [norm_one] at h3; rw [norm_pow] at h1 h2
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb1 2, pow_le_pow_left₀ (norm_nonneg _) hb1 3]
    have hsq : a ^ 2 * ‖z‖ ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha0.le (norm_nonneg z)]
    rw [min_eq_right hsq, hfac, norm_mul]
    calc ‖B1 a z - 1‖ * ‖1 + B1 a z + (B1 a z) ^ 2 + (B1 a z) ^ 3‖
        ≤ (a ^ 2 * ‖z‖ ^ 2) * 259 :=
          mul_le_mul hsub hbd (norm_nonneg _) (by positivity)
      _ ≤ 1300 * (a ^ 2 * ‖z‖ ^ 2) := by nlinarith [sq_nonneg a, sq_nonneg ‖z‖]
  · push Not at hsm
    have hsq : 1 ≤ a ^ 2 * ‖z‖ ^ 2 := by nlinarith
    rw [min_eq_left hsq, mul_one]
    have hsub := norm_sub_le ((B1 a z) ^ 4) 1
    rw [norm_pow, norm_one] at hsub
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb1 4]

set_option maxHeartbeats 1600000 in
/-- Sharp RH-conditional bound on `E1Sum K k s` for `1/2 + δ0 ≤ s.re ≤ 1`. -/
lemma E1Sum_crit_setup (hRH : RiemannHypothesis) {K k : ℕ} {δ0 : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hkK : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4)
    {s : ℂ} (hs_lo : 1 / 2 + δ0 ≤ s.re) (hs_hi : s.re ≤ 1) :
    ∃ (S_Λ S_p : ℂ),
      E1Sum K k s = ((q00Blk K k : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s - S_p) ∧
      q00Blk K k * ‖S_Λ - S_p‖ ≤ 32000 * (Real.log (9 * ((K ^ 2 : ℕ) : ℝ))) ^ 2 *
        q00UB K k * ((K ^ 2 : ℕ) : ℝ) ^ (1 / 2 + δ0 - s.re) ∧
      primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s - S_Λ =
        (1 - (B1 (aBox K) s) ^ 4) * primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s -
        (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
          (B1 (aBox K) ((((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) - 1 - s) ^ 4 *
            primeSum K (2 * K) (s + 1 - (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            primeSum (2 * K) (4 * K) (s + 1 - (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I))) *
          (-(deriv Z (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) / Z (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)) +
            1 / ((((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) - 1)) := by
  have hb := aBox_bounds hK
  have hqb := q_bounds hRH hK hkK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log (2 + |s.im|) := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |s.im| by linarith [abs_nonneg s.im])]
  have ha_14 : aBox K ≤ 1 / 4 := by linarith [hb.ha_small]
  have hq00_nn : 0 ≤ q00Blk K k := by unfold q00Blk; positivity
  set Sa : ℂ → ℂ := primeSum K (2 * K)
  set Sb : ℂ → ℂ := primeSum (2 * K) (4 * K)
  let inner : ℕ → ℝ := fun m =>
    ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
      Real.log (a : ℝ) * Real.log (b : ℝ) *
        boxcar4 (aBox K) (Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ))
  let S_Λ : ℂ := ∑ m ∈ Finset.Ico (L1Blk K) (U1Blk K),
    (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ)
  let S_p : ℂ := ∑ p ∈ Q1Set K,
    ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ (1 + s) * (inner p : ℂ)
  have hE1_eq : E1Sum K k s = ((q00Blk K k : ℝ) : ℂ) * (Sa s * Sb s - S_p) := by
    unfold E1Sum
    rw [Fintype.sum_sum_type]
    simp only [qBlk, sgnBlk, mBlk]
    rw [Finset.sum_coe_sort (QaSet K ×ˢ QbSet K)
        (fun ab => ((q00Blk K k * Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ) * 1 : ℝ) : ℂ) * ((ab.1 * ab.2 : ℕ) : ℂ) ^ (-s)),
      Finset.sum_product,
      Finset.sum_coe_sort (Q1Set K)
        (fun p => ((q00Blk K k * (Real.log (p : ℝ) / (p : ℝ)) * inner p * (-1) : ℝ) : ℂ) * (p : ℂ) ^ (-s))]
    have h1 : ∑ a ∈ QaSet K, ∑ b ∈ QbSet K,
        ((q00Blk K k * Real.log (a : ℝ) * Real.log (b : ℝ) * 1 : ℝ) : ℂ) * ((a * b : ℕ) : ℂ) ^ (-s) =
        ((q00Blk K k : ℝ) : ℂ) * (Sa s * Sb s) := by
      unfold Sa Sb primeSum QaSet QbSet
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Nat.cast_mul, show ((a : ℂ) * (b : ℂ)) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]]
      simp only [mul_one, Complex.ofReal_mul]; ring
    have h2 : ∑ p ∈ Q1Set K,
        ((q00Blk K k * (Real.log (p : ℝ) / (p : ℝ)) * inner p * (-1) : ℝ) : ℂ) * (p : ℂ) ^ (-s) =
        -((q00Blk K k : ℝ) : ℂ) * S_p := by
      unfold S_p; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp_pos.ne'), Complex.cpow_one, Complex.cpow_neg]
      simp only [mul_neg_one, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_natCast]; ring
    rw [h1, h2]; ring
  -- Step 1: nonprime error
  have hpp_err : q00Blk K k * ‖S_Λ - S_p‖ ≤
      32000 * (Real.log (9 * N)) ^ 2 * q00UB K k * N ^ (1 / 2 + δ0 - s.re) := by
    have hdiff_eq : S_Λ - S_p =
        ∑ m ∈ (Finset.Ico (L1Blk K) (U1Blk K)).filter (fun m : ℕ => ¬m.Prime),
          (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ) := by
      unfold S_Λ S_p Q1Set
      rw [Finset.sum_filter (p := fun m : ℕ => ¬m.Prime)]
      have hsplit : ∑ m ∈ Finset.Ico (L1Blk K) (U1Blk K),
            (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ) =
          (∑ m ∈ Finset.Ico (L1Blk K) (U1Blk K),
            if m.Prime then (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ) else 0) +
          (∑ m ∈ Finset.Ico (L1Blk K) (U1Blk K),
            if ¬m.Prime then (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by by_cases h : m.Prime <;> simp [h]
      rw [hsplit]
      have hpr_eq : ∑ m ∈ (Finset.Ico (L1Blk K) (U1Blk K)).filter Nat.Prime,
            ((Real.log (m : ℝ) : ℝ) : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ) =
          ∑ m ∈ Finset.Ico (L1Blk K) (U1Blk K),
            if m.Prime then (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m.Prime <;> simp [hm, ArithmeticFunction.vonMangoldt_apply_prime]
      rw [hpr_eq]; ring
    have hnorm : ‖S_Λ - S_p‖ ≤ 15 * 512 * (L1Blk K : ℝ) ^ (1 / 2 - s.re) * (Real.log (8 * (L1Blk K : ℝ))) ^ 2 := by
      rw [hdiff_eq]
      have hsub : (Finset.Ico (L1Blk K) (U1Blk K)).filter (fun m : ℕ => ¬m.Prime) ⊆
          (Finset.Icc 1 ⌊(U1Blk K : ℝ)⌋₊).filter (fun m : ℕ => (L1Blk K : ℝ) ≤ (m : ℝ) ∧ ¬m.Prime) := by
        intro m hm
        have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans (by have := hb.hL1_10k; omega : 1 ≤ L1Blk K) hI.1,
          by rw [Nat.floor_natCast]; exact hI.2.le⟩, by exact_mod_cast hI.1, (Finset.mem_filter.mp hm).2⟩
      have hpp := primePower_sum_bound (L := (L1Blk K : ℝ)) (U := (U1Blk K : ℝ))
        (by have := hb.hL1_10k; exact_mod_cast (by omega : 2 ≤ L1Blk K)) hb.hU1_8L1 (σ := s.re) (by linarith) (by linarith)
      calc ‖∑ m ∈ _, _‖ ≤ ∑ m ∈ (Finset.Ico (L1Blk K) (U1Blk K)).filter (fun m : ℕ => ¬m.Prime),
              15 * (ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
            have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
            have hm_pos : 0 < m := lt_of_lt_of_le (by have := hb.hL1_10k; omega) hI.1
            have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
            have hin_nn : 0 ≤ inner m := Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb' =>
              mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le))
                (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le))) (boxcar4_nonneg hb.ha0 _)
            rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              Real.norm_of_nonneg hin_nn, Complex.norm_natCast_cpow_of_pos hm_pos,
              show (1 + s).re = 1 + s.re by simp, Real.rpow_add hmR, Real.rpow_one]
            calc ArithmeticFunction.vonMangoldt m / ((m : ℝ) * (m : ℝ) ^ s.re) * inner m
                ≤ ArithmeticFunction.vonMangoldt m / ((m : ℝ) * (m : ℝ) ^ s.re) * (15 * (m : ℝ)) := by
                  gcongr; exact inner_boxcar4_sum_le hRH hK m
              _ = 15 * (ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re)) := by
                  rw [Real.rpow_neg hmR.le]; field_simp
        _ ≤ 15 * ∑ m ∈ (Finset.Icc 1 ⌊(U1Blk K : ℝ)⌋₊).filter (fun m : ℕ => (L1Blk K : ℝ) ≤ (m : ℝ) ∧ ¬m.Prime),
              ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) (by norm_num)
        _ ≤ 15 * (512 * (L1Blk K : ℝ) ^ (1 / 2 - s.re) * (Real.log (8 * (L1Blk K : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_left hpp (by norm_num)
        _ = _ := by ring
    have hL1_p : (L1Blk K : ℝ) ^ (1 / 2 - s.re) ≤ N ^ (1 / 2 + δ0 - s.re) :=
      (Real.rpow_le_rpow_of_nonpos hb.hN_pos hb.hL1_ge_N (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith))
    have hlog8 : Real.log (8 * (L1Blk K : ℝ)) ≤ 2 * Real.log (9 * N) := by
      have : 8 * (L1Blk K : ℝ) ≤ (9 * N) ^ 2 := by
        nlinarith [hb.hU1_hi, hb.hL1_lt_U1, hb.hN_ge1]
      have := Real.log_le_log (by linarith [hb.hL1_ge_N, hb.hN_pos]) this
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    calc q00Blk K k * ‖S_Λ - S_p‖
        ≤ q00UB K k * (15 * 512 * N ^ (1 / 2 + δ0 - s.re) * (2 * Real.log (9 * N)) ^ 2) := by
          have : 0 ≤ Real.log (8 * (L1Blk K : ℝ)) := Real.log_nonneg (by linarith [hb.hL1_ge_N, hb.hN_ge1])
          exact mul_le_mul hqb.hq00_le (hnorm.trans (by gcongr)) (norm_nonneg _) (by unfold q00UB; positivity)
      _ = 30720 * (Real.log (9 * N)) ^ 2 * q00UB K k * N ^ (1 / 2 + δ0 - s.re) := by
          ring
      _ ≤ 32000 * (Real.log (9 * N)) ^ 2 * q00UB K k * N ^ (1 / 2 + δ0 - s.re) := by
          have : 0 ≤ (Real.log (9 * N)) ^ 2 * q00UB K k * N ^ (1 / 2 + δ0 - s.re) :=
            mul_nonneg (mul_nonneg (sq_nonneg _) (by unfold q00UB; positivity)) (Real.rpow_nonneg hb.hN_pos.le _)
          nlinarith
  -- Step 2: Mellin representation of S_Λ
  let F_b : ℂ → ℂ := fun z => (B1 (aBox K) (z - 1 - s)) ^ 4 * Sa (s + 1 - z) * Sb (s + 1 - z)
  let g : ℂ → ℂ := fun z => F_b z * (-(deriv Z z / Z z) + 1 / (z - 1))
  have hFb_diff : Differentiable ℂ F_b := fun z => by
    have hB : DifferentiableAt ℂ (fun w : ℂ => (B1 (aBox K) (w - 1 - s)) ^ 4) z :=
      ((B1_analyticAt hb.ha0 _).differentiableAt.comp z
        ((differentiableAt_id.sub (differentiableAt_const 1)).sub (differentiableAt_const s))).pow 4
    have hS_diff : ∀ (L U : ℕ), DifferentiableAt ℂ (fun w : ℂ => primeSum L U (s + 1 - w)) z := fun L U => by
      unfold primeSum
      exact DifferentiableAt.fun_sum fun p hp =>
        (differentiableAt_const _).mul ((differentiableAt_const (p : ℂ)).cpow
          (((differentiableAt_const s).add (differentiableAt_const 1)).sub differentiableAt_id).neg
          (Or.inl (by simpa using (Finset.mem_filter.mp hp).2.pos)))
    exact (hB.mul (hS_diff K (2 * K))).mul (hS_diff (2 * K) (4 * K))
  have hSΛ_int : S_Λ = (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, g ((2 : ℂ) + (v : ℂ) * Complex.I) := by
    have hSΛ_tsum : S_Λ = ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ) := by
      have hsupp : ∀ m : ℕ, m ∉ Finset.Ico (L1Blk K) (U1Blk K) →
          (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ) = 0 := fun m hm => by
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
          have hin0 : inner m = 0 := Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb' => by
            have haI := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
            have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1
            have hu_lo : 2 * N ≤ ((a * b : ℕ) : ℝ) := by
              push_cast; change 2 * ((K ^ 2 : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ); rw [hb.hN_eq]
              nlinarith [show (K : ℝ) ≤ a by exact_mod_cast haI.1, show 2 * (K : ℝ) ≤ b by exact_mod_cast hbI.1]
            have hu_hi : ((a * b : ℕ) : ℝ) ≤ 8 * N := by
              push_cast; change (a : ℝ) * (b : ℝ) ≤ 8 * ((K ^ 2 : ℕ) : ℝ); rw [hb.hN_eq]
              nlinarith [show (a : ℝ) ≤ 2 * K by exact_mod_cast haI.2.le, show (b : ℝ) ≤ 4 * K by exact_mod_cast hbI.2.le]
            have hL1pos : (0 : ℝ) < L1Blk K := lt_of_lt_of_le hb.hN_pos hb.hL1_ge_N
            have hU1pos : (0 : ℝ) < U1Blk K := lt_trans hL1pos hb.hL1_lt_U1
            simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
            have hbc0 : boxcar4 (aBox K) (Real.log (m : ℝ) - Real.log ((a * b : ℕ) : ℝ)) = 0 := by
              rcases hm with hlt | hge
              · refine boxcar4_eq_zero_of_le hb.ha0 ?_
                have h1 := Real.log_le_log (by positivity) (hb.hL1_exp.trans hu_lo)
                rw [Real.log_mul hL1pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
                have h2 := Real.log_le_log hm_pos (show (m : ℝ) ≤ L1Blk K by exact_mod_cast hlt.le)
                linarith
              · refine boxcar4_eq_zero_of_ge hb.ha0 ?_
                have h1 := Real.log_le_log (by linarith [hb.hN_pos] : (0:ℝ) < ((a * b : ℕ) : ℝ))
                  (hu_hi.trans hb.hU1_exp)
                rw [Real.log_mul hU1pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
                have h2 := Real.log_le_log hU1pos (show (U1Blk K : ℝ) ≤ m by exact_mod_cast hge)
                linarith
            rw [hbc0, mul_zero]
          simp [hin0]
      rw [tsum_eq_sum hsupp]
    let F_m : ℕ → ℝ → ℂ := fun m v =>
      LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((2 : ℂ) + (v : ℂ) * Complex.I) m *
        F_b ((2 : ℂ) + (v : ℂ) * Complex.I)
    have hB_int : Integrable (fun v : ℝ => (6 / (1 + aBox K * |v - s.im|)) ^ 4) := by
      have h1 := (int_decay_box_plain hb.ha0 ha_14).1.comp_sub_right s.im
      refine (h1.const_mul (2 * 6 ^ 4)).mono'
        (Continuous.pow (continuous_const.div
          (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs))
          fun v => by change (1:ℝ) + aBox K * |v - s.im| ≠ 0; nlinarith [abs_nonneg (v - s.im), hb.ha0]) 4).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (by positivity)]
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + |v - s.im|) := by
            linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
              Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |v - s.im| by linarith [abs_nonneg (v - s.im)])]
          have hnn : (0:ℝ) ≤ 6 ^ 4 / (1 + aBox K * |v - s.im|) ^ 4 := by positivity
          rw [div_pow]
          calc (6:ℝ)^4 / (1 + aBox K * |v - s.im|)^4 = 1 * _ := (one_mul _).symm
            _ ≤ (2 * Real.log (2 + |v - s.im|)) * _ := mul_le_mul_of_nonneg_right (by linarith) hnn
            _ = _ := by ring)
    have hterm : ∀ m : ℕ, 1 ≤ m →
        (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ) =
        (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, F_m m v := by
      intro m hm
      have hm0 : m ≠ 0 := by omega
      have hinner_int : (inner m : ℂ) = (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
          F_b ((2 : ℂ) + (v : ℂ) * Complex.I) * ((m : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I - 1 - s))⁻¹ := by
        have h := mellin_inner_boxcar4 hb.ha0 ha_14 (QaSet K) (QbSet K)
          (fun _ hx => (Finset.mem_filter.mp hx).2) (fun _ hy => (Finset.mem_filter.mp hy).2)
          (by linarith) hs_hi hm
        exact h
      calc (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ)
          = (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) *
              ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
                F_b ((2 : ℂ) + (v : ℂ) * Complex.I) * ((m : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I - 1 - s))⁻¹) := by
              rw [hinner_int]
        _ = (1 / (2 * Real.pi : ℂ)) *
              ((ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * ∫ v : ℝ,
                F_b ((2 : ℂ) + (v : ℂ) * Complex.I) * ((m : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I - 1 - s))⁻¹) := by
              ring
        _ = (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
              (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) *
                (F_b ((2 : ℂ) + (v : ℂ) * Complex.I) * ((m : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I - 1 - s))⁻¹) := by
              rw [MeasureTheory.integral_const_mul]
        _ = (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, F_m m v := by
              refine congrArg ((1 / (2 * Real.pi : ℂ)) * ·) (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
              dsimp only [F_m]; rw [LSeries.term_of_ne_zero hm0]
              set z : ℂ := (2 : ℂ) + (v : ℂ) * Complex.I
              have hsplit : (m : ℂ) ^ z = (m : ℂ) ^ (1 + s) * (m : ℂ) ^ (z - 1 - s) := by
                rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hm0)]; congr 1; ring
              rw [hsplit]; ring
    have hsum_L : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
    set M_ab : ℝ :=
      (∑ a ∈ QaSet K, Real.log (a : ℝ) * (a : ℝ) ^ (1 - s.re)) *
      (∑ b ∈ QbSet K, Real.log (b : ℝ) * (b : ℝ) ^ (1 - s.re))
    have hMab_nn : 0 ≤ M_ab := mul_nonneg
      (Finset.sum_nonneg fun a ha => mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le)) (by positivity))
      (Finset.sum_nonneg fun b hb' => mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le)) (by positivity))
    have hFb_bd : ∀ v : ℝ, ‖F_b ((2 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        M_ab * (6 / (1 + aBox K * |v - s.im|)) ^ 4 := fun v => by
      dsimp only [F_b]; set z : ℂ := (2 : ℂ) + (v : ℂ) * Complex.I
      have hSa_bd : ‖Sa (s + 1 - z)‖ ≤ ∑ a ∈ QaSet K, Real.log (a : ℝ) * (a : ℝ) ^ (1 - s.re) := by
        unfold Sa primeSum QaSet; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le)),
          Complex.norm_natCast_cpow_of_pos (Finset.mem_filter.mp ha).2.pos,
          show (-(s + 1 - z)).re = 1 - s.re by simp [z]; ring]
      have hSb_bd : ‖Sb (s + 1 - z)‖ ≤ ∑ b ∈ QbSet K, Real.log (b : ℝ) * (b : ℝ) ^ (1 - s.re) := by
        unfold Sb primeSum QbSet
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb' => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le)),
          Complex.norm_natCast_cpow_of_pos (Finset.mem_filter.mp hb').2.pos,
          show (-(s + 1 - z)).re = 1 - s.re by simp [z]; ring]
      have hb1 := norm_B1_div_bound hb.ha0 (σ := 1 - s.re) (by rw [abs_of_nonneg (by linarith)]; nlinarith [hb.ha_small]) (t := v - s.im)
      rw [show ((1 - s.re : ℝ) : ℂ) + ((v - s.im : ℝ) : ℂ) * Complex.I = z - 1 - s by
        apply Complex.ext <;> simp [z] <;> ring] at hb1
      have hpow4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
      rw [norm_mul, norm_mul, norm_pow]
      calc ‖B1 (aBox K) (z - 1 - s)‖ ^ 4 * ‖Sa (s + 1 - z)‖ * ‖Sb (s + 1 - z)‖
          ≤ (6 / (1 + aBox K * |v - s.im|)) ^ 4 *
              (∑ a ∈ QaSet K, Real.log (a : ℝ) * (a : ℝ) ^ (1 - s.re)) *
              (∑ b ∈ QbSet K, Real.log (b : ℝ) * (b : ℝ) ^ (1 - s.re)) := by gcongr
        _ = M_ab * (6 / (1 + aBox K * |v - s.im|)) ^ 4 := by dsimp only [M_ab]; ring
    have hFm_bd : ∀ m v, ‖F_m m v‖ ≤
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 m‖ * M_ab *
          (6 / (1 + aBox K * |v - s.im|)) ^ 4 := fun m v => by
      dsimp only [F_m]
      by_cases hm0 : m = 0
      · subst hm0; simp [LSeries.term]
      · rw [norm_mul]
        have hlt : ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((2 : ℂ) + (v : ℂ) * Complex.I) m‖ =
            ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 m‖ := by
          rw [LSeries.term_of_ne_zero hm0, LSeries.term_of_ne_zero hm0, norm_div, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm0),
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm0)]; simp
        rw [hlt]; calc _ ≤ ‖LSeries.term _ 2 m‖ * (M_ab * (6 / (1 + aBox K * |v - s.im|)) ^ 4) :=
            mul_le_mul_of_nonneg_left (hFb_bd v) (norm_nonneg _)
          _ = _ := by ring
    have hFm_meas : ∀ m, AEStronglyMeasurable (F_m m) volume := fun m => by
      dsimp only [F_m]
      have hlin : Continuous (fun v : ℝ => (2 : ℂ) + (v : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hT : Continuous (fun v : ℝ =>
          LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((2 : ℂ) + (v : ℂ) * Complex.I) m) := by
        by_cases hm0 : m = 0
        · subst hm0; simpa [LSeries.term] using continuous_const
        · simp_rw [LSeries.term_of_ne_zero hm0]
          exact continuous_const.div (hlin.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hm0)))
            fun v => Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hm0))
      exact (hT.mul (hFb_diff.continuous.comp hlin)).aestronglyMeasurable
    have hFm_int : ∀ m, Integrable (F_m m) volume := fun m =>
      (hB_int.const_mul _).mono' (hFm_meas m) (Filter.Eventually.of_forall (hFm_bd m))
    have hFm_sum : ∑' m, ∫⁻ v, ‖F_m m v‖ₑ ≠ ⊤ := by
      let C_m : ℕ → ℝ := fun m =>
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 m‖ *
          (M_ab * ∫ v : ℝ, (6 / (1 + aBox K * |v - s.im|)) ^ 4)
      have hC_nn : ∀ m, 0 ≤ C_m m := fun m =>
        mul_nonneg (norm_nonneg _) (mul_nonneg hMab_nn (integral_nonneg fun _ => by positivity))
      have hle : ∀ m, ∫⁻ v, ‖F_m m v‖ₑ ≤ ENNReal.ofReal (C_m m) := fun m => by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hFm_int m)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ v : ℝ, ‖F_m m v‖
            ≤ ∫ v : ℝ, (‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 m‖ * M_ab) *
                (6 / (1 + aBox K * |v - s.im|)) ^ 4 :=
              integral_mono (hFm_int m).norm (hB_int.const_mul _) (hFm_bd m)
          _ = C_m m := by dsimp only [C_m]; rw [integral_const_mul]; ring
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' m, C_m m)) ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_tsum_of_nonneg hC_nn (hsum_L.norm.mul_right _)]; exact tsum_le_tsum hle
    have hswap := MeasureTheory.integral_tsum hFm_meas hFm_sum
    have hcongr_m : (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 + s) * (inner m : ℂ)) =
        fun m => (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, F_m m v := by
      ext m; by_cases hm0 : m = 0
      · subst hm0; simp [F_m, LSeries.term]
      · exact hterm m (Nat.pos_of_ne_zero hm0)
    rw [hSΛ_tsum, hcongr_m, tsum_mul_left, ← hswap]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    have hpull : ∑' m : ℕ, F_m m v =
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((2 : ℂ) + (v : ℂ) * Complex.I) *
          F_b ((2 : ℂ) + (v : ℂ) * Complex.I) := by dsimp only [F_m]; rw [tsum_mul_right]; rfl
    have hre_gt : 1 < ((2 : ℂ) + (v : ℂ) * Complex.I).re := by simp
    have hne1 : ((2 : ℂ) + (v : ℂ) * Complex.I) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this
    rw [hpull, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre_gt,
      neg_div, logDeriv_zeta_eq hne1 (Z_ne_zero_of_rh hRH (by simp; norm_num))]
    dsimp only [g]; ring
  -- Step 3: Shift contour from 2 to 1/2 + δ0
  let g_c : ℂ → ℂ := fun z =>
    F_b z * (-(deriv Z z / Z z)) +
    (if z = 1 then deriv F_b 1 else (F_b z - F_b 1) / (z - 1)) +
    F_b 1 / (z - 1)
  have hgc_eq : ∀ z : ℂ, z ≠ 1 → g_c z = g z := fun z hz => by
    dsimp only [g_c, g]; rw [ite_eq_right hz]; ring
  set M_ab_hi : ℝ :=
    (∑ a ∈ QaSet K, Real.log (a : ℝ) * (a : ℝ) ^ (3 / 2 : ℝ)) *
    (∑ b ∈ QbSet K, Real.log (b : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ))
  have hMab_hi_nn : 0 ≤ M_ab_hi := mul_nonneg
    (Finset.sum_nonneg fun a ha => mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le)) (by positivity))
    (Finset.sum_nonneg fun b hb' => mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le)) (by positivity))
  have hshift := vertical_shift_rect (f := g_c) (σ1 := 1 / 2 + δ0) (σ2 := 2)
    (by linarith) 1 (F_b 1) (by simp; linarith) (by simp)
    (fun z h1 _ hz1 => by
      have heq : g_c =ᶠ[𝓝 z] g := by filter_upwards [eventually_ne_nhds hz1] with w hw; exact hgc_eq w hw
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
      have hZa := Z_analyticAt (s := z) (by linarith)
      have hZne := Z_ne_zero_of_rh hRH (s := z) (by linarith)
      exact (hFb_diff z).mul (((hZa.deriv.differentiableAt.div hZa.differentiableAt hZne).neg).add
        ((differentiableAt_const (1 : ℂ)).div (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz1))))
    (by
      have hfun : (fun z : ℂ => g_c z - F_b 1 / (z - 1)) = fun z =>
          F_b z * (-(deriv Z z / Z z)) +
          (if z = 1 then deriv F_b 1 else (F_b z - F_b 1) / (z - 1)) := by ext z; dsimp only [g_c]; ring
      rw [hfun]
      have hZa := Z_analyticAt (s := 1) (by norm_num)
      have hZne := Z_ne_zero_of_rh hRH (s := 1) (by norm_num)
      have h1 : ContinuousAt (fun z : ℂ => F_b z * (-(deriv Z z / Z z))) 1 :=
        (hFb_diff 1).continuousAt.mul ((hZa.deriv.continuousAt.div hZa.continuousAt hZne).neg)
      have h2 : ContinuousAt (fun z : ℂ => if z = 1 then deriv F_b 1 else (F_b z - F_b 1) / (z - 1)) 1 := by
        have hlim : Tendsto (fun z : ℂ => (F_b z - F_b 1) / (z - 1)) (𝓝[≠] 1) (𝓝 (deriv F_b 1)) := by
          have h := (hFb_diff 1).hasDerivAt.tendsto_slope
          refine h.congr fun z => ?_
          simp only [slope_def_field]
        rw [ContinuousAt, ite_eq_left rfl]
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        rcases Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε with ⟨r, hr, hr'⟩
        filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr] with z hz
        by_cases hz1 : z = 1
        · subst hz1; simp [hε]
        · rw [ite_eq_right hz1]; exact hr' hz1 (Metric.mem_ball.mp hz)
      exact h1.add h2)
    (C := 16 * (6 / aBox K) ^ 4 * M_ab_hi * (6000 / δ0 ^ 2)) (T0 := 2 * (|s.im| + 1))
    (by positivity) (by simp; linarith [abs_nonneg s.im])
    (fun z h1 h2 ht => by
      have hz1 : z ≠ 1 := fun h0 => by subst h0; simp at ht; linarith [abs_nonneg s.im]
      rw [hgc_eq z hz1]
      have hre_w : |(z - 1 - s).re| ≤ 3 / 2 := abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩
      have hb1 : ‖B1 (aBox K) (z - 1 - s)‖ ≤ 6 / (1 + aBox K * |z.im - s.im|) := by
        have ha_small := hb.ha_small
        have h := norm_B1_div_bound hb.ha0 (σ := (z - 1 - s).re)
          (by nlinarith [hb.ha0, hre_w, ha_small]) (t := z.im - s.im)
        rwa [show (((z - 1 - s).re : ℝ) : ℂ) + ((z.im - s.im : ℝ) : ℂ) * Complex.I = z - 1 - s by
          apply Complex.ext <;> simp] at h
      have hhalf : |z.im| / 2 ≤ |z.im - s.im| := by
        have := abs_add_le (z.im - s.im) s.im; simp at this; linarith
      have hpow4 : ‖B1 (aBox K) (z - 1 - s)‖ ^ 4 ≤ 16 * (6 / aBox K) ^ 4 / |z.im| ^ 4 := by
        have ha0 := hb.ha0
        have hzim_pos : 0 < |z.im| := by linarith [abs_nonneg s.im]
        calc ‖B1 (aBox K) (z - 1 - s)‖ ^ 4
            ≤ (6 / (1 + aBox K * |z.im - s.im|)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
          _ ≤ (6 / (aBox K * (|z.im| / 2))) ^ 4 := pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_left (by norm_num) (mul_pos ha0 (by linarith)) (by nlinarith [ha0])) 4
          _ = 16 * (6 / aBox K) ^ 4 / |z.im| ^ 4 := by
              rw [div_pow, div_pow, mul_pow, div_pow]; have : aBox K ≠ 0 := ha0.ne'; field_simp; ring
      have hexp_le : (-(s + 1 - z)).re ≤ 3 / 2 := by simp; linarith
      have hSa_bd : ‖Sa (s + 1 - z)‖ ≤ ∑ a ∈ QaSet K, Real.log (a : ℝ) * (a : ℝ) ^ (3 / 2 : ℝ) := by
        unfold Sa primeSum QaSet; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_filter.mp ha).2.one_lt.le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ha1),
          Complex.norm_natCast_cpow_of_pos (Finset.mem_filter.mp ha).2.pos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha1 hexp_le) (Real.log_nonneg ha1)
      have hSb_bd : ‖Sb (s + 1 - z)‖ ≤ ∑ b ∈ QbSet K, Real.log (b : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) := by
        unfold Sb primeSum QbSet
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb' => ?_)
        have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast (Finset.mem_filter.mp hb').2.one_lt.le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hb1'),
          Complex.norm_natCast_cpow_of_pos (Finset.mem_filter.mp hb').2.pos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1' hexp_le) (Real.log_nonneg hb1')
      have hld := logDeriv_Z_bound_of_rh hRH hδ0 (by linarith : δ0 ≤ 1 / 2) h1 (by linarith : z.re ≤ 4)
      have hlog_sq : Real.log (2 + |z.im|) ≤ 4 * z.im ^ 2 := by
        have h2' := (Real.log_le_log (by linarith [abs_nonneg z.im])
          (by linarith [abs_nonneg s.im] : 2 + |z.im| ≤ 1 + 2 * |z.im|)).trans (log_one_add_le_two_sqrt (by positivity))
        have hsq : Real.sqrt (2 * |z.im|) ≤ 2 * |z.im| := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith [abs_nonneg z.im, abs_nonneg s.im]⟩
        have hzz : |z.im| ≤ z.im ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.im, abs_nonneg s.im]
        linarith
      have hzi_inv : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]
        exact div_le_one_of_le₀ ((show 1 ≤ |z.im| by linarith [abs_nonneg s.im]).trans
          (by simpa using Complex.abs_im_le_norm (z - 1))) (norm_nonneg _)
      have hmid : ‖-(deriv Z z / Z z) + 1 / (z - 1)‖ ≤ (6000 / δ0 ^ 2) * z.im ^ 2 := by
        have h1' : ‖-(deriv Z z / Z z) + 1 / (z - 1)‖ ≤ (1200 / δ0 ^ 2) * Real.log (2 + |z.im|) + 1 :=
          (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hld hzi_inv)
        have h1d : (1 : ℝ) ≤ 1200 / δ0 ^ 2 * z.im ^ 2 := by
          have hz2 : 1 ≤ z.im ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s.im]
          have hd2 : 1 ≤ 1200 / δ0 ^ 2 := (le_div_iff₀ (sq_pos_of_pos hδ0)).mpr (by nlinarith)
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hlog_sq (by positivity : (0:ℝ) ≤ 1200 / δ0 ^ 2)
        have hcomb : 1200 / δ0 ^ 2 * (4 * z.im ^ 2) + 1200 / δ0 ^ 2 * z.im ^ 2 = 6000 / δ0 ^ 2 * z.im ^ 2 := by ring
        linarith
      dsimp only [g, F_b]; rw [norm_mul, norm_mul, norm_mul, norm_pow]
      calc ‖B1 (aBox K) (z - 1 - s)‖ ^ 4 * ‖Sa (s + 1 - z)‖ * ‖Sb (s + 1 - z)‖ *
              ‖-(deriv Z z / Z z) + 1 / (z - 1)‖
          ≤ (16 * (6 / aBox K) ^ 4 / |z.im| ^ 4) *
              (∑ a ∈ QaSet K, Real.log (a : ℝ) * (a : ℝ) ^ (3 / 2 : ℝ)) *
              (∑ b ∈ QbSet K, Real.log (b : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ)) *
              ((6000 / δ0 ^ 2) * z.im ^ 2) := by gcongr
        _ = 16 * (6 / aBox K) ^ 4 * M_ab_hi * (6000 / δ0 ^ 2) / z.im ^ 2 := by
            have h4 : |z.im| ^ 4 = z.im ^ 2 * z.im ^ 2 := by
              rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]; ring
            have hz2 : z.im ^ 2 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by rw [← sq_abs]; nlinarith [abs_nonneg s.im]))
            have ha0 : aBox K ≠ 0 := hb.ha0.ne'
            have hd0 : δ0 ≠ 0 := hδ0.ne'
            dsimp only [M_ab_hi]; rw [h4]; field_simp)
  have hSΛ_eq : Sa s * Sb s - S_Λ =
      (1 - (B1 (aBox K) s) ^ 4) * Sa s * Sb s -
      (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by
    have h1 : (∫ v : ℝ, g_c ((2 : ℂ) + (v : ℂ) * Complex.I)) = ∫ v : ℝ, g ((2 : ℂ) + (v : ℂ) * Complex.I) :=
      integral_congr_ae (Filter.Eventually.of_forall fun v => hgc_eq _ (fun h0 => by have := congrArg Complex.re h0; simp at this))
    have h2 : (∫ v : ℝ, g_c (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)) =
        ∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) :=
      integral_congr_ae (Filter.Eventually.of_forall fun v => hgc_eq _ (fun h0 => by have := congrArg Complex.re h0; simp at this; linarith))
    have hdiff := hshift.2.2; rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, h1, h2] at hdiff
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hFb1 : F_b 1 = (B1 (aBox K) s) ^ 4 * Sa s * Sb s := by
      dsimp only [F_b]; rw [show (1 : ℂ) - 1 - s = -s by ring, B1_neg, show s + 1 - 1 = s by ring]
    rw [hSΛ_int, show (∫ v : ℝ, g ((2 : ℂ) + (v : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * F_b 1 + ∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) by
      linear_combination hdiff, mul_add,
      show (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) * F_b 1) = F_b 1 by field_simp, hFb1]
    ring
  exact ⟨S_Λ, S_p, hE1_eq, hpp_err, hSΛ_eq⟩

end BH04
end
