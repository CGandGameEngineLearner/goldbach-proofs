import Mathlib
import Main
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis
import Conjectures.Goldbach.RoughShortKernelCoprimeModel

open Filter Topology Finset MeasureTheory
open scoped BigOperators ArithmeticFunction.Moebius

namespace Mv01Mobius

private noncomputable def bSeq (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)

private lemma mertens_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |KMSource.AquilaHinge.partialSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x| ≤
        C * x ^ (1 / 2 + ε) := by
  have hRH := AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr
    riemannHypothesis
  obtain ⟨C, hC, hM⟩ := AnalyticNumberTheory.RiemannZeta.mertensM_isBigO_of_riemannHypothesisProp
    hRH ε hε
  refine ⟨C, hC, fun x hx => ?_⟩
  have heq : KMSource.AquilaHinge.partialSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x =
      (AnalyticNumberTheory.RiemannZeta.mertensM x : ℝ) := by
    unfold KMSource.AquilaHinge.partialSum AnalyticNumberTheory.RiemannZeta.mertensM
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    rw [Int.cast_sum]; simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_add]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [heq]
  exact hM x hx

private lemma cut_sum (c : ℕ → ℝ) (x y : ℝ) (hxy : x ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, c n) =
      KMSource.AquilaHinge.partialSum c y - KMSource.AquilaHinge.partialSum c x := by
  classical
  have he : Finset.Icc 0 ⌊y⌋₊ \ Finset.Icc 0 ⌊x⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and, not_le, and_comm]
  have hsub : Finset.Icc 0 ⌊x⌋₊ ⊆ Finset.Icc 0 ⌊y⌋₊ := fun n hn =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hxy)⟩
  unfold KMSource.AquilaHinge.partialSum
  rw [← he, Finset.sum_sdiff_eq_sub hsub]

private lemma bSeq_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      |KMSource.AquilaHinge.partialSum bSeq y - KMSource.AquilaHinge.partialSum bSeq x| ≤ C * x ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C0, hC0, hM⟩ := mertens_bound (1 / 4) (by norm_num)
  let c : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ)
  refine ⟨6 * C0, by positivity, fun x y hx hxy => ?_⟩
  let f : ℝ → ℝ := fun t => t⁻¹
  have hder (t : ℝ) (ht : 1 ≤ t) : HasDerivAt f (-(t ^ 2)⁻¹) t := by
    simpa only [f, neg_div, one_div, id_eq] using (hasDerivAt_id t).fun_inv (show t ≠ 0 by linarith)
  have hint : IntegrableOn (deriv f) (Set.Icc x y) := by
    apply IntegrableOn.congr_fun (f := fun t : ℝ => -(t ^ 2)⁻¹) _ _ measurableSet_Icc
    · apply ContinuousOn.integrableOn_compact isCompact_Icc
      exact (((continuous_pow 2 : Continuous fun t : ℝ => t ^ 2).continuousOn).inv₀
        (fun t ht => pow_ne_zero 2 (show t ≠ 0 by linarith [ht.1]))).neg
    · intro t ht; exact (hder t (hx.trans ht.1)).deriv.symm
  have hab := sum_mul_eq_sub_sub_integral_mul c (zero_le_one.trans hx) hxy
    (fun t ht => (hder t (hx.trans ht.1)).differentiableAt) hint
  have hsum : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n * c n) =
      KMSource.AquilaHinge.partialSum bSeq y - KMSource.AquilaHinge.partialSum bSeq x := by
    rw [← cut_sum bSeq x y hxy]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [f, bSeq, c, div_eq_mul_inv, mul_comm]
  rw [hsum] at hab
  have hbd (t : ℝ) (ht : 1 ≤ t) : |f t * KMSource.AquilaHinge.partialSum c t| ≤ C0 * t ^ (-(1 / 4 : ℝ)) := by
    have ht0 : 0 < t := by linarith
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * |KMSource.AquilaHinge.partialSum c t|
        ≤ t⁻¹ * (C0 * t ^ (1 / 2 + 1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hM t ht) (inv_nonneg.mpr ht0.le)
      _ = C0 * (t ^ (-1 : ℝ) * t ^ (3 / 4 : ℝ)) := by
          rw [Real.rpow_neg_one]; norm_num; ring
      _ = C0 * t ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add ht0]; norm_num
  have hmono : y ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by norm_num)
  have hmaj : IntegrableOn (fun t : ℝ => C0 * t ^ (-(5 / 4 : ℝ))) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) (by linarith)).const_mul C0
  have hint_bd : |∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t| ≤
      4 * C0 * x ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t‖
        ≤ ∫ t in Set.Ioc x y, C0 * t ^ (-(5 / 4 : ℝ)) := by
          refine norm_integral_le_of_norm_le (hmaj.mono_set (fun _ ht => ht.1)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht1 : 1 ≤ t := hx.trans ht.1.le
          have ht0 : 0 < t := by linarith
          rw [Real.norm_eq_abs, (hder t ht1).deriv, abs_mul, abs_neg,
            abs_of_nonneg (by positivity : 0 ≤ (t ^ 2)⁻¹)]
          calc (t ^ 2)⁻¹ * |KMSource.AquilaHinge.partialSum c t|
              ≤ (t ^ 2)⁻¹ * (C0 * t ^ (1 / 2 + 1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hM t ht1) (by positivity)
            _ = C0 * (t ^ (-2 : ℝ) * t ^ (3 / 4 : ℝ)) := by
                rw [Real.rpow_neg ht0.le, Real.rpow_two]; norm_num; ring
            _ = C0 * t ^ (-(5 / 4 : ℝ)) := by
                rw [← Real.rpow_add ht0]; norm_num
      _ ≤ ∫ t in Set.Ioi x, C0 * t ^ (-(5 / 4 : ℝ)) :=
          setIntegral_mono_set hmaj
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
              mul_nonneg hC0.le (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _))
            (Filter.Eventually.of_forall fun _ ht => ht.1)
      _ = 4 * C0 * x ^ (-(1 / 4 : ℝ)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) (by linarith)]
          norm_num; ring
  have h1 : |f y * KMSource.AquilaHinge.partialSum c y| ≤ C0 * x ^ (-(1 / 4 : ℝ)) :=
    (hbd y (hx.trans hxy)).trans (mul_le_mul_of_nonneg_left hmono hC0.le)
  have h2 := hbd x hx
  have heq : KMSource.AquilaHinge.partialSum bSeq y - KMSource.AquilaHinge.partialSum bSeq x =
      (f y * KMSource.AquilaHinge.partialSum c y - f x * KMSource.AquilaHinge.partialSum c x) -
      ∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t := by
    simpa [c, KMSource.AquilaHinge.partialSum] using hab
  rw [heq]
  calc |(f y * KMSource.AquilaHinge.partialSum c y - f x * KMSource.AquilaHinge.partialSum c x) -
          ∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t|
      ≤ |f y * KMSource.AquilaHinge.partialSum c y - f x * KMSource.AquilaHinge.partialSum c x| +
        |∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t| := abs_sub _ _
    _ ≤ |f y * KMSource.AquilaHinge.partialSum c y| + |f x * KMSource.AquilaHinge.partialSum c x| +
        |∫ t in Set.Ioc x y, deriv f t * KMSource.AquilaHinge.partialSum c t| := by
        linarith [abs_sub (f y * KMSource.AquilaHinge.partialSum c y) (f x * KMSource.AquilaHinge.partialSum c x)]
    _ ≤ 6 * C0 * x ^ (-(1 / 4 : ℝ)) := by linarith

private lemma tendsto_partialSum_bSeq_zero :
    Tendsto (KMSource.AquilaHinge.partialSum bSeq) atTop (nhds 0) := by
  obtain ⟨C, hC, htail⟩ := bSeq_tail_bound
  have hcauchy : CauchySeq (fun n : ℕ => KMSource.AquilaHinge.partialSum bSeq (n : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((C / ε) ^ (4 : ℝ) + 1)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hbd_step (a b : ℕ) (ha : N ≤ a) (hab : a ≤ b) :
        |KMSource.AquilaHinge.partialSum bSeq (b : ℝ) - KMSource.AquilaHinge.partialSum bSeq (a : ℝ)| < ε := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by
        have hpos : (1 : ℝ) ≤ (N : ℝ) := by
          have : (0 : ℝ) ≤ (C / ε) ^ (4 : ℝ) := Real.rpow_nonneg (by positivity) _
          linarith
        exact hpos.trans (by exact_mod_cast ha)
      have h1 := htail (a : ℝ) (b : ℝ) ha1 (by exact_mod_cast hab)
      have h2 : (C / ε) ^ (4 : ℝ) < (a : ℝ) := by
        have : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        linarith
      have h3 : (a : ℝ) ^ (-(1 / 4 : ℝ)) < ε / C := by
        have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
        have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h2
          (by norm_num : (0 : ℝ) < 1 / 4)
        rw [← Real.rpow_mul (by positivity : 0 ≤ C / ε)] at hpow
        norm_num at hpow
        rw [Real.rpow_neg ha0.le]
        have hpos : 0 < C / ε := by positivity
        rw [inv_lt_comm₀ (Real.rpow_pos_of_pos ha0 _) (by positivity)]
        simpa [one_div, inv_div] using hpow
      calc |KMSource.AquilaHinge.partialSum bSeq (b : ℝ) - KMSource.AquilaHinge.partialSum bSeq (a : ℝ)|
          ≤ C * (a : ℝ) ^ (-(1 / 4 : ℝ)) := h1
        _ < C * (ε / C) := mul_lt_mul_of_pos_left h3 hC
        _ = ε := by field_simp
    rcases le_total m n with h | h
    · rw [abs_sub_comm]; exact hbd_step m n hm h
    · exact hbd_step n m hn h
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_real : Tendsto (KMSource.AquilaHinge.partialSum bSeq) atTop (nhds L) := by
    have hfl : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
    exact (hL.comp hfl).congr fun x => by
      simp only [Function.comp_apply, KMSource.AquilaHinge.partialSum, Nat.floor_natCast]
  have hS_bd (x : ℝ) (hx : 1 ≤ x) : |KMSource.AquilaHinge.partialSum bSeq x - L| ≤ C * x ^ (-(1 / 4 : ℝ)) := by
    have hlim : Tendsto (fun y : ℝ => |KMSource.AquilaHinge.partialSum bSeq y - KMSource.AquilaHinge.partialSum bSeq x|)
        atTop (nhds |L - KMSource.AquilaHinge.partialSum bSeq x|) := (hL_real.sub_const _).abs
    rw [abs_sub_comm]
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop x] with y hy using htail x y hx hy
  have hL_zero : L = 0 := by
    by_contra hne
    have hpos : 0 < |L| := abs_pos.mpr hne
    let s : ℝ := 1 + min (1 / 2) (|L| / (2 * (1 + 4 * C)))
    have hs1 : 1 < s := by
      have : 0 < min (1 / 2 : ℝ) (|L| / (2 * (1 + 4 * C))) := lt_min (by norm_num) (by positivity)
      dsimp only [s]; linarith
    have hs_sm : s - 1 ≤ |L| / (2 * (1 + 4 * C)) := by
      dsimp only [s]; linarith [min_le_right (1 / 2 : ℝ) (|L| / (2 * (1 + 4 * C)))]
    have hsum_s : Summable (fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) := by
      have hdom : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      refine Summable.of_norm_bounded hdom fun n => ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      calc |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) ^ (-s)
          ≤ 1 * (n : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = (n : ℝ) ^ (-s) := one_mul _
    have hsum_eq : (∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) =
        (riemannZeta (s : ℂ)).re⁻¹ := by
      have hC_sum : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (s : ℂ) := by
        refine Summable.of_norm_bounded (Real.summable_nat_rpow.mpr (by linarith : -s < -1)) fun n => ?_
        by_cases hn : n = 0
        · simp [LSeries.term, hn, Real.zero_rpow (by linarith : -s ≠ 0)]
        · simp only [LSeries.term, ite_eq_right hn, norm_div, Complex.norm_intCast,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
          rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
          have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
          have hnn := Real.rpow_nonneg (Nat.cast_nonneg n) (-s)
          calc (‖(ArithmeticFunction.moebius n : ℤ)‖ : ℝ) * (n : ℝ) ^ (-s)
              = |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) ^ (-s) := by
                rw [Int.norm_eq_abs]
            _ ≤ 1 * (n : ℝ) ^ (-s) := mul_le_mul_of_nonneg_right hm hnn
            _ = (n : ℝ) ^ (-s) := one_mul _
      have hmul : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (s : ℂ) *
          riemannZeta (s : ℂ) = 1 := by
        have hz : riemannZeta (s : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (s : ℂ) :=
          zeta_eq_tsum_one_div_nat_cpow (by simpa using hs1)
        have hL1 : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) (s : ℂ) := by
          refine Summable.of_norm_bounded (Real.summable_nat_rpow.mpr (by linarith : -s < -1)) fun n => ?_
          by_cases hn : n = 0
          · simp [LSeries.term, hn, Real.zero_rpow (by linarith : -s ≠ 0)]
          · simp only [LSeries.term, ite_eq_right hn, norm_div, norm_one,
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
            rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]
        have hconv := LSeries_convolution' hC_sum hL1
        have hones : LSeries (fun _ : ℕ => (1 : ℂ)) (s : ℂ) = riemannZeta (s : ℂ) := by
          rw [hz, LSeries]; refine tsum_congr fun n => ?_
          by_cases hn : n = 0 <;> simp [LSeries.term, hn, Complex.zero_cpow (show (s : ℂ) ≠ 0 by exact_mod_cast (by linarith : s ≠ 0))]
        rw [← hones, ← hconv]
        have hfun : (LSeries.convolution (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
            (fun _ : ℕ => (1 : ℂ))) = fun n : ℕ => if n = 1 then (1 : ℂ) else 0 := by
          ext n
          by_cases hn : n = 0
          · simp [LSeries.convolution, hn]
          · have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
              ArithmeticFunction.moebius_mul_coe_zeta
            simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
            have heq : LSeries.convolution (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
                (fun _ : ℕ => (1 : ℂ)) n =
                ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
              rw [LSeries.convolution_def]
              simp only [mul_one]
              rw [Nat.sum_divisorsAntidiagonal (fun d _ => ((ArithmeticFunction.moebius d : ℤ) : ℂ))]
              push_cast; rfl
            rw [heq, h]
            split_ifs <;> simp
        rw [hfun, LSeries]
        rw [tsum_eq_single 1]
        · simp [LSeries.term]
        · intro n hn; by_cases h0 : n = 0 <;> simp [LSeries.term, h0, hn]
      have hz_real : riemannZeta (s : ℂ) = Complex.ofReal (∑' n : ℕ, (n : ℝ) ^ (-s)) := by
        rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs1), Complex.ofReal_tsum]
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · subst hn
          have hns : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
          rw [Nat.cast_zero, Complex.zero_cpow hns, div_zero, Nat.cast_zero,
            Real.zero_rpow (by linarith), Complex.ofReal_zero]
        · rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg]
          exact (Complex.ofReal_cpow (Nat.cast_nonneg n) (-s)).symm
      have hL_real' : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (s : ℂ) =
          Complex.ofReal (∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) := by
        rw [LSeries, Complex.ofReal_tsum]
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term, Real.zero_rpow (by linarith : -s ≠ 0)]
        · simp only [LSeries.term, ite_eq_right hn]
          rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
            ← Complex.ofReal_cpow (Nat.cast_nonneg n) (-s)]
          push_cast; rfl
      rw [hL_real', hz_real] at hmul
      have hrmul : (∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) *
          (∑' n : ℕ, (n : ℝ) ^ (-s)) = 1 := by exact_mod_cast hmul
      have hre : (riemannZeta (s : ℂ)).re = ∑' n : ℕ, (n : ℝ) ^ (-s) := by
        rw [hz_real, Complex.ofReal_re]
      rw [hre]
      exact eq_inv_of_mul_eq_one_left hrmul
    have hzeta_ge : 1 / (s - 1) ≤ (riemannZeta (s : ℂ)).re := by
      have hz_real : (riemannZeta (s : ℂ)).re = ∑' n : ℕ, (n : ℝ) ^ (-s) := by
        rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs1)]
        have : (∑' n : ℕ, 1 / (n : ℂ) ^ (s : ℂ)) = Complex.ofReal (∑' n : ℕ, (n : ℝ) ^ (-s)) := by
          rw [Complex.ofReal_tsum]; refine tsum_congr fun n => ?_
          by_cases hn : n = 0
          · subst hn
            rw [Nat.cast_zero, Complex.zero_cpow (by exact_mod_cast (by linarith : s ≠ 0)),
              div_zero, Nat.cast_zero, Real.zero_rpow (by linarith), Complex.ofReal_zero]
          · rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg]
            exact (Complex.ofReal_cpow (Nat.cast_nonneg n) (-s)).symm
        rw [this, Complex.ofReal_re]
      rw [hz_real]
      have hdom : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := Real.summable_nat_rpow.mpr (by linarith)
      have hfin (M : ℕ) : (∫ t in (1 : ℝ)..(M + 1 : ℝ), t ^ (-s)) ≤
          ∑' n : ℕ, (n : ℝ) ^ (-s) := by
        have hstep : ∀ k : ℕ, (∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-s)) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-s) := fun k => by
          have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
          have hint_k : IntervalIntegrable (fun t : ℝ => t ^ (-s)) volume (k + 1 : ℕ) (k + 2 : ℕ) :=
            (continuousOn_id.rpow_const (fun t ht => Or.inl (by
              change t ≠ 0; have : (k + 1 : ℝ) ≤ t := by
                rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h ⊢ <;> linarith
              linarith))).intervalIntegrable
          calc (∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-s))
              ≤ ∫ _t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-s) := by
                refine intervalIntegral.integral_mono_on (by push_cast; linarith) hint_k
                  intervalIntegrable_const fun t ht => ?_
                exact Real.rpow_le_rpow_of_nonpos hk1 ht.1 (by linarith)
            _ = ((k + 1 : ℕ) : ℝ) ^ (-s) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        have hsplit : (∫ t in (1 : ℝ)..(M + 1 : ℝ), t ^ (-s)) =
            ∑ k ∈ Finset.range M, ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-s) := by
          induction M with
          | zero => simp
          | succ M ih =>
            rw [Finset.sum_range_succ, ← ih]
            have ha : IntervalIntegrable (fun t : ℝ => t ^ (-s)) volume 1 (M + 1 : ℝ) :=
              (continuousOn_id.rpow_const (fun t ht => Or.inl (by
                change t ≠ 0; rcases Set.mem_uIcc.mp ht with h | h <;> linarith))).intervalIntegrable
            have hb : IntervalIntegrable (fun t : ℝ => t ^ (-s)) volume (M + 1 : ℝ) (M + 2 : ℝ) :=
              (continuousOn_id.rpow_const (fun t ht => Or.inl (by
                change t ≠ 0; rcases Set.mem_uIcc.mp ht with h | h <;> linarith))).intervalIntegrable
            have := intervalIntegral.integral_add_adjacent_intervals ha hb
            push_cast at this ⊢; rw [show (M : ℝ) + 1 + 1 = (M : ℝ) + 2 by ring]; exact this.symm
        rw [hsplit]
        calc ∑ k ∈ Finset.range M, ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-s)
            ≤ ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ (-s) :=
              Finset.sum_le_sum fun k _ => hstep k
          _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) := by
              have hinj : Function.Injective (fun k : ℕ => k + 1) := Nat.succ_injective
              have heq_img : (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ (-s)) =
                ∑ n ∈ (Finset.range M).image (fun k : ℕ => k + 1), (n : ℝ) ^ (-s) := by
                symm; exact Finset.sum_image (f := fun n : ℕ => (n : ℝ) ^ (-s)) (fun _ _ _ _ h => hinj h)
              rw [heq_img]
              exact hdom.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      have hlim_int : Tendsto (fun M : ℕ => ∫ t in (1 : ℝ)..(M + 1 : ℝ), t ^ (-s))
          atTop (nhds (1 / (s - 1))) := by
        have heq (M : ℕ) : (∫ t in (1 : ℝ)..(M + 1 : ℝ), t ^ (-s)) =
            (1 - ((M + 1 : ℝ) ^ (1 - s))) / (s - 1) := by
          rw [integral_rpow (Or.inr ⟨by linarith, fun h0 => by
            rcases Set.mem_uIcc.mp h0 with h | h <;> linarith [Nat.cast_nonneg (α := ℝ) M]⟩)]
          rw [show -s + 1 = 1 - s by ring, Real.one_rpow,
            div_eq_div_iff (show 1 - s ≠ 0 by linarith) (show s - 1 ≠ 0 by linarith)]; ring
        simp_rw [heq]
        have h0 : Tendsto (fun M : ℕ => (M + 1 : ℝ) ^ (1 - s)) atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < s - 1)).comp
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) |>.congr fun M => by
              simp [show -(s - 1) = 1 - s by ring]
        simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const (s - 1)
      exact le_of_tendsto hlim_int (Filter.Eventually.of_forall hfin)
    have hL_s_bd : |∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)| ≤ s - 1 := by
      rw [hsum_eq]
      have hz_pos : 0 < (riemannZeta (s : ℂ)).re := lt_of_lt_of_le (by positivity) hzeta_ge
      rw [abs_of_nonneg (inv_nonneg.mpr hz_pos.le)]
      calc ((riemannZeta (s : ℂ)).re)⁻¹ ≤ (1 / (s - 1))⁻¹ :=
            inv_anti₀ (by positivity) hzeta_ge
        _ = s - 1 := by field_simp
    -- Compare initial sums of μ(n) n^{-s} with L via Abel summation on S(t) = partialSum bSeq t - L
    have hdiff_L : |(∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) - L| ≤
        4 * C * (s - 1) := by
      let g : ℝ → ℝ := fun t => t ^ (1 - s)
      have hder (t : ℝ) (ht : 1 ≤ t) : HasDerivAt g ((1 - s) * t ^ (-s)) t := by
        have ht0 : 0 < t := by linarith
        simpa [g, show 1 - s - 1 = -s by ring] using
          Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := 1 - s)
      have hfin_eq (y : ℝ) (hy : 1 ≤ y) :
          |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) - L| ≤
            C * y ^ (-(1 / 4 : ℝ)) + 4 * C * (s - 1) := by
        have hint : IntegrableOn (deriv g) (Set.Icc 1 y) := by
          apply IntegrableOn.congr_fun (f := fun t : ℝ => (1 - s) * t ^ (-s)) _ _ measurableSet_Icc
          · apply ContinuousOn.integrableOn_compact isCompact_Icc
            exact continuousOn_const.mul
              (continuousOn_id.rpow_const (fun t ht => Or.inl (show t ≠ 0 by linarith [ht.1])))
          · intro t ht; exact (hder t ht.1).deriv.symm
        have hab := sum_mul_eq_sub_sub_integral_mul bSeq (by norm_num : (0 : ℝ) ≤ 1) hy
          (fun t ht => (hder t ht.1).differentiableAt) hint
        have hsum_cut : (∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊, g n * bSeq n) =
            (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) - 1 := by
          have h1 : Finset.Icc 1 ⌊y⌋₊ = insert 1 (Finset.Ioc 1 ⌊y⌋₊) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
            have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
            omega
          rw [Nat.floor_one, h1, Finset.sum_insert (by simp)]
          have h1val : (ArithmeticFunction.moebius 1 : ℝ) * ((1 : ℕ) : ℝ) ^ (-s) = 1 := by simp
          rw [h1val, add_sub_cancel_left]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : (0 : ℝ) < n := by
            exact_mod_cast (show 0 < n by linarith [(Finset.mem_Ioc.mp hn).1])
          simp only [g, bSeq, div_eq_mul_inv]
          rw [show (n : ℝ) ^ (-s) = (n : ℝ) ^ (1 - s) * (n : ℝ)⁻¹ by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring]
          ring
        have hb1 : KMSource.AquilaHinge.partialSum bSeq 1 = 1 := by
          simp [KMSource.AquilaHinge.partialSum, bSeq, Finset.sum_Icc_succ_top]
        have hL_int : (∫ t in Set.Ioc 1 y, deriv g t * L) = L * (y ^ (1 - s) - 1) := by
          have heq : (∫ t in Set.Ioc 1 y, deriv g t * L) =
              ∫ t in (1 : ℝ)..y, deriv g t * L := by
            rw [intervalIntegral.integral_of_le hy]
          rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht => by
              have ht1 : 1 ≤ t := by rcases Set.mem_uIcc.mp ht with h | h <;> linarith
              rw [(hder t ht1).deriv]
              have hd := (hder t ht1).mul_const L
              convert hd using 1)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
              ((hint.mono_set Set.Ioc_subset_Icc_self).mul_const L))]
          simp [g, Real.one_rpow]; ring
        have hS_split : (∫ t in Set.Ioc 1 y, deriv g t * KMSource.AquilaHinge.partialSum bSeq t) =
            (∫ t in Set.Ioc 1 y, deriv g t * (KMSource.AquilaHinge.partialSum bSeq t - L)) +
            (∫ t in Set.Ioc 1 y, deriv g t * L) := by
          have hint_b : IntegrableOn (fun t => deriv g t * KMSource.AquilaHinge.partialSum bSeq t) (Set.Ioc 1 y) := by
            have hmeas_ps : AEStronglyMeasurable (KMSource.AquilaHinge.partialSum bSeq) (volume.restrict (Set.Ioc 1 y)) := by
              unfold KMSource.AquilaHinge.partialSum
              have hstep : ∀ n : ℕ, Measurable (fun t : ℝ => if n ≤ ⌊t⌋₊ then bSeq n else 0) :=
                fun n => measurable_const.ite (measurableSet_le measurable_const Nat.measurable_floor) measurable_const
              have heq : ∀ t ∈ Set.Ioc (1 : ℝ) y,
                  (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, bSeq n) =
                    ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, if n ≤ ⌊t⌋₊ then bSeq n else 0 := fun t ht => by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext n; simp only [Finset.mem_Icc, Finset.mem_filter, Nat.zero_le, true_and]
                exact ⟨fun h => ⟨h.trans (Nat.floor_mono ht.2), h⟩, fun h => h.2⟩
              exact (Finset.measurable_sum _ fun n _ => hstep n).aestronglyMeasurable.congr
                (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (heq t ht).symm)
            have hbd_ps : ∀ t ∈ Set.Ioc (1 : ℝ) y, ‖KMSource.AquilaHinge.partialSum bSeq t‖ ≤ |L| + C := fun t ht => by
              rw [Real.norm_eq_abs]
              have h1 := hS_bd t ht.1.le
              have h2 : t ^ (-(1 / 4 : ℝ)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by norm_num)
              have h3 : |KMSource.AquilaHinge.partialSum bSeq t| ≤ |KMSource.AquilaHinge.partialSum bSeq t - L| + |L| := by
                calc |KMSource.AquilaHinge.partialSum bSeq t| = |(KMSource.AquilaHinge.partialSum bSeq t - L) + L| := by ring_nf
                  _ ≤ |KMSource.AquilaHinge.partialSum bSeq t - L| + |L| := abs_add_le _ _
              nlinarith
            have hmeas_dg : AEStronglyMeasurable (deriv g) (volume.restrict (Set.Ioc 1 y)) :=
              (hint.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
            refine (IntegrableOn.of_bound (by simp) (hmeas_dg.mul hmeas_ps)
              ((s - 1) * (|L| + C)) ?_)
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [norm_mul, (hder t ht.1.le).deriv, Real.norm_eq_abs, abs_mul,
              abs_of_neg (by linarith : 1 - s < 0), abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
            have htp : t ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by linarith)
            exact mul_le_mul (by nlinarith) (hbd_ps t ht) (norm_nonneg _) (by positivity)
          have hint_L : IntegrableOn (fun t => deriv g t * L) (Set.Ioc 1 y) :=
            (hint.mono_set Set.Ioc_subset_Icc_self).mul_const L
          have hint_sub : IntegrableOn (fun t => deriv g t * (KMSource.AquilaHinge.partialSum bSeq t - L)) (Set.Ioc 1 y) :=
            (hint_b.sub hint_L).congr_fun (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
          rw [← integral_add hint_sub hint_L]
          exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
        have hbd_S : |∫ t in Set.Ioc 1 y, deriv g t * (KMSource.AquilaHinge.partialSum bSeq t - L)| ≤
            4 * C * (s - 1) := by
          have hmaj : IntegrableOn (fun t : ℝ => (s - 1) * C * t ^ (-(5 / 4 : ℝ))) (Set.Ioi 1) :=
            (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) (by norm_num)).const_mul _
          rw [← Real.norm_eq_abs]
          calc ‖∫ t in Set.Ioc 1 y, deriv g t * (KMSource.AquilaHinge.partialSum bSeq t - L)‖
              ≤ ∫ t in Set.Ioc 1 y, (s - 1) * C * t ^ (-(5 / 4 : ℝ)) := by
                refine norm_integral_le_of_norm_le (hmaj.mono_set (fun _ ht => ht.1)) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
                have ht1 : 1 ≤ t := ht.1.le
                have ht0 : 0 < t := by linarith
                rw [Real.norm_eq_abs, (hder t ht1).deriv, abs_mul, abs_mul,
                  abs_of_neg (by linarith : 1 - s < 0),
                  abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
                calc -(1 - s) * t ^ (-s) * |KMSource.AquilaHinge.partialSum bSeq t - L|
                    = (s - 1) * t ^ (-s) * |KMSource.AquilaHinge.partialSum bSeq t - L| := by ring
                  _ ≤ (s - 1) * t ^ (-s) * (C * t ^ (-(1 / 4 : ℝ))) :=
                      mul_le_mul_of_nonneg_left (hS_bd t ht1) (by positivity)
                  _ = (s - 1) * C * (t ^ (-s) * t ^ (-(1 / 4 : ℝ))) := by ring
                  _ ≤ (s - 1) * C * (t ^ (-1 : ℝ) * t ^ (-(1 / 4 : ℝ))) := by
                      gcongr
                  _ = (s - 1) * C * t ^ (-(5 / 4 : ℝ)) := by
                      rw [← Real.rpow_add ht0]; norm_num
            _ ≤ ∫ t in Set.Ioi 1, (s - 1) * C * t ^ (-(5 / 4 : ℝ)) :=
                setIntegral_mono_set hmaj
                  (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
                    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _))
                  (Filter.Eventually.of_forall fun _ ht => ht.1)
            _ = 4 * C * (s - 1) := by
                rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) (by norm_num)]
                norm_num; ring
        have hgy1 : g 1 = 1 := by simp [g]
        have hgy_le : g y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
        have hgy_nn : 0 ≤ g y := Real.rpow_nonneg (by linarith) _
        have heq_main :
            (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) - L =
            g y * (KMSource.AquilaHinge.partialSum bSeq y - L) -
            ∫ t in Set.Ioc 1 y, deriv g t * (KMSource.AquilaHinge.partialSum bSeq t - L) := by
          have hab' : (∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊y⌋₊, g n * bSeq n) =
              g y * KMSource.AquilaHinge.partialSum bSeq y - g 1 * KMSource.AquilaHinge.partialSum bSeq 1 -
              ∫ t in Set.Ioc 1 y, deriv g t * KMSource.AquilaHinge.partialSum bSeq t := hab
          rw [hsum_cut, hgy1, hb1, hS_split, hL_int] at hab'
          dsimp only [g] at hab' ⊢
          linarith
        rw [heq_main]
        calc |g y * (KMSource.AquilaHinge.partialSum bSeq y - L) -
              ∫ t in Set.Ioc 1 y, deriv g t * (KMSource.AquilaHinge.partialSum bSeq t - L)|
            ≤ |g y * (KMSource.AquilaHinge.partialSum bSeq y - L)| +
              |∫ t in Set.Ioc 1 y, deriv g t * (KMSource.AquilaHinge.partialSum bSeq t - L)| := abs_sub _ _
          _ ≤ 1 * (C * y ^ (-(1 / 4 : ℝ))) + 4 * C * (s - 1) := by
              rw [abs_mul, abs_of_nonneg hgy_nn]
              linarith [mul_le_mul hgy_le (hS_bd y hy) (abs_nonneg _) (by norm_num)]
          _ = C * y ^ (-(1 / 4 : ℝ)) + 4 * C * (s - 1) := by ring
      have htsum_lim : Tendsto (fun M : ℕ =>
          |(∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) - L|)
          atTop (nhds |(∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) - L|) := by
        have hp : Tendsto (fun M : ℕ =>
            ∑ n ∈ Finset.range (M + 1), (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s))
            atTop (nhds (∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s))) :=
          (hsum_s.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
        refine (hp.sub_const L).abs.congr fun M => ?_
        congr 2
        rw [show Finset.range (M + 1) = Finset.Icc 0 M by ext k; simp,
          Finset.Icc_eq_cons_Ioc (Nat.zero_le M), Finset.sum_cons]
        simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, zero_add]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      have hbound_lim : Tendsto (fun M : ℕ => C * (M : ℝ) ^ (-(1 / 4 : ℝ)) + 4 * C * (s - 1))
          atTop (nhds (4 * C * (s - 1))) := by
        have h0 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
        simpa using (h0.const_mul C).add_const (4 * C * (s - 1))
      refine le_of_tendsto_of_tendsto htsum_lim hbound_lim ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      have := hfin_eq (M : ℝ) (by exact_mod_cast hM)
      rwa [Nat.floor_natCast] at this
    have hL_abs : |L| ≤ (1 + 4 * C) * (s - 1) := by
      have := abs_sub_le L (∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-s)) 0
      simp only [sub_zero] at this
      rw [abs_sub_comm] at hdiff_L
      linarith
    have : (1 + 4 * C) * (s - 1) ≤ |L| / 2 := by
      have := mul_le_mul_of_nonneg_left hs_sm (by positivity : 0 ≤ 1 + 4 * C)
      have heq : (1 + 4 * C) * (|L| / (2 * (1 + 4 * C))) = |L| / 2 := by field_simp
      linarith
    linarith
  rwa [hL_zero] at hL_real

theorem mobius_totient_zero_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N X : ℕ, 1 ≤ N → 1 ≤ X →
      |∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime N),
        (ArithmeticFunction.moebius d : ℝ) / (d.totient : ℝ)| ≤
        C * (N : ℝ) ^ ε * (X : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  classical
  let δ := min ε (1 / 4)
  let β := 1 / 2 - δ
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ_le : δ ≤ ε := min_le_left _ _
  have hδ_q : δ ≤ 1 / 4 := min_le_right _ _
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 := by dsimp only [β]; linarith
  obtain ⟨C0, hC0, hM⟩ := mertens_bound δ hδ
  obtain ⟨D, hD, hW⟩ := KMSource.AquilaHinge.weightedCorrectionBound β ε hβ1 hε
  let K0 : ℝ := max 1 (C0 + C0 / β)
  have hK0 : 1 ≤ K0 := le_max_left _ _
  refine ⟨K0 * D, by positivity, fun N X hN hX => ?_⟩
  have hH_bd (y : ℝ) (hy : 1 ≤ y) : |KMSource.AquilaHinge.partialSum bSeq y| ≤ K0 * y ^ (-β) := by
    have hM' (t : ℝ) (ht : 1 ≤ t) :
        |KMSource.AquilaHinge.partialSum (fun n => (ArithmeticFunction.moebius n : ℝ)) t| ≤
          C0 * t ^ (1 - β) := by
      have heq : 1 - β = 1 / 2 + δ := by dsimp only [β]; ring
      rw [heq]; exact hM t ht
    have hinv := KMSource.AquilaHinge.inversePrefixBound (fun n => (ArithmeticFunction.moebius n : ℝ))
      β C0 hβ hC0.le hM' tendsto_partialSum_bSeq_zero y hy
    exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (by linarith) _))
  obtain ⟨hsumW, hW_le⟩ := hW N hN
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have hconv : (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime N),
      (ArithmeticFunction.moebius d : ℝ) / (d.totient : ℝ)) =
      ∑ j ∈ Finset.Icc 1 X, KMSource.AquilaHinge.correctionSequence N j *
        KMSource.AquilaHinge.partialSum bSeq ((X : ℝ) / (j : ℝ)) := by
    have h1 : (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime N),
        (ArithmeticFunction.moebius d : ℝ) / (d.totient : ℝ)) =
        ∑ d ∈ Finset.Icc 1 X, KMSource.AquilaHinge.sievedCoefficient N d := by
      rw [Finset.sum_filter]; rfl
    rw [h1]
    have h2 : ∀ d ∈ Finset.Icc 1 X, KMSource.AquilaHinge.sievedCoefficient N d =
        ∑ p ∈ d.divisorsAntidiagonal,
          KMSource.AquilaHinge.mobiusKernel p.1 * KMSource.AquilaHinge.correctionSequence N p.2 := fun d _ => by
      rw [← KMSource.AquilaHinge.correctionConvolution N, ArithmeticFunction.mul_apply]
    rw [Finset.sum_congr rfl h2]
    have h3 : (∑ d ∈ Finset.Icc 1 X, ∑ p ∈ d.divisorsAntidiagonal,
          KMSource.AquilaHinge.mobiusKernel p.1 * KMSource.AquilaHinge.correctionSequence N p.2) =
        ∑ j ∈ Finset.Icc 1 X, KMSource.AquilaHinge.correctionSequence N j *
          ∑ m ∈ Finset.Icc 1 (X / j), KMSource.AquilaHinge.mobiusKernel m := by
      have hL : (∑ d ∈ Finset.Icc 1 X, ∑ p ∈ d.divisorsAntidiagonal,
            KMSource.AquilaHinge.mobiusKernel p.1 * KMSource.AquilaHinge.correctionSequence N p.2) =
          ∑ p ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 ≤ X),
            KMSource.AquilaHinge.mobiusKernel p.1 * KMSource.AquilaHinge.correctionSequence N p.2 := by
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij' (fun x => x.2) (fun p => ⟨p.1 * p.2, p⟩) ?_ ?_ ?_ ?_ ?_
        · intro x hx
          have hd := Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).1
          have hpair := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2
          have h1p : 1 ≤ x.2.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hpair; omega
          have h2p : 1 ≤ x.2.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hpair; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨h1p, by nlinarith⟩, Finset.mem_Icc.mpr ⟨h2p, by nlinarith⟩⟩,
            by rw [hpair.1]; exact hd.2⟩
        · intro p hp
          have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have hle := (Finset.mem_filter.mp hp).2
          have h1p := (Finset.mem_Icc.mp hpr.1).1
          have h2p := (Finset.mem_Icc.mp hpr.2).1
          exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hle⟩,
            Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by nlinarith⟩⟩
        · intro x hx
          have hpair := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2
          exact Sigma.ext hpair.1 (heq_of_eq rfl)
        · intro _ _; rfl
        · intro _ _; rfl
      rw [hL, Finset.sum_filter]
      have hR : (∑ j ∈ Finset.Icc 1 X, KMSource.AquilaHinge.correctionSequence N j *
            ∑ m ∈ Finset.Icc 1 (X / j), KMSource.AquilaHinge.mobiusKernel m) =
          ∑ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X,
            if p.1 * p.2 ≤ X then
              KMSource.AquilaHinge.mobiusKernel p.1 * KMSource.AquilaHinge.correctionSequence N p.2
            else 0 := by
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [Finset.mul_sum]
        have hf : (Finset.Icc 1 X).filter (fun m => m * j ≤ X) = Finset.Icc 1 (X / j) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hm1, _⟩, hle⟩; exact ⟨hm1, (Nat.le_div_iff_mul_le hj1).mpr hle⟩
          · rintro ⟨hm1, hle⟩
            have hmj := (Nat.le_div_iff_mul_le hj1).mp hle
            exact ⟨⟨hm1, by nlinarith⟩, hmj⟩
        rw [← Finset.sum_filter, hf]
        refine Finset.sum_congr rfl fun m _ => mul_comm _ _
      exact hR.symm
    rw [h3]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hfl : ⌊(X : ℝ) / (j : ℝ)⌋₊ = X / j := by
      rw [Nat.floor_div_natCast, Nat.floor_natCast]
    unfold KMSource.AquilaHinge.partialSum
    rw [hfl, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    simp only [bSeq, ArithmeticFunction.map_zero, Int.cast_zero, zero_div, zero_add]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hconv]
  calc |∑ j ∈ Finset.Icc 1 X, KMSource.AquilaHinge.correctionSequence N j *
          KMSource.AquilaHinge.partialSum bSeq ((X : ℝ) / (j : ℝ))|
      ≤ ∑ j ∈ Finset.Icc 1 X, |KMSource.AquilaHinge.correctionSequence N j| *
          |KMSource.AquilaHinge.partialSum bSeq ((X : ℝ) / (j : ℝ))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 X, |KMSource.AquilaHinge.correctionSequence N j| *
          (K0 * ((X : ℝ) / (j : ℝ)) ^ (-β)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hjX : (j : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
        have harg : 1 ≤ (X : ℝ) / (j : ℝ) := (le_div_iff₀ (by linarith)).mpr (by linarith)
        exact mul_le_mul_of_nonneg_left (hH_bd _ harg) (abs_nonneg _)
    _ = K0 * (X : ℝ) ^ (-β) * ∑ j ∈ Finset.Icc 1 X, KMSource.AquilaHinge.weightedCorrection N β j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        rw [Real.div_rpow hX0.le hj0.le, Real.rpow_neg hj0.le, div_inv_eq_mul]
        unfold KMSource.AquilaHinge.weightedCorrection
        ring
    _ ≤ K0 * (X : ℝ) ^ (-β) * (∑' j : ℕ, KMSource.AquilaHinge.weightedCorrection N β j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsumW.sum_le_tsum _ (fun j _ => mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg j) _))
    _ ≤ K0 * (X : ℝ) ^ (-β) * (D * (N : ℝ) ^ ε) := by
        exact mul_le_mul_of_nonneg_left hW_le (by positivity)
    _ ≤ K0 * D * (N : ℝ) ^ ε * (X : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
        have hpow : (X : ℝ) ^ (-β) ≤ (X : ℝ) ^ (-(1 / 2 : ℝ) + ε) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [β]; linarith)
        calc K0 * (X : ℝ) ^ (-β) * (D * (N : ℝ) ^ ε)
            = K0 * D * (N : ℝ) ^ ε * (X : ℝ) ^ (-β) := by ring
          _ ≤ K0 * D * (N : ℝ) ^ ε * (X : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by gcongr

theorem singular_lower (n : ℕ) :
    (5 / 4 : ℝ) * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
      2 * (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hprod_nn : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  suffices hC2 : (5 / 8 : ℝ) ≤
      ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1 by
    calc (5 / 4 : ℝ) * _ = 2 * (5 / 8 : ℝ) * _ := by ring
      _ ≤ 2 * _ * _ := by gcongr
  let f : Nat.Primes → ℝ := fun p => if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
  have hf_sum : Summable (fun p : Nat.Primes => f p - 1) := by
    have hdom : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
    have hsub : Summable (fun p : Nat.Primes => (((p.1 - 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have hinj : Function.Injective (fun p : Nat.Primes => p.1 - 1) := by
        intro a b h
        have ha := a.2.two_le; have hb := b.2.two_le
        change a.1 - 1 = b.1 - 1 at h
        exact Subtype.ext (by omega)
      exact hdom.comp_injective hinj
    refine Summable.of_norm_bounded hsub fun p => ?_
    rw [Real.norm_eq_abs]
    by_cases hp : 2 < p.1
    · simp only [f, ite_eq_left hp, sub_sub_cancel_left, abs_neg]
      rw [abs_of_nonneg (by positivity), one_div, Nat.cast_sub (by omega : 1 ≤ p.1), Nat.cast_one]
    · simp only [f, ite_eq_right hp, sub_self, abs_zero]
      positivity
  have hmult : Multipliable f := by
    convert Real.multipliable_one_add_of_summable hf_sum using 1
    ext p; ring
  have hfin (S : Finset Nat.Primes) : (5 / 8 : ℝ) ≤ ∏ p ∈ S, f p := by
    let p3 : Nat.Primes := ⟨3, by decide⟩
    let T := S.erase p3
    have hT_ge : (5 / 6 : ℝ) ≤ ∏ p ∈ T, f p := by
      have hweier (A : Finset Nat.Primes) (hA : ∀ p ∈ A, 0 ≤ 1 - f p ∧ 1 - f p ≤ 1) :
          1 - ∑ p ∈ A, (1 - f p) ≤ ∏ p ∈ A, f p := by
        classical
        induction A using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha]
          have ha_bd := hA a (Finset.mem_insert_self a s)
          have ih' := ih (fun p hp => hA p (Finset.mem_insert_of_mem hp))
          have hsum_nn : 0 ≤ ∑ p ∈ s, (1 - f p) :=
            Finset.sum_nonneg fun p hp => (hA p (Finset.mem_insert_of_mem hp)).1
          have hfa_nn : 0 ≤ f a := by linarith
          calc 1 - ((1 - f a) + ∑ p ∈ s, (1 - f p))
              ≤ f a * (1 - ∑ p ∈ s, (1 - f p)) := by nlinarith
            _ ≤ f a * ∏ p ∈ s, f p := mul_le_mul_of_nonneg_left ih' hfa_nn
      have hT_ok : ∀ p ∈ T, 0 ≤ 1 - f p ∧ 1 - f p ≤ 1 := fun p _ => by
        by_cases hp : 2 < p.1
        · have h3 : (3 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp
          simp only [f, ite_eq_left hp, sub_sub_cancel]
          exact ⟨div_nonneg zero_le_one (sq_nonneg _), by
            rw [div_le_one (by nlinarith)]; nlinarith⟩
        · simp [f, hp]
      have hsum_le : ∑ p ∈ T, (1 - f p) ≤ 1 / 6 := by
        let M := T.sup (fun p => p.1) + 2
        let K := (Finset.Icc 2 M).image (fun k => 2 * k + 1)
        have hsub : (T.filter (fun p => 4 < p.1)).image Subtype.val ⊆ K := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          have hgt : 4 < p.1 := (Finset.mem_filter.mp hp).2
          have hodd : p.1 % 2 = 1 := (p.2.eq_two_or_odd).resolve_left (by omega)
          have hle : p.1 ≤ T.sup (fun p => p.1) :=
            Finset.le_sup (f := fun p : Nat.Primes => p.1) (Finset.mem_filter.mp hp).1
          exact Finset.mem_image.mpr ⟨p.1 / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        have heq_f : ∑ p ∈ T, (1 - f p) =
            ∑ x ∈ (T.filter (fun p => 4 < p.1)).image Subtype.val,
              1 / ((x : ℝ) - 1) ^ 2 := by
          have hinj_v : Set.InjOn (fun p : Nat.Primes => p.1)
              ((T.filter (fun p : Nat.Primes => 4 < p.1)) : Set Nat.Primes) :=
            fun _ _ _ _ h => Subtype.ext h
          have hsum_im := Finset.sum_image (g := fun p : Nat.Primes => p.1)
            (f := fun x : ℕ => 1 / ((x : ℝ) - 1) ^ 2) hinj_v
          exact (by
            have him : (T.filter (fun p => 4 < p.1)).image Subtype.val =
                (T.filter (fun p => 4 < p.1)).image (fun p : Nat.Primes => p.1) := rfl
            rw [him, hsum_im, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hne3 : p.1 ≠ 3 := fun e => (Finset.mem_erase.mp hp).1 (Subtype.ext e)
            by_cases h4 : 4 < p.1
            · simp [f, h4, show 2 < p.1 by omega]
            · have h2 : p.1 = 2 := by
                have := p.2.two_le; by_contra hne
                have : p.1 = 4 := by omega
                exact (by decide : ¬ Nat.Prime 4) (this ▸ p.2)
              simp [f, h2])
        rw [heq_f]
        have htel (m : ℕ) : ∑ k ∈ Finset.Icc 2 (m + 1),
            (1 / (2 * (2 * (k : ℝ) - 1)) - 1 / (2 * (2 * (k : ℝ) + 1))) =
            1 / 6 - 1 / (2 * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
          induction m with
          | zero => simp; norm_num
          | succ m ih =>
            rw [show m + 1 + 1 = (m + 1) + 1 by omega,
              Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2), ih]
            push_cast; ring
        calc ∑ x ∈ (T.filter (fun p => 4 < p.1)).image Subtype.val, 1 / ((x : ℝ) - 1) ^ 2
            ≤ ∑ x ∈ K, 1 / ((x : ℝ) - 1) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Finset.Icc 2 M, 1 / (2 * (k : ℝ)) ^ 2 := by
              rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
              refine Finset.sum_congr rfl fun k _ => by push_cast; ring
          _ ≤ ∑ k ∈ Finset.Icc 2 M,
                (1 / (2 * (2 * (k : ℝ) - 1)) - 1 / (2 * (2 * (k : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              have hdiff : 1 / (2 * (2 * (k : ℝ) - 1)) - 1 / (2 * (2 * (k : ℝ) + 1)) =
                  1 / ((2 * (k : ℝ)) ^ 2 - 1) := by
                have h1 : 2 * (2 * (k : ℝ) - 1) ≠ 0 := by linarith
                have h2 : 2 * (2 * (k : ℝ) + 1) ≠ 0 := by linarith
                have h3 : (2 * (k : ℝ)) ^ 2 - 1 ≠ 0 := by nlinarith
                calc 1 / (2 * (2 * (k : ℝ) - 1)) - 1 / (2 * (2 * (k : ℝ) + 1))
                    = (1 * (2 * (2 * (k : ℝ) + 1)) - 2 * (2 * (k : ℝ) - 1) * 1) /
                        (2 * (2 * (k : ℝ) - 1) * (2 * (2 * (k : ℝ) + 1))) :=
                      div_sub_div 1 1 h1 h2
                  _ = (2 * 2) / (2 * 2 * ((2 * (k : ℝ)) ^ 2 - 1)) := by ring
                  _ = 1 / ((2 * (k : ℝ)) ^ 2 - 1) := by
                      rw [show (2 : ℝ) * 2 = 4 by norm_num,
                        show (4 : ℝ) / (4 * ((2 * (k : ℝ)) ^ 2 - 1)) =
                          (4 * 1) / (4 * ((2 * (k : ℝ)) ^ 2 - 1)) by ring,
                        mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
              rw [hdiff]
              exact one_div_le_one_div_of_le (by nlinarith) (by linarith)
          _ = 1 / 6 - 1 / (2 * (2 * ((M : ℕ) : ℝ) + 1)) := by
              have hM' : M = (M - 1) + 1 := by omega
              rw [hM', htel (M - 1)]
          _ ≤ 1 / 6 := by
              have : 0 ≤ 1 / (2 * (2 * ((M : ℕ) : ℝ) + 1)) := by positivity
              linarith
      linarith [hweier T hT_ok]
    by_cases h3 : p3 ∈ S
    · rw [← Finset.mul_prod_erase S f h3]
      have hf3 : f p3 = 3 / 4 := by norm_num [f, p3]
      rw [hf3]; linarith
    · have hTeq : T = S := Finset.erase_eq_of_notMem h3
      rw [hTeq] at hT_ge; linarith
  exact ge_of_tendsto hmult.hasProd (Filter.Eventually.of_forall hfin)


theorem hinge_power_saving :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (z : ℝ), 4 ≤ N → Even N → (1 / 100 : ℝ) ≤ z →
        z ≤ (4999 / 10000 : ℝ) →
        |(∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ z⌋₊).filter (fun d => d.Coprime N),
          (ArithmeticFunction.moebius d : ℝ) / (d.totient : ℝ) *
            (z * Real.log (N : ℝ) - Real.log (d : ℝ))) -
          (2 * (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1) *
            ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))| ≤
          C * (N : ℝ) ^ (-z / 2 + ε) := by
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
  let β : ℝ := 1 / 2 - δ
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 / 2 := by dsimp only [β]; linarith
  have hβ1' : β < 1 := by linarith
  obtain ⟨K, hK1, hbase⟩ := KMSource.AquilaHinge.baseFromMertens
    (fun ε' hε' => by
      obtain ⟨C, hC, hM⟩ :=
        AnalyticNumberTheory.RiemannZeta.mertensM_isBigO_of_riemannHypothesisProp
          (AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr
            riemannHypothesis) ε' hε'
      refine ⟨C, hC, fun x hx => ?_⟩
      simpa only [AnalyticNumberTheory.RiemannZeta.mertensM, Int.cast_sum] using hM x hx)
    (KMSource.GoldbachGrahamMoebius.hc_moebius_aux_axer
      KMSource.GoldbachGrahamMoebius.hc_moebius_aux_mu_littleO)
    KMSource.GoldbachMoebiusLog.tendsto_logMoebiusSum_one
    β hβ0 hβ1
  obtain ⟨D, hDpos, hW⟩ := KMSource.AquilaHinge.weightedCorrectionBound β (ε / 2) hβ1' (by linarith)
  refine ⟨K * D, mul_pos (by linarith) hDpos, fun N z hN hEven hz_lo hz_hi => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hz0 : 0 < z := by linarith
  have hz1 : z < 1 := by linarith
  have hcut := KM.hinge_cut hN hz0.le hz1
  have hest := KM.est hβ0.le hβ1' hK1 hbase hN hEven hz0 hz1
  have hW' := (hW N (by omega)).2
  rw [← hcut]
  change |KM.hinge N z - KMSource.AquilaHinge.singular N| ≤ _
  calc |KM.hinge N z - KMSource.AquilaHinge.singular N|
      ≤ K * ((N : ℝ) ^ z) ^ (-β) * (∑' n : ℕ, KMSource.AquilaHinge.weightedCorrection N β n) := hest
    _ ≤ K * ((N : ℝ) ^ z) ^ (-β) * (D * (N : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hW' (by positivity)
    _ = K * D * ((N : ℝ) ^ (z * (-β)) * (N : ℝ) ^ (ε / 2)) := by
        rw [← Real.rpow_mul hN0.le]; ring
    _ = K * D * (N : ℝ) ^ (z * (-β) + ε / 2) := by
        rw [← Real.rpow_add hN0]
    _ ≤ K * D * (N : ℝ) ^ (-z / 2 + ε) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
        have hzd : z * δ ≤ δ := by
          calc z * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hz1.le hδ0.le
            _ = δ := one_mul δ
        dsimp only [β]; linarith

end Mv01Mobius
