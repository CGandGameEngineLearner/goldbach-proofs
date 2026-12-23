import Mathlib
import Conjectures.TriangleLogSaving.Fb10.Defs
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryMinorArcs

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

/-- Weighted prime exponential sum on `Ioc a b`. -/
def SLam (a b : ℕ) (α : ℝ) : ℂ :=
  ∑ q ∈ Ioc a b, (Λ q : ℂ) * e (α * (q : ℝ))

/-- Exponential sum for a real weight `f` on `Ioc c d`. -/
def expFn (c d : ℕ) (f : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ x ∈ Ioc c d, (f x : ℂ) * e (α * (x : ℝ))

/-- Circle-method major/minor arc cutoffs: `P = Y^(1/25)`, `Q = Y^(23/25)`. -/
def arcP (Y : ℕ) : ℝ := (Y : ℝ) ^ (1 / 25 : ℝ)
def arcQ (Y : ℕ) : ℝ := (Y : ℝ) ^ (23 / 25 : ℝ)

/-- Major-arc contribution to `wConv`. -/
def majorConv (Y a b c d : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℂ :=
  (1 / (Real.log (Y : ℝ) : ℂ)) *
    ∫ α in majorArcs (arcP Y) (arcQ Y), (SLam a b α * expFn c d f α) * e (-α * (n : ℝ))

/-- Minor-arc contribution to `wConv`. -/
def minorConv (Y a b c d : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℂ :=
  (1 / (Real.log (Y : ℝ) : ℂ)) *
    ∫ α in minorArcs (arcP Y) (arcQ Y), (SLam a b α * expFn c d f α) * e (-α * (n : ℝ))

lemma continuous_SLam (a b : ℕ) : Continuous (SLam a b) := by
  unfold SLam
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const))

lemma continuous_expFn (c d : ℕ) (f : ℕ → ℝ) : Continuous (expFn c d f) := by
  unfold expFn
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const))

lemma periodic_expFn (c d : ℕ) (f : ℕ → ℝ) : Function.Periodic (expFn c d f) 1 := by
  intro α
  unfold expFn
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := e_periodic_mul_nat x α
  dsimp only at h
  rw [h]

lemma arcP_ge_one {Y : ℕ} (hY : 1 ≤ Y) : 1 ≤ arcP Y := by
  unfold arcP
  exact Real.one_le_rpow (by exact_mod_cast hY) (by norm_num)

lemma two_mul_arcP_le_arcQ {Y : ℕ} (hY : 16 ≤ Y) : 2 * arcP Y ≤ arcQ Y := by
  unfold arcP arcQ
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have h2_le : (2 : ℝ) ≤ (Y : ℝ) ^ (22 / 25 : ℝ) := by
    have h1 : (2 : ℝ) ^ (25 : ℕ) ≤ (Y : ℝ) ^ (22 : ℕ) := by
      have h16 : (16 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      have hpow : (16 : ℝ) ^ (22 : ℕ) ≤ (Y : ℝ) ^ (22 : ℕ) := pow_le_pow_left₀ (by norm_num) h16 22
      have hnum : (2 : ℝ) ^ (25 : ℕ) ≤ (16 : ℝ) ^ (22 : ℕ) := by norm_num
      exact hnum.trans hpow
    have hr := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 25)
    rwa [← Real.rpow_natCast (2 : ℝ) 25, ← Real.rpow_mul (by norm_num),
      show ((25 : ℕ) : ℝ) * (1 / 25 : ℝ) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (Y : ℝ) 22, ← Real.rpow_mul hY_pos.le,
      show ((22 : ℕ) : ℝ) * (1 / 25 : ℝ) = 22 / 25 by norm_num] at hr
  calc 2 * (Y : ℝ) ^ (1 / 25 : ℝ)
      ≤ (Y : ℝ) ^ (22 / 25 : ℝ) * (Y : ℝ) ^ (1 / 25 : ℝ) := by gcongr
    _ = (Y : ℝ) ^ ((22 / 25 : ℝ) + 1 / 25) := (Real.rpow_add hY_pos _ _).symm
    _ = (Y : ℝ) ^ (23 / 25 : ℝ) := by norm_num

/-- Fourier orthogonality: `wConv` equals an interval integral over any unit interval. -/
lemma wConv_eq_integral {Y a b c d n : ℕ} (hc : 1 ≤ c) (f : ℕ → ℝ) (α₀ : ℝ) :
    (wConv Y a b c d f n : ℂ) =
      (1 / (Real.log (Y : ℝ) : ℂ)) *
        ∫ α in α₀..(α₀ + 1), (SLam a b α * expFn c d f α) * e (-α * (n : ℝ)) := by
  have hexpand : ∀ α : ℝ,
      (SLam a b α * expFn c d f α) * e (-α * (n : ℝ)) =
        ∑ q ∈ Ioc a b, ∑ x ∈ Ioc c d,
          ((Λ q : ℂ) * (f x : ℂ)) * (e (α * ((q + x : ℕ) : ℝ)) * e (-α * (n : ℝ))) := by
    intro α
    unfold SLam expFn
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : e (α * (q : ℝ)) * e (α * (x : ℝ)) = e (α * ((q + x : ℕ) : ℝ)) := by
      rw [← e_add]; congr 1; push_cast; ring
    calc (Λ q : ℂ) * e (α * (q : ℝ)) * ((f x : ℂ) * e (α * (x : ℝ))) * e (-α * (n : ℝ))
        = (Λ q : ℂ) * (f x : ℂ) * ((e (α * (q : ℝ)) * e (α * (x : ℝ))) * e (-α * (n : ℝ))) := by ring
      _ = _ := by rw [he]
  have hcont_term : ∀ q x : ℕ, Continuous fun α : ℝ =>
      ((Λ q : ℂ) * (f x : ℂ)) * (e (α * ((q + x : ℕ) : ℝ)) * e (-α * (n : ℝ))) := fun q x =>
    continuous_const.mul
      ((continuous_e.comp (continuous_id.mul continuous_const)).mul
        (continuous_e.comp (continuous_neg.mul continuous_const)))
  have hint_sum : ∫ α in α₀..(α₀ + 1), (SLam a b α * expFn c d f α) * e (-α * (n : ℝ)) =
      ∑ q ∈ Ioc a b, (Λ q : ℂ) * (if n - q ∈ Ioc c d then (f (n - q) : ℂ) else 0) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum (fun q _ =>
      (continuous_finsetSum _ fun x _ => hcont_term q x).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun x _ => (hcont_term q x).intervalIntegrable _ _)]
    have hinner : ∑ x ∈ Ioc c d,
        ∫ α in α₀..(α₀ + 1),
          ((Λ q : ℂ) * (f x : ℂ)) * (e (α * ((q + x : ℕ) : ℝ)) * e (-α * (n : ℝ))) =
        (Λ q : ℂ) * ∑ x ∈ Ioc c d, (f x : ℂ) * (if q + x = n then (1 : ℂ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral_e_mul_nat_sub_shift]
      ring
    rw [hinner]
    congr 1
    by_cases hmem : n - q ∈ Ioc c d
    · have hqlt : q < n := by have := (mem_Ioc.mp hmem).1; omega
      have heq : ∑ x ∈ Ioc c d, (f x : ℂ) * (if q + x = n then (1 : ℂ) else 0) =
          ∑ x ∈ Ioc c d, if x = n - q then (f x : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : q + x = n ↔ x = n - q := by omega
        by_cases h : x = n - q
        · simp [h, show q + (n - q) = n by omega]
        · simp [mt hiff.mp h, h]
      rw [heq, Finset.sum_ite_eq' _ _ (fun x => (f x : ℂ)), ite_eq_left hmem]
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : q + x ≠ n := by
        intro heq; apply hmem
        have : n - q = x := by omega
        rwa [this]
      simp [hne]
  unfold wConv
  push_cast
  rw [hint_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hmem : n - q ∈ Ioc c d <;> simp [hmem]

/-- Decomposition of `wConv` into major-arc and minor-arc integrals. -/
lemma wConv_eq_majorConv_add_minorConv {Y a b c d n : ℕ} (hY : 16 ≤ Y) (hc : 1 ≤ c)
    (f : ℕ → ℝ) :
    (wConv Y a b c d f n : ℂ) = majorConv Y a b c d f n + minorConv Y a b c d f n := by
  set P := arcP Y
  set Q := arcQ Y
  have hP1 : 1 ≤ P := arcP_ge_one (by omega)
  have hPQ : 2 * P ≤ Q := two_mul_arcP_le_arcQ hY
  set α₀ : ℝ := -(1 / Q)
  rw [wConv_eq_integral hc f α₀]
  unfold majorConv minorConv
  rw [← mul_add]
  congr 1
  let G : ℝ → ℂ := fun α => (SLam a b α * expFn c d f α) * e (-α * (n : ℝ))
  have hG_cont : Continuous G :=
    ((continuous_SLam a b).mul (continuous_expFn c d f)).mul
      (continuous_e.comp (continuous_neg.mul continuous_const))
  have hsub_maj : majorArcs P Q ⊆ Set.Icc α₀ (1 - 1 / Q) := majorArcs_subset_Icc hP1 hPQ
  have hsub_min : minorArcs P Q ⊆ Set.Icc α₀ (1 - 1 / Q) := minorArcs_subset_Icc P Q
  have hInt_all : IntegrableOn G (Set.Icc α₀ (1 - 1 / Q)) := hG_cont.continuousOn.integrableOn_Icc
  have heq_end : α₀ + 1 = 1 - 1 / Q := by dsimp [α₀]; ring
  rw [intervalIntegral.integral_of_le (by linarith : α₀ ≤ α₀ + 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, heq_end,
    ← majorArcs_union_minorArcs hP1 hPQ,
    MeasureTheory.setIntegral_union (disjoint_majorArcs_minorArcs P Q)
      (measurableSet_minorArcs P Q)
      (hInt_all.mono_set hsub_maj)
      (hInt_all.mono_set hsub_min)]

/-- `SLam a b α = primeExpSum b α - primeExpSum a α`. -/
lemma SLam_eq_sub_primeExpSum {a b : ℕ} (hab : a ≤ b) (α : ℝ) :
    SLam a b α = primeExpSum (b : ℝ) α - primeExpSum (a : ℝ) α := by
  have hpe : ∀ k : ℕ, primeExpSum (k : ℝ) α = ∑ n ∈ Icc 1 k, (Λ n : ℂ) * e (α * (n : ℝ)) := by
    intro k; unfold primeExpSum expSum; rw [Nat.floor_natCast]
  rw [hpe b, hpe a]
  unfold SLam
  have hu : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 a) (Ioc a b) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [mem_Icc] at h1; simp only [mem_Ioc] at h2; omega
  rw [hu, Finset.sum_union hd]
  ring

/-- Vaughan minor-arc bound on `SLam a b α` for `P = Y^(1/25)`, `Q = Y^(23/25)`. -/
lemma norm_SLam_le_on_minorArcs {Y a b : ℕ} (hY : 16 ≤ Y) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ Y)
    {α : ℝ} (hα : α ∈ minorArcs (arcP Y) (arcQ Y)) :
    ‖SLam a b α‖ ≤ 60000 * (Y : ℝ) ^ (49 / 50 : ℝ) * (Real.log (Y : ℝ)) ^ 4 := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hP1 : 1 ≤ arcP Y := arcP_ge_one (by omega)
  have hPQ : 2 * arcP Y ≤ arcQ Y := two_mul_arcP_le_arcQ hY
  have hsingle : ∀ k : ℕ, 2 ≤ k → k ≤ Y →
      ‖primeExpSum (k : ℝ) α‖ ≤ 30000 * (Y : ℝ) ^ (49 / 50 : ℝ) * (Real.log (Y : ℝ)) ^ 4 := by
    intro k hk2 hkY
    have hmin := norm_primeExpSum_le_on_minorArcs (show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2) hP1 hPQ hα
    have hkR : (k : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hkY
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hlog_le : Real.log (k : ℝ) ≤ Real.log (Y : ℝ) := Real.log_le_log hk_pos hkR
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    have ht1 : (k : ℝ) * (arcP Y) ^ (-(1 / 2 : ℝ)) ≤ (Y : ℝ) ^ (49 / 50 : ℝ) := by
      unfold arcP
      rw [← Real.rpow_mul hY_pos.le]
      calc (k : ℝ) * (Y : ℝ) ^ ((1 / 25 : ℝ) * -(1 / 2 : ℝ))
          ≤ (Y : ℝ) * (Y : ℝ) ^ (-(1 / 50 : ℝ)) := by
            gcongr; norm_num
        _ = (Y : ℝ) ^ (1 : ℝ) * (Y : ℝ) ^ (-(1 / 50 : ℝ)) := by rw [Real.rpow_one]
        _ = (Y : ℝ) ^ ((1 : ℝ) + -(1 / 50 : ℝ)) := (Real.rpow_add hY_pos _ _).symm
        _ = (Y : ℝ) ^ (49 / 50 : ℝ) := by norm_num
    have ht2 : (k : ℝ) ^ (4 / 5 : ℝ) ≤ (Y : ℝ) ^ (49 / 50 : ℝ) := by
      calc (k : ℝ) ^ (4 / 5 : ℝ) ≤ (Y : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_le_rpow hk_pos.le hkR (by norm_num)
        _ ≤ (Y : ℝ) ^ (49 / 50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have ht3 : (k : ℝ) ^ (1 / 2 : ℝ) * (arcQ Y) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) ^ (49 / 50 : ℝ) := by
      unfold arcQ
      rw [← Real.rpow_mul hY_pos.le]
      calc (k : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ ((23 / 25 : ℝ) * (1 / 2 : ℝ))
          ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (23 / 50 : ℝ) := by
            have : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hk_pos.le hkR (by norm_num)
            have heq : (23 / 25 : ℝ) * (1 / 2 : ℝ) = 23 / 50 := by norm_num
            rw [heq]; gcongr
        _ = (Y : ℝ) ^ ((1 / 2 : ℝ) + 23 / 50) := (Real.rpow_add hY_pos _ _).symm
        _ = (Y : ℝ) ^ (48 / 50 : ℝ) := by norm_num
        _ ≤ (Y : ℝ) ^ (49 / 50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hlog4 : (Real.log (k : ℝ)) ^ 4 ≤ (Real.log (Y : ℝ)) ^ 4 := pow_le_pow_left₀ hlog_nn hlog_le 4
    calc ‖primeExpSum (k : ℝ) α‖
        ≤ 10000 * ((k : ℝ) * (arcP Y) ^ (-(1 / 2 : ℝ)) + (k : ℝ) ^ (4 / 5 : ℝ) +
            (k : ℝ) ^ (1 / 2 : ℝ) * (arcQ Y) ^ (1 / 2 : ℝ)) * (Real.log (k : ℝ)) ^ 4 := hmin
      _ ≤ 10000 * ((Y : ℝ) ^ (49 / 50 : ℝ) + (Y : ℝ) ^ (49 / 50 : ℝ) + (Y : ℝ) ^ (49 / 50 : ℝ)) *
            (Real.log (Y : ℝ)) ^ 4 := by gcongr
      _ = 30000 * (Y : ℝ) ^ (49 / 50 : ℝ) * (Real.log (Y : ℝ)) ^ 4 := by ring
  rw [SLam_eq_sub_primeExpSum hab]
  calc ‖primeExpSum (b : ℝ) α - primeExpSum (a : ℝ) α‖
      ≤ ‖primeExpSum (b : ℝ) α‖ + ‖primeExpSum (a : ℝ) α‖ := norm_sub_le _ _
    _ ≤ 30000 * (Y : ℝ) ^ (49 / 50 : ℝ) * (Real.log (Y : ℝ)) ^ 4 +
        30000 * (Y : ℝ) ^ (49 / 50 : ℝ) * (Real.log (Y : ℝ)) ^ 4 := by
        exact add_le_add (hsingle b (ha.trans hab) hb) (hsingle a ha (hab.trans hb))
    _ = 60000 * (Y : ℝ) ^ (49 / 50 : ℝ) * (Real.log (Y : ℝ)) ^ 4 := by ring

/-- Parseval L² bound on `minorConv` for any bounded right-hand-side weight `f`. -/
theorem sum_sq_minorConv_le {Y a b c d : ℕ} (hY : 16 ≤ Y) (ha : 2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Y) (hd : d ≤ Y) (f : ℕ → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hf : ∀ x ∈ Ioc c d, |f x| ≤ B) (S : Finset ℕ) :
    ∑ n ∈ S, ‖minorConv Y a b c d f n‖ ^ 2 ≤
      (60000 * B) ^ 2 * (Y : ℝ) ^ (74 / 25 : ℝ) * (Real.log (Y : ℝ)) ^ 6 := by
  set P := arcP Y
  set Q := arcQ Y
  set α₀ : ℝ := -(1 / Q)
  set U := minorArcs P Q
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hU : MeasurableSet U := measurableSet_minorArcs P Q
  have hsub : U ⊆ Set.Icc α₀ (α₀ + 1) := by
    simpa only [α₀, sub_eq_neg_add] using minorArcs_subset_Icc P Q
  let F : ℝ → ℂ := U.indicator fun α => SLam a b α * expFn c d f α
  have hSF_cont : Continuous (fun α => SLam a b α * expFn c d f α) :=
    (continuous_SLam a b).mul (continuous_expFn c d f)
  have hF_lp : MemLp F 2 (volume.restrict (Set.Ioc α₀ (α₀ + 1))) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image hSF_cont.norm).isBounded.subset_closedBall (0 : ℝ)
    refine MemLp.of_bound (hSF_cont.measurable.indicator hU).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    by_cases hu : α ∈ U
    · simp only [F, Set.indicator_of_mem hu]
      have hmem : ‖SLam a b α * expFn c d f α‖ ∈
          (fun t => ‖SLam a b t * expFn c d f t‖) '' Set.Icc α₀ (α₀ + 1) :=
        ⟨α, Set.Ioc_subset_Icc_self hα, rfl⟩
      have := hM hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this
    · simp only [F, Set.indicator_of_notMem hu, norm_zero]
      have hmem : ‖SLam a b α₀ * expFn c d f α₀‖ ∈
          (fun t => ‖SLam a b t * expFn c d f t‖) '' Set.Icc α₀ (α₀ + 1) :=
        ⟨α₀, Set.left_mem_Icc.mpr (by linarith), rfl⟩
      have := hM hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at this
      exact (norm_nonneg _).trans this
  have hrew_n : ∀ n : ℕ, ‖minorConv Y a b c d f n‖ ^ 2 =
      (1 / (Real.log (Y : ℝ)) ^ 2) * ‖∫ α in α₀..(α₀ + 1), F α * e (-α * (n : ℝ))‖ ^ 2 := by
    intro n
    unfold minorConv
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hlogY_pos.le,
      mul_pow, one_div_pow]
    congr 2
    rw [intervalIntegral.integral_of_le (by linarith : α₀ ≤ α₀ + 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hfun : (fun α => F α * e (-α * (n : ℝ))) =
        U.indicator (fun α => (SLam a b α * expFn c d f α) * e (-α * (n : ℝ))) := by
      ext α; by_cases hu : α ∈ U <;> simp [F, hu]
    rw [hfun, MeasureTheory.setIntegral_indicator hU, Set.inter_eq_right.mpr hsub]
  simp_rw [hrew_n]
  rw [← Finset.mul_sum]
  have hparseval := sum_sq_integral_e_neg_le F α₀ hF_lp S
  set M_sup : ℝ := 60000 * (Y : ℝ) ^ (49 / 50 : ℝ) * (Real.log (Y : ℝ)) ^ 4
  have hnorm_F : ∀ α : ℝ, ‖F α‖ ^ 2 ≤ M_sup ^ 2 * ‖expFn c d f α‖ ^ 2 := by
    intro α
    by_cases hu : α ∈ U
    · simp only [F, Set.indicator_of_mem hu, norm_mul, mul_pow]
      gcongr
      exact norm_SLam_le_on_minorArcs hY ha hab hb hu
    · simp only [F, Set.indicator_of_notMem hu, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
  have hInt1 : IntervalIntegrable (fun α => ‖F α‖ ^ 2) volume α₀ (α₀ + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hF_lp.integrable_norm_pow (by norm_num)
  have hInt2 : IntervalIntegrable (fun α => M_sup ^ 2 * ‖expFn c d f α‖ ^ 2) volume α₀ (α₀ + 1) :=
    (continuous_const.mul ((continuous_expFn c d f).norm.pow 2)).intervalIntegrable _ _
  have hL2_expFn : ∫ α in (0 : ℝ)..1, ‖expFn c d f α‖ ^ 2 ≤ B ^ 2 * (Y : ℝ) := by
    have heq : (fun α => ‖expFn c d f α‖ ^ 2) =
        fun α => ‖expSum (fun x => (f x : ℂ)) (Ioc c d) α‖ ^ 2 := by
      ext α; rfl
    rw [heq, integral_norm_sq_expSum]
    calc ∑ x ∈ Ioc c d, ‖(f x : ℂ)‖ ^ 2
        ≤ ∑ _x ∈ Ioc c d, B ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2
      _ = ((Ioc c d).card : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (Y : ℝ) * B ^ 2 := by
          gcongr
          have : (Ioc c d).card ≤ Y := by rw [Nat.card_Ioc]; omega
          exact_mod_cast this
      _ = B ^ 2 * (Y : ℝ) := by ring
  have hint_bd : ∫ α in α₀..(α₀ + 1), ‖F α‖ ^ 2 ≤ M_sup ^ 2 * (B ^ 2 * (Y : ℝ)) := by
    calc ∫ α in α₀..(α₀ + 1), ‖F α‖ ^ 2
        ≤ ∫ α in α₀..(α₀ + 1), M_sup ^ 2 * ‖expFn c d f α‖ ^ 2 :=
          intervalIntegral.integral_mono (by linarith) hInt1 hInt2 hnorm_F
      _ = M_sup ^ 2 * ∫ α in (0 : ℝ)..1, ‖expFn c d f α‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral_periodic_add (fun α => by simp [periodic_expFn c d f α]) α₀]
      _ ≤ M_sup ^ 2 * (B ^ 2 * (Y : ℝ)) := mul_le_mul_of_nonneg_left hL2_expFn (sq_nonneg _)
  have hYpow : ((Y : ℝ) ^ (49 / 50 : ℝ)) ^ 2 * (Y : ℝ) = (Y : ℝ) ^ (74 / 25 : ℝ) := by
    calc ((Y : ℝ) ^ (49 / 50 : ℝ)) ^ 2 * (Y : ℝ)
        = (Y : ℝ) ^ ((49 / 50 : ℝ) * (2 : ℕ)) * (Y : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_natCast ((Y : ℝ) ^ (49 / 50 : ℝ)) 2, ← Real.rpow_mul hY_pos.le,
            Real.rpow_one]
      _ = (Y : ℝ) ^ ((49 / 50 : ℝ) * (2 : ℕ) + (1 : ℝ)) := (Real.rpow_add hY_pos _ _).symm
      _ = (Y : ℝ) ^ (74 / 25 : ℝ) := by norm_num
  calc (1 / (Real.log (Y : ℝ)) ^ 2) * ∑ n ∈ S, ‖∫ α in α₀..(α₀ + 1), F α * e (-α * (n : ℝ))‖ ^ 2
      ≤ (1 / (Real.log (Y : ℝ)) ^ 2) * (M_sup ^ 2 * (B ^ 2 * (Y : ℝ))) :=
        mul_le_mul_of_nonneg_left (hparseval.trans hint_bd) (by positivity)
    _ = (60000 * B) ^ 2 * (((Y : ℝ) ^ (49 / 50 : ℝ)) ^ 2 * (Y : ℝ)) * (Real.log (Y : ℝ)) ^ 6 := by
        dsimp [M_sup]; field_simp [hlogY_pos.ne']
    _ = (60000 * B) ^ 2 * (Y : ℝ) ^ (74 / 25 : ℝ) * (Real.log (Y : ℝ)) ^ 6 := by rw [hYpow]

/-- Chebyshev exceptional-set bound from minor arcs on a single micro-interval `S`. -/
theorem card_minor_bad_interval_le {Y a b c d : ℕ} (hY : 16 ≤ Y) (ha : 2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Y) (hd : d ≤ Y) (f : ℕ → ℝ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hf : ∀ x ∈ Ioc c d, |f x| ≤ B) (S : Finset ℕ) :
    ((S.filter fun n => ε * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 < ‖minorConv Y a b c d f n‖).card : ℝ) ≤
      (60000 * B / ε) ^ 2 * (Y : ℝ) ^ (24 / 25 : ℝ) * (Real.log (Y : ℝ)) ^ 10 := by
  set T := S.filter fun n => ε * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 < ‖minorConv Y a b c d f n‖
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  set thr : ℝ := ε * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2
  have hthr_pos : 0 < thr := by dsimp [thr]; positivity
  have hcheb : (T.card : ℝ) * thr ^ 2 ≤ ∑ n ∈ S, ‖minorConv Y a b c d f n‖ ^ 2 := by
    calc (T.card : ℝ) * thr ^ 2
        = ∑ _n ∈ T, thr ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ n ∈ T, ‖minorConv Y a b c d f n‖ ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          exact pow_le_pow_left₀ hthr_pos.le (le_of_lt (mem_filter.mp hn).2) 2
      _ ≤ ∑ n ∈ S, ‖minorConv Y a b c d f n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hsum := sum_sq_minorConv_le hY ha hab hb hd f hB hf S
  have hle := hcheb.trans hsum
  rw [← le_div_iff₀ (sq_pos_of_pos hthr_pos)] at hle
  have hYpow : (Y : ℝ) ^ (74 / 25 : ℝ) / (Y : ℝ) ^ 2 = (Y : ℝ) ^ (24 / 25 : ℝ) := by
    rw [← Real.rpow_natCast (Y : ℝ) 2, ← Real.rpow_sub hY_pos]
    norm_num
  calc (T.card : ℝ)
      ≤ ((60000 * B) ^ 2 * (Y : ℝ) ^ (74 / 25 : ℝ) * (Real.log (Y : ℝ)) ^ 6) / thr ^ 2 := hle
    _ = (60000 * B / ε) ^ 2 * ((Y : ℝ) ^ (74 / 25 : ℝ) / (Y : ℝ) ^ 2) * (Real.log (Y : ℝ)) ^ 10 := by
        dsimp [thr]; field_simp [hε.ne', hY_pos.ne', hlogY_pos.ne']
    _ = (60000 * B / ε) ^ 2 * (Y : ℝ) ^ (24 / 25 : ℝ) * (Real.log (Y : ℝ)) ^ 10 := by rw [hYpow]

end
end Fb10
