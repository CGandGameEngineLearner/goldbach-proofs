import Mathlib

/-!
# Mean squares, point samples and divisor correlations

Formalization of the supplied Poisson–Dirichlet statements (openai/math,
Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2).
The disjoint-interval argument adapts the verified Guth–Maynard module
credited below. The divisor comparison uses a gcd and two quotients.
-/

namespace JZero

open Finset MeasureTheory
open scoped ComplexConjugate

private theorem smallLog (m n Y : ℕ) (hm : 1 ≤ m) (hmn : m < n) (hn : n ≤ Y) :
    ((n : ℝ) - (m : ℝ)) / (Y : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hn' : (0 : ℝ) < n := hm'.trans hmn'
  refine (div_le_div_of_nonneg_left (sub_nonneg.mpr hmn'.le) hn'
    (show (n : ℝ) ≤ Y by exact_mod_cast hn)).trans ?_
  have h := Real.log_le_sub_one_of_pos (div_pos hm' hn')
  rw [Real.log_div hm'.ne' hn'.ne'] at h
  rw [Real.log_div hn'.ne' hm'.ne', sub_div, div_self hn'.ne']
  linarith

private theorem osc (a T ω : ℝ) (h : ω ≠ 0) :
    ‖∫ t in a..(a + T), Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))‖ ≤ 2 / |ω| := by
  have h0 : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
  simp_rw [mul_right_comm Complex.I _ (ω : ℂ)]
  rw [integral_exp_mul_complex h0, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ((norm_sub_le ..).trans ?_) (abs_nonneg _)
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  norm_num

private noncomputable def rows (Y : ℕ) (T : ℝ) (m n : ℕ) :=
    (if m = n then T else 0) + 2 * (Y : ℝ) * (1 / ((n - m : ℕ) : ℝ) +
      1 / ((m - n : ℕ) : ℝ))

private theorem rows_symm (Y : ℕ) (T : ℝ) (m n : ℕ) :
    rows Y T m n = rows Y T n m := by
  unfold rows
  by_cases h : m = n
  · subst n; rfl
  simp only [h, Ne.symm h, ite_false]
  rw [add_comm (1 / _)]

private theorem rows_sum (Y : ℕ) (T : ℝ) (m : ℕ) (hm : m ∈ Icc 1 Y) :
    (∑ n ∈ Icc 1 Y, rows Y T m n) ≤
      T + 4 * (Y : ℝ) * (∑ d ∈ Icc 1 Y, (1 : ℝ) / (d : ℝ)) := by
  have hv (f : ℕ → ℕ) (hf : ∀ i ∈ Icc 1 Y, f i ≤ Y)
      (hi : ∀ i j, 0 < f i → 0 < f j → f i = f j → i = j) :
      (∑ i ∈ Icc 1 Y, (1 : ℝ) / (f i : ℝ)) ≤ (∑ d ∈ Icc 1 Y, (1 : ℝ) / (d : ℝ)) := by
    let B := (Icc 1 Y).filter fun i => 0 < f i
    have hh : B.image f ⊆ Icc 1 Y := by
      intro d hd
      obtain ⟨i, h, rfl⟩ := mem_image.mp hd
      exact mem_Icc.mpr ⟨(mem_filter.mp h).2, hf i (mem_filter.mp h).1⟩
    calc
      _ = ∑ i ∈ B, (1 : ℝ) / (f i : ℝ) := by
        apply Eq.symm
        refine sum_subset (filter_subset _ _) fun i h h' => ?_
        have : f i = 0 := by
          have h0 : ¬ 0 < f i := fun hu => h' (mem_filter.mpr ⟨h, hu⟩)
          omega
        simp [this]
      _ = ∑ d ∈ B.image f, (1 : ℝ) / (d : ℝ) := by
        exact (sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ))
          (fun i h j h' => hi i j (mem_filter.mp h).2 (mem_filter.mp h').2)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => by positivity)
  have hl := hv (fun i => i - m) (fun i h => (Nat.sub_le ..).trans (mem_Icc.mp h).2)
    (by intros; omega)
  have hr := hv (fun i => m - i) (fun i _ => (Nat.sub_le ..).trans (mem_Icc.mp hm).2)
    (by intros; omega)
  simp only [rows, sum_add_distrib, sum_ite_eq, hm, ite_true, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hl hr) (Nat.cast_nonneg (α := ℝ) Y)]

private theorem int_rows (Y : ℕ) (a T : ℝ) (hT : 0 ≤ T)
    (m n : ℕ) (hm : m ∈ Icc 1 Y) (hn : n ∈ Icc 1 Y) :
    ‖∫ t in a..(a + T), Complex.exp (Complex.I * (t : ℂ) *
      ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ))‖ ≤ rows Y T m n := by
  have aux (p q : ℕ) (hp : p ∈ Icc 1 Y) (hq : q ∈ Icc 1 Y) (h : p < q) :
      2 / |Real.log (q : ℝ) - Real.log (p : ℝ)| ≤ rows Y T p q ∧
      Real.log (q : ℝ) - Real.log (p : ℝ) ≠ 0 := by
    have p0 : (0 : ℝ) < p := by exact_mod_cast (mem_Icc.mp hp).1
    have q0 : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
    have hY : (0 : ℝ) < Y := q0.trans_le (by exact_mod_cast (mem_Icc.mp hq).2)
    have h1 := smallLog p q Y (mem_Icc.mp hp).1 h (mem_Icc.mp hq).2
    rw [Real.log_div q0.ne' p0.ne'] at h1
    have h2 : (0 : ℝ) < ((q : ℝ) - p) / Y :=
      div_pos (sub_pos.mpr (by exact_mod_cast h)) hY
    refine ⟨?_, (h2.trans_le h1).ne'⟩
    rw [abs_of_pos (h2.trans_le h1)]
    refine (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) h2 h1).trans ?_
    simp only [rows, h.ne, ite_false, Nat.sub_eq_zero_of_le h.le, Nat.cast_zero,
      div_zero, add_zero, zero_add, Nat.cast_sub h.le]
    rw [div_div_eq_mul_div, mul_one_div]
  rcases lt_trichotomy m n with h|h|h
  · exact (osc a T _ (aux m n hm hn h).2).trans (aux m n hm hn h).1
  · subst n
    simp [rows, Real.norm_eq_abs, abs_of_nonneg hT]
  · have hx := aux n m hn hm h
    refine (osc a T _ (sub_ne_zero.mpr (sub_ne_zero.mp hx.2).symm)).trans ?_
    rw [abs_sub_comm, rows_symm]
    exact hx.1

private theorem forms (Y : ℕ) (T : ℝ) (c : ℕ → ℂ) (hT : 0 ≤ T) :
    (∑ n ∈ Icc 1 Y, ∑ m ∈ Icc 1 Y, ‖c n‖ * ‖c m‖ * rows Y T m n) ≤
      (T + 4 * (Y : ℝ) * (∑ d ∈ Icc 1 Y, (1 : ℝ) / (d : ℝ))) *
        (∑ n ∈ Icc 1 Y, ‖c n‖ ^ 2) := by
  let S := Icc 1 Y
  let F (n m : ℕ) := ‖c n‖ ^ 2 * rows Y T n m
  have hrow : (∑ n ∈ S, ∑ m ∈ S, F n m) ≤
      (T + 4 * (Y : ℝ) * (∑ d ∈ S, (1 : ℝ) / (d : ℝ))) * (∑ n ∈ S, ‖c n‖ ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    simp only [F, ← mul_sum]
    rw [mul_comm (‖c n‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (rows_sum Y T n hn) (sq_nonneg _)
  have hs : (∑ n ∈ S, ∑ m ∈ S, F m n) = ∑ n ∈ S, ∑ m ∈ S, F n m := sum_comm
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  calc
    _ ≤ ∑ n ∈ S, ∑ m ∈ S, (F n m + F m n) := by
      simp only [mul_sum]
      refine sum_le_sum fun n _ => sum_le_sum fun m _ => ?_
      have hr : 0 ≤ rows Y T m n := by unfold rows; split <;> positivity
      unfold F
      rw [rows_symm Y T n m]
      nlinarith [mul_nonneg (sq_nonneg (‖c n‖ - ‖c m‖)) hr]
    _ ≤ _ := by
      simp only [sum_add_distrib, hs]
      exact (add_le_add hrow hrow).trans_eq (two_mul _).symm

theorem means : ((∀ m n Y : ℕ, 1 ≤ m → m < n → n ≤ Y →
        ((n : ℝ) - (m : ℝ)) / (Y : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ))) ∧
      (∀ a T ω : ℝ, ω ≠ 0 →
        ‖∫ t in a..(a + T), Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))‖ ≤ 2 / |ω|) ∧
      (∀ (Y : ℕ) (a T : ℝ) (c : ℕ → ℂ), 1 ≤ Y → 0 ≤ T →
        let P : ℝ → ℂ := fun t =>
          ∑ n ∈ Finset.Icc 1 Y, c n * Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))
        (∫ t in a..(a + T), ‖P t‖ ^ 2) ≤
          (T + 4 * (Y : ℝ) * (∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / (d : ℝ))) *
            (∑ n ∈ Finset.Icc 1 Y, ‖c n‖ ^ 2))) := by
  refine ⟨smallLog, osc, ?_⟩
  intro Y a T c _ hT P
  let S := Icc 1 Y
  let f (n m : ℕ) (t : ℝ) := Complex.exp (Complex.I * (t : ℂ) *
      ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ))
  let F (n m : ℕ) (t : ℝ) := c n * conj (c m) * f n m t
  have hx (t : ℝ) : ((‖P t‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ S, ∑ m ∈ S, F n m t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold P
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    simp only [F, f, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_sub, mul_sub, neg_mul]
    simp only [sub_eq_add_neg, Complex.exp_add]
    ring
  have hc (n m : ℕ) : Continuous (F n m) := by unfold F f; fun_prop
  calc
    _ ≤ ‖((∫ t in a..(a + T), ‖P t‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ = ‖∑ n ∈ S, ∑ m ∈ S, ∫ t in a..(a + T), F n m t‖ := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hx]
      have h (n : ℕ) : Continuous (fun t => ∑ m ∈ S, F n m t) :=
        continuous_finsetSum S (fun m _ => hc n m)
      rw [intervalIntegral.integral_finsetSum (fun n _ => (h n).intervalIntegrable ..)]
      simp_rw [intervalIntegral.integral_finsetSum (fun m _ => (hc _ m).intervalIntegrable ..)]
    _ ≤ ∑ n ∈ S, ∑ m ∈ S, ‖c n‖ * ‖c m‖ * rows Y T m n := by
      refine (norm_sum_le ..).trans (sum_le_sum fun n hn =>
        (norm_sum_le ..).trans (sum_le_sum fun m hm => ?_))
      unfold F
      rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (int_rows Y a T hT m n hm hn) (by positivity)
    _ ≤ _ := forms Y T c hT

end JZero

-- SPDX-License-Identifier: Apache-2.0
-- The disjoint interval argument adapts GMProof.mv_sum_intervalIntegral_le
-- from GuthMaynardDirichletPolyLargeValues/MvBound.lean (commit 6f12646d0d2921446350aed82c8030e338c1c2a2).
namespace JZero
open MeasureTheory

theorem points :
    ((∀ (f f' : ℝ → ℂ) (t : ℝ),
        (∀ u ∈ Set.uIcc (t - 1 / 2) (t + 1 / 2), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.uIcc (t - 1 / 2) (t + 1 / 2)) →
        ‖f t‖ ^ 2 ≤ 2 * ∫ u in (t - 1 / 2)..(t + 1 / 2), (‖f u‖ ^ 2 + ‖f' u‖ ^ 2)) ∧
      (∀ (f f' : ℝ → ℂ) (a T : ℝ) (Tset : Finset ℝ), 0 ≤ T →
        (∀ t ∈ Tset, a ≤ t ∧ t ≤ a + T) →
        (∀ t1 ∈ Tset, ∀ t2 ∈ Tset, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
        (∀ u ∈ Set.uIcc (a - 1 / 2) (a + T + 1 / 2), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.uIcc (a - 1 / 2) (a + T + 1 / 2)) →
        (∑ t ∈ Tset, ‖f t‖ ^ 2) ≤
          2 * ∫ u in (a - 1 / 2)..(a + T + 1 / 2), (‖f u‖ ^ 2 + ‖f' u‖ ^ 2)))
    := by
  suffices hp : ∀ (f f' : ℝ → ℂ) (t : ℝ),
        (∀ u ∈ Set.uIcc (t - 1 / 2) (t + 1 / 2), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.uIcc (t - 1 / 2) (t + 1 / 2)) →
        ‖f t‖ ^ 2 ≤ 2 * ∫ u in (t - 1 / 2)..(t + 1 / 2), (‖f u‖ ^ 2 + ‖f' u‖ ^ 2) by
    refine ⟨hp, ?_⟩
    intro f f' a T S hT hin hsep hd hc
    have hab : a - 1/2 ≤ a + T + 1/2 := by linarith
    rw [Set.uIcc_of_le hab] at hd hc
    have sub (t : ℝ) (ht : t ∈ S) :
        Set.uIcc (t - 1/2) (t + 1/2) ⊆ Set.Icc (a - 1/2) (a + T + 1/2) := by
      rw [Set.uIcc_of_le (by linarith : t - 1/2 ≤ t + 1/2)]
      exact Set.Icc_subset_Icc (by linarith [(hin t ht).1]) (by linarith [(hin t ht).2])
    let g (u : ℝ) := ‖f u‖ ^ 2 + ‖f' u‖ ^ 2
    have hf : ContinuousOn f (Set.Icc (a - 1/2) (a + T + 1/2)) :=
      fun u hu => (hd u hu).continuousAt.continuousWithinAt
    have hg : IntegrableOn g (Set.Ioc (a - 1/2) (a + T + 1/2)) :=
      ((hf.norm.pow 2).add (hc.norm.pow 2)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    let U (t : ℝ) := Set.Ioc (t - 1/2) (t + 1/2)
    have hu (t : ℝ) (ht : t ∈ S) : U t ⊆ Set.Ioc (a - 1/2) (a + T + 1/2) :=
      Set.Ioc_subset_Ioc (by linarith [(hin t ht).1]) (by linarith [(hin t ht).2])
    have disj : Set.PairwiseDisjoint (S : Set ℝ) U := by
      intro t ht s hs hne
      rw [Function.onFun, Set.disjoint_left]
      intro u h₁ h₂
      have : |t - s| < 1 := abs_lt.mpr
        ⟨by linarith [h₁.2,h₂.1], by linarith [h₁.1,h₂.2]⟩
      exact (hsep t ht s hs hne).not_gt this
    calc
      _ ≤ ∑ t ∈ S, 2 * ∫ u in U t, g u := by
        refine Finset.sum_le_sum fun t ht => ?_
        have h := hp f f' t (fun u hu => hd u (sub t ht hu)) (hc.mono (sub t ht))
        rw [intervalIntegral.integral_of_le (by linarith : t - 1/2 ≤ t + 1/2)] at h
        exact h
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc)
          disj (fun t ht => hg.mono_set (hu t ht)), intervalIntegral.integral_of_le hab]
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hg ?_ ?_) (by norm_num)
        · exact Filter.Eventually.of_forall fun u => by simp only [Pi.zero_apply,g]; positivity
        · exact (Set.iUnion₂_subset hu).eventuallySubset
  intro f f' t hd hc
  let a := t - 1/2
  let b := t + 1/2
  have hab : a ≤ b := by unfold a b; linarith
  have ht : t ∈ Set.Icc a b := by unfold a b; constructor <;> linarith
  have hf : ContinuousOn f (Set.uIcc a b) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  let M := ∫ u in a..b, ‖f' u‖
  have bd (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖f t‖ ≤ ‖f x‖ + M := by
    have hs : Set.uIcc x t ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact Set.uIcc_subset_Icc hx ht
    have he : (∫ u in x..t, f' u) = f t - f x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hd u (hs hu)) (hc.mono hs).intervalIntegrable
    have hle : ‖f t - f x‖ ≤ M := by
      rw [← he]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      unfold M
      rw [intervalIntegral.integral_of_le hab]
      refine setIntegral_mono_set hc.norm.intervalIntegrable.1
        (Filter.Eventually.of_forall fun u => norm_nonneg _) ?_
      have hv := Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc hs
      rw [Set.uIoc_of_le hab] at hv
      exact hv.eventuallySubset
    linarith [norm_sub_norm_le (f t) (f x)]
  have ht1 : b - a = 1 := by unfold a b; ring
  have h1 := intervalIntegral.integral_mono_on hab
    (continuous_const.intervalIntegrable _ _)
    ((hf.norm.add continuousOn_const).intervalIntegrable (μ:=volume)) bd
  change (∫ _u in a..b, ‖f t‖) ≤ (∫ u in a..b, (‖f u‖ + M)) at h1
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hf.norm.intervalIntegrable
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, ht1, one_smul,
    one_smul] at h1
  let g (u : ℝ) := ‖f u‖ ^ 2 + ‖f' u‖ ^ 2
  have cg : ContinuousOn g (Set.uIcc a b) := (hf.norm.pow 2).add (hc.norm.pow 2)
  have h2 : (∫ u in a..b, ‖f t‖ * (‖f u‖ + ‖f' u‖)) ≤
      ∫ u in a..b, (‖f t‖ ^ 2 / 2 + g u) := by
    refine intervalIntegral.integral_mono_on hab
      ((continuousOn_const.mul (hf.norm.add hc.norm)).intervalIntegrable)
      ((continuousOn_const.add cg).intervalIntegrable) ?_
    intro u _
    unfold g
    nlinarith [sq_nonneg (‖f t‖/2 - ‖f u‖), sq_nonneg (‖f t‖/2 - ‖f' u‖)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hf.norm.intervalIntegrable hc.norm.intervalIntegrable,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) cg.intervalIntegrable,
    intervalIntegral.integral_const, ht1, one_smul] at h2
  change ‖f t‖ ^ 2 ≤ 2 * ∫ u in a..b, g u
  unfold M at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (f t))]

end JZero

namespace JZero

theorem arith :
    (∀ a b mn rs : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → 2 ≤ mn → 2 ≤ rs →
      ((∃ h : ℕ, 1 ≤ h ∧ mn - 1 = a * h ∧ rs - 1 = b * h) ↔
        ((b : ℤ) * (mn : ℤ) - (a : ℤ) * (rs : ℤ) = (b : ℤ) - (a : ℤ) ∧ a ∣ (mn - 1)))) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((Nat.divisors n).card) ^ 2 ≤
        (((Nat.divisors n) ×ˢ ((Nat.divisors n) ×ˢ (Nat.divisors n))).filter
          (fun t => t.1 * t.2.1 * t.2.2 ∣ n)).card) := by
  constructor
  · intro a b mn rs ha _ _ hm hr
    have hiff : b * (mn - 1) = a * (rs - 1) ↔
        (b : ℤ) * mn - (a : ℤ) * rs = (b : ℤ) - a := by
      rw [← Int.ofNat_inj, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (show 1 ≤ mn by omega), Nat.cast_sub (show 1 ≤ rs by omega),
        Nat.cast_one]
      constructor <;> intro h <;> linear_combination h
    rw [← hiff]
    constructor
    · rintro ⟨h, _, h₁, h₂⟩
      exact ⟨by rw [h₁, h₂]; ring, ⟨h, h₁⟩⟩
    · rintro ⟨he, h, h₁⟩
      refine ⟨h, ?_, h₁, ?_⟩
      · by_contra! hlt
        have hz : h = 0 := by omega
        rw [hz, mul_zero] at h₁
        omega
      · apply mul_left_cancel₀ (show a ≠ 0 by omega)
        rw [← he, h₁]
        ring
  · intro n hn
    let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
      (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
    have hf : Function.Injective f := by
      let g : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (t.1 * t.2.1, t.1 * t.2.2)
      have hi : Function.LeftInverse g f := by
        rintro ⟨x,y⟩
        dsimp only [f,g]
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x y),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)]
      exact hi.injective
    rw [sq, ← Finset.card_product, ← Finset.card_image_of_injective _ hf]
    apply Finset.card_le_card
    rw [Finset.image_subset_iff]
    rintro ⟨x,y⟩ hxy
    rcases Finset.mem_product.mp hxy with ⟨hx,hy⟩
    have hxn : x ∣ n := (Nat.mem_divisors.mp hx).1
    have hyn : y ∣ n := (Nat.mem_divisors.mp hy).1
    have hprod : Nat.gcd x y * (x / Nat.gcd x y) * (y / Nat.gcd x y) ∣ n := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x y),
        ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right x y), ← Nat.lcm_eq_mul_div]
      exact Nat.lcm_dvd hxn hyn
    dsimp only [f]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr
      ⟨?_, ?_⟩⟩, hprod⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left x y).trans hxn, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y)).trans hxn,
        by omega⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x y)).trans hyn,
        by omega⟩

end JZero

theorem Conjectures.Goldbach.RoughDirichletMeanSquareAndShiftedTauSquare : (by
  classical
  exact
    ((∀ m n Y : ℕ, 1 ≤ m → m < n → n ≤ Y →
        ((n : ℝ) - (m : ℝ)) / (Y : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ))) ∧
      (∀ a T ω : ℝ, ω ≠ 0 →
        ‖∫ t in a..(a + T), Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))‖ ≤ 2 / |ω|) ∧
      (∀ (Y : ℕ) (a T : ℝ) (c : ℕ → ℂ), 1 ≤ Y → 0 ≤ T →
        let P : ℝ → ℂ := fun t =>
          ∑ n ∈ Finset.Icc 1 Y, c n * Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))
        (∫ t in a..(a + T), ‖P t‖ ^ 2) ≤
          (T + 4 * (Y : ℝ) * (∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / (d : ℝ))) *
            (∑ n ∈ Finset.Icc 1 Y, ‖c n‖ ^ 2))) ∧
    ((∀ (f f' : ℝ → ℂ) (t : ℝ),
        (∀ u ∈ Set.uIcc (t - 1 / 2) (t + 1 / 2), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.uIcc (t - 1 / 2) (t + 1 / 2)) →
        ‖f t‖ ^ 2 ≤ 2 * ∫ u in (t - 1 / 2)..(t + 1 / 2), (‖f u‖ ^ 2 + ‖f' u‖ ^ 2)) ∧
      (∀ (f f' : ℝ → ℂ) (a T : ℝ) (Tset : Finset ℝ), 0 ≤ T →
        (∀ t ∈ Tset, a ≤ t ∧ t ≤ a + T) →
        (∀ t1 ∈ Tset, ∀ t2 ∈ Tset, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
        (∀ u ∈ Set.uIcc (a - 1 / 2) (a + T + 1 / 2), HasDerivAt f (f' u) u) →
        ContinuousOn f' (Set.uIcc (a - 1 / 2) (a + T + 1 / 2)) →
        (∑ t ∈ Tset, ‖f t‖ ^ 2) ≤
          2 * ∫ u in (a - 1 / 2)..(a + T + 1 / 2), (‖f u‖ ^ 2 + ‖f' u‖ ^ 2))) ∧
    (∀ a b mn rs : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → 2 ≤ mn → 2 ≤ rs →
      ((∃ h : ℕ, 1 ≤ h ∧ mn - 1 = a * h ∧ rs - 1 = b * h) ↔
        ((b : ℤ) * (mn : ℤ) - (a : ℤ) * (rs : ℤ) = (b : ℤ) - (a : ℤ) ∧ a ∣ (mn - 1)))) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((Nat.divisors n).card) ^ 2 ≤
        (((Nat.divisors n) ×ˢ ((Nat.divisors n) ×ˢ (Nat.divisors n))).filter
          (fun t => t.1 * t.2.1 * t.2.2 ∣ n)).card)) := by
  obtain ⟨hc,hd⟩ := JZero.arith
  exact ⟨JZero.means,JZero.points,hc,hd⟩
