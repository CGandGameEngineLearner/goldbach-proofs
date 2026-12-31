import ResearchSupport.DeltaGln.DeltaVarianceRange

/-! The larger range in the manuscript, conditional on its averaged prefix
theorem. This file is not used for the original four-task cutoff. -/
set_option autoImplicit false
open Finset Filter Asymptotics
open scoped Topology
noncomputable section
namespace GoldbachGL.Variance

/-- The prefix bound from the manuscript for one given n. -/
structure PaperPrefix (n : ℕ) (C : ℝ) (B : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ C
  bounds : ∀ h ∈ Icc 1 n, 0 ≤ B h ∧ Prefix w n h (B h)
  total : ∀ H ≤ n, (∑ h ∈ Icc 1 H, B h) ≤
    C * (n:ℝ)^(3/4:ℝ) * Real.sqrt H * Real.log (2 * (n:ℝ))^3

/-- The lower scale n^(5/6) log(2n)^(4/3) of the manuscript. -/
def lowerScale (n : ℕ) : ℝ :=
  (n:ℝ)^(5/6:ℝ) * Real.log (2 * (n:ℝ))^(4/3:ℝ)

private theorem log_pair {n : ℕ} (hn : 1 < n) :
    Real.log n ≤ Real.log (2*(n:ℝ)) ∧ Real.log (2*(n:ℝ)) ≤ 2*Real.log n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  constructor
  · exact Real.log_le_log hp (by linarith)
  · rw [Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ n by exact_mod_cast (show 2 ≤ n from hn))]

private theorem prefix_cost {n a : ℕ} {C : ℝ} {B : ℕ → ℝ}
    (hn : 1 < n) (hb : PaperPrefix n C B) :
    (a:ℝ) * (∑ h ∈ Icc 1 (n/(a+1)), B h) ≤
      C * (n:ℝ)^(5/4:ℝ) * Real.sqrt a * Real.log (2 * (n:ℝ))^3 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hlog := (Real.log_natCast_nonneg n).trans (log_pair hn).1
  have hC := hb.nonneg
  have hh : (a:ℝ) * (↑(n/(a+1) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right (n/(a+1)) (Nat.le_succ a)).trans
      (Nat.mul_div_le n (a+1))
  have hrad : (a:ℝ) * Real.sqrt (↑(n/(a+1) : ℕ) : ℝ) ≤ Real.sqrt a * Real.sqrt n := by
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg a)
    rwa [Real.sqrt_mul (by positivity : 0 ≤ (a:ℝ)), ← mul_assoc, Real.mul_self_sqrt
      (by positivity : 0 ≤ (a:ℝ))] at h
  have hid : (n:ℝ)^(3/4:ℝ) * Real.sqrt n = (n:ℝ)^(5/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]
    norm_num
  refine (mul_le_mul_of_nonneg_left (hb.total _ (Nat.div_le_self n (a+1)))
    (by positivity : 0 ≤ (a:ℝ))).trans ?_
  calc
    _ = C * (n:ℝ)^(3/4:ℝ) * ((a:ℝ) * Real.sqrt (↑(n/(a+1) : ℕ) : ℝ)) *
        Real.log (2*(n:ℝ))^3 := by ring
    _ ≤ C * (n:ℝ)^(3/4:ℝ) * (Real.sqrt a * Real.sqrt n) *
        Real.log (2*(n:ℝ))^3 := by gcongr
    _ = _ := by rw [← hid]; ring

/-- A pointwise form of the two error terms in the manuscript. -/
theorem paper_error {n a : ℕ} {C : ℝ} {B : ℕ → ℝ}
    (hn : 1 < n) (ha : 0 < a) (hb : PaperPrefix n C B) :
    |V n a - (3 * (a:ℝ)^2 + a) / (2 * ((n:ℝ) + 1)) * primeSquares n| ≤
      8 * Real.log 4 * ((a:ℝ)^3 / n) * Real.log (2*(n:ℝ)) +
      16 * Real.log 4 * C * (n:ℝ)^(5/4:ℝ) * Real.sqrt a * Real.log (2*(n:ℝ))^3 := by
  have hn' : 0 < n := Nat.zero_lt_of_lt hn
  have hl := Real.log_natCast_nonneg n
  have hln := (log_pair hn).1
  have h₄ := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hθ := Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ (n:ℝ))
  have hsum : mass n ≤ Real.log 4 * ((n:ℝ)+1) * Real.log (2*(n:ℝ)) := by
    rw [mass_eq]
    refine (primeSquares_bounds n).2.trans ?_
    have hh := hθ.trans (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ) ≤ n+1) h₄.le)
    exact mul_le_mul hh hln hl (by positivity)
  have hm : Icc 1 (n/(a+1)) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.div_le_self _ _)
  have hpos : ∀ i ∈ Icc 1 (n/(a+1)), 0 ≤ B i := fun i hi => (hb.bounds i (hm hi)).1
  rw [← mass_eq]
  refine (finite_error hn' ha le_rfl B hpos (fun i hi => (hb.bounds i (hm hi)).2)).trans ?_
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left hsum
      (by positivity : 0 ≤ 8 * (a:ℝ)^3 / (n * ((n:ℝ)+1)))).trans_eq ?_
    field_simp
  · rw [abs_sum_eq]
    have hS := sum_nonneg hpos
    calc
      _ ≤ 2 * ((Real.log 4 * n) * (8 * a / (n:ℝ)) * ∑ h ∈ Icc 1 (n/(a+1)), B h) := by
        gcongr
      _ = 16 * Real.log 4 * ((a:ℝ) * ∑ h ∈ Icc 1 (n/(a+1)), B h) := by
        field_simp
        ring
      _ ≤ 16 * Real.log 4 * (C * (n:ℝ)^(5/4:ℝ) * Real.sqrt a *
          Real.log (2*(n:ℝ))^3) :=
        mul_le_mul_of_nonneg_left (prefix_cost hn hb) (by positivity)
      _ = _ := by ring

private theorem cost_ratio {n a : ℕ} {C : ℝ} {B : ℕ → ℝ}
    (hn : 1 < n) (ha : 0 < a) (hb : PaperPrefix n C B) :
    (∑ h ∈ Icc 1 (n/(a+1)), B h) / ((a:ℝ) * Real.log n) ≤
      2 * C * (lowerScale n / (a:ℝ))^(3/2:ℝ) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have hl' := hl.trans_le (log_pair hn).1
  have hC := hb.nonneg
  have hscale : lowerScale n ^ (3/2:ℝ) = (n:ℝ)^(5/4:ℝ) * Real.log (2*(n:ℝ))^2 := by
    unfold lowerScale
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hl'.le, show (5/6:ℝ)*(3/2) = 5/4 by norm_num,
      show (4/3:ℝ)*(3/2) = 2 by norm_num, Real.rpow_two]
  have ha2 : (a:ℝ)^2 = (a:ℝ)^(3/2:ℝ) * Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha', show (3/2:ℝ)+1/2 = 2 by norm_num,
      Real.rpow_two]
  calc
    _ = ((a:ℝ) * ∑ h ∈ Icc 1 (n/(a+1)), B h) / ((a:ℝ)^2 * Real.log n) := by field_simp
    _ ≤ (C * (n:ℝ)^(5/4:ℝ) * Real.sqrt a * Real.log (2*(n:ℝ))^3) /
        ((a:ℝ)^2 * Real.log n) := div_le_div_of_nonneg_right (prefix_cost hn hb) (by positivity)
    _ = (C * lowerScale n ^ (3/2:ℝ) * Real.sqrt a * Real.log (2*(n:ℝ))) /
        ((a:ℝ)^2 * Real.log n) := by rw [hscale]; ring
    _ ≤ (C * lowerScale n ^ (3/2:ℝ) * Real.sqrt a * (2*Real.log n)) /
        ((a:ℝ)^2 * Real.log n) := by
      have hlo : 0 ≤ lowerScale n := by unfold lowerScale; positivity
      have := (log_pair hn).2
      gcongr
    _ = _ := by
      rw [ha2, Real.div_rpow (by unfold lowerScale; positivity) ha'.le]
      field_simp

/-- The range n^(5/6) log(2n)^(4/3) = o(A) and A = o(n).
Only this extension needs the manuscript's stronger summed prefix bound. -/
theorem paper_asymptotic {A : ℕ → ℕ} {C : ℝ} {B : ℕ → ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, PaperPrefix n C (B n))
    (hl : lowerScale =o[atTop] (fun n => (A n:ℝ)))
    (hs : (fun n => (A n:ℝ)) =o[atTop] (fun n => (n:ℝ))) :
    (fun n => V n (A n)) ~[atTop] (fun n => (3/2:ℝ) * (A n:ℝ)^2 * Real.log n) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n => (A n:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/6)).comp ht)
    filter_upwards [hl.eventuallyLE, eventually_gt_atTop 1,
      (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with n hn hnn hlog
    have hlo : 1 ≤ Real.log (2*(n:ℝ)) := hlog.trans (log_pair hnn).1
    rw [Real.norm_of_nonneg (by unfold lowerScale; positivity),
      Real.norm_of_nonneg (by positivity : 0 ≤ (A n:ℝ))] at hn
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)^(5/6:ℝ))
      (Real.one_le_rpow hlo (by norm_num : (0:ℝ) ≤ 4/3))).trans hn
  apply asymptotic_of_ratio
  refine ratio_of_prefix (H := fun n => n/(A n+1)) (B := B)
    hA hs.tendsto_div_nhds_zero ?_ ?_
  · have hlim := (hl.tendsto_div_nhds_zero.rpow_const_nhds_zero
      (by norm_num : (0:ℝ) < 3/2)).const_mul (2*C)
    rw [mul_zero] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hp] with n hn
      exact div_nonneg (sum_nonneg fun h hh =>
        (hn.bounds h (Icc_subset_Icc_right (Nat.div_le_self _ _) hh)).1)
          (mul_nonneg (by positivity) (Real.log_natCast_nonneg n))
    · filter_upwards [hp, eventually_gt_atTop 1,
        hA.eventually (eventually_gt_atTop 0)] with n hb hn ha
      exact cost_ratio hn (by exact_mod_cast ha : 0 < A n) hb
  · filter_upwards [hp] with n hb
    have hsub : Icc 1 (n/(A n+1)) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.div_le_self _ _)
    exact ⟨le_rfl, fun h hh => (hb.bounds h (hsub hh)).1, fun h hh => (hb.bounds h (hsub hh)).2⟩

end GoldbachGL.Variance
