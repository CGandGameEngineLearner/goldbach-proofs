import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Transverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth dyadic labels

Cardinal splines of order `n + 2` are obtained by averaging the triangular
hat `n` times. Averages preserve the partition of unity and insert a fair
bit in the refinement mask. The planar construction uses order eight.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace Peres.Splines

section Line

/-- Convolution with Lebesgue measure restricted to the unit interval. -/
def avg (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in x - 1..x, f t

/-- The order `n + 2` cardinal B-spline, indexed by its degree of smoothness. -/
def spline : ℕ → ℝ → ℝ
  | 0 => fun x => max 0 (min x (2 - x))
  | n + 1 => avg (spline n)

theorem avg_contDiff {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ (↑(n + 1 : ℕ)) (avg f) := by
  let F := fun x => ∫ t in (0 : ℝ)..x, f t
  have hd (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 x)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  have hF : ContDiff ℝ (↑n + 1) F := by
    refine contDiff_succ_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [show deriv F = f from funext fun x => (hd x).deriv]
      exact hf
  have he : avg f = fun x => F x - F (x - 1) := by
    funext x
    exact (intervalIntegral.integral_interval_sub_left
      (hf.continuous.intervalIntegrable 0 x)
      (hf.continuous.intervalIntegrable 0 (x - 1))).symm
  rw [he, Nat.cast_add, Nat.cast_one]
  exact hF.sub (hF.comp (contDiff_id.sub contDiff_const))

theorem spline_contDiff (n : ℕ) : ContDiff ℝ n (spline n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, spline]
    fun_prop
  | succ n ih => exact avg_contDiff ih

theorem spline_continuous (n : ℕ) : Continuous (spline n) := (spline_contDiff n).continuous

theorem spline_nonneg (n : ℕ) (x : ℝ) : 0 ≤ spline n x := by
  induction n generalizing x with
  | zero => exact le_max_left _ _
  | succ n ih =>
    exact intervalIntegral.integral_nonneg_of_forall (show x - 1 ≤ x by linarith) ih

theorem spline_zero (n : ℕ) {x : ℝ} (hx : x ≤ 0 ∨ ↑n + 2 ≤ x) :
    spline n x = 0 := by
  induction n generalizing x with
  | zero =>
    apply max_eq_left
    simp only [Nat.cast_zero, zero_add] at hx
    rcases hx with h | h
    · exact min_le_of_left_le h
    · exact min_le_of_right_le (by linarith)
  | succ n ih =>
    rw [spline, avg]
    have hz : ∀ t ∈ Set.uIcc (x - 1) x, spline n t = 0 := by
      rw [Set.uIcc_of_le (by linarith)]
      intro t ht
      have hl := ht.1
      have hr := ht.2
      rw [Nat.cast_succ] at hx
      apply ih
      rcases hx with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [intervalIntegral.integral_congr (g := fun _ => 0) hz]
    simp

theorem spline_pos (n : ℕ) {x : ℝ} (hl : 0 < x) (hr : x < ↑n + 2) :
    0 < spline n x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hr
    exact lt_max_of_lt_right (lt_min hl (by linarith))
  | succ n ih =>
    refine intervalIntegral.integral_pos (show x - 1 < x by linarith)
      (spline_continuous n).continuousOn (fun t _ => spline_nonneg n t) ?_
    rw [Nat.cast_succ] at hr
    have h : max (x - 1) 0 < min x (↑n + 2) :=
      max_lt (lt_min (by linarith) (by linarith)) (lt_min hl (by positivity))
    obtain ⟨t, ht, ht'⟩ := exists_between h
    obtain ⟨ha, hb⟩ := max_lt_iff.mp ht
    obtain ⟨hc, hd⟩ := lt_min_iff.mp ht'
    exact ⟨t, ⟨ha.le, hc.le⟩, ih hb hd⟩

theorem spline_pos_iff (n : ℕ) (x : ℝ) : 0 < spline n x ↔ 0 < x ∧ x < ↑n + 2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => spline_pos n h.1 h.2⟩
  · exact lt_of_not_ge fun h' => h.ne' (spline_zero n (.inl h'))
  · exact lt_of_not_ge fun h' => h.ne' (spline_zero n (.inr h'))

theorem spline_compactSupport (n : ℕ) : HasCompactSupport (spline n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := 0) (b := (n : ℝ) + 2)) ?_
  intro x hx
  exact Set.Ioo_subset_Icc_self ((spline_pos_iff n x).mp
    (lt_of_le_of_ne (spline_nonneg n x) (Ne.symm hx)))

/-- Normalized binomial coefficients, extended by zero to negative offsets. -/
def mask (n : ℕ) (r : ℤ) : ℝ :=
  if 0 ≤ r then ((n + 2).choose r.toNat : ℝ) / 2 ^ (n + 1) else 0

theorem mask_nonneg (n : ℕ) (r : ℤ) : 0 ≤ mask n r := by
  unfold mask
  split <;> positivity

theorem mask_zero (n : ℕ) {r : ℤ} (h : r < 0 ∨ ↑n + 2 < r) :
    mask n r = 0 := by
  unfold mask
  split
  · rw [Nat.choose_eq_zero_of_lt (show n + 2 < r.toNat by omega)]
    simp
  · rfl

theorem mask_succ (n : ℕ) (r : ℤ) :
    mask (n + 1) r = (mask n r + mask n (r - 1)) / 2 := by
  rcases lt_trichotomy r 0 with h | h | h
  · simp [mask, h.not_ge, show ¬ 1 ≤ r by omega]
  · subst r
    simp [mask, pow_succ _ (n + 1), div_mul_eq_div_div]
  · have hr : r.toNat = (r - 1).toNat.succ := by omega
    simp only [mask, ite_eq_left h.le, ite_eq_left (show 0 ≤ r - 1 by omega), hr,
      Nat.choose_succ_succ (n + 2), Nat.cast_add, pow_succ _ (n + 1)]
    ring

private theorem hat_refine (x : ℝ) :
    spline 0 x = 1/2 * spline 0 (2*x) + spline 0 (2*x - 1) +
      1/2 * spline 0 (2*x - 2) := by
  simp only [spline]
  grind

private theorem hat_partition (x : ℝ) : HasSum (fun k : ℤ => spline 0 (x - k)) 1 := by
  let l := ⌊x⌋
  have hl : (l : ℝ) ≤ x := Int.floor_le x
  have hr : x < (l : ℝ) + 1 := Int.lt_floor_add_one x
  have hz : ∀ k ∉ ({l, l - 1} : Finset ℤ), spline 0 (x - k) = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    apply spline_zero
    rw [Nat.cast_zero]
    rcases (show k + 2 ≤ l ∨ l + 1 ≤ k by omega) with h | h
    · have : (k : ℝ) + 2 ≤ l := by exact_mod_cast h
      right
      linarith
    · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
      left
      linarith
  have H : HasSum (fun k : ℤ => spline 0 (x - k))
      (∑ k ∈ ({l, l - 1} : Finset ℤ), spline 0 (x - k)) :=
    hasSum_sum_of_ne_finset_zero hz
  convert H using 1
  rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  simp only [spline, Int.cast_sub, Int.cast_one]
  grind

/-- An elementary interchange rule. Only a common finite set of indices
can contribute anywhere on the interval. -/
private theorem interval_hasSum {ι : Type*} {a b : ℝ} (s : Finset ι)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (h : ∀ t, HasSum (fun k => F k t) (f t))
    (hc : ∀ k, Continuous (F k))
    (hz : ∀ k ∉ s, ∀ t ∈ Set.uIcc a b, F k t = 0) :
    HasSum (fun k => ∫ t in a..b, F k t) (∫ t in a..b, f t) := by
  have he : Set.EqOn f (fun t => ∑ k ∈ s, F k t) (Set.uIcc a b) := by
    intro t ht
    exact (h t).unique (hasSum_sum_of_ne_finset_zero (s := s)
      (fun k hk => hz k hk t ht))
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_finsetSum
    (f := F) (fun k _ => (hc k).intervalIntegrable _ _)]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [intervalIntegral.integral_congr (g := fun _ => 0) (hz k hk)]
  simp

/-- Integer translates form a partition of unity on the entire line. -/
theorem spline_partition (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℤ => spline n (x - k)) 1 := by
  induction n generalizing x with
  | zero => exact hat_partition x
  | succ n ih =>
    let s := Finset.Icc ⌊x - 1 - (↑n + 2)⌋ ⌊x⌋
    let F := fun (k : ℤ) (t : ℝ) => spline n (t - k)
    have hc (k : ℤ) : Continuous (F k) :=
      (spline_continuous n).comp (continuous_id.sub continuous_const)
    have hz : ∀ k ∉ s, ∀ t ∈ Set.uIcc (x - 1) x, F k t = 0 := by
      rw [Set.uIcc_of_le (by linarith)]
      intro k hk t ht
      apply spline_zero
      by_contra! h
      have hl := ht.1
      have hr := ht.2
      apply hk
      exact Finset.mem_Icc.mpr
        ⟨le_trans (Int.floor_mono (show x - 1 - (↑n + 2) ≤ (k : ℝ) by linarith))
          (by simp), Int.le_floor.mpr (by linarith)⟩
    have H := interval_hasSum (f := fun _ => 1) s ih hc hz
    rw [intervalIntegral.integral_const, smul_eq_mul, show (x - (x - 1)) * 1 = 1 by ring] at H
    refine H.congr_fun fun k => ?_
    rw [spline, avg, intervalIntegral.integral_comp_sub_right,
      show x - 1 - k = x - k - 1 by ring]

/-- Backward probabilities for every fine label, including negative labels. -/
theorem mask_column (n : ℕ) (m : ℤ) :
    HasSum (fun k : ℤ => mask n (m - 2*k)) 1 := by
  induction n generalizing m with
  | zero =>
    let l := m / 2
    let s : Finset ℤ := {l, l - 1}
    have hz : ∀ k ∉ s, mask 0 (m - 2*k) = 0 := by
      intro k hk
      simp only [s, Finset.mem_insert, Finset.mem_singleton, l] at hk
      exact mask_zero 0 (by omega)
    have H : HasSum (fun k : ℤ => mask 0 (m - 2*k))
        (∑ k ∈ s, mask 0 (m - 2*k)) :=
      hasSum_sum_of_ne_finset_zero hz
    convert H using 1
    unfold s
    rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    have h : m - 2*l = 0 ∨ m - 2*l = 1 := by unfold l; omega
    rw [show m - 2*(l - 1) = m - 2*l + 2 by ring]
    rcases h with h | h <;> rw [h] <;> norm_num [mask, Nat.choose]
  | succ n ih =>
    have H := ((ih m).add (ih (m - 1))).mul_right (1/2)
    rw [show (1 + 1 : ℝ) * (1/2) = 1 by norm_num] at H
    refine H.congr_fun fun k => ?_
    rw [mask_succ, show m - 2*k - 1 = m - 1 - 2*k by ring]
    ring

private theorem hat_refinement (x : ℝ) :
    HasSum (fun r : ℤ => mask 0 r * spline 0 (2*x - r)) (spline 0 x) := by
  let s : Finset ℤ := {0, 1, 2}
  have hz : ∀ r ∉ s, mask 0 r * spline 0 (2*x - r) = 0 := by
    intro r hr
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
    rw [mask_zero 0 (by omega), zero_mul]
  have H : HasSum (fun r : ℤ => mask 0 r * spline 0 (2*x - r))
      (∑ r ∈ s, mask 0 r * spline 0 (2*x - r)) :=
    hasSum_sum_of_ne_finset_zero hz
  convert H using 1
  norm_num [s, mask, Nat.choose]
  rw [hat_refine x]
  ring

/-- Splitting the moving average at its midpoint inserts the next bit.
The lower half contributes at `r + 1` and the upper half at `r`. -/
theorem spline_refinement (n : ℕ) (x : ℝ) :
    HasSum (fun r : ℤ => mask n r * spline n (2*x - r)) (spline n x) := by
  induction n generalizing x with
  | zero => exact hat_refinement x
  | succ n ih =>
    let s := Finset.Icc (0 : ℤ) (↑n + 2)
    let F := fun (r : ℤ) (t : ℝ) => mask n r * spline n (2*t - r)
    have hc (r : ℤ) : Continuous (F r) :=
      continuous_const.mul ((spline_continuous n).comp
        ((continuous_const.mul continuous_id).sub continuous_const))
    have hz (a b : ℝ) : ∀ r ∉ s, ∀ t ∈ Set.uIcc a b, F r t = 0 := by
      intro r hr t _
      simp only [s, Finset.mem_Icc] at hr
      unfold F
      rw [mask_zero n (by omega), zero_mul]
    have hi (a b : ℝ) := interval_hasSum (f := spline n) s ih hc (hz a b)
    have H := (((Equiv.subRight (1 : ℤ)).hasSum_iff).mpr
      (hi (x - 1) (x - 1/2))).add (hi (x - 1/2) x)
    rw [intervalIntegral.integral_add_adjacent_intervals
      ((spline_continuous n).intervalIntegrable _ _)
      ((spline_continuous n).intervalIntegrable _ _)] at H
    refine H.congr_fun fun r => ?_
    simp only [Function.comp_apply, Equiv.subRight_apply, mask_succ, spline, avg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_sub
        (spline n) (show (2 : ℝ) ≠ 0 by norm_num), smul_eq_mul, Int.cast_sub, Int.cast_one]
    rw [show 2*(x - 1) - (r - 1) = 2*x - r - 1 by ring,
        show 2*(x - 1/2) - (r - 1) = 2*x - r by ring,
        show 2*(x - 1/2) - r = 2*x - r - 1 by ring]
    ring

end Line

section Plane

/-- Integer grid labels in the two coordinates. -/
abbrev Label := ℤ × ℤ

/-- Evaluation of the order-eight spline at scale `j`. -/
def lineWeight (j : ℕ) (k : ℤ) (t : ℝ) : ℝ := spline 6 (2^j * t - k)

/-- Spatial probabilities of the labels, in the complex plane. -/
def weight (j : ℕ) (k : Label) (z : ℂ) : ℝ :=
  lineWeight j k.1 z.re * lineWeight j k.2 z.im

/-- `beta k m` is the probability of the coarser label `k` given the finer `m`. -/
def beta (k m : Label) : ℝ :=
  mask 6 (m.1 - 2*k.1) * mask 6 (m.2 - 2*k.2)

theorem beta_nonneg (k m : Label) : 0 ≤ beta k m :=
  mul_nonneg (mask_nonneg _ _) (mask_nonneg _ _)

theorem weight_nonneg (j : ℕ) (k : Label) (z : ℂ) : 0 ≤ weight j k z :=
  mul_nonneg (spline_nonneg _ _) (spline_nonneg _ _)

theorem weight_contDiff (j : ℕ) (k : Label) : ContDiff ℝ 3 (weight j k) := by
  have hd : ContDiff ℝ 3 (spline 6) :=
    (spline_contDiff 6).of_le (by norm_num)
  have hr : ContDiff ℝ 3 (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ 3 (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  exact (hd.comp ((contDiff_const.mul hr).sub contDiff_const)).mul
    (hd.comp ((contDiff_const.mul hi).sub contDiff_const))

theorem weight_continuous (j : ℕ) (k : Label) : Continuous (weight j k) :=
  (weight_contDiff j k).continuous

private theorem sum_product {f g : ℤ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun k : Label => f k.1 * g k.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-- Each column of the refinement matrix has mass one. -/
theorem beta_column (m : Label) : HasSum (fun k => beta k m) 1 := by
  simpa only [beta, one_mul] using sum_product (mask_column 6 m.1) (mask_column 6 m.2)

/-- At any point and level the label probabilities sum to one. -/
theorem partition (j : ℕ) (z : ℂ) : HasSum (fun k => weight j k z) 1 := by
  simpa only [weight, lineWeight, one_mul] using sum_product (spline_partition 6 (2^j * z.re))
    (spline_partition 6 (2^j * z.im))

theorem weight_le_one (j : ℕ) (k : Label) (z : ℂ) : weight j k z ≤ 1 := by
  have h := partition j z
  exact (h.summable.le_tsum k (fun i _ => weight_nonneg j i z)).trans_eq h.tsum_eq

private theorem line_refinement (j : ℕ) (k : ℤ) (t : ℝ) :
    HasSum (fun m : ℤ => mask 6 (m - 2*k) * lineWeight (j + 1) m t)
      (lineWeight j k t) := by
  have H := (Equiv.subRight (2*k)).hasSum_iff.mpr (spline_refinement 6 (2^j*t - k))
  refine H.congr_fun fun m => ?_
  simp only [lineWeight, Function.comp_apply, Equiv.subRight_apply, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, pow_succ]
  ring_nf

/-- Refinement for order eight in both coordinates. -/
theorem refinement (j : ℕ) (k : Label) (z : ℂ) :
    HasSum (fun m => beta k m * weight (j + 1) m z) (weight j k z) := by
  refine (sum_product (line_refinement j k.1 z.re) (line_refinement j k.2 z.im)).congr_fun
    fun m => ?_
  unfold beta weight
  ring

/-- Coordinate of a label center. -/
def coord (j : ℕ) (k : ℤ) : ℝ := (k + 4 : ℝ) / 2^j

/-- Center of the square supporting the spatial weight. -/
def center (j : ℕ) (k : Label) : ℂ := ⟨coord j k.1, coord j k.2⟩

/-- The disk used for the local field decomposition. -/
def disk (A : ℝ) (j : ℕ) (k : Label) : Set ℂ :=
  Metric.ball (center j k) (A / 2^j)

private theorem coord_scaled (j : ℕ) (k : ℤ) :
    2^j * coord j k = (k : ℝ) + 4 :=
  mul_div_cancel₀ _ (by positivity)

private theorem coord_abs (j : ℕ) (k : ℤ) (t : ℝ) :
    |t - coord j k| * 2^j = |2^j * t - k - 4| := by
  rw [mul_comm, ← abs_of_pos (show (0 : ℝ) < 2^j by positivity), ← abs_mul,
    mul_sub, coord_scaled, abs_of_pos (show (0 : ℝ) < 2^j by positivity)]
  ring_nf

theorem lineWeight_pos_iff (j : ℕ) (k : ℤ) (t : ℝ) :
    0 < lineWeight j k t ↔ |t - coord j k| < 4 / 2^j := by
  rw [lineWeight, spline_pos_iff, lt_div_iff₀ (by positivity), coord_abs, abs_lt]
  norm_num
  grind

/-- The positive set is precisely the interior of a square of side `8 / 2^j`. -/
theorem weight_pos_iff (j : ℕ) (k : Label) (z : ℂ) :
    0 < weight j k z ↔
      |z.re - coord j k.1| < 4 / 2^j ∧ |z.im - coord j k.2| < 4 / 2^j := by
  rw [weight, ← lineWeight_pos_iff, ← lineWeight_pos_iff]
  exact ⟨fun h => ⟨pos_of_mul_pos_left h (spline_nonneg _ _),
    pos_of_mul_pos_right h (spline_nonneg _ _)⟩, fun h => mul_pos h.1 h.2⟩

private theorem center_dist_le {j : ℕ} {k : Label} {z : ℂ} {r : ℝ}
    (hr : |z.re - coord j k.1| ≤ r) (hi : |z.im - coord j k.2| ≤ r) :
    dist z (center j k) ≤ r + r := by
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hr hi)

theorem dist_center_le {j : ℕ} {k : Label} {z : ℂ} (hz : 0 < weight j k z) :
    dist z (center j k) ≤ 8 / 2^j := by
  obtain ⟨hr, hi⟩ := (weight_pos_iff j k z).mp hz
  exact (center_dist_le hr.le hi.le).trans_eq (by ring)

theorem weight_tsupport (j : ℕ) (k : Label) :
    tsupport (weight j k) ⊆ Metric.closedBall (center j k) (8 / 2^j) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro z hz
  exact Metric.mem_closedBall.mpr
    (dist_center_le (lt_of_le_of_ne (weight_nonneg j k z) (Ne.symm hz)))

theorem weight_compactSupport (j : ℕ) (k : Label) : HasCompactSupport (weight j k) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (weight_tsupport j k)

theorem weight_tsupport_disk {A : ℝ} (hA : 8 < A) (j : ℕ) (k : Label) :
    tsupport (weight j k) ⊆ disk A j k :=
  (weight_tsupport j k).trans
    (Metric.closedBall_subset_ball (div_lt_div_of_pos_right hA (by positivity)))

private theorem coord_step (j : ℕ) {k m : ℤ} (hm : mask 6 (m - 2*k) ≠ 0) :
    |coord (j + 1) m - coord j k| ≤ 4 / 2^(j + 1) := by
  have h : 0 ≤ m - 2*k ∧ m - 2*k ≤ 8 := by
    by_contra h
    exact hm (mask_zero 6 (by omega))
  have hl : 0 ≤ (m : ℝ) - 2*k := by exact_mod_cast h.1
  have hr : (m : ℝ) - 2*k ≤ 8 := by exact_mod_cast h.2
  rw [abs_sub_comm, le_div_iff₀ (by positivity), coord_abs, pow_succ, mul_comm ((2 : ℝ)^j),
    mul_assoc, coord_scaled, abs_le]
  constructor <;> linarith

theorem center_step (j : ℕ) {k m : Label} (hm : 0 < beta k m) :
    dist (center (j + 1) m) (center j k) ≤ 8 / 2^(j + 1) := by
  obtain ⟨hr, hi⟩ := mul_ne_zero_iff.mp hm.ne'
  refine (center_dist_le (k := k) (z := center (j + 1) m)
    (coord_step j hr) (coord_step j hi)).trans_eq ?_
  ring

/-- Every positive backward transition yields strictly nested disks. -/
theorem nested {A : ℝ} (hA : 8 < A) (j : ℕ) {k m : Label} (hm : 0 < beta k m) :
    Metric.closedBall (center (j + 1) m) (A / 2^(j + 1)) ⊆ disk A j k := by
  apply Metric.closedBall_subset_ball'
  refine (add_le_add_right (center_step j hm) _).trans_lt ?_
  rw [← add_div, pow_succ, mul_comm ((2 : ℝ)^j), div_mul_eq_div_div]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- There is one strictly positive lower bound at all levels throughout
the radius-three rescaled disks. -/
theorem uniform_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ j k z, dist z (center j k) ≤ 3 / 2^j → c ≤ weight j k z := by
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 7)).exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num)) (spline_continuous 6).continuousOn
  have ht' : 0 < spline 6 t :=
    spline_pos 6 (by linarith [ht.1]) (by norm_num; linarith [ht.2])
  refine ⟨spline 6 t * spline 6 t, mul_pos ht' ht', fun j k z hz => ?_⟩
  have h (a : ℤ) (u : ℝ) (hu : |u - coord j a| ≤ 3 / 2^j) :
      spline 6 t ≤ lineWeight j a u := by
    rw [le_div_iff₀ (by positivity), coord_abs, abs_le] at hu
    exact hmin (show 2^j * u - a ∈ Set.Icc (1 : ℝ) 7 from ⟨by linarith, by linarith⟩)
  rw [dist_eq_norm] at hz
  exact mul_le_mul (h _ _ ((Complex.abs_re_le_norm _).trans hz))
    (h _ _ ((Complex.abs_im_le_norm _).trans hz)) ht'.le (spline_nonneg _ _)

def coarseCoord (s : ℕ) (k : ℤ) : ℤ := (k + 4) / 2^s - 4

/-- Assign the lower-left coarse grid center. Each coordinate is rounded
down by less than one rescaled unit. -/
def coarse (s : ℕ) (k : Label) : Label := (coarseCoord s k.1, coarseCoord s k.2)

private theorem coarseCoord_spec (s : ℕ) (k : ℤ) :
    (coarseCoord s k + 4) * 2^s ≤ k + 4 ∧
    k + 4 < (coarseCoord s k + 4) * 2^s + 2^s := by
  rw [← Int.ediv_eq_iff_of_pos (by positivity)]
  simp [coarseCoord]

private theorem coord_coarse_le (s j : ℕ) (k : ℤ) :
    |coord (j+s) k - coord j (coarseCoord s k)| ≤ 1 / 2^j := by
  have hl : (coarseCoord s k + 4 : ℝ) * 2^s ≤ k + 4 :=
    by exact_mod_cast (coarseCoord_spec s k).1
  have hr : (k : ℝ) + 4 < (coarseCoord s k + 4 : ℝ) * 2^s + 2^s :=
    by exact_mod_cast (coarseCoord_spec s k).2
  have he : (2^j * coord (j+s) k) * 2^s = (k : ℝ) + 4 := by
    rw [mul_right_comm, ← pow_add, coord_scaled]
  rw [le_div_iff₀ (by positivity), coord_abs, abs_le]
  have hp : (0 : ℝ) < 2^s := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith
  · apply le_of_mul_le_mul_right _ hp
    linarith

theorem center_coarse_le (s j : ℕ) (k : Label) :
    dist (center (j+s) k) (center j (coarse s k)) ≤ 2 / 2^j := by
  refine (center_dist_le (k := coarse s k) (z := center (j+s) k)
    (coord_coarse_le s j k.1) (coord_coarse_le s j k.2)).trans_eq ?_
  ring

theorem dist_coarse_le {s : ℕ} {A : ℝ} (hs : A ≤ 2^s)
    {j : ℕ} {k : Label} {z : ℂ}
    (hz : z ∈ Metric.closedBall (center (j+s) k) (A / 2^(j+s))) :
    dist z (center j (coarse s k)) ≤ 3 / 2^j := by
  have hA : A / 2^(j+s) ≤ (1 : ℝ) / 2^j := by
    rw [pow_add, mul_comm ((2 : ℝ)^j), div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hs) (by positivity)
  refine (dist_triangle z (center (j+s) k) _).trans ?_
  refine (add_le_add ((Metric.mem_closedBall.mp hz).trans hA)
    (center_coarse_le s j k)).trans_eq ?_
  ring

theorem coarse_nested {s : ℕ} {A : ℝ} (hA : 8 < A) (hs : A ≤ 2^s)
    (j : ℕ) (k : Label) :
    Metric.closedBall (center (j+s) k) (A / 2^(j+s)) ⊆ disk A j (coarse s k) :=
  fun _ hz => (dist_coarse_le hs hz).trans_lt
    (div_lt_div_of_pos_right (by linarith) (by positivity))

/-- A coarser weight dominates the indicator of the entire fine disk,
including the region where the fine weight vanishes. -/
theorem coarse_cover :
    ∃ M : ℝ, 0 < M ∧ ∀ (A : ℝ) (s : ℕ), A ≤ 2^s → ∀ j k z,
      z ∈ Metric.closedBall (center (j+s) k) (A / 2^(j+s)) →
        1 ≤ M * weight j (coarse s k) z := by
  obtain ⟨c, hc, h⟩ := uniform_lower
  refine ⟨c⁻¹, inv_pos.mpr hc, fun A s hs j k z hz => ?_⟩
  rw [← div_eq_inv_mul, one_le_div hc]
  exact h _ _ _ (dist_coarse_le hs hz)

private def children (s : ℕ) (l : ℤ) : Finset ℤ :=
  Finset.Icc ((l + 4) * 2^s - 4) ((l + 4) * 2^s - 4 + 2^s - 1)

private theorem child_mem (s : ℕ) (k : ℤ) : k ∈ children s (coarseCoord s k) := by
  have h := coarseCoord_spec s k
  exact Finset.mem_Icc.mpr (by omega)

private theorem children_card (s : ℕ) (l : ℤ) :
    (children s l).card = 2^s := by
  rw [children, Int.card_Icc, show (l+4)*2^s - 4 + 2^s - 1 + 1 - ((l+4)*2^s - 4) =
    (2:ℤ)^s by ring]
  have he : (2:ℤ)^s = ↑((2:ℕ)^s) := by norm_cast
  rw [he, Int.toNat_natCast]

/-- Each coarse label has at most `4^s` fine preimages at lag `s`. -/
theorem coarse_fibres (s : ℕ) (K : Finset Label) (l : Label) :
    (K.filter fun k => coarse s k = l).card ≤ 4^s := by
  refine (Finset.card_le_card (t := (children s l.1) ×ˢ (children s l.2)) ?_).trans_eq ?_
  · intro k hk
    rw [← (Finset.mem_filter.mp hk).2]
    exact Finset.mem_product.mpr ⟨child_mem s k.1, child_mem s k.2⟩
  · rw [Finset.card_product, children_card, children_card, ← mul_pow, show (2:ℕ)*2 = 4 by norm_num]

private def window (N : ℕ) (u : ℝ) : Finset ℤ :=
  Finset.Icc (⌊u⌋ - 4 - N) (⌊u⌋ - 4 + N)

private theorem window_mem {N : ℕ} {u : ℝ} {k : ℤ} (hu : |u - k - 4| ≤ N) :
    k ∈ window N u := by
  have hl : (k + 4 - N : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by
    push_cast
    linarith [(abs_le.mp hu).1])
  have hr : ⌊u⌋ ≤ (k + 4 + N : ℤ) := by
    have h : u ≤ ((k + 4 + N : ℤ) : ℝ) := by
      push_cast
      linarith [(abs_le.mp hu).2]
    simpa using Int.floor_mono h
  exact Finset.mem_Icc.mpr (by omega)

private theorem window_card (N : ℕ) (u : ℝ) : (window N u).card = 2*N + 1 := by
  rw [window, Int.card_Icc]
  omega

private def square (N j : ℕ) (z : ℂ) : Finset Label :=
  window N (2^j * z.re) ×ˢ window N (2^j * z.im)

private theorem square_card (N j : ℕ) (z : ℂ) : (square N j z).card = (2*N + 1)^2 := by
  simp only [square, Finset.card_product, window_card, sq]

private theorem square_mem {N j : ℕ} {z : ℂ} {k : Label}
    (hz : dist z (center j k) ≤ N / 2^j) : k ∈ square N j z := by
  rw [dist_eq_norm] at hz
  have hr : |z.re - coord j k.1| ≤ N / 2^j := (Complex.abs_re_le_norm _).trans hz
  have hi : |z.im - coord j k.2| ≤ N / 2^j := (Complex.abs_im_le_norm _).trans hz
  rw [le_div_iff₀ (by positivity), coord_abs] at hr hi
  exact Finset.mem_product.mpr ⟨window_mem hr, window_mem hi⟩

/-- Uniform overlap count, independent of the point and scale. -/
theorem overlap {N : ℕ} {A : ℝ} (hN : A ≤ N) (j : ℕ) (z : ℂ) (K : Finset Label) :
    (K.filter fun k => dist z (center j k) ≤ A / 2^j).card ≤ (2*N + 1)^2 := by
  refine (Finset.card_le_card (t := square N j z) ?_).trans_eq (square_card _ _ _)
  intro k hk
  exact square_mem ((Finset.mem_filter.mp hk).2.trans
    (div_le_div_of_nonneg_right hN (by positivity)))

private def hits (R : Set ℂ) (A : ℝ) (j : ℕ) : Set Label :=
  {k | ∃ z ∈ R, dist z (center j k) ≤ A / 2^j}

private theorem hits_subset {R : Set ℂ} (hR : Bornology.IsBounded R) (A : ℝ) :
    ∃ N : ℕ, ∀ j, hits R A j ⊆ (square (N*2^j) j 0 : Set Label) := by
  obtain ⟨r, hr⟩ := hR.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt (r + |A|)
  refine ⟨N, fun j k hk => ?_⟩
  obtain ⟨z, hz, hzk⟩ := hk
  apply square_mem
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]
  have hz' : dist 0 z ≤ r := (dist_comm 0 z).trans_le (Metric.mem_closedBall.mp (hr hz))
  have hA : A / 2^j ≤ |A| := by
    rw [div_le_iff₀ (by positivity)]
    exact (le_abs_self A).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num)))
  exact (dist_triangle 0 z _).trans ((add_le_add hz' (hzk.trans hA)).trans hN.le)

private theorem hits_finite {R : Set ℂ} (hR : Bornology.IsBounded R) (A : ℝ) (j : ℕ) :
    (hits R A j).Finite := by
  obtain ⟨N, hN⟩ := hits_subset hR A
  exact (Finset.finite_toSet _).subset (hN j)

/-- The finite set of labels whose closed disks meet a bounded mark region. -/
def relevant {R : Set ℂ} (hR : Bornology.IsBounded R) (A : ℝ) (j : ℕ) : Finset Label :=
  (hits_finite hR A j).toFinset

theorem mem_relevant {R : Set ℂ} (hR : Bornology.IsBounded R) {A : ℝ} {j : ℕ} {k : Label} :
    k ∈ relevant hR A j ↔ ∃ z ∈ R, dist z (center j k) ≤ A / 2^j :=
  Set.Finite.mem_toFinset _

theorem relevant_card {R : Set ℂ} (hR : Bornology.IsBounded R) (A : ℝ) :
    ∃ C : ℕ, ∀ j, (relevant hR A j).card ≤ C * 4^j := by
  obtain ⟨N, hN⟩ := hits_subset hR A
  refine ⟨(2*N+1)^2, fun j => ?_⟩
  refine (Finset.card_le_card (t := square (N*2^j) j 0)
    (fun k hk => hN j ((mem_relevant hR).mp hk))).trans ?_
  rw [square_card, show (4:ℕ)^j = (2^j)^2 by rw [← pow_mul, mul_comm j, pow_mul]; norm_num,
    ← mul_pow]
  apply Nat.pow_le_pow_left
  rw [add_mul, one_mul, mul_assoc]
  exact Nat.add_le_add_left (one_le_pow₀ (by norm_num)) _

theorem coarse_relevant {R : Set ℂ} (hR : Bornology.IsBounded R)
    {A : ℝ} {s j : ℕ} {k : Label} (hA : 8 < A) (hs : A ≤ 2^s)
    (hk : k ∈ relevant hR A (j+s)) : coarse s k ∈ relevant hR A j := by
  obtain ⟨z, hz, hzk⟩ := (mem_relevant hR).mp hk
  exact (mem_relevant hR).mpr ⟨z, hz, Metric.ball_subset_closedBall
    (coarse_nested hA hs j k (Metric.mem_closedBall.mpr hzk))⟩

theorem relevant_of_pos {R : Set ℂ} (hR : Bornology.IsBounded R)
    {A : ℝ} {j : ℕ} {k : Label} {z : ℂ} (hA : 8 < A) (hz : z ∈ R)
    (hk : 0 < weight j k z) : k ∈ relevant hR A j :=
  (mem_relevant hR).mpr ⟨z, hz, (dist_center_le hk).trans
    (div_le_div_of_nonneg_right hA.le (by positivity))⟩

open Filter Topology in
theorem center_tendsto {z : ℂ} {p : ℕ → Label} (hp : ∀ j, 0 < weight j (p j) z) :
    Tendsto (fun j => center j (p j)) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun j => (dist_comm _ _).trans_le (dist_center_le (hp j)))
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop 8)

end Plane

section Law

open ProbabilityTheory
open scoped ENNReal

/-- Forward transition obtained by Bayes' rule. On a zero-probability
row we use the next marginal to keep the kernel Markov everywhere. -/
def forward (j : ℕ) (p : ℂ × Label) (m : Label) : ℝ :=
  if weight j p.2 p.1 = 0 then weight (j+1) m p.1
  else beta p.2 m * weight (j+1) m p.1 / weight j p.2 p.1

theorem forward_nonneg (j : ℕ) (p : ℂ × Label) (m : Label) : 0 ≤ forward j p m := by
  unfold forward
  split
  · exact weight_nonneg _ _ _
  · exact div_nonneg (mul_nonneg (beta_nonneg _ _) (weight_nonneg _ _ _)) (weight_nonneg _ _ _)

theorem forward_sum (j : ℕ) (p : ℂ × Label) : HasSum (forward j p) 1 := by
  by_cases hz : weight j p.2 p.1 = 0
  · exact (partition (j+1) p.1).congr_fun fun m => by simp only [forward, hz, ↓reduceIte]
  · have h := (refinement j p.2 p.1).div_const (weight j p.2 p.1)
    rw [div_self hz] at h
    exact h.congr_fun fun m => by simp only [forward, hz, ↓reduceIte]

theorem weight_forward (j : ℕ) (z : ℂ) (k m : Label) :
    weight j k z * forward j (z, k) m = beta k m * weight (j+1) m z := by
  by_cases hz : weight j k z = 0
  · have h := refinement j k z
    have hl := h.summable.le_tsum m (fun i _ =>
      mul_nonneg (beta_nonneg k i) (weight_nonneg (j+1) i z))
    rw [h.tsum_eq, hz] at hl
    rw [hz, zero_mul]
    exact le_antisymm (mul_nonneg (beta_nonneg _ _) (weight_nonneg _ _ _)) hl
  · simp only [forward, hz, ↓reduceIte, mul_div_cancel₀ _ hz]

private theorem forward_measurable (j : ℕ) (m : Label) :
    Measurable (fun p => forward j p m) := by
  apply measurable_from_prod_countable_left
  intro k
  have hw := (weight_continuous j k).measurable
  have hv := (weight_continuous (j+1) m).measurable
  exact Measurable.ite (measurableSet_eq_fun hw measurable_const)
    hv (((measurable_const (a := beta k m)).mul hv).div hw)

variable {B : Type*} [MeasurableSpace B]

private def pmf (f : Label → ℝ) (hn : ∀ k, 0 ≤ f k) (hs : HasSum f 1) : PMF Label := by
  refine ⟨fun k => ENNReal.ofReal (f k), CompleteLattice.summable.hasSum_iff.mpr ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs.summable, hs.tsum_eq, ENNReal.ofReal_one]

private def discrete (f : B → Label → ℝ) (hn : ∀ b k, 0 ≤ f b k)
    (hs : ∀ b, HasSum (f b) 1) (hm : ∀ k, Measurable (fun b => f b k)) :
    Kernel B Label where
  toFun b := (pmf (f b) (hn b) (hs b)).toMeasure
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s h
    simp only [PMF.toMeasure_apply _ h]
    apply Measurable.tsum
    intro k
    by_cases hk : k ∈ s
    · simp only [Set.indicator_of_mem hk]
      exact (hm k).ennreal_ofReal
    · simp only [Set.indicator_of_notMem hk]
      exact measurable_const

private instance discrete_markov (f : B → Label → ℝ) (hn : ∀ b k, 0 ≤ f b k)
    (hs : ∀ b, HasSum (f b) 1) (hm : ∀ k, Measurable (fun b => f b k)) :
    IsMarkovKernel (discrete f hn hs hm) :=
  ⟨fun b => inferInstanceAs (IsProbabilityMeasure (pmf (f b) (hn b) (hs b)).toMeasure)⟩

private theorem discrete_apply (f : B → Label → ℝ) (hn : ∀ b k, 0 ≤ f b k)
    (hs : ∀ b, HasSum (f b) 1) (hm : ∀ k, Measurable (fun b => f b k))
    (b : B) (k : Label) : discrete f hn hs hm b {k} = ENNReal.ofReal (f b k) :=
  PMF.toMeasure_apply_singleton (pmf (f b) (hn b) (hs b)) k (measurableSet_singleton _)

/-! ### A kernel on infinite histories

Coordinate zero stores the marked point, so the same family of transition
kernels works for all marks. The label of level `j` is in coordinate `j+1`.
-/

private abbrev State : ℕ → Type
  | 0 => ℂ
  | _ + 1 => Label

private instance stateMeasurable : ∀ n, MeasurableSpace (State n)
  | 0 => inferInstanceAs (MeasurableSpace ℂ)
  | _ + 1 => inferInstanceAs (MeasurableSpace Label)

private abbrev Past (n : ℕ) := ∀ i : Finset.Iic n, State i
private abbrev Walk := ∀ i : ℕ, State i

private def mark (n : ℕ) (u : Past n) : ℂ := u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩

private theorem mark_measurable (n : ℕ) : Measurable (mark n) :=
  measurable_pi_apply (X := fun i : Finset.Iic n => State i)
    ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩

private def last (j : ℕ) (u : Past (j+1)) : Label :=
  u ⟨j+1, Finset.mem_Iic.mpr le_rfl⟩

private theorem last_measurable (j : ℕ) : Measurable (last j) :=
  measurable_pi_apply (X := fun i : Finset.Iic (j+1) => State i)
    ⟨j+1, Finset.mem_Iic.mpr le_rfl⟩

private def initial (z : ℂ) : Past 0 :=
  (MeasurableEquiv.piUnique (fun i : Finset.Iic (0:ℕ) => State i.val)).symm z

private theorem initial_measurable : Measurable initial :=
  (MeasurableEquiv.piUnique (fun i : Finset.Iic (0:ℕ) => State i.val)).symm.measurable

private theorem mark_initial (z : ℂ) : mark 0 (initial z) = z :=
  (MeasurableEquiv.piUnique (fun i : Finset.Iic (0:ℕ) => State i.val)).apply_symm_apply z

private def step : (n : ℕ) → Kernel (Past n) (State (n+1))
  | 0 => (discrete (fun z k => weight 0 k z) (fun z k => weight_nonneg _ k z)
      (partition 0) (fun k => (weight_continuous 0 k).measurable)).comap
        (mark 0) (mark_measurable 0)
  | j+1 => (discrete (forward j) (forward_nonneg j) (forward_sum j)
      (forward_measurable j)).comap (fun u => (mark (j+1) u, last j u))
        ((mark_measurable (j+1)).prodMk (last_measurable j))

private instance step_markov : ∀ n, IsMarkovKernel (step n)
  | 0 => by rw [step]; infer_instance
  | j+1 => by rw [step]; infer_instance

private theorem step_zero (z : ℂ) (k : Label) :
    step 0 (initial z) {k} = ENNReal.ofReal (weight 0 k z) := by
  rw [step, Kernel.comap_apply, discrete_apply, mark_initial]

private theorem step_succ (j : ℕ) (u : Past (j+1)) (m : Label) :
    step (j+1) u {m} = ENNReal.ofReal (forward j (mark (j+1) u, last j u) m) := by
  rw [step, Kernel.comap_apply, discrete_apply]

private def forget (w : Walk) (j : ℕ) : Label := w (j+1)

private theorem forget_measurable : Measurable forget :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (X := State) (j+1)

/-- The joint label law conditional on the marked point. -/
def labels : Kernel ℂ (ℕ → Label) :=
  ((Kernel.traj step 0).comap initial initial_measurable).map forget

instance labels_markov : IsMarkovKernel labels := by
  unfold labels
  exact Kernel.IsMarkovKernel.map _ forget_measurable

private theorem labels_apply (z : ℂ) {E : Set (ℕ → Label)} (hE : MeasurableSet E) :
    labels z E = Kernel.traj step 0 (initial z) (forget ⁻¹' E) := by
  rw [labels, Kernel.map_apply _ forget_measurable, Kernel.comap_apply,
    Measure.map_apply forget_measurable hE]

theorem pick_measurable (j : ℕ) (k : Label) :
    MeasurableSet {p : ℕ → Label | p j = k} :=
  (measurable_pi_apply j) (measurableSet_singleton _)

private theorem pick_zero (z : ℂ) (k : Label) :
    labels z {p | p 0 = k} = ENNReal.ofReal (weight 0 k z) := by
  rw [labels_apply z (pick_measurable 0 k), ← step_zero,
    ← Kernel.map_traj_succ_self (κ := step) (a := 0),
    Kernel.map_apply _ (measurable_pi_apply _),
    Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
  rfl

open Preorder in
private theorem mark_partial (z : ℂ) (j : ℕ) :
    ∀ᵐ u ∂Kernel.partialTraj step 0 j (initial z), mark j u = z := by
  rw [← Kernel.traj_map_frestrictLe_apply,
    ae_map_iff (measurable_frestrictLe _).aemeasurable
      (measurableSet_eq_fun (mark_measurable j) measurable_const)]
  have he : ∀ᵐ u ∂(Kernel.traj step 0 (initial z)).map (frestrictLe 0), mark 0 u = z := by
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
      ae_dirac_iff (measurableSet_eq_fun (mark_measurable 0) measurable_const)]
    exact mark_initial z
  exact ae_of_ae_map (measurable_frestrictLe _).aemeasurable he

private def pad (j : ℕ) (u : Past (j+1)) (i : ℕ) : Label :=
  if h : i ≤ j then u ⟨i+1, Finset.mem_Iic.mpr (Nat.succ_le_succ h)⟩ else 0

private theorem pad_measurable (j : ℕ) : Measurable (pad j) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i ≤ j
  · simp only [pad, dite_eq_left hi]
    exact measurable_pi_apply (X := fun a : Finset.Iic (j+1) => State a)
      ⟨i+1, Finset.mem_Iic.mpr (Nat.succ_le_succ hi)⟩
  · simp only [pad, dite_eq_right hi]
    exact measurable_const

open Preorder in
private theorem attach (z : ℂ) (j : ℕ) {k m : Label} {E : Set (ℕ → Label)}
    (hE : MeasurableSet E)
    (hd : ∀ p q : ℕ → Label, (∀ i ≤ j, p i = q i) → (p ∈ E ↔ q ∈ E))
    (hk : ∀ p ∈ E, p j = k) :
    labels z (E ∩ {p | p (j+1) = m}) =
      ENNReal.ofReal (forward j (z,k) m) * labels z E := by
  let S := pad j ⁻¹' E
  have hS : MeasurableSet S := hE.preimage (pad_measurable j)
  have he : forget ⁻¹' E = frestrictLe (j+1) ⁻¹' S := by
    ext w
    exact hd (forget w) (pad j (frestrictLe (j+1) w)) (fun i hi => by
      simp only [forget, pad, dite_eq_left hi]; rfl)
  have hp : forget ⁻¹' (E ∩ {p | p (j+1) = m}) =
      (fun w : Walk => (frestrictLe (j+1) w, w (j+1+1))) ⁻¹' (S ×ˢ {m}) := by
    rw [Set.preimage_inter, he]
    rfl
  rw [labels_apply z (hE.inter (pick_measurable _ _)), hp,
    ← Measure.map_apply ((measurable_frestrictLe _).prodMk (measurable_pi_apply _))
      (hS.prod (measurableSet_singleton _)),
    ← Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le _),
    Measure.compProd_apply_prod hS (measurableSet_singleton _),
    labels_apply z hE, he,
    ← Measure.map_apply (measurable_frestrictLe _) hS, Kernel.traj_map_frestrictLe_apply,
    ← setLIntegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae (mark_partial z (j+1))] with u hu hz
  have hlast : last j u = k := by
    have h := hk (pad j u) hu
    simpa only [pad, last, dite_eq_left (le_refl j)] using h
  rw [step_succ, hz, hlast]

private theorem pick_pair_of_marginal (z : ℂ) (j : ℕ) (k m : Label)
    (h : labels z {p | p j = k} = ENNReal.ofReal (weight j k z)) :
    labels z ({p | p j = k} ∩ {p | p (j+1) = m}) =
      ENNReal.ofReal (beta k m * weight (j+1) m z) := by
  rw [attach z j (k := k) (pick_measurable _ _) (fun p q hpq => by
    simp only [Set.mem_ofPred_eq, hpq j le_rfl]) (fun _ hp => hp), h,
    mul_comm, ← ENNReal.ofReal_mul (weight_nonneg _ _ _), weight_forward]

/-- The infinite path has the prescribed marginal distribution at every level. -/
theorem marginal (z : ℂ) (j : ℕ) (k : Label) :
    labels z {p | p j = k} = ENNReal.ofReal (weight j k z) := by
  induction j generalizing k with
  | zero => exact pick_zero z k
  | succ j ih =>
    let E := fun m : Label => {p : ℕ → Label | p j = m} ∩ {p | p (j+1) = k}
    have he : {p : ℕ → Label | p (j+1) = k} = ⋃ m, E m := by
      ext p
      simp [E]
    have hd : Pairwise (Function.onFun Disjoint E) := by
      intro m n hmn
      exact Set.disjoint_left.mpr fun p hp hq => hmn (Eq.trans (Eq.symm hp.1) hq.1)
    have hm (m : Label) : MeasurableSet (E m) := (pick_measurable _ _).inter (pick_measurable _ _)
    have hs := (beta_column k).mul_right (weight (j+1) k z)
    rw [one_mul] at hs
    rw [he, measure_iUnion hd hm]
    conv_rhs => rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (beta_nonneg _ _) (weight_nonneg _ _ _)) hs.summable]
    exact tsum_congr fun m => pick_pair_of_marginal z j m k (ih m)

/-- The reverse transition probabilities do not depend on the mark. -/
theorem backward (z : ℂ) (j : ℕ) (k m : Label) :
    labels z ({p | p j = k} ∩ {p | p (j+1) = m}) =
      ENNReal.ofReal (beta k m) * labels z {p | p (j+1) = m} := by
  rw [pick_pair_of_marginal z j k m (marginal z j k), marginal, ENNReal.ofReal_mul
    (beta_nonneg _ _)]

/-- Event specifying all labels through and including level `j`. -/
def cylinder (j : ℕ) (p : ℕ → Label) : Set (ℕ → Label) := {q | ∀ i ≤ j, q i = p i}

theorem cylinder_zero (p : ℕ → Label) : cylinder 0 p = {q | q 0 = p 0} := by
  ext q
  simp [cylinder]

theorem cylinder_succ (j : ℕ) (p : ℕ → Label) :
    cylinder (j+1) p = cylinder j p ∩ {q | q (j+1) = p (j+1)} := by
  ext q
  refine ⟨fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩, fun h i hi => ?_⟩
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · exact h.2
  · exact h.1 _ (by omega)

theorem cylinder_measurable (j : ℕ) (p : ℕ → Label) : MeasurableSet (cylinder j p) := by
  induction j with
  | zero => rw [cylinder_zero]; exact pick_measurable _ _
  | succ j ih => rw [cylinder_succ]; exact ih.inter (pick_measurable _ _)

/-- Product of the numerical backward probabilities. -/
def backMass (j : ℕ) (p : ℕ → Label) : ℝ :=
  ∏ i ∈ Finset.range j, beta (p i) (p (i+1))

theorem backMass_nonneg (j : ℕ) (p : ℕ → Label) : 0 ≤ backMass j p :=
  Finset.prod_nonneg fun _ _ => beta_nonneg _ _

/-- Exact finite-history probabilities, including histories with a zero row. -/
theorem history_probability (z : ℂ) (j : ℕ) (p : ℕ → Label) :
    labels z (cylinder j p) = ENNReal.ofReal (weight j (p j) z * backMass j p) := by
  induction j with
  | zero => simp [cylinder_zero, marginal, backMass]
  | succ j ih =>
    have hd (u v : ℕ → Label) (he : ∀ i ≤ j, u i = v i) :
        u ∈ cylinder j p ↔ v ∈ cylinder j p :=
      ⟨fun hu i hi => (he i hi).symm.trans (hu i hi),
       fun hv i hi => (he i hi).trans (hv i hi)⟩
    have hb : backMass (j+1) p = backMass j p * beta (p j) (p (j+1)) :=
      Finset.prod_range_succ _ _
    rw [cylinder_succ, attach z j (k := p j) (cylinder_measurable _ _) hd
      (fun u hu => hu j le_rfl), ih, ← ENNReal.ofReal_mul (forward_nonneg _ _ _), hb]
    congr 1
    rw [← mul_assoc, mul_comm (forward _ _ _), weight_forward]
    ring

/-- Finite histories ending at a given label are parametrized by their
earlier labels. Values beyond the specified level never enter the formulas. -/
def ending (j : ℕ) (k : Label) (h : Fin j → Label) (i : ℕ) : Label :=
  if hi : i < j then h ⟨i, hi⟩ else k

@[simp] theorem ending_last (j : ℕ) (k : Label) (h : Fin j → Label) :
    ending j k h j = k := by simp [ending]

theorem cylinder_union (j : ℕ) (k : Label) :
    (⋃ h, cylinder j (ending j k h)) = {p | p j = k} := by
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨h, hh⟩
    exact (hh _ le_rfl).trans (ending_last _ _ _)
  · intro hp
    refine ⟨fun i => p i.val, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · rw [ending_last]
      exact hp
    · simp [ending, hi]

theorem cylinder_disjoint (j : ℕ) (k : Label) :
    Pairwise (Function.onFun Disjoint (fun h => cylinder j (ending j k h))) := by
  intro h g hne
  refine Set.disjoint_left.mpr fun p hp hq => hne (funext fun i => ?_)
  have he := (hp i.val i.isLt.le).symm.trans (hq i.val i.isLt.le)
  simpa only [ending, dite_eq_left i.isLt] using he

private theorem backMass_sum_of_pos (j : ℕ) (k : Label) {z : ℂ} (hz : 0 < weight j k z) :
    HasSum (fun h => backMass j (ending j k h)) 1 := by
  have he := measure_iUnion (μ := labels z) (cylinder_disjoint j k)
    (fun h => cylinder_measurable j (ending j k h))
  rw [cylinder_union, marginal] at he
  simp_rw [history_probability, ending_last, ENNReal.ofReal_mul (weight_nonneg _ _ _)] at he
  rw [ENNReal.tsum_mul_left] at he
  have hs : ∑' h, ENNReal.ofReal (backMass j (ending j k h)) = 1 := by
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hz)
      ENNReal.ofReal_ne_top).mp
    rw [mul_one]
    exact he.symm
  have H := ENNReal.hasSum_toReal (hs.trans_ne (by simp))
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hs, ENNReal.toReal_one] at H
  exact H.congr_fun fun _ => (ENNReal.toReal_ofReal (backMass_nonneg _ _)).symm

/-- A weighted integral over an entire history differs from the integral
over the current label by a constant independent of the mark. -/
theorem history_real (z : ℂ) (j : ℕ) (p : ℕ → Label) :
    (labels z).real (cylinder j p) =
      backMass j p * (labels z).real {q | q j = p j} := by
  rw [measureReal_def, history_probability,
    ENNReal.toReal_ofReal (mul_nonneg (weight_nonneg _ _ _) (backMass_nonneg _ _)),
    measureReal_def, marginal, ENNReal.toReal_ofReal (weight_nonneg _ _ _), mul_comm]

/-! ### Extension of an arbitrary finite marked law -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

abbrev Augmented (Ω : Type*) := Ω × (ℕ → Label)

/-- Information before assigning the labels, pulled back to the extension. -/
abbrev beforeLabels (Ω : Type*) [m : MeasurableSpace Ω] : MeasurableSpace (Augmented Ω) :=
  m.comap Prod.fst

theorem beforeLabels_le : beforeLabels Ω ≤ inferInstanceAs (MeasurableSpace (Augmented Ω)) :=
  measurable_iff_comap_le.mp measurable_fst

/-- Attach the same kernel to a prelimit or limiting marked measure. -/
abbrev extend (μ : Measure Ω) {X : Ω → ℂ} (hX : Measurable X) : Measure (Augmented Ω) :=
  μ ⊗ₘ labels.comap X hX

variable (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℂ} (hX : Measurable X)

theorem extend_fst : (extend μ hX).map Prod.fst = μ :=
  Measure.fst_compProd _ _

theorem conditional_history_event {E : Set (ℕ → Label)} (hE : MeasurableSet E) :
    (fun w : Augmented Ω => (labels (X w.1)).real E) =ᵐ[extend μ hX]
      (extend μ hX)[(Prod.snd ⁻¹' E).indicator (fun _ => (1 : ℝ)) | beforeLabels Ω] := by
  have hm : Measurable (fun a => (labels (X a)).real E) :=
    ((labels.measurable_coe hE).comp hX).ennreal_toReal
  have hpre : Measurable[beforeLabels Ω] (fun w : Augmented Ω => (labels (X w.1)).real E) :=
    hm.comp (Measurable.of_comap_le le_rfl)
  have hi : Integrable (fun w : Augmented Ω => (labels (X w.1)).real E) (extend μ hX) := by
    refine Integrable.of_bound (hm.comp measurable_fst).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun w => (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  refine ae_eq_condExp_of_forall_setIntegral_eq beforeLabels_le
    ((integrable_const _).indicator (hE.preimage measurable_snd))
    (fun _ _ _ => hi.integrableOn) ?_ hpre.aestronglyMeasurable
  rintro _ ⟨s, hs, rfl⟩ _
  rw [← setIntegral_map hs hm.aestronglyMeasurable measurable_fst.aemeasurable, extend_fst,
    setIntegral_indicator (hE.preimage measurable_snd), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, show (Prod.fst : Augmented Ω → Ω) ⁻¹' s ∩ Prod.snd ⁻¹' E = s ×ˢ E from rfl,
    extend, Measure.compProd_apply_prod hs hE]
  exact integral_toReal (((labels.measurable_coe hE).comp hX).aemeasurable)
    (ae_of_all _ fun _ => measure_lt_top _ _)

/-- The weights are versions of the conditional probabilities of the
selected labels given all data preceding the randomization. -/
theorem law (j : ℕ) (k : Label) :
    (fun w : Augmented Ω => weight j k (X w.1)) =ᵐ[extend μ hX]
      (extend μ hX)[({w | w.2 j = k} : Set (Augmented Ω)).indicator
        (fun _ => (1 : ℝ)) | beforeLabels Ω] := by
  have H := conditional_history_event μ hX (pick_measurable j k)
  have he : (Prod.snd : Augmented Ω → (ℕ → Label)) ⁻¹' {p | p j = k} =
      {w | w.2 j = k} := rfl
  simp only [measureReal_def, marginal, ENNReal.toReal_ofReal (weight_nonneg _ _ _), he] at H
  exact H

theorem history_law (j : ℕ) (p : ℕ → Label) :
    (fun w : Augmented Ω => weight j (p j) (X w.1) * backMass j p) =ᵐ[extend μ hX]
      (extend μ hX)[(Prod.snd ⁻¹' cylinder j p).indicator
        (fun _ => (1 : ℝ)) | beforeLabels Ω] := by
  have H := conditional_history_event μ hX (cylinder_measurable j p)
  simp only [measureReal_def, history_probability,
    ENNReal.toReal_ofReal (mul_nonneg (weight_nonneg _ _ _) (backMass_nonneg _ _))] at H
  exact H

theorem measurePreserving_fst : MeasurePreserving Prod.fst (extend μ hX) μ :=
  ⟨measurable_fst, extend_fst μ hX⟩

/-- Test a label event against an integrable observable on the original law. -/
theorem integral_label_event {E : Set (ℕ → Label)} (hE : MeasurableSet E)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    (∫ w in Prod.snd ⁻¹' E, f w.1 ∂extend μ hX) =
      ∫ a, (labels (X a)).real E * f a ∂μ := by
  have hm : MeasurableSet ((Prod.snd : Augmented Ω → (ℕ → Label)) ⁻¹' E) :=
    hE.preimage measurable_snd
  have hi : Integrable (fun w : Augmented Ω => f w.1) (extend μ hX) :=
    (measurePreserving_fst μ hX).integrable_comp_of_integrable hf
  rw [← integral_indicator hm, Measure.integral_compProd (hi.indicator hm)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have he : (fun p : ℕ → Label =>
      ((Prod.snd : Augmented Ω → (ℕ → Label)) ⁻¹' E).indicator (fun w => f w.1) (a, p)) =
      E.indicator (fun _ => f a) := by
    funext p
    by_cases hp : p ∈ E <;> simp [hp]
  dsimp only
  rw [he, integral_indicator_const _ hE, smul_eq_mul]
  rfl

theorem integral_pick (j : ℕ) (k : Label) {f : Ω → ℝ} (hf : Integrable f μ) :
    (∫ w in {w : Augmented Ω | w.2 j = k}, f w.1 ∂extend μ hX) =
      ∫ a, weight j k (X a) * f a ∂μ := by
  have H := integral_label_event μ hX (pick_measurable j k) hf
  simp only [measureReal_def, marginal, ENNReal.toReal_ofReal (weight_nonneg _ _ _)] at H
  exact H

/-- One history contributes the terminal spatial test times its numerical
backward probability, for the same marked law on both sides. -/
theorem integral_history (j : ℕ) (p : ℕ → Label) {f : Ω → ℝ} (hf : Integrable f μ) :
    (∫ w in Prod.snd ⁻¹' cylinder j p, f w.1 ∂extend μ hX) =
      backMass j p * ∫ a, weight j (p j) (X a) * f a ∂μ := by
  rw [integral_label_event μ hX (cylinder_measurable j p) hf, ← integral_const_mul]
  simp_rw [history_real]
  simp only [measureReal_def, marginal,
    ENNReal.toReal_ofReal (weight_nonneg _ _ _), mul_assoc]

omit [IsFiniteMeasure μ] in
theorem ae_weight_pos :
    ∀ᵐ w ∂extend μ hX, ∀ j, 0 < weight j (w.2 j) (X w.1) := by
  rw [ae_all_iff]
  intro j
  have h : ∀ᵐ w ∂extend μ hX, ∀ k, w.2 j = k → 0 < weight j k (X w.1) := by
    rw [ae_all_iff]
    intro k
    refine Measure.ae_compProd_of_ae_ae ?_ (ae_of_all _ fun a => ?_)
    · exact MeasurableSet.imp ((pick_measurable j k).preimage measurable_snd)
        (measurableSet_lt measurable_const
          ((weight_continuous j k).measurable.comp (hX.comp measurable_fst)))
    · by_cases hk : 0 < weight j k (X a)
      · exact ae_of_all _ fun _ _ => hk
      · have hz : labels (X a) {p | p j = k} = 0 := by
          rw [marginal, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hk)]
        exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ hp he => (hp he).elim
  exact h.mono fun w hw => hw (w.2 j) rfl

omit [IsFiniteMeasure μ] in
theorem ae_beta_pos :
    ∀ᵐ w ∂extend μ hX, ∀ j, 0 < beta (w.2 j) (w.2 (j+1)) := by
  rw [ae_all_iff]
  intro j
  have h : ∀ᵐ w ∂extend μ hX, ∀ k m, w.2 j = k ∧ w.2 (j+1) = m → 0 < beta k m := by
    simp only [ae_all_iff]
    intro k m
    by_cases hm : 0 < beta k m
    · exact ae_of_all _ fun _ _ => hm
    have hE := (pick_measurable j k).inter (pick_measurable (j+1) m)
    refine Measure.ae_compProd_of_ae_ae ?_ (ae_of_all _ fun a => ?_)
    · exact MeasurableSet.imp (hE.preimage measurable_snd)
        (measurableSet_lt measurable_const measurable_const)
    · have hz : labels (X a) ({p | p j = k} ∩ {p | p (j+1) = m}) = 0 := by
        rw [backward, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hm), zero_mul]
      exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ hp he => (hp he).elim
  exact h.mono fun w hw => hw _ _ ⟨rfl, rfl⟩

theorem weight_center_pos (j : ℕ) (k : Label) : 0 < weight j k (center j k) := by
  rw [weight_pos_iff]
  simp only [center, sub_self, abs_zero]
  constructor <;> positivity

/-- The backward probabilities of all histories ending at `k` sum to one,
independently of both the base sample and the marked point. -/
theorem backMass_sum (j : ℕ) (k : Label) :
    HasSum (fun h => backMass j (ending j k h)) 1 :=
  backMass_sum_of_pos j k (weight_center_pos j k)

omit [IsFiniteMeasure μ] in
theorem ae_nested {A : ℝ} (hA : 8 < A) :
    ∀ᵐ w ∂extend μ hX, ∀ j,
      Metric.closedBall (center (j+1) (w.2 (j+1))) (A / 2^(j+1)) ⊆ disk A j (w.2 j) :=
  (ae_beta_pos μ hX).mono fun _ hw j => nested hA j (hw j)

omit [IsFiniteMeasure μ] in
theorem ae_location :
    ∀ᵐ w ∂extend μ hX, ∀ j, dist (X w.1) (center j (w.2 j)) ≤ 8 / 2^j :=
  (ae_weight_pos μ hX).mono fun _ hw j => dist_center_le (hw j)

open Filter Topology in
omit [IsFiniteMeasure μ] in
/-- The labels alone recover the mark almost surely. -/
theorem ae_center_tendsto :
    ∀ᵐ w ∂extend μ hX, Tendsto (fun j => center j (w.2 j)) atTop (𝓝 (X w.1)) :=
  (ae_weight_pos μ hX).mono fun _ hw => center_tendsto hw

theorem ae_relevant {R : Set ℂ} (hR : Bornology.IsBounded R)
    {A : ℝ} (hA : 8 < A) (hXR : ∀ᵐ a ∂μ, X a ∈ R) :
    ∀ᵐ w ∂extend μ hX, ∀ j, w.2 j ∈ relevant hR A j := by
  have hm : ∀ᵐ w ∂extend μ hX, X w.1 ∈ R :=
    (measurePreserving_fst μ hX).quasiMeasurePreserving.ae hXR
  filter_upwards [hm, ae_weight_pos μ hX] with w hw hw'
  exact fun j => relevant_of_pos hR hA hw (hw' j)

end Law

section Finite

open ProbabilityTheory
open scoped ENNReal

/-! ### Finite histories on bounded mark regions

An atom is coded by a tuple with `j+1` labels. For the raw information,
a tuple is attached to the original sample by extending it arbitrarily
past the current level. Invariance of raw events under this operation is
proved below. No conditioning on a null event is needed.
-/

abbrev Prefix (j : ℕ) := Fin (j+1) → Label

def record (j : ℕ) (p : ℕ → Label) : Prefix j := fun i => p i.val

def fill (j : ℕ) (q : Prefix j) (i : ℕ) : Label :=
  if h : i < j+1 then q ⟨i,h⟩ else 0

theorem record_fill (j : ℕ) (q : Prefix j) : record j (fill j q) = q := by
  funext i
  simp only [record, fill, dite_eq_left i.isLt]

theorem fill_record (j : ℕ) (p : ℕ → Label) {i : ℕ} (hi : i ≤ j) :
    fill j (record j p) i = p i := by
  simp [record, fill, Nat.lt_succ_of_le hi]

theorem record_eq_iff (j : ℕ) (p r : ℕ → Label) :
    record j p = record j r ↔ ∀ i ≤ j, p i = r i := by
  exact ⟨fun h i hi => congrFun h ⟨i, Nat.lt_succ_of_le hi⟩,
    fun h => funext fun i => h i (Nat.le_of_lt_succ i.isLt)⟩

theorem record_set (j : ℕ) (q : Prefix j) :
    {p | record j p = q} = cylinder j (fill j q) := by
  ext p
  have h := record_eq_iff j p (fill j q)
  rw [record_fill] at h
  exact h

theorem record_measurable (j : ℕ) : Measurable (record j) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.val

/-- Nonnegative history probabilities prior to averaging the mark. -/
def probability (j : ℕ) (q : Prefix j) (z : ℂ) :=
  backMass j (fill j q) * weight j (fill j q j) z

theorem probability_nonneg (j : ℕ) (q : Prefix j) (z : ℂ) : 0 ≤ probability j q z :=
  mul_nonneg (backMass_nonneg j _) (weight_nonneg _ _ _)

theorem probability_continuous (j : ℕ) (q : Prefix j) : Continuous (probability j q) :=
  continuous_const.mul (weight_continuous j _)

theorem record_probability (z : ℂ) (j : ℕ) (q : Prefix j) :
    labels z {p | record j p = q} = ENNReal.ofReal (probability j q z) := by
  rw [record_set, history_probability, probability, mul_comm]

/-- Admissible *individual* label sets may depend on the level. -/
def Valid (K : ℕ → Finset Label) (j : ℕ) (p : ℕ → Label) : Prop :=
  (∀ i ≤ j, p i ∈ K i) ∧ ∀ i < j, 0 < beta (p i) (p (i+1))

open scoped Classical in
def histories (K : ℕ → Finset Label) (j : ℕ) : Finset (Prefix j) :=
  (Fintype.piFinset (fun i : Fin (j+1) => K i)).filter
    (fun q => ∀ i < j, 0 < beta (fill j q i) (fill j q (i+1)))

theorem mem_histories (K : ℕ → Finset Label) (j : ℕ) (p : ℕ → Label) :
    record j p ∈ histories K j ↔ Valid K j p := by
  rw [histories, Finset.mem_filter, Fintype.mem_piFinset]
  refine and_congr ⟨fun h i hi => h ⟨i, Nat.lt_succ_of_le hi⟩,
    fun h i => h i (Nat.le_of_lt_succ i.isLt)⟩ ?_
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [fill_record j p (le_of_lt hi), fill_record j p (Nat.succ_le_of_lt hi)]

theorem valid_fill {K : ℕ → Finset Label} {j : ℕ} {q : Prefix j}
    (hq : q ∈ histories K j) : Valid K j (fill j q) := by
  rw [← mem_histories, record_fill]
  exact hq

theorem Valid.mono {K : ℕ → Finset Label} {i j : ℕ} {p : ℕ → Label}
    (h : Valid K j p) (hij : i ≤ j) : Valid K i p :=
  ⟨fun _ hl => h.1 _ (hl.trans hij), fun _ hl => h.2 _ (hl.trans_le hij)⟩

/-- Membership in `K` is required only for positive spatial probabilities. -/
def Covers (K : ℕ → Finset Label) (z : ℂ) : Prop :=
  ∀ j k, 0 < weight j k z → k ∈ K j

theorem record_mem_of_pos {K : ℕ → Finset Label} {j : ℕ} {q : Prefix j} {z : ℂ}
    (hz : Covers K z) (hq : 0 < probability j q z) : q ∈ histories K j := by
  let p := fill j q
  have hw : 0 < weight j (p j) z := pos_of_mul_pos_right hq (backMass_nonneg _ _)
  have hp : 0 < backMass j p := pos_of_mul_pos_left hq (weight_nonneg _ _ _)
  have hb (i : ℕ) (hi : i < j) : 0 < beta (p i) (p (i+1)) := by
    refine lt_of_le_of_ne (beta_nonneg _ _) fun he => hp.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) he.symm
  have hpos (i : ℕ) (hi : i ≤ j) : 0 < weight i (p i) z := by
    induction hi using Nat.decreasingInduction with
    | self => exact hw
    | of_succ i hi ih =>
      have he := refinement i (p i) z
      exact (mul_pos (hb i hi) ih).trans_le ((he.summable.le_tsum (p (i+1)) (fun m _ =>
        mul_nonneg (beta_nonneg _ _) (weight_nonneg _ _ _))).trans_eq he.tsum_eq)
  have hv : Valid K j p := ⟨fun i hi => hz _ _ (hpos i hi), hb⟩
  exact (record_fill j q) ▸ (mem_histories K j p).mpr hv

/-- Exact normalization on a finite list of histories. -/
theorem normalized {K : ℕ → Finset Label} {z : ℂ} (hz : Covers K z) (j : ℕ) :
    ∑ q : histories K j, probability j q z = 1 := by
  let E := fun q : Prefix j => {p | record j p = q}
  have hd : Pairwise (Function.onFun Disjoint E) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hp hq => h (Eq.trans (Eq.symm hp) hq)
  have hm (q : Prefix j) : MeasurableSet (E q) :=
    record_measurable j (measurableSet_singleton q)
  have h := measure_iUnion (μ := labels z) hd hm
  rw [Set.iUnion_eq_univ_iff.mpr (fun p => ⟨record j p, rfl⟩), measure_univ] at h
  have hs : ∀ q ∉ histories K j, labels z (E q) = 0 := by
    intro q hq
    unfold E
    rw [record_probability, ENNReal.ofReal_eq_zero]
    exact le_of_not_gt fun hp => hq (record_mem_of_pos hz hp)
  rw [tsum_eq_sum hs, ← Finset.sum_attach] at h
  apply ENNReal.ofReal_eq_one.mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => probability_nonneg _ _ _)]
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl (fun q _ => (record_probability z j q.val).symm)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Read a finite tuple from an augmented sample. -/
def picked (j : ℕ) (w : Augmented Ω) : Prefix j := record j w.2

/-- Attach a fixed history to an unlabelled sample. -/
def tag (p : ℕ → Label) (a : Ω) : Augmented Ω := (a, p)

theorem picked_measurable (j : ℕ) : Measurable (picked (Ω := Ω) j) :=
  (record_measurable j).comp measurable_snd

theorem picked_event_measurable (j : ℕ) (q : Prefix j) :
    MeasurableSet {w : Augmented Ω | picked j w = q} :=
  picked_measurable j (measurableSet_singleton _)

variable (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℂ} (hX : Measurable X)
    {K : ℕ → Finset Label}

theorem ae_mem_histories (hc : ∀ᵐ a ∂μ, Covers K (X a)) (j : ℕ) :
    ∀ᵐ w ∂extend μ hX, picked j w ∈ histories K j := by
  have h := (measurePreserving_fst μ hX).quasiMeasurePreserving.ae hc
  filter_upwards [h, ae_weight_pos μ hX, ae_beta_pos μ hX] with w hw hw' hw''
  exact (mem_histories _ _ _).mpr
    ⟨fun i _ => hw i _ (hw' i), fun i _ => hw'' i⟩

theorem restrict_atom (j : ℕ) (q : Prefix j) :
    ((extend μ hX).restrict {w | picked j w = q}).map Prod.fst =
      μ.withDensity (fun a => ENNReal.ofReal (probability j q (X a))) := by
  ext s hs
  have he : (Prod.fst : Augmented Ω → Ω) ⁻¹' s ∩ {w | picked j w = q} =
      s ×ˢ {p | record j p = q} := rfl
  have hm : MeasurableSet {p | record j p = q} :=
    record_measurable j (measurableSet_singleton q)
  rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs), he,
    extend, Measure.compProd_apply_prod hs hm,
    withDensity_apply _ hs]
  exact lintegral_congr fun a => record_probability (X a) j q

theorem record_law (j : ℕ) (q : Prefix j) :
    (fun w : Augmented Ω => probability j q (X w.1)) =ᵐ[extend μ hX]
      (extend μ hX)[({w | picked j w = q} : Set (Augmented Ω)).indicator
        (fun _ => (1 : ℝ)) | beforeLabels Ω] := by
  have hm : MeasurableSet {p | record j p = q} :=
    record_measurable j (measurableSet_singleton q)
  have H := conditional_history_event μ hX hm
  simp only [measureReal_def, record_probability, ENNReal.toReal_ofReal
    (probability_nonneg _ _ _)] at H
  exact H

/-- The unsigned history law on any event determined by the original sample
and the tuple of labels. This applies with the same tags to all prelimit laws. -/
theorem split_event (hc : ∀ᵐ a ∂μ, Covers K (X a)) (j : ℕ) {s : Set (Augmented Ω)}
    (hs : MeasurableSet s)
    (hread : ∀ w, w ∈ s ↔ tag (fill j (picked j w)) w.1 ∈ s) :
    ((extend μ hX).restrict s).map Prod.fst =
      ∑ q : histories K j, (μ.restrict (tag (fill j q) ⁻¹' s)).withDensity
        (fun a => ENNReal.ofReal (probability j q (X a))) := by
  let E := fun q : Prefix j => {w : Augmented Ω | picked j w = q}
  have hm (q : Prefix j) : MeasurableSet (s ∩ E q) := hs.inter (picked_event_measurable _ _)
  have hd : (histories K j : Set (Prefix j)).PairwiseDisjoint (fun q => s ∩ E q) :=
    fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ h₁ h₂ =>
      hne (Eq.trans (Eq.symm h₁.2) h₂.2)
  have he : s =ᵐ[extend μ hX] ⋃ q ∈ histories K j, s ∩ E q := by
    filter_upwards [ae_mem_histories μ hX hc j] with w hw
    rw [Set.mem_iUnion₂]
    exact ⟨fun h => ⟨picked j w, hw, h, rfl⟩,
      fun h => h.elim fun _ h' => h'.2.1⟩
  rw [Measure.restrict_congr_set he, Measure.restrict_biUnion_finset hd hm,
    Measure.map_sum measurable_fst.aemeasurable, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun q _ => ?_
  have ht : MeasurableSet (tag (fill j q) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  have hp : s ∩ E q = Prod.fst ⁻¹' (tag (fill j q) ⁻¹' s) ∩ E q := by
    ext w
    by_cases hw : picked j w = q
    · have h := hread w
      rw [hw] at h
      exact and_congr h Iff.rfl
    · exact iff_of_false (fun h => hw h.2) (fun h => hw h.2)
  rw [hp, ← Measure.restrict_restrict (measurable_fst ht), ← Measure.restrict_map measurable_fst ht]
  unfold E
  rw [restrict_atom, restrict_withDensity ht]

end Finite

section Raw

open ProbabilityTheory
open scoped ENNReal

/-- Raw exterior observations indexed by spatial scale and label.
The first usable scale is `start`. Only the nestedness of exteriors
over transitions of positive probability is required. -/
structure Scheme (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  K : ℕ → Finset Label
  start : ℕ
  base : MeasurableSpace Ω
  ext : ℕ → Label → MeasurableSpace Ω
  base_le : base ≤ mΩ
  ext_le : ∀ j k, ext j k ≤ base
  deeper : ∀ j, start ≤ j → ∀ k ∈ K j, ∀ m ∈ K (j+1), 0 < beta k m →
    ext j k ≤ ext (j+1) m

namespace Scheme

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (D : Scheme Ω)

/-- The base data and the labels through the current level. -/
abbrev view (j : ℕ) : MeasurableSpace (Augmented Ω) :=
  D.base.comap Prod.fst ⊔ (⊤ : MeasurableSpace (Prefix j)).comap (picked j)

/-- A raw event is determined by the base and finite tuple. In every
admissible history its section is measurable for the current exterior. -/
abbrev raw (j : ℕ) : MeasurableSpace (Augmented Ω) :=
  D.view j ⊓ ⨅ p : ℕ → Label, ⨅ _ : Valid D.K j p, (D.ext j (p j)).map (tag p)

theorem raw_view (j : ℕ) : D.raw j ≤ D.view j := inf_le_left

theorem raw_le (j : ℕ) : D.raw j ≤ inferInstanceAs (MeasurableSpace (Augmented Ω)) := by
  refine (D.raw_view j).trans (sup_le
    ((MeasurableSpace.comap_mono D.base_le).trans measurable_fst.comap_le) ?_)
  have hm : (⊤ : MeasurableSpace (Prefix j)) ≤ inferInstanceAs (MeasurableSpace (Prefix j)) :=
    fun s _ => (Set.to_countable s).measurableSet
  exact (MeasurableSpace.comap_mono hm).trans (picked_measurable j).comap_le

theorem tag_measurable {j : ℕ} {p : ℕ → Label} (hp : Valid D.K j p) :
    Measurable[D.ext j (p j), D.raw j] (tag p) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  exact inf_le_right.trans ((iInf_le _ p).trans (iInf_le _ hp))

theorem raw_picked (j : ℕ) : Measurable[D.raw j, ⊤] (picked j) := by
  rw [measurable_iff_comap_le]
  refine le_inf le_sup_right (le_iInf fun p => le_iInf fun _ => ?_)
  rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
  exact (show Measurable[D.ext j (p j), ⊤] (fun _ : Ω => record j p) from
    measurable_const).comap_le

theorem raw_label (j : ℕ) :
    Measurable[D.raw j] (fun w : Augmented Ω => w.2 j) := by
  have h : Measurable[⊤] (fun q : Prefix j => q (Fin.last j)) := measurable_from_top
  exact h.comp (D.raw_picked j)

theorem read_event {j : ℕ} {s : Set (Augmented Ω)} (hs : MeasurableSet[D.raw j] s)
    (w : Augmented Ω) : w ∈ s ↔ tag (fill j (picked j w)) w.1 ∈ s := by
  have hv := D.raw_view j _ hs
  unfold view at hv
  rw [← MeasurableSpace.comap_prodMk] at hv
  obtain ⟨t, _, rfl⟩ := hv
  simp only [Set.mem_preimage, tag, picked, record_fill]

theorem view_succ (j : ℕ) : D.view j ≤ D.view (j+1) := by
  let cut : Prefix (j+1) → Prefix j := fun q i => q i.castSucc
  have h : Measurable[⊤, ⊤] cut := fun _ _ => trivial
  refine sup_le_sup le_rfl ?_
  have ht := MeasurableSpace.comap_mono (g := picked (Ω := Ω) (j+1)) h.comap_le
  rw [MeasurableSpace.comap_comp] at ht
  exact ht

theorem raw_succ (j : ℕ) (hj : D.start ≤ j) : D.raw j ≤ D.raw (j+1) := by
  refine le_inf ((D.raw_view j).trans (D.view_succ j)) ?_
  refine le_iInf fun p => le_iInf fun hp => ?_
  have hmono : D.ext j (p j) ≤ D.ext (j+1) (p (j+1)) :=
    D.deeper j hj _ (hp.1 j (by omega)) _ (hp.1 _ le_rfl) (hp.2 _ (by omega))
  rw [← MeasurableSpace.comap_le_iff_le_map]
  exact (D.tag_measurable (hp.mono (Nat.le_succ j))).comap_le.trans hmono

/-- The raw filtration requires no completion. All observed labels are
available, and the current exterior contains the earlier exteriors. -/
def filtration : Filtration ℕ (inferInstance : MeasurableSpace (Augmented Ω)) where
  seq n := D.raw (D.start + n)
  mono' := monotone_nat_of_le_succ fun _ => D.raw_succ _ (Nat.le_add_right _ _)
  le' _ := D.raw_le _

variable (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℂ} (hX : Measurable X)

theorem split (hc : ∀ᵐ a ∂μ, Covers D.K (X a)) (j : ℕ) {s : Set (Augmented Ω)}
    (hs : MeasurableSet[D.raw j] s) :
    ((extend μ hX).restrict s).map Prod.fst =
      ∑ q : histories D.K j, (μ.restrict (tag (fill j q) ⁻¹' s)).withDensity
        (fun a => ENNReal.ofReal (probability j q (X a))) :=
  split_event μ hX hc j (D.raw_le j _ hs) (D.read_event hs)

end Scheme

/-- The label sets are closed under positive backward moves. -/
def ParentClosed (K : ℕ → Finset Label) : Prop :=
  ∀ j k m, m ∈ K (j+1) → 0 < beta k m → k ∈ K j

theorem backMass_pos_iff (j : ℕ) (p : ℕ → Label) :
    0 < backMass j p ↔ ∀ i < j, 0 < beta (p i) (p (i+1)) := by
  constructor
  · intro h i hi
    exact lt_of_le_of_ne (beta_nonneg _ _) fun he =>
      h.ne' (Finset.prod_eq_zero (Finset.mem_range.mpr hi) he.symm)
  · exact fun h => Finset.prod_pos fun i hi => h i (Finset.mem_range.mp hi)

theorem ParentClosed.valid {K : ℕ → Finset Label} (hK : ParentClosed K)
    {j : ℕ} {p : ℕ → Label} (hk : p j ∈ K j) (hp : 0 < backMass j p) : Valid K j p := by
  have hb := (backMass_pos_iff j p).mp hp
  refine ⟨?_, hb⟩
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact hk
  | of_succ i hi ih => exact hK _ _ _ ih (hb i hi)

def earlier (j : ℕ) (p : ℕ → Label) (i : Fin j) := p i.val

theorem earlier_ending (j : ℕ) (k : Label) (h : Fin j → Label) :
    earlier j (ending j k h) = h := by
  funext i
  simp only [earlier, ending, dite_eq_left i.isLt]

theorem current_earlier_iff (j : ℕ) (p : ℕ → Label) (k : Label) (h : Fin j → Label) :
    p j = k ∧ earlier j p = h ↔ p ∈ cylinder j (ending j k h) := by
  constructor
  · rintro ⟨rfl, rfl⟩ i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact (ending_last _ _ _).symm
    · simp only [ending, dite_eq_left hi, earlier]
  · intro hp
    refine ⟨(hp _ le_rfl).trans (ending_last _ _ _), ?_⟩
    funext i
    exact (hp i i.isLt.le).trans (congrFun (earlier_ending j k h) i)

open scoped Classical in
/-- Previous tuples of positive numerical probability, at a fixed label. -/
def ancestors (K : ℕ → Finset Label) (j : ℕ) (k : Label) : Finset (Fin j → Label) :=
  (Fintype.piFinset (fun i : Fin j => K i)).filter (fun h => 0 < backMass j (ending j k h))

theorem mem_ancestors {K : ℕ → Finset Label} (hK : ParentClosed K) {j : ℕ}
    {k : Label} (hk : k ∈ K j) (h : Fin j → Label) :
    h ∈ ancestors K j k ↔ 0 < backMass j (ending j k h) := by
  rw [ancestors, Finset.mem_filter, Fintype.mem_piFinset]
  refine and_iff_right_of_imp fun hp i => ?_
  have hv := hK.valid (p := ending j k h) ((ending_last _ _ _).symm ▸ hk) hp
  exact (congrFun (earlier_ending j k h) i) ▸ hv.1 i i.isLt.le

theorem ancestors_total {K : ℕ → Finset Label} (hK : ParentClosed K) {j : ℕ}
    {k : Label} (hk : k ∈ K j) :
    ∑ h ∈ ancestors K j k, backMass j (ending j k h) = 1 := by
  have hz (h) (hh : h ∉ ancestors K j k) : backMass j (ending j k h) = 0 :=
    le_antisymm (le_of_not_gt fun hp => hh ((mem_ancestors hK hk h).mpr hp))
      (backMass_nonneg _ _)
  exact (hasSum_sum_of_ne_finset_zero hz).unique (backMass_sum j k)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : Ω → ℂ}

theorem current_earlier_event (j : ℕ) (k : Label) (h : Fin j → Label) :
    {w : Augmented Ω | w.2 j = k ∧ earlier j w.2 = h} =
      Prod.snd ⁻¹' cylinder j (ending j k h) :=
  Set.ext fun w => current_earlier_iff j w.2 k h

theorem current_earlier_law (μ : Measure Ω) [IsFiniteMeasure μ] (hX : Measurable X)
    (j : ℕ) (k : Label) (h : Fin j → Label) :
    (fun w : Augmented Ω => backMass j (ending j k h) * weight j k (X w.1)) =ᵐ[extend μ hX]
      (extend μ hX)[({w : Augmented Ω | w.2 j = k ∧ earlier j w.2 = h}).indicator
        (fun _ => (1 : ℝ)) | beforeLabels Ω] := by
  rw [current_earlier_event]
  have hh := history_law μ hX j (ending j k h)
  simp only [ending_last] at hh
  exact Filter.EventuallyEq.trans (ae_of_all _ fun _ => mul_comm _ _) hh

theorem ae_ancestors (μ : Measure Ω) [IsFiniteMeasure μ] (hX : Measurable X)
    {K : ℕ → Finset Label} (hK : ParentClosed K) (hc : ∀ᵐ a ∂μ, Covers K (X a)) (j : ℕ) :
    ∀ᵐ w ∂extend μ hX, w.2 j ∈ K j ∧ earlier j w.2 ∈ ancestors K j (w.2 j) := by
  filter_upwards [ae_mem_histories μ hX hc j] with w hw
  have hv := (mem_histories K j w.2).mp hw
  have hk := hv.1 j le_rfl
  refine ⟨hk, (mem_ancestors hK hk _).mpr ((backMass_pos_iff _ _).mpr ?_)⟩
  have he := (current_earlier_iff j w.2 _ _).mp ⟨rfl, rfl⟩
  intro i hi
  rw [← he i hi.le, ← he (i+1) hi]
  exact hv.2 i hi

namespace Scheme

variable (D : Scheme Ω)

theorem visible (j : ℕ) (k : Label) {s : Set (Augmented Ω)}
    (hs : MeasurableSet[(D.ext j k).comap Prod.fst] s) :
    MeasurableSet[D.raw j] ({w : Augmented Ω | w.2 j = k} ∩ s) := by
  obtain ⟨t, ht, rfl⟩ := hs
  refine ⟨?_, MeasurableSpace.measurableSet_iInf.mpr fun p =>
    MeasurableSpace.measurableSet_iInf.mpr fun _ => ?_⟩
  · have hl := D.raw_view j _ ((D.raw_label j) (measurableSet_singleton k))
    have hle : D.base.comap Prod.fst ≤ D.view j := le_sup_left
    exact hl.inter (hle _ ⟨t, D.ext_le j k _ ht, rfl⟩)
  · change MeasurableSet[D.ext j (p j)] (tag p ⁻¹' ({w | w.2 j = k} ∩ Prod.fst ⁻¹' t))
    by_cases hp : p j = k
    · subst k
      have he : tag p ⁻¹' ({w : Augmented Ω | w.2 j = p j} ∩ Prod.fst ⁻¹' t) = t := by
        ext a
        exact ⟨fun ha => ha.2, fun ha => ⟨rfl, ha⟩⟩
      rw [he]
      exact ht
    · have h : tag p ⁻¹' {w : Augmented Ω | w.2 j = k} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ha => hp ha
      rw [Set.preimage_inter, h, Set.empty_inter]
      exact @MeasurableSet.empty Ω (D.ext j (p j))

theorem sections (hK : ParentClosed D.K) {j : ℕ} {s : Set (Augmented Ω)}
    (hs : MeasurableSet[D.raw j] s) {k : Label} (hk : k ∈ D.K j)
    {h : Fin j → Label} (hh : h ∈ ancestors D.K j k) :
    ∃ t : Set (Augmented Ω), MeasurableSet[(D.ext j k).comap Prod.fst] t ∧
      ∀ w : Augmented Ω, w.2 j = k → earlier j w.2 = h → (w ∈ s ↔ w ∈ t) := by
  let p := ending j k h
  have ep : p j = k := ending_last j k h
  have hp : Valid D.K j p := hK.valid (by rw [ep]; exact hk)
    ((mem_ancestors hK hk h).mp hh)
  have ht : MeasurableSet[D.ext j k] (tag p ⁻¹' s) := by
    exact (congrArg (fun l => MeasurableSet[D.ext j l] (tag p ⁻¹' s)) ep).mp
      (D.tag_measurable hp hs)
  refine ⟨Prod.fst ⁻¹' (tag p ⁻¹' s), ⟨_, ht, rfl⟩, ?_⟩
  intro w hw he
  have hr : picked j w = picked j (tag p w.1) :=
    (record_eq_iff j w.2 p).mpr ((current_earlier_iff j w.2 k h).mp ⟨hw, he⟩)
  have hv := D.read_event hs w
  rw [hr] at hv
  exact hv.trans (D.read_event hs (tag p w.1)).symm

/-- The full raw sections interface, with the *same* assigned labels,
conditional laws and terminal exterior information. -/
def labelSections (μ : Measure Ω) [IsFiniteMeasure μ] (hX : Measurable X)
    (hK : ParentClosed D.K) (hc : ∀ᵐ a ∂μ, Covers D.K (X a)) (j : ℕ) :
    Transverse.LabelSections (extend μ hX) (D.raw j) (beforeLabels Ω)
      (D.K j) (fun w => w.2 j) (fun k w => weight j k (X w.1)) where
  F_le := D.raw_le _
  base_le := beforeLabels_le
  G k := (D.ext j k).comap Prod.fst
  exterior_le k := MeasurableSpace.comap_mono ((D.ext_le j k).trans D.base_le)
  visible k _ hs := D.visible j k hs
  η := Fin j → Label
  I := ancestors D.K j
  prior w := earlier j w.2
  β k h := backMass j (ending j k h)
  nonneg _ _ _ _ := backMass_nonneg _ _
  total _ hk := ancestors_total hK hk
  supported := ae_ancestors μ hX hK hc j
  atom_meas k h := by
    rw [current_earlier_event]
    exact (cylinder_measurable _ _).preimage measurable_snd
  sections _ hs _ hk _ hh := D.sections hK hs hk hh
  w_nonneg _ _ := weight_nonneg _ _ _
  label_law k := law μ hX j k
  history_law k _ h _ := current_earlier_law μ hX j k h

/-- Selection of any exterior observable at the current label is raw
measurable, including unbounded real or complex observables. -/
theorem measurable_selected {E : Type*} [MeasurableSpace E] (j : ℕ) (f : Label → Ω → E)
    (hf : ∀ k, Measurable[D.ext j k] (f k)) :
    Measurable[D.raw j] (fun w : Augmented Ω => f (w.2 j) w.1) := by
  intro s hs
  have he : (fun w : Augmented Ω => f (w.2 j) w.1) ⁻¹' s =
      ⋃ k, {w : Augmented Ω | w.2 j = k} ∩ Prod.fst ⁻¹' (f k ⁻¹' s) := by
    ext w
    rw [Set.mem_iUnion]
    exact ⟨fun hw => ⟨w.2 j, rfl, hw⟩, fun h => by
      obtain ⟨k, h₁, h₂⟩ := h
      change w.2 j = k at h₁
      subst k
      exact h₂⟩
  rw [he]
  exact MeasurableSet.iUnion fun k => D.visible j k ⟨_, hf k hs, rfl⟩

variable (μ : Measure Ω) [IsFiniteMeasure μ] (hX : Measurable X)

/-- The base is generated before randomizing labels and can include less
than the original data. Only the mark needs to be base measurable. -/
def observation (hb : Measurable[D.base] X) :
    LabelObservation (extend μ hX) D.filtration (D.base.comap Prod.fst) (beforeLabels Ω) where
  base_le := MeasurableSpace.comap_mono D.base_le
  hidden_le := beforeLabels_le
  ι n := Prefix (D.start + n)
  countable _ := inferInstance
  L n := picked (D.start + n)
  measurable _ _ := picked_event_measurable _ _
  observed n := D.raw_view (D.start + n)
  probabilities n q := by
    have hp : Measurable[D.base.comap Prod.fst] (fun w : Augmented Ω =>
        probability (D.start + n) q (X w.1)) :=
      ((probability_continuous _ _).measurable.comp hb).comp (Measurable.of_comap_le le_rfl)
    exact hp.aestronglyMeasurable.congr (record_law μ hX _ _)

open Filter Topology in
omit [IsFiniteMeasure μ] in
theorem mark_revealed :
    AEStronglyMeasurable[⨆ n, D.filtration n]
      (fun w : Augmented Ω => X w.1) (extend μ hX) := by
  let c := fun n (w : Augmented Ω) => center (D.start+n) (w.2 (D.start+n))
  have hm (n : ℕ) : Measurable[D.filtration n] (c n) :=
    (measurable_of_countable (center _)).comp (D.raw_label _)
  have ht : Tendsto (fun n => D.start+n) atTop atTop :=
    (tendsto_add_atTop_nat D.start).congr' (Eventually.of_forall fun _ => Nat.add_comm _ _)
  refine ⟨fun w => limUnder atTop (fun n => c n w), ?_, ?_⟩
  · exact @StronglyMeasurable.limUnder ℕ (Augmented Ω) ℂ (⨆ n, D.filtration n) _ _
      atTop _ c _ _ (fun n => (hm n).stronglyMeasurable.mono (le_iSup D.filtration n))
  · exact (ae_center_tendsto μ hX).mono fun _ h => (h.comp ht).limUnder_eq.symm

end Scheme
end Raw

section Spatial

open Filter Topology

variable {R U : Set ℂ} {A : ℝ}

/-- Every possible parent disk contains the entire child disk. -/
theorem relevant_parentClosed (hR : Bornology.IsBounded R) (hA : 8 < A) :
    ParentClosed (relevant hR A) := by
  intro j k m hm hb
  obtain ⟨z, hz, hzm⟩ := (mem_relevant hR).mp hm
  exact (mem_relevant hR).mpr ⟨z, hz, Metric.ball_subset_closedBall
    (nested hA j hb (Metric.mem_closedBall.mpr hzm))⟩

theorem relevant_covers (hR : Bornology.IsBounded R) (hA : 8 < A)
    {z : ℂ} (hz : z ∈ R) : Covers (relevant hR A) z :=
  fun _ _ hp => relevant_of_pos hR hA hz hp

/-- One starting scale suffices for all disks that can meet the mark
region. The choice depends only on the region, domain and enlargement. -/
theorem eventually_inside (hR : IsCompact R) (hU : IsOpen U) (hi : R ⊆ U) (A : ℝ) :
    ∀ᶠ j in atTop, ∀ k ∈ relevant hR.isBounded A j,
      Metric.closedBall (center j k) (A / 2^j) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := hR.exists_thickening_subset_open hU hi
  have ht : Tendsto (fun j : ℕ => (A + A) / 2^j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop _
  filter_upwards [ht.eventually_lt_const hδ] with j hj
  intro k hk y hy
  obtain ⟨z, hz, hzk⟩ := (mem_relevant hR.isBounded).mp hk
  apply hsub
  apply Metric.mem_thickening_iff.mpr
  rw [add_div] at hj
  exact ⟨z, hz, (dist_triangle_right y z _).trans_lt
    ((add_le_add (Metric.mem_closedBall.mp hy) hzk).trans_lt hj)⟩

end Spatial
end Peres.Splines
end
