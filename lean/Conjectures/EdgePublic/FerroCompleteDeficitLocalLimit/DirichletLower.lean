import Mathlib
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.TreeMerge
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.RiemannLimits
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.SingleBoxUpper

namespace Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section
open Finset Real

/- The endpoint convention is encoded by a ghost value at each end of the
   one-dimensional interval. The Dirichlet ghost value is zero. The Neumann
   value repeats the endpoint. Both bases use frequencies indexed from zero. -/

def dAngle (l : ℕ) (k : Fin l) : ℝ := ((k.val : ℝ) + 1) * π / ((l : ℝ) + 1)
def nAngle (l : ℕ) (k : Fin l) : ℝ := (k.val : ℝ) * π / (l : ℝ)
def dEig (l : ℕ) (k : Fin l) : ℝ := 1 - cos (dAngle l k)
def nEig (l : ℕ) (k : Fin l) : ℝ := 1 - cos (nAngle l k)

def dMode (l : ℕ) (k x : Fin l) : ℝ :=
  √(2 / ((l : ℝ) + 1)) * sin (((x.val : ℝ) + 1) * dAngle l k)
def nMode (l : ℕ) (k x : Fin l) : ℝ :=
  √((if k.val = 0 then 1 else 2) / (l : ℝ)) *
    cos (((x.val : ℝ) + 1 / 2) * nAngle l k)

def pathLap (d : Bool) (l : ℕ) (x y : Fin l) : ℝ :=
  (if x = y then 1 else 0) -
    (if y.val + 1 = x.val ∨ d = false ∧ x.val = 0 ∧ x = y then 1 / 2 else 0) -
    (if x.val + 1 = y.val ∨ d = false ∧ x.val + 1 = l ∧ x = y then 1 / 2 else 0)

def dLap := pathLap true
def nLap := pathLap false

lemma pathLap_symm (d : Bool) (l : ℕ) (x y : Fin l) :
    pathLap d l x y = pathLap d l y x := by
  by_cases h : x = y
  · rw [h]
  · simp only [pathLap, h, Ne.symm h, and_false, or_false, ↓reduceIte]
    ring

private lemma lap_recurrence (d : Bool) (l : ℕ) (x : Fin l) (f : ℝ → ℝ)
    (h0 : f (-1) = if d then 0 else f 0)
    (hL : f l = if d then 0 else f ((l : ℝ) - 1)) :
    (∑ y : Fin l, pathLap d l x y * f y.val) =
      f x.val - 1 / 2 * f ((x.val : ℝ) - 1) - 1 / 2 * f ((x.val : ℝ) + 1) := by
  have left :
      (∑ y : Fin l, (if y.val + 1 = x.val ∨ d = false ∧ x.val = 0 ∧ x = y
        then (1 : ℝ) / 2 else 0) * f y.val) = 1 / 2 * f ((x.val : ℝ) - 1) := by
    by_cases hx : x.val = 0
    · cases d <;> simp [hx, h0, ite_mul]
    · let z : Fin l := ⟨x.val - 1, by omega⟩
      rw [Finset.sum_eq_single z]
      · have hz : z.val + 1 = x.val := by dsimp [z]; omega
        have he : (z.val : ℝ) + 1 = x.val := by exact_mod_cast hz
        rw [ite_eq_left (Or.inl hz), show (x.val : ℝ) - 1 = z.val by linarith]
      · intro y _ h
        have hy : y.val + 1 ≠ x.val := by
          intro hh; apply h; ext; dsimp [z]; omega
        simp [hy, hx]
      · simp
  have right :
      (∑ y : Fin l, (if x.val + 1 = y.val ∨ d = false ∧ x.val + 1 = l ∧ x = y
        then (1 : ℝ) / 2 else 0) * f y.val) = 1 / 2 * f ((x.val : ℝ) + 1) := by
    by_cases hx : x.val + 1 = l
    · have he : (x.val : ℝ) + 1 = l := by exact_mod_cast hx
      have hh (y : Fin l) : l ≠ y.val := by omega
      rw [he, hL, show (l : ℝ) - 1 = x.val by linarith]
      cases d <;> simp [hx, hh, ite_mul]
    · let z : Fin l := ⟨x.val + 1, by omega⟩
      rw [Finset.sum_eq_single z]
      · rw [ite_eq_left (Or.inl (show x.val + 1 = z.val from rfl))]
        simp [z]
      · intro y _ h
        have hy : x.val + 1 ≠ y.val := by
          intro hh; apply h; ext; dsimp [z]; omega
        simp [hy, hx]
      · simp
  simp only [pathLap, sub_mul, Finset.sum_sub_distrib, left, right]
  simp [ite_mul]

lemma dAngle_end (l : ℕ) (k : Fin l) :
    ((l : ℝ) + 1) * dAngle l k = (k.val + 1 : ℕ) * π := by
  simp only [dAngle, Nat.cast_add, Nat.cast_one]
  field_simp

lemma nAngle_end (l : ℕ) (k : Fin l) :
    (l : ℝ) * nAngle l k = (k.val : ℝ) * π := by
  have hl : (l : ℝ) ≠ 0 := by exact_mod_cast k.pos.ne'
  unfold nAngle
  field_simp

lemma dEig_mode (l : ℕ) (k x : Fin l) :
    (∑ y : Fin l, dLap l x y * dMode l k y) = dEig l k * dMode l k x := by
  let f (u : ℝ) := √(2 / ((l : ℝ) + 1)) * sin ((u + 1) * dAngle l k)
  have h0 : f (-1) = 0 := by simp [f]
  have hL : f l = 0 := by simp only [f, dAngle_end, sin_nat_mul_pi, mul_zero]
  change (∑ y : Fin l, pathLap true l x y * f y.val) = dEig l k * f x.val
  rw [lap_recurrence true l x f h0 hL]
  dsimp only [f, dEig]
  rw [show ((x.val : ℝ) - 1 + 1) * dAngle l k =
      ((x.val : ℝ) + 1) * dAngle l k - dAngle l k by ring,
    show ((x.val : ℝ) + 1 + 1) * dAngle l k =
      ((x.val : ℝ) + 1) * dAngle l k + dAngle l k by ring,
    Real.sin_sub, Real.sin_add]
  ring

lemma nEig_mode (l : ℕ) (k x : Fin l) :
    (∑ y : Fin l, nLap l x y * nMode l k y) = nEig l k * nMode l k x := by
  let f (u : ℝ) := √((if k.val = 0 then 1 else 2) / (l : ℝ)) *
    cos ((u + 1 / 2) * nAngle l k)
  have h0 : f (-1) = f 0 := by
    dsimp [f]
    rw [show (-1 + 1 / 2) * nAngle l k = -((0 + 1 / 2) * nAngle l k) by ring, cos_neg]
  have hL : f l = f ((l : ℝ) - 1) := by
    dsimp [f]
    rw [add_mul, show ((l : ℝ) - 1 + 1 / 2) * nAngle l k =
        (l : ℝ) * nAngle l k - 1 / 2 * nAngle l k by ring,
        nAngle_end, Real.cos_add, Real.cos_sub, sin_nat_mul_pi]
    ring
  change (∑ y : Fin l, pathLap false l x y * f y.val) = nEig l k * f x.val
  rw [lap_recurrence false l x f h0 hL]
  dsimp only [f, nEig]
  rw [show ((x.val : ℝ) - 1 + 1 / 2) * nAngle l k =
      ((x.val : ℝ) + 1 / 2) * nAngle l k - nAngle l k by ring,
    show ((x.val : ℝ) + 1 + 1 / 2) * nAngle l k =
      ((x.val : ℝ) + 1 / 2) * nAngle l k + nAngle l k by ring,
    Real.cos_sub, Real.cos_add]
  ring

lemma dAngle_pos (l : ℕ) (k : Fin l) : 0 < dAngle l k := by
  unfold dAngle; positivity

lemma dAngle_lt (l : ℕ) (k : Fin l) : dAngle l k < π := by
  unfold dAngle
  rw [div_lt_iff₀ (by positivity), mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ k.isLt) Real.pi_pos

lemma nAngle_lt (l : ℕ) (k : Fin l) : nAngle l k < π := by
  have hl : (0 : ℝ) < l := by exact_mod_cast k.pos
  unfold nAngle
  rw [div_lt_iff₀ hl, mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast k.isLt) Real.pi_pos

lemma dEig_mono (l : ℕ) : StrictMono (dEig l) := by
  intro k j hk
  apply sub_lt_sub_left
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (dAngle_pos l k).le (dAngle_lt l j).le
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (by exact_mod_cast Nat.succ_lt_succ (show k.val < j.val from hk)) Real.pi_pos) (by positivity)

lemma nEig_mono (l : ℕ) : StrictMono (nEig l) := by
  intro k j hk
  have hl : (0 : ℝ) < l := by exact_mod_cast k.pos
  apply sub_lt_sub_left
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ nAngle l k by unfold nAngle; positivity)
    (nAngle_lt l j).le
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (by exact_mod_cast (show k.val < j.val from hk)) Real.pi_pos) hl

private lemma trig_step_sum (l : ℕ) (a t : ℝ) :
    (∑ x : Fin l, cos (2 * (((x.val : ℝ) + t) * a))) * (2 * sin a) =
      sin (2 * ((l : ℝ) + t) * a - a) - sin (2 * t * a - a) := by
  let g (x : ℕ) := sin (2 * ((x : ℝ) + t) * a - a)
  have h (x : ℕ) : cos (2 * (((x : ℝ) + t) * a)) * (2 * sin a) = g (x+1) - g x := by
    simp only [g, Nat.cast_add, Nat.cast_one]
    rw [show 2 * ((x : ℝ) + 1 + t) * a - a = 2 * ((x : ℝ) + t) * a + a by ring,
      Real.sin_add, Real.sin_sub, ← mul_assoc 2]
    ring
  rw [Finset.sum_mul]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun x => g (x+1) - g x), Finset.sum_range_sub]
  simp [g]

lemma dMode_norm (l : ℕ) (k : Fin l) :
    ∑ x : Fin l, dMode l k x * dMode l k x = 1 := by
  have ha := Real.sin_pos_of_pos_of_lt_pi (dAngle_pos l k) (dAngle_lt l k)
  have hc := trig_step_sum l (dAngle l k) 1
  rw [mul_assoc 2 ((l : ℝ) + 1), dAngle_end, mul_left_comm 2 _ π,
    show 2 * 1 * dAngle l k - dAngle l k = dAngle l k by ring,
    Real.sin_nat_mul_two_pi_sub] at hc
  have he : ∑ x : Fin l, cos (2 * (((x.val : ℝ) + 1) * dAngle l k)) = -1 := by
    apply mul_right_cancel₀ (show 2 * sin (dAngle l k) ≠ 0 by positivity)
    rw [hc]; ring
  simp only [dMode, ← sq, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 / ((l : ℝ) + 1) by positivity),
    Real.sin_sq_eq_half_sub, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma nMode_norm (l : ℕ) (k : Fin l) :
    ∑ x : Fin l, nMode l k x * nMode l k x = 1 := by
  have hl : (0 : ℝ) < l := by exact_mod_cast k.pos
  by_cases hk : k.val = 0
  · simp only [nMode, nAngle, hk, Nat.cast_zero, zero_mul, zero_div, mul_zero, cos_zero,
      ↓reduceIte, mul_one, ← sq, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / (l : ℝ) by positivity),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have ha := Real.sin_pos_of_pos_of_lt_pi (show 0 < nAngle l k by unfold nAngle; positivity)
    (nAngle_lt l k)
  have hc := trig_step_sum l (nAngle l k) (1/2)
  rw [show 2 * ((l : ℝ) + 1 / 2) * nAngle l k - nAngle l k =
      2 * ((l : ℝ) * nAngle l k) by ring,
    show 2 * (1 / 2) * nAngle l k - nAngle l k = 0 by ring,
    nAngle_end, Real.sin_two_mul, Real.sin_nat_mul_pi, Real.sin_zero] at hc
  have he : ∑ x : Fin l, cos (2 * (((x.val : ℝ) + 1/2) * nAngle l k)) = 0 := by
    apply mul_right_cancel₀ (show 2 * sin (nAngle l k) ≠ 0 by positivity)
    rw [hc]; ring
  have hs (x : ℝ) : cos x ^ 2 = 1 / 2 + cos (2 * x) / 2 := by
    rw [Real.cos_two_mul]; ring
  simp only [nMode, hk, ↓reduceIte, ← sq, mul_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 / (l : ℝ) by positivity),
    hs, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, he,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma path_orthogonal {d : Bool} {l : ℕ} {E : Fin l → ℝ}
    {f : Fin l → Fin l → ℝ}
    (hEig : ∀ k x, (∑ y, pathLap d l x y * f k y) = E k * f k x)
    (hmono : StrictMono E) (hnorm : ∀ k, ∑ x, f k x * f k x = 1)
    (k j : Fin l) : ∑ x, f k x * f j x = if k = j then 1 else 0 := by
  by_cases h : k = j
  · simp [h, hnorm]
  rw [ite_eq_right h]
  have he : E k * (∑ x, f k x * f j x) = E j * (∑ x, f k x * f j x) := by
    calc
      _ = ∑ x, (∑ y, pathLap d l x y * f k y) * f j x := by
        simp_rw [hEig k, Finset.mul_sum, mul_assoc]
      _ = ∑ y, f k y * (∑ x, pathLap d l y x * f j x) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [pathLap_symm]; ring
      _ = _ := by
        simp_rw [hEig j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
  exact (mul_eq_zero.mp (show (E k - E j) * (∑ x, f k x * f j x) = 0 by
    rw [sub_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr (hmono.injective.ne h))

lemma dMode_orth (l : ℕ) (k j : Fin l) :
    ∑ x : Fin l, dMode l k x * dMode l j x = if k = j then 1 else 0 :=
  path_orthogonal (d := true) (dEig_mode l) (dEig_mono l) (dMode_norm l) k j

lemma nMode_orth (l : ℕ) (k j : Fin l) :
    ∑ x : Fin l, nMode l k x * nMode l j x = if k = j then 1 else 0 :=
  path_orthogonal (d := false) (nEig_mode l) (nEig_mono l) (nMode_norm l) k j

/-- Tangent line bound for a family of trial states given in an eigenbasis.
    The columns of the trial coefficient matrix have norm at most one. -/
theorem trace_lower_frame {I J : Type*} [Fintype I] [Fintype J]
    (μ : I → ℝ) (r : J → I → ℝ) (t : ℝ) (a : J → ℝ)
    (hframe : ∀ i, ∑ j, r j i ^ 2 ≤ 1) :
    ∑ j, ((1 + t * a j) * (∑ i, r j i ^ 2) - t * (∑ i, μ i * r j i ^ 2)) *
      exp (-t * a j) ≤ ∑ i, exp (-t * μ i) := by
  calc
    _ ≤ ∑ j, ∑ i, exp (-t * μ i) * r j i ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t * μ i + t * a j))
        (show 0 ≤ exp (-t * a j) * r j i ^ 2 by positivity)
      rw [← mul_assoc (exp _), ← Real.exp_add,
        show -t * μ i + t * a j + -t * a j = -t * μ i by ring] at ht
      exact le_trans (by ring_nf; exact le_rfl) ht
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hframe i)

/-- The loss in the trace is controlled directly by the lost norm. -/
theorem trace_lower_truncated {I J : Type*} [Fintype I] [Fintype J]
    (μ : I → ℝ) (r : J → I → ℝ) (t : ℝ) (a w err : J → ℝ)
    (ht : 0 ≤ t) (ha : ∀ j, 0 ≤ a j)
    (hframe : ∀ i, ∑ j, r j i ^ 2 ≤ 1)
    (hmass : ∀ j, w j - err j ≤ ∑ i, r j i ^ 2)
    (henergy : ∀ j, (∑ i, μ i * r j i ^ 2) ≤ a j * w j) :
    ∑ j, (w j - (1 + t * a j) * err j) * exp (-t * a j) ≤
      ∑ i, exp (-t * μ i) := by
  apply le_trans _ (trace_lower_frame μ r t a hframe)
  refine Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left (hmass j)
    (show 0 ≤ 1 + t * a j from add_nonneg zero_le_one (mul_nonneg ht (ha j)))
  linarith [mul_le_mul_of_nonneg_left (henergy j) ht]

lemma dMode_bound (l : ℕ) (k x : Fin l) :
    |dMode l k x| ≤ √(2 / (l : ℝ)) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast k.pos
  rw [dMode, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)).trans
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hl (by linarith))

lemma nMode_bound (l : ℕ) (k x : Fin l) :
    |nMode l k x| ≤ √(2 / (l : ℝ)) := by
  rw [nMode, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)).trans
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by split <;> norm_num) (by positivity))

lemma nMode_lipschitz (l : ℕ) (k x y : Fin l) :
    |nMode l k x - nMode l k y| ≤ √(2 / (l : ℝ)) *
      (|(x.val : ℝ) - y.val| * nAngle l k) := by
  have ha : 0 ≤ nAngle l k := by unfold nAngle; positivity
  rw [nMode, nMode, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul _ _ (abs_nonneg _) (Real.sqrt_nonneg _)
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by split <;> norm_num) (by positivity))
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [← sub_mul, add_sub_add_right_eq_sub, abs_mul, abs_of_nonneg ha]


open Filter Topology

lemma angle_quadratic (a : ℝ) : 1 - cos a = a ^ 2 / 2 * Real.sinc (a / 2) ^ 2 := by
  by_cases h : a = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero (div_ne_zero h two_ne_zero)]
  have hc := Real.cos_two_mul_eq_one_sub (a / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc
  rw [hc]
  field_simp
  ring

lemma tendsto_scaled_eigenvalue {α : Type*} {u : Filter α}
    (β L : α → ℝ) (a F : ℝ) (hF : 0 < F) (hβ : ∀ i, 0 < β i)
    (hL : Tendsto L u atTop) (hscale : Tendsto (fun i => L i / √(β i)) u (𝓝 F)) :
    Tendsto (fun i => β i * (1 - cos (a / L i))) u (𝓝 (a ^ 2 / (2 * F ^ 2))) := by
  have hs : Tendsto (fun i => Real.sinc (a / L i / 2)) u (𝓝 1) := by
    have ha : Tendsto (fun i => a / L i / 2) u (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := a) |>.div_atTop hL).div_const 2
    simpa only [Function.comp_def, Real.sinc_zero] using (continuous_sinc.tendsto 0).comp ha
  have h := ((tendsto_const_nhds (x := a ^ 2 / 2)).div
    (hscale.pow 2) (by positivity)).mul (hs.pow 2)
  rw [one_pow, mul_one, div_div] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Pi.div_apply, angle_quadratic, div_pow, Real.sq_sqrt (hβ i).le]
  have hb := hβ i
  field_simp

def endPenalty (l : ℕ) (x : Fin l) : ℝ :=
  (if x.val = 0 then 1 / 2 else 0) + (if x.val + 1 = l then 1 / 2 else 0)

lemma dLap_eq_nLap (l : ℕ) (x y : Fin l) :
    dLap l x y = nLap l x y + if x = y then endPenalty l x else 0 := by
  by_cases h : x = y
  · subst y
    simp [dLap, nLap, pathLap, endPenalty]
  · simp [dLap, nLap, pathLap, h]

lemma nLap_row_sum (l : ℕ) (x : Fin l) :
    ∑ y, nLap l x y = 0 := by
  have h := lap_recurrence false l x (fun _ => (1 : ℝ)) rfl rfl
  norm_num [nLap] at h ⊢
  exact h

lemma dLap_row_sum (l : ℕ) (x : Fin l) :
    ∑ y, dLap l x y = endPenalty l x := by
  simp [dLap_eq_nLap, sum_add_distrib, nLap_row_sum]

lemma dLap_offdiag (l : ℕ) (x y : Fin l) (h : x ≠ y) :
    dLap l x y ≤ 0 := by
  simp only [dLap, pathLap, h, ↓reduceIte]
  split_ifs <;> norm_num

lemma dEig_nonneg (l : ℕ) (k : Fin l) : 0 ≤ dEig l k :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma nEig_nonneg (l : ℕ) (k : Fin l) : 0 ≤ nEig l k :=
  sub_nonneg.mpr (Real.cos_le_one _)


open scoped Classical

lemma collision_count (B : Type*) [Fintype B] [DecidableEq B] (p : ℕ) :
    Fintype.card {x : Fin p → B // ¬Function.Injective x} * Fintype.card B ≤
      p ^ 2 * (Fintype.card B) ^ p := by
  let D := {x : Fin p → B // ¬Function.Injective x}
  have h (x : D) : ∃ i j, x.val i = x.val j ∧ i ≠ j := by
    have hh := x.property
    unfold Function.Injective at hh
    push Not at hh
    exact hh
  choose i j hij hne using h
  let f : D × B → (Fin p × Fin p) × (Fin p → B) :=
    fun z => ((i z.1, j z.1), Function.update z.1.val (i z.1) z.2)
  let g : (Fin p × Fin p) × (Fin p → B) → (Fin p → B) × B :=
    fun z => (Function.update z.2 z.1.1 (z.2 z.1.2), z.2 z.1.1)
  have e (x : D) (a : B) : g (f (x, a)) = (x.val, a) := by
    simp only [f, g, Function.update_of_ne (hne x).symm, Function.update_self,
      ← hij x, Function.update_idem, Function.update_eq_self]
  have hi : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ hxy
    have hh := congrArg g hxy
    rw [e, e, Prod.mk.injEq] at hh
    exact Prod.ext (Subtype.ext hh.1) hh.2
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq, D]
    using Fintype.card_le_of_injective f hi

lemma collision_loss {B : Type*} [Fintype B] [DecidableEq B] {p : ℕ} (v : (Fin p → B) → ℝ)
    (C : ℝ) (hv : ∀ x, |v x| ≤ C) :
    (∑ x, v x * v x) - (Fintype.card {x : Fin p → B // ¬Function.Injective x} : ℝ) * C ^ 2 ≤
      ∑ x : {x : Fin p → B // Function.Injective x}, v x.val * v x.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => Function.Injective x), sub_le_iff_le_add]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _x : {x : Fin p → B // ¬Function.Injective x}, C ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv x.val) _
    _ = _ := by simp

lemma collision_loss_rate (B : Type*) [Fintype B] [DecidableEq B] [Nonempty B] (p : ℕ) (C : ℝ) (hc : 0 ≤ C) :
    (Fintype.card {x : Fin p → B // ¬Function.Injective x} : ℝ) *
      (√(C / (Fintype.card B : ℝ)) ^ p) ^ 2 ≤
        (p : ℝ)^2 * C ^ p / Fintype.card B := by
  have hm : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have h : (Fintype.card {x : Fin p → B // ¬Function.Injective x} : ℝ) *
      Fintype.card B ≤ (p : ℝ) ^ 2 * (Fintype.card B : ℝ) ^ p := by
    exact_mod_cast collision_count B p
  rw [← pow_mul, mul_comm p, pow_mul, Real.sq_sqrt (by positivity), div_pow]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg hc p)]




section SymmetricTrials
variable {B : Type*} {p : ℕ}

def modeProduct (φ : B → B → ℝ) (k x : Fin p → B) : ℝ :=
  tMode (X := fun _ : Fin p => B) (fun _ => φ) k x

def symTrial (φ : B → B → ℝ) (k x : Fin p → B) : ℝ :=
  (∑ τ : Equiv.Perm (Fin p), modeProduct φ (k ∘ τ) x) / p.factorial

/-- The squared norm of the projection of a word onto the symmetric subspace.
Each distinct occupancy vector receives total weight one across its words. -/
def symWeight (k : Fin p → B) : ℝ :=
  (∑ τ : Equiv.Perm (Fin p), if k ∘ τ = k then (1 : ℝ) else 0) / p.factorial

lemma symWeight_nonneg (k : Fin p → B) : 0 ≤ symWeight k := by
  unfold symWeight
  positivity

private lemma product_reindex (φ : B → B → ℝ) (k x : Fin p → B)
    (τ : Equiv.Perm (Fin p)) : modeProduct φ (k ∘ τ) (x ∘ τ) = modeProduct φ k x := by
  exact Equiv.prod_comp τ (fun i => φ (k i) (x i))

lemma symTrial_symm (φ : B → B → ℝ) (k x : Fin p → B) (σ : Equiv.Perm (Fin p)) :
    symTrial φ k (x ∘ σ) = symTrial φ k x := by
  unfold symTrial
  congr 1
  refine (Fintype.sum_equiv (Equiv.mulRight σ) _ _ ?_).symm
  intro τ
  exact (product_reindex φ (k ∘ τ) x σ).symm

lemma symTrial_bound (φ : B → B → ℝ) (C : ℝ) (hC : ∀ j y, |φ j y| ≤ C)
    (k x : Fin p → B) : |symTrial φ k x| ≤ C ^ p := by
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  rw [symTrial, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _τ : Equiv.Perm (Fin p), C ^ p := by
      refine sum_le_sum fun τ _ => ?_
      simpa only [modeProduct, prod_const, card_univ, Fintype.card_fin]
        using tMode_abs_le (X := fun _ : Fin p => B) (fun _ => φ) (fun _ => C)
          (fun _ => hC) (k ∘ τ) x
    _ = _ := by simp [Fintype.card_perm, mul_comm]

variable [Fintype B] [DecidableEq B]

lemma modeProduct_orth (φ : B → B → ℝ)
    (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
    (k j : Fin p → B) :
    ∑ x, modeProduct φ k x * modeProduct φ j x = if k = j then 1 else 0 :=
  tMode_orth (X := fun _ : Fin p => B) (fun _ => φ) (fun _ => ho) k j

omit [DecidableEq B] in
lemma symTrial_pair (φ : B → B → ℝ) (k : Fin p → B) (v : (Fin p → B) → ℝ)
    (hv : ∀ x (τ : Equiv.Perm (Fin p)), v (x ∘ τ) = v x) :
    ∑ x, symTrial φ k x * v x = ∑ x, modeProduct φ k x * v x := by
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  simp only [symTrial, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [sum_comm, div_eq_iff hp.ne']
  have he (τ : Equiv.Perm (Fin p)) : ∑ x, modeProduct φ (k ∘ τ) x * v x =
      ∑ x, modeProduct φ k x * v x := by
    let e : (Fin p → B) ≃ (Fin p → B) :=
      { toFun := fun x => x ∘ τ
        invFun := fun x => x ∘ τ.symm
        left_inv := fun x => by ext i; simp
        right_inv := fun x => by ext i; simp }
    refine (Fintype.sum_equiv e _ _ ?_).symm
    intro x
    change modeProduct φ k x * v x = modeProduct φ (k ∘ τ) (x ∘ τ) * v (x ∘ τ)
    rw [product_reindex, hv]
  simp_rw [he]
  simp [Fintype.card_perm, mul_comm]

lemma symTrial_norm (φ : B → B → ℝ)
    (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
    (k : Fin p → B) : ∑ x, symTrial φ k x * symTrial φ k x = symWeight k := by
  rw [symTrial_pair φ k _ (symTrial_symm φ k)]
  simp_rw [mul_comm (modeProduct φ k _), symTrial, div_mul_eq_mul_div,
    Finset.sum_mul, ← Finset.sum_div]
  rw [sum_comm]
  simp only [symWeight, modeProduct_orth φ ho]
  congr 1
  exact sum_congr rfl fun τ _ => by split_ifs <;> rfl

omit [DecidableEq B] in
lemma symTrial_eigen (φ H : B → B → ℝ) (e : B → ℝ)
    (he : ∀ k x, (∑ y, H x y * φ k y) = e k * φ k x) (k x : Fin p → B) :
    tLap (X := fun _ : Fin p => B) (fun _ => H) (symTrial φ k) x =
      (∑ i, e (k i)) * symTrial φ k x := by
  have h (τ : Equiv.Perm (Fin p)) :
      tLap (X := fun _ : Fin p => B) (fun _ => H) (modeProduct φ (k ∘ τ)) x =
        (∑ i, e (k i)) * modeProduct φ (k ∘ τ) x := by
    unfold modeProduct
    rw [tMode_eigen _ _ (fun _ => e) (fun _ => he)]
    rw [show (∑ i, e ((k ∘ τ) i)) = ∑ i, e (k i) from
      Equiv.sum_comp τ (fun i => e (k i))]
  simp only [symTrial, tLap, ← mul_div_assoc, ← sum_div, mul_sum]
  congr 1
  simp_rw [← h]
  unfold tLap
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]


def spinTrial (φ : B → B → ℝ) (k : Fin p → B) : ParticleSet B p → ℝ :=
  restrictSym (symTrial φ k)

lemma spinTrial_mass [Nonempty B] (φ : B → B → ℝ)
    (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ j y, |φ j y| ≤ √(C / (Fintype.card B : ℝ)))
    (k : Fin p → B) :
    symWeight k - (p : ℝ)^2 * C ^ p / Fintype.card B ≤
      ∑ A, spinTrial φ k A * spinTrial φ k A := by
  rw [spinTrial, restrictSym_orth _ _ (symTrial_symm φ k) (symTrial_symm φ k),
    ← symTrial_norm φ ho k]
  refine le_trans (sub_le_sub_left (collision_loss_rate B p C hc) _) ?_
  exact collision_loss (symTrial φ k) _ (symTrial_bound φ _ hb k)

lemma spinTrial_coeff (φ : B → B → ℝ) (k : Fin p → B) (ψ : ParticleSet B p → ℝ) :
    ∑ A, spinTrial φ k A * ψ A = coeff (modeProduct φ) (labelled ψ) k := by
  rw [← labelled_orth, coeff, ← symTrial_pair φ k (labelled ψ) (labelled_symm ψ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : Function.Injective x
  · rw [spinTrial, show labelled (restrictSym (symTrial φ k)) x = symTrial φ k x from
      labelled_restrictSym _ (symTrial_symm φ k) ⟨x,hx⟩]
  · simp [labelled, hx]

lemma spinTrial_frame (φ : B → B → ℝ)
    (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
    (ψ : ParticleSet B p → ℝ) :
    ∑ k, (∑ A, spinTrial φ k A * ψ A) ^ 2 = ∑ A, ψ A * ψ A := by
  simp_rw [spinTrial_coeff, sq]
  rw [modes_parseval _ (modeProduct_orth φ ho), labelled_orth]

end SymmetricTrials


section TrialEnergy
variable {B : Type*} [Fintype B] [DecidableEq B] {p : ℕ}

def wall (H : B → B → ℝ) (a : B) : ℝ := ∑ b, H a b

/-- The row sum supplies the boundary potential. Ordered pairs count each bond twice. -/
def hardCoreForm (H : B → B → ℝ) (ψ : ParticleSet B p → ℝ) : ℝ :=
  (∑ A : ParticleSet B p, (∑ a ∈ A.val, wall H a) * ψ A ^ 2) -
    (∑ a, ∑ b, H a b * swapEdge ψ a b) / 4

def tupleForm (H : B → B → ℝ) (v : (Fin p → B) → ℝ) : ℝ :=
  (∑ x : Fin p → B, (∑ i, wall H (x i)) * v x ^ 2) -
    (∑ a, ∑ b, H a b * freeEdge v a b) / 2

private lemma penalty_le (H : B → B → ℝ) (hw : ∀ a, 0 ≤ wall H a)
    (v : (Fin p → B) → ℝ) (hv : ∀ x (τ : Equiv.Perm (Fin p)), v (x ∘ τ) = v x) :
    (∑ A : ParticleSet B p, (∑ a ∈ A.val, wall H a) * restrictSym v A ^ 2) ≤
      ∑ x, (∑ i, wall H (x i)) * v x ^ 2 := by
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hm (x : Distinct B p) :
      (∑ i, wall H (x.val i)) * v x.val ^ 2 =
        (∑ a ∈ (occupied x).val, wall H a) * restrictSym v (occupied x) ^ 2 / p.factorial := by
    rw [← labelled_restrictSym v hv x, labelled_apply, div_pow, Real.sq_sqrt hp.le,
      ← mul_div_assoc]
    simp only [occupied, Finset.sum_image (x.property.injOn)]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => Function.Injective x)]
  apply le_add_of_le_of_nonneg
  · change _ ≤ ∑ x : Distinct B p, (∑ i, wall H (x.val i)) * v x.val ^ 2
    simp_rw [hm, ← sum_div]
    rw [occupied_sum (fun A => (∑ a ∈ A.val, wall H a) * restrictSym v A ^ 2),
      mul_div_cancel_left₀ _ hp.ne']
  · exact sum_nonneg fun x _ => mul_nonneg (sum_nonneg fun i _ => hw _) (sq_nonneg _)

lemma restrictSym_energy (H : B → B → ℝ) (hw : ∀ a, 0 ≤ wall H a)
    (hH : ∀ a b, H a b = H b a) (hn : ∀ a b, a ≠ b → H a b ≤ 0)
    (v : (Fin p → B) → ℝ) (hv : ∀ x (τ : Equiv.Perm (Fin p)), v (x ∘ τ) = v x) :
    hardCoreForm H (restrictSym v) ≤ tupleForm H v := by
  have he : (∑ a, ∑ b, H a b * (freeEdge v a b + freeEdge v b a)) ≤
      ∑ a, ∑ b, H a b * swapEdge (restrictSym v) a b := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases h : a = b
    · subst b
      have h0 : freeEdge v a a = 0 := by
        refine sum_eq_zero fun x _ => sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · rw [← hi, Function.update_eq_self]
          simp
        · rfl
      simp [h0, swapEdge_split, directedSwap]
    exact mul_le_mul_of_nonpos_left (restrictSym_edge_le v hv a b) (hn a b h)
  have hswap : (∑ a, ∑ b, H a b * freeEdge v b a) = ∑ a, ∑ b, H a b * freeEdge v a b := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [hH]
  simp only [mul_add, sum_add_distrib, hswap] at he
  apply sub_le_sub (penalty_le H hw v hv)
  linarith

omit [DecidableEq B] in
private lemma update_interchange (H : B → B → ℝ) (hH : ∀ a b, H a b = H b a)
    (v : (Fin p → B) → ℝ) (i : Fin p) :
    (∑ x : Fin p → B, ∑ y, H (x i) y * v (Function.update x i y) ^ 2) =
      ∑ x : Fin p → B, ∑ y, H (x i) y * v x ^ 2 := by
  let f : ((Fin p → B) × B) → ((Fin p → B) × B) :=
    fun z => (Function.update z.1 i z.2, z.1 i)
  have hf : Function.Involutive f := by
    rintro ⟨x,y⟩
    simp [f]
  let e := Equiv.ofBijective f hf.bijective
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨x,y⟩
  simp [e, f, hH (x i) y]

private lemma freeEdge_expand (H : B → B → ℝ) (v : (Fin p → B) → ℝ) :
    (∑ a, ∑ b, H a b * freeEdge v a b) =
      ∑ i, ∑ x : Fin p → B, ∑ b, H (x i) b * (v (Function.update x i b) - v x) ^ 2 := by
  simp only [freeEdge, Finset.mul_sum]
  rw [sum_comm]
  have e (b : B) :
      (∑ a, ∑ x : Fin p → B, ∑ i, H a b *
        (if x i = a then (v (Function.update x i b) - v x) ^ 2 else 0)) =
      ∑ i, ∑ x : Fin p → B, H (x i) b * (v (Function.update x i b) - v x) ^ 2 := by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    simp [mul_ite]
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma tupleForm_eq (H : B → B → ℝ) (hH : ∀ a b, H a b = H b a)
    (v : (Fin p → B) → ℝ) :
    tupleForm H v = ∑ x, tLap (X := fun _ : Fin p => B) (fun _ => H) v x * v x := by
  have id (a b h : ℝ) : h * (b - a) ^ 2 = h * b ^ 2 + h * a ^ 2 - 2 * (h * b * a) := by ring
  unfold tupleForm
  rw [freeEdge_expand]
  simp only [wall, tLap, sum_mul, id, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, update_interchange H hH v]
  rw [sum_comm (s := univ) (t := univ) (f := fun x i => ∑ y, H (x i) y * v x ^ 2)]
  conv_rhs => rw [sum_comm]
  ring

lemma spinTrial_energy (φ H : B → B → ℝ) (e : B → ℝ)
    (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
    (he : ∀ k x, (∑ y, H x y * φ k y) = e k * φ k x)
    (hw : ∀ a, 0 ≤ wall H a) (hH : ∀ a b, H a b = H b a)
    (hn : ∀ a b, a ≠ b → H a b ≤ 0) (k : Fin p → B) :
    hardCoreForm H (spinTrial φ k) ≤ (∑ i, e (k i)) * symWeight k := by
  refine le_trans (restrictSym_energy H hw hH hn _ (symTrial_symm φ k)) (le_of_eq ?_)
  rw [tupleForm_eq H hH, ← symTrial_norm φ ho k]
  simp_rw [symTrial_eigen φ H e he, mul_assoc]
  rw [← mul_sum]

/-- A finite-volume lower bound using any selected set of ordered mode words. -/
theorem dirichlet_sector_lower [Nonempty B] {I : Type*} [Fintype I] (p : ℕ)
    (φ H : B → B → ℝ) (e : B → ℝ)
    (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
    (he : ∀ k x, (∑ y, H x y * φ k y) = e k * φ k x)
    (he0 : ∀ k, 0 ≤ e k)
    (hw : ∀ a, 0 ≤ wall H a) (hH : ∀ a b, H a b = H b a)
    (hn : ∀ a b, a ≠ b → H a b ≤ 0)
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ j y, |φ j y| ≤ √(C / (Fintype.card B : ℝ)))
    (μ : I → ℝ) (u : I → ParticleSet B p → ℝ)
    (hu : ∀ i, ∑ A, u i A * u i A = 1)
    (hparse : ∀ ψ : ParticleSet B p → ℝ, (∑ i, (∑ A, ψ A * u i A)^2) = ∑ A, ψ A * ψ A)
    (henergy : ∀ ψ : ParticleSet B p → ℝ, (∑ i, μ i * (∑ A, ψ A * u i A)^2) = hardCoreForm H ψ)
    (t : ℝ) (ht : 0 ≤ t) (s : Finset (Fin p → B)) :
    ∑ k ∈ s, (symWeight k - (1 + t * (∑ i, e (k i))) *
      ((p : ℝ)^2 * C ^ p / Fintype.card B)) * exp (-t * (∑ i, e (k i))) ≤
      ∑ i, exp (-t * μ i) := by
  rw [← Finset.sum_attach]
  apply trace_lower_truncated μ (fun k : s => fun i => ∑ A, spinTrial φ k.val A * u i A) t
    (fun k : s => ∑ i, e (k.val i)) (fun k : s => symWeight k.val)
    (fun _ => (p : ℝ)^2 * C ^ p / Fintype.card B) ht
  · exact fun _ => sum_nonneg fun _ _ => he0 _
  · intro i
    change (∑ k ∈ s.attach, (∑ A, spinTrial φ k.val A * u i A) ^ 2) ≤ 1
    rw [sum_attach s (fun k => (∑ A, spinTrial φ k A * u i A) ^ 2),
      ← hu i, ← spinTrial_frame φ ho (u i)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  · intro k
    rw [hparse]
    exact spinTrial_mass φ ho C hc hb k.val
  · intro k
    rw [henergy]
    exact spinTrial_energy φ H e ho he hw hH hn k.val

end TrialEnergy


section BoxModes

abbrev Rect (L : Fin 3 → ℕ) := ∀ i, Fin (L i)

def rectLap (d : Bool) (L : Fin 3 → ℕ) (x y : Rect L) : ℝ :=
  ∑ i, ∑ z : Fin (L i), if Function.update x i z = y then pathLap d (L i) (x i) z else 0

def dBoxMode (L : Fin 3 → ℕ) (k x : Rect L) : ℝ :=
  tMode (X := fun i => Fin (L i)) (fun i => dMode (L i)) k x

def dBoxEig (L : Fin 3 → ℕ) (k : Rect L) : ℝ := ∑ i, dEig (L i) (k i)

lemma rectLap_apply (d : Bool) (L : Fin 3 → ℕ) (x : Rect L) (v : Rect L → ℝ) :
    (∑ y, rectLap d L x y * v y) = tLap (X := fun i => Fin (L i))
      (fun i => pathLap d (L i)) v x := by
  simp only [rectLap, sum_mul, tLap]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [ite_mul]

lemma rectLap_entry (d : Bool) (L : Fin 3 → ℕ) (x y : Rect L) :
    rectLap d L x y = ∑ i, if Function.update x i (y i) = y then
      pathLap d (L i) (x i) (y i) else 0 := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (y i) (mem_univ _)]
  intro z _ hz
  apply ite_eq_right
  intro he
  apply hz
  simpa using congrFun he i

lemma rectLap_symm (d : Bool) (L : Fin 3 → ℕ) (x y : Rect L) :
    rectLap d L x y = rectLap d L y x := by
  rw [rectLap_entry, rectLap_entry]
  refine sum_congr rfl fun i _ => ?_
  have h (a b : Rect L) (e : Function.update a i (b i) = b) :
      Function.update b i (a i) = a := by
    conv_lhs => arg 1; rw [← e]
    simp
  rw [pathLap_symm]
  simp only [show Function.update x i (y i) = y ↔ Function.update y i (x i) = x from
    ⟨h x y, h y x⟩]

lemma rectLap_offdiag (d : Bool) (L : Fin 3 → ℕ) (x y : Rect L) (hne : x ≠ y) :
    rectLap d L x y ≤ 0 := by
  rw [rectLap_entry]
  refine sum_nonpos fun i _ => ?_
  split_ifs with hi
  · have hn : x i ≠ y i := by
      intro he
      rw [← he, Function.update_eq_self] at hi
      exact hne hi
    simp only [pathLap, hn, ↓reduceIte]
    split_ifs <;> norm_num
  · exact le_rfl

lemma rectLap_wall (d : Bool) (L : Fin 3 → ℕ) (x : Rect L) :
    wall (rectLap d L) x = if d then ∑ i, endPenalty (L i) (x i) else 0 := by
  have h := rectLap_apply d L x (fun _ => 1)
  simp only [mul_one, tLap] at h
  unfold wall
  rw [h]
  cases d
  · change (∑ i, ∑ y, nLap (L i) (x i) y) = 0
    simp [nLap_row_sum]
  · change (∑ i, ∑ y, dLap (L i) (x i) y) = _
    simp [dLap_row_sum]

lemma rectLap_wall_nonneg (d : Bool) (L : Fin 3 → ℕ) (x : Rect L) :
    0 ≤ wall (rectLap d L) x := by
  rw [rectLap_wall]
  split
  · exact sum_nonneg fun _ _ => by unfold endPenalty; split_ifs <;> norm_num
  · exact le_rfl

lemma dBoxMode_orth (L : Fin 3 → ℕ) (k j : Rect L) :
    ∑ x, dBoxMode L k x * dBoxMode L j x = if k = j then 1 else 0 :=
  tMode_orth (X := fun i => Fin (L i)) (fun i => dMode (L i)) (fun i => dMode_orth (L i)) k j

lemma dBoxMode_eigen (L : Fin 3 → ℕ) (k x : Rect L) :
    (∑ y, rectLap true L x y * dBoxMode L k y) = dBoxEig L k * dBoxMode L k x := by
  rw [rectLap_apply]
  exact tMode_eigen (X := fun i => Fin (L i)) (fun i => dMode (L i)) (fun i => dLap (L i))
    (fun i => dEig (L i)) (fun i => dEig_mode (L i)) k x

lemma dBoxMode_bound (L : Fin 3 → ℕ) (k x : Rect L) :
    |dBoxMode L k x| ≤ √(8 / (Fintype.card (Rect L) : ℝ)) := by
  apply (tMode_abs_le (X := fun i => Fin (L i)) (fun i => dMode (L i))
    (fun i => √(2 / (L i : ℝ))) (fun i => dMode_bound (L i)) k x).trans
  apply le_of_eq
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity), Finset.prod_div_distrib]
  simp [Rect, Fintype.card_pi]
  norm_num

lemma dBoxEig_nonneg (L : Fin 3 → ℕ) (k : Rect L) : 0 ≤ dBoxEig L k :=
  sum_nonneg fun _ _ => dEig_nonneg _ _

end BoxModes

def nBoxMode (L : Fin 3 → ℕ) (k x : Rect L) : ℝ :=
  tMode (X := fun i => Fin (L i)) (fun i => nMode (L i)) k x

def nBoxEig (L : Fin 3 → ℕ) (k : Rect L) : ℝ := ∑ i, nEig (L i) (k i)

lemma nBoxMode_orth (L : Fin 3 → ℕ) (k j : Rect L) :
    ∑ x, nBoxMode L k x * nBoxMode L j x = if k = j then 1 else 0 :=
  tMode_orth (X := fun i => Fin (L i)) (fun i => nMode (L i)) (fun i => nMode_orth (L i)) k j

lemma nBoxMode_eigen (L : Fin 3 → ℕ) (k x : Rect L) :
    (∑ y, rectLap false L x y * nBoxMode L k y) = nBoxEig L k * nBoxMode L k x := by
  rw [rectLap_apply]
  exact tMode_eigen (X := fun i => Fin (L i)) (fun i => nMode (L i)) (fun i => nLap (L i))
    (fun i => nEig (L i)) (fun i => nEig_mode (L i)) k x

lemma nBoxMode_bound (L : Fin 3 → ℕ) (k x : Rect L) :
    |nBoxMode L k x| ≤ √(8 / (Fintype.card (Rect L) : ℝ)) := by
  apply (tMode_abs_le (X := fun i => Fin (L i)) (fun i => nMode (L i))
    (fun i => √(2 / (L i : ℝ))) (fun i => nMode_bound (L i)) k x).trans
  apply le_of_eq
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity), Finset.prod_div_distrib]
  simp [Rect, Fintype.card_pi]
  norm_num

lemma nBoxEig_nonneg (L : Fin 3 → ℕ) (k : Rect L) : 0 ≤ nBoxEig L k :=
  sum_nonneg fun _ _ => nEig_nonneg _ _


lemma nBoxMode_lipschitz (L : Fin 3 → ℕ) (k x : Rect L) (i : Fin 3) (y : Fin (L i))
    (hadj : (x i).val + 1 = y.val ∨ y.val + 1 = (x i).val) :
    |nBoxMode L k x - nBoxMode L k (Function.update x i y)| ≤
      nAngle (L i) (k i) * √(8 / (Fintype.card (Rect L) : ℝ)) := by
  have hd := nMode_lipschitz (L i) (k i) (x i) y
  have h1 : |((x i).val : ℝ) - y.val| = 1 := by
    rcases hadj with h | h
    · have he : ((x i).val : ℝ) + 1 = y.val := by exact_mod_cast h
      rw [show ((x i).val : ℝ) - y.val = -1 by linarith, abs_neg, abs_one]
    · have he : (y.val : ℝ) + 1 = (x i).val := by exact_mod_cast h
      rw [show ((x i).val : ℝ) - y.val = 1 by linarith, abs_one]
  rw [h1, one_mul, mul_comm] at hd
  refine (tMode_diff_le (X := fun j => Fin (L j)) (fun j => nMode (L j))
    (fun j => √(2 / (L j : ℝ))) (fun j => nMode_bound (L j)) k x i y _ hd).trans ?_
  apply le_of_eq
  rw [mul_assoc, mul_prod_erase _ (fun j => √(2 / (L j : ℝ))) (mem_univ i),
    ← Real.sqrt_prod _ (fun _ _ => by positivity), Finset.prod_div_distrib]
  simp [Rect, Fintype.card_pi]
  norm_num

structure SectorSpectrum {B : Type*} [Fintype B] [DecidableEq B]
    (H : B → B → ℝ) (p : ℕ) where
  μ : ParticleSet B p → ℝ
  u : ParticleSet B p → ParticleSet B p → ℝ
  normalized : ∀ i, ∑ A, u i A * u i A = 1
  parseval : ∀ ψ : ParticleSet B p → ℝ, (∑ i, (∑ A, ψ A * u i A)^2) = ∑ A, ψ A * ψ A
  energy : ∀ ψ : ParticleSet B p → ℝ, (∑ i, μ i * (∑ A, ψ A * u i A)^2) = hardCoreForm H ψ

def SectorSpectrum.trace {B : Type*} [Fintype B] [DecidableEq B]
    {H : B → B → ℝ} {p : ℕ} (S : SectorSpectrum H p) (t : ℝ) : ℝ :=
  ∑ i, exp (-t * S.μ i)

def sectorTrialSum {I : Type*} [Fintype I] (p : ℕ) (b vol : ℝ) (cost : I → ℝ) : ℝ :=
  ∑ k : Fin p → I, (symWeight k - (1 + ∑ i, cost (k i)) * ((p : ℝ)^2 * 8 ^ p / vol)) *
    exp (∑ i, (-b - cost (k i)))

lemma symWeight_map {I B : Type*} {p : ℕ} (f : I ↪ B) (k : Fin p → I) :
    symWeight (f ∘ k) = symWeight k := by
  unfold symWeight
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  have h : (f ∘ k) ∘ τ = f ∘ k ↔ k ∘ τ = k :=
    ⟨fun he => funext fun i => f.injective (congrFun he i), fun he =>
       by rw [Function.comp_assoc, he]⟩
  simp only [h]

theorem dBox_sector_lower {I : Type*} [Fintype I] (L : Fin 3 → ℕ)
    [Nonempty (Rect L)] (p : ℕ) (S : SectorSpectrum (rectLap true L) p)
    (f : I ↪ Rect L) (b t : ℝ) (ht : 0 ≤ t) :
    sectorTrialSum p b (Fintype.card (Rect L)) (fun i => t * dBoxEig L (f i)) ≤
      exp (-b * p) * S.trace t := by
  let g : (Fin p → I) → (Fin p → Rect L) := fun k => f ∘ k
  have hg : Function.Injective g := fun _ _ h => funext fun i => f.injective (congrFun h i)
  have hh := dirichlet_sector_lower p (dBoxMode L) (rectLap true L) (dBoxEig L)
    (dBoxMode_orth L) (dBoxMode_eigen L) (dBoxEig_nonneg L)
    (rectLap_wall_nonneg true L) (rectLap_symm true L) (rectLap_offdiag true L)
    8 (by norm_num) (dBoxMode_bound L) S.μ S.u S.normalized S.parseval S.energy t ht
    (univ.image g)
  rw [sum_image hg.injOn] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun k _ => le_of_eq ?_
  dsimp only [g, Function.comp_apply]
  rw [symWeight_map, Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, mul_left_comm (exp _), ← Real.exp_add]
  ring_nf


/- At positive tilt the full sector sum suffices for the lower estimate. This allows
   direct use of restricted trial vectors without any highest weight projection. -/
section DirichletLimit

def freqIndex (n : Freq3) : Fin 3 → ℕ := ![n.1,n.2.1,n.2.2]

def finiteCost (L : Fin 3 → ℕ) (t : ℝ) (n : Freq3) : ℝ :=
  ∑ i, t * (1 - cos ((((freqIndex n i : ℝ) + 1) * π) / ((L i : ℝ) + 1)))

lemma freqIndex_injective : Function.Injective freqIndex := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp [freqIndex] at e0 e1 e2
  simp [e0,e1,e2]

def embedModes (s : Finset Freq3) (L : Fin 3 → ℕ)
    (h : ∀ n : s, ∀ i, freqIndex n.val i < L i) : s ↪ Rect L where
  toFun n i := ⟨freqIndex n.val i, h n i⟩
  inj' := by
    intro n m he
    apply Subtype.ext
    apply freqIndex_injective
    exact funext fun i => congrArg Fin.val (congrFun he i)

lemma finiteCost_embed (s : Finset Freq3) (L : Fin 3 → ℕ)
    (h : ∀ n : s, ∀ i, freqIndex n.val i < L i) (t : ℝ) (n : s) :
    finiteCost L t n.val = t * dBoxEig L (embedModes s L h n) := by
  unfold dBoxEig
  rw [mul_sum]
  rfl

variable {α : Type*} {u : Filter α} {F : ℝ} {L : α → Fin 3 → ℕ} {β : α → ℝ}

lemma finiteCost_tendsto (hF : 0 < F) (hb : ∀ a, 0 < β a)
    (hL : ∀ i, Tendsto (fun a => L a i) u atTop)
    (hr : ∀ i, Tendsto (fun a => ((L a i : ℝ) + 1) / √(β a)) u (𝓝 F)) (n : Freq3) :
    Tendsto (fun a => finiteCost (L a) (β a) n) u
      (𝓝 (spacing 1 F * waveSq true n)) := by
  have hw : spacing 1 F * waveSq true n =
      ∑ i, (((freqIndex n i : ℝ) + 1) * π)^2 / (2 * F ^ 2) := by
    simp [spacing, waveSq, freqIndex, Fin.sum_univ_succ]
    ring
  rw [hw]
  apply tendsto_finsetSum
  intro i _
  exact tendsto_scaled_eigenvalue β (fun a => (L a i : ℝ) + 1) _ F hF hb
    (tendsto_atTop_add_const_right u 1 (tendsto_natCast_atTop_atTop.comp (hL i))) (hr i)

lemma sectorTrial_tendsto {I : Type*} [Fintype I]
    (p : ℕ) (b : ℝ) (vol : α → ℝ) (cost : α → I → ℝ) (w : I → ℝ)
    (hvol : Tendsto vol u atTop) (hw : ∀ i, Tendsto (fun a => cost a i) u (𝓝 (w i))) :
    Tendsto (fun a => sectorTrialSum p b (vol a) (cost a)) u
      (𝓝 (∑ k : Fin p → I, symWeight k * exp (∑ i, (-b - w (k i))))) := by
  apply tendsto_finsetSum
  intro k _
  have he : Tendsto (fun a => (p : ℝ)^2 * 8 ^ p / vol a) u (𝓝 0) :=
    tendsto_const_nhds.div_atTop hvol
  have hs : Tendsto (fun a => ∑ i, cost a (k i)) u (𝓝 (∑ i, w (k i))) :=
    tendsto_finsetSum _ (fun i _ => hw (k i))
  have hq : Tendsto (fun a => ∑ i, (-b - cost a (k i))) u (𝓝 (∑ i, (-b - w (k i)))) :=
    tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.sub (hw (k i)))
  have ht := ((tendsto_const_nhds (x := symWeight k)).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).add hs).mul he)).mul hq.exp
  simpa only [mul_zero, sub_zero, Real.exp_eq_exp_ℝ] using ht

lemma rect_volume_tendsto (hL : ∀ i, Tendsto (fun a => L a i) u atTop) :
    Tendsto (fun a => Fintype.card (Rect (L a))) u atTop := by
  apply tendsto_atTop_mono' u _ (hL 0)
  filter_upwards [(hL 1).eventually (eventually_ge_atTop 1),
    (hL 2).eventually (eventually_ge_atTop 1)] with a ha hb
  simp only [Rect, Fintype.card_pi, Fintype.card_fin]
  rw [Fin.prod_univ_three]
  exact le_trans (Nat.le_mul_of_pos_right _ ha) (Nat.le_mul_of_pos_right _ hb)

def dBoxTrace (L : Fin 3 → ℕ) (S : ∀ p, SectorSpectrum (rectLap true L) p) (t b : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (Fintype.card (Rect L) + 1), exp (-b * p) * (S p).trace t

theorem dBox_lower_finite (L : Fin 3 → ℕ) (S : ∀ p, SectorSpectrum (rectLap true L) p)
    (s : Finset Freq3) (P : ℕ) (b t : ℝ) (ht : 0 ≤ t)
    (hvol : P + 1 ≤ Fintype.card (Rect L))
    (hfit : ∀ n : s, ∀ i, freqIndex n.val i < L i) :
    (∑ p ∈ Finset.range (P + 1), sectorTrialSum p b (Fintype.card (Rect L))
      (fun n : s => finiteCost L t n.val)) ≤ dBoxTrace L S t b := by
  have : Nonempty (Rect L) := Fintype.card_pos_iff.mp (by omega)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show P + 1 ≤ Fintype.card (Rect L) + 1 by omega))
    (f := fun p : ℕ => exp (-b * p) * (S p).trace t)
    (fun p _ _ => mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)))
  refine sum_le_sum fun p _ => ?_
  simp_rw [finiteCost_embed s L hfit]
  exact dBox_sector_lower L p (S p) (embedModes s L hfit) b t ht

theorem dBox_lower_eventually (hF : 0 < F) (hb : ∀ a, 0 < β a)
    (hL : ∀ i, Tendsto (fun a => L a i) u atTop)
    (hr : ∀ i, Tendsto (fun a => ((L a i : ℝ) + 1) / √(β a)) u (𝓝 F))
    (s : Finset Freq3) (P : ℕ) (b z : ℝ)
    (hz : z < ∑ p ∈ Finset.range (P+1), ∑ k : Fin p → s, symWeight k *
      exp (∑ i, modeExponent true b 1 F (k i).val)) :
    ∀ᶠ a in u, ∀ S : ∀ p, SectorSpectrum (rectLap true (L a)) p,
      z < dBoxTrace (L a) S (β a) b := by
  have ht :
      Tendsto (fun a => ∑ p ∈ Finset.range (P+1), sectorTrialSum p b
        (Fintype.card (Rect (L a))) (fun n : s => finiteCost (L a) (β a) n.val)) u
        (𝓝 (∑ p ∈ Finset.range (P+1), ∑ k : Fin p → s, symWeight k *
          exp (∑ i, modeExponent true b 1 F (k i).val))) := by
    refine tendsto_finsetSum _ fun p _ => ?_
    exact sectorTrial_tendsto p b (fun a => Fintype.card (Rect (L a)))
      (fun a (n : s) => finiteCost (L a) (β a) n.val)
      (fun n => spacing 1 F * waveSq true n.val)
      (tendsto_natCast_atTop_atTop.comp (rect_volume_tendsto hL))
      (fun n => finiteCost_tendsto hF hb hL hr n.val)
  have hf : ∀ᶠ a in u, ∀ n : s, ∀ i, freqIndex n.val i < L a i :=
    eventually_all.mpr fun n => eventually_all.mpr fun i =>
      (hL i).eventually (eventually_gt_atTop _)
  filter_upwards [ht.eventually (Ioi_mem_nhds hz), hf,
    (rect_volume_tendsto hL).eventually (eventually_ge_atTop (P+1))] with a ha hf' hv S
  exact lt_of_lt_of_le ha (dBox_lower_finite (L a) S s P b (β a) (hb a).le hv hf')

theorem dirichlet_box_lower {b ε : ℝ} (hb0 : 0 ≤ b) (hF : 0 < F) (hε : 0 < ε)
    (hb : ∀ a, 0 < β a)
    (hL : ∀ i, Tendsto (fun a => L a i) u atTop)
    (hr : ∀ i, Tendsto (fun a => ((L a i : ℝ) + 1) / √(β a)) u (𝓝 F)) :
    ∀ᶠ a in u, ∀ S : ∀ p, SectorSpectrum (rectLap true (L a)) p,
      dirichletLog b 1 F - ε < log (dBoxTrace (L a) S (β a) b) := by
  obtain ⟨s,K,hK⟩ := dirichlet_lower_occupancy hb0 zero_lt_one hF hε
  have hp := occupancyZ_pos s K (modeExponent true b 1 F)
  have he := (Real.lt_log_iff_exp_lt hp).mp hK
  have hw := occupancy_le_word_sum K (fun n : s => modeExponent true b 1 F n.val)
  have h := dBox_lower_eventually hF hb hL hr s (Fintype.card s * K) b
    (exp (dirichletLog b 1 F - ε)) (lt_of_lt_of_le he hw)
  filter_upwards [h] with a ha S
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans (ha S))).mpr (ha S)

end DirichletLimit


section BoardLink

def rectPenalty (d : Bool) (L : Fin 3 → ℕ) (A : Finset (Rect L)) : ℝ :=
  if d then ∑ x ∈ A, ∑ i, endPenalty (L i) (x i) else 0

def advanceCount (L : Fin 3 → ℕ) (x y : Rect L) : ℝ :=
  ∑ i, if Function.update x i (nextSite (x i)) = y then (1 : ℝ) else 0

private lemma advance_iff {L : Fin 3 → ℕ} {x y : Rect L} (i : Fin 3) (hxy : x ≠ y) :
    Function.update x i (nextSite (x i)) = y ↔
      Function.update x i (y i) = y ∧ (x i).val + 1 = (y i).val := by
  by_cases h : (x i).val + 1 < L i
  · have ht : (nextSite (x i)).val = (x i).val + 1 := by simp [nextSite, h]
    constructor
    · intro e
      have hx : nextSite (x i) = y i := by simpa using congrFun e i
      exact ⟨hx ▸ e, ht.symm.trans (congrArg Fin.val hx)⟩
    · rintro ⟨e, he⟩
      rw [Fin.ext (ht.trans he), e]
  · have hn : (x i).val + 1 ≠ (y i).val := by omega
    simp [nextSite, h, hxy, hn]

lemma rectLap_offdiag_advance (d : Bool) (L : Fin 3 → ℕ) (x y : Rect L) (hxy : x ≠ y) :
    rectLap d L x y = -(advanceCount L x y + advanceCount L y x) / 2 := by
  rw [rectLap_entry, advanceCount, advanceCount, ← sum_add_distrib, ← sum_neg_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have he : Function.update y i (x i) = x ↔ Function.update x i (y i) = y := by
    constructor <;> intro h
    · conv_lhs => arg 1; rw [← h]
      simp
    · conv_lhs => arg 1; rw [← h]
      simp
  simp only [advance_iff i hxy, advance_iff i hxy.symm, he]
  by_cases hx : Function.update x i (y i) = y
  · have hn : x i ≠ y i := by
      intro h
      rw [← h, Function.update_eq_self] at hx
      exact hxy hx
    simp only [hx, true_and, ↓reduceIte, pathLap, hn, and_false, or_false]
    split_ifs <;> ring
  · simp [hx]

lemma advance_sum (L : Fin 3 → ℕ) (f : Rect L → Rect L → ℝ) :
    (∑ x, ∑ y, advanceCount L x y * f x y) =
      ∑ x : Rect L, ∑ i, f x (Function.update x i (nextSite (x i))) := by
  refine sum_congr rfl fun x _ => ?_
  simp only [advanceCount, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma rectLap_sum (d : Bool) (L : Fin 3 → ℕ) (f : Rect L → Rect L → ℝ)
    (hf : ∀ x, f x x = 0) (hs : ∀ x y, f x y = f y x) :
    (∑ x, ∑ y, rectLap d L x y * f x y) =
      -(∑ x : Rect L, ∑ i, f x (Function.update x i (nextSite (x i)))) := by
  have h (x y : Rect L) : rectLap d L x y * f x y =
      -(advanceCount L x y * f x y + advanceCount L y x * f x y) / 2 := by
    by_cases hxy : x = y
    · simp [hxy, hf]
    rw [rectLap_offdiag_advance d L x y hxy]
    ring
  have he : (∑ x, ∑ y, advanceCount L y x * f x y) =
      ∑ x, ∑ y, advanceCount L x y * f x y := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [hs]
  simp only [h, ← sum_div, sum_neg_distrib, sum_add_distrib, he, advance_sum]
  ring

lemma rectPenalty_axes (L : Fin 3 → ℕ) (A : Finset (Rect L)) :
    rectPenalty true L A = ∑ i, ∑ x : Rect L, if x ∈ A then endPenalty (L i) (x i) else 0 := by
  change (∑ x ∈ A, ∑ i, endPenalty (L i) (x i)) = _
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  have hf : (univ.filter (fun x : Rect L => x ∈ A)) = A := by ext x; simp
  rw [hf]

lemma rectPenalty_wall (d : Bool) (L : Fin 3 → ℕ) (A : Finset (Rect L)) :
    rectPenalty d L A = ∑ x ∈ A, wall (rectLap d L) x := by
  cases d <;> simp [rectPenalty, rectLap_wall]

lemma hardCoreForm_rect (d : Bool) (L : Fin 3 → ℕ) (p : ℕ)
    (ψ : ParticleSet (Rect L) p → ℝ) :
    hardCoreForm (rectLap d L) ψ = dotProduct ψ ((HMat (rectBox L) p).mulVec ψ) +
      ∑ A, rectPenalty d L A.val * ψ A ^ 2 := by
  have h0 (x : Rect L) : swapEdge ψ x x = 0 := by
    simp [swapEdge_split, directedSwap]
  have hs (x y : Rect L) : swapEdge ψ x y = swapEdge ψ y x := by
    unfold swapEdge
    rw [Equiv.swap_comm]
  have hq : dotProduct ψ ((HMat (rectBox L) p).mulVec ψ) =
      (1/4 : ℝ) * ∑ x : Rect L, ∑ i, swapEdge ψ x (Function.update x i (nextSite (x i))) := by
    have h := quad_HMat (l := rectBox L) (p := p) ψ
    rw [Fintype.sum_prod_type] at h
    exact h
  rw [hardCoreForm, rectLap_sum d L (swapEdge ψ) h0 hs, hq]
  simp only [rectPenalty_wall]
  ring

def rectSpectrum (d : Bool) (L : Fin 3 → ℕ) (p : ℕ) :
    SectorSpectrum (rectLap d L) p where
  μ := level (rectBox L) (rectPenalty d L) p
  u := wave (rectBox L) (rectPenalty d L) p
  normalized i := (wave_orth (rectBox L) (rectPenalty d L) p i i).trans (ite_eq_left rfl)
  parseval := wave_parseval (rectBox L) (rectPenalty d L) p
  energy ψ := (wave_energy (rectBox L) (rectPenalty d L) p ψ).trans (hardCoreForm_rect d L p ψ).symm

lemma dBoxTrace_penalized (L : Fin 3 → ℕ) (t b : ℝ) :
    dBoxTrace L (rectSpectrum true L) t b =
      penalized (rectBox L) (rectPenalty true L) t b := by
  unfold dBoxTrace penalized
  rw [show Fintype.card (Rect L) = V (rectBox L) from card_X (rectBox L)]
  rfl

theorem penalized_box_lower {α : Type*} {u : Filter α} {F b ε : ℝ}
    {L : α → Fin 3 → ℕ} {β : α → ℝ} (hb0 : 0 ≤ b) (hF : 0 < F) (hε : 0 < ε)
    (hb : ∀ a, 0 < β a)
    (hL : ∀ i, Tendsto (fun a => L a i) u atTop)
    (hr : ∀ i, Tendsto (fun a => ((L a i : ℝ) + 1) / √(β a)) u (𝓝 F)) :
    ∀ᶠ a in u, dirichletLog b 1 F - ε <
      log (penalized (rectBox (L a)) (rectPenalty true (L a)) (β a) b) := by
  filter_upwards [dirichlet_box_lower hb0 hF hε hb hL hr] with a ha
  rw [← dBoxTrace_penalized]
  exact ha _

end BoardLink


theorem penalized_box_lower_uniform {F b ε : ℝ} {m : ℕ → ℕ} {β : ℕ → ℝ}
    (hb0 : 0 ≤ b) (hF : 0 < F) (hε : 0 < ε) (hb : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun l => (m l : ℝ) / √(β l)) atTop (𝓝 F)) :
    ∀ᶠ l in atTop, ∀ L : Fin 3 → ℕ, (∀ i, m l ≤ L i ∧ L i ≤ m l + 1) →
      dirichletLog b 1 F - ε ≤ log (penalized (rectBox L) (rectPenalty true L) (β l) b) := by
  let sides (δ : Fin 3 → Fin 2) (l : ℕ) (i : Fin 3) := m l + (δ i).val
  have hL (δ : Fin 3 → Fin 2) (i : Fin 3) :
      Tendsto (fun l => sides δ l i) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hm
  have hR (δ : Fin 3 → Fin 2) (i : Fin 3) :
      Tendsto (fun l => ((sides δ l i : ℝ) + 1) / √(β l)) atTop (𝓝 F) := by
    have h1 : Tendsto (fun l => (((δ i).val : ℝ) + 1) / √(β l)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hβ)
    simpa only [sides, Nat.cast_add, add_assoc, ← add_div, add_zero] using hr.add h1
  have h : ∀ᶠ l in atTop, ∀ δ : Fin 3 → Fin 2,
      dirichletLog b 1 F - ε < log
        (penalized (rectBox (sides δ l)) (rectPenalty true (sides δ l)) (β l) b) :=
    eventually_all.mpr fun δ => penalized_box_lower hb0 hF hε hb (hL δ) (hR δ)
  filter_upwards [h] with l hl L he
  let δ : Fin 3 → Fin 2 := fun i => ⟨L i - m l, by have := he i; omega⟩
  have heq : sides δ l = L := by
    funext i
    exact Nat.add_sub_of_le (he i).1
  have hh := hl δ
  rw [heq] at hh
  exact hh.le


section SymmetricBessel

lemma trial_bessel {Y J : Type*} [Fintype Y] [Fintype J] [DecidableEq J]
    (v : Y → ℝ) (u : J → Y → ℝ)
    (ho : ∀ i j, ∑ y, u i y * u j y = if i = j then 1 else 0) :
    ∑ i, (∑ y, v y * u i y)^2 ≤ ∑ y, v y * v y := by
  let c := fun i => ∑ y, v y * u i y
  let w := fun y => ∑ i, c i * u i y
  have hm (g : Y → ℝ) :
      ∑ y, w y * g y = ∑ i, c i * ∑ y, u i y * g y := by
    simp only [w, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have hi (j : J) : ∑ y, u j y * w y = c j := by
    simp_rw [mul_comm (u j _) (w _), hm, ho]
    simp
  have hw : ∑ y, w y * w y = ∑ i, c i ^ 2 := by
    simp only [hm, hi, sq]
  have hv : ∑ y, w y * v y = ∑ i, c i ^ 2 := by
    rw [hm]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_comm (u i _) (v _)]
    exact (sq _).symm
  have hs : 0 ≤ ∑ y, (v y * v y + w y * w y - 2 * (w y * v y)) := by
    exact sum_nonneg fun y _ => by nlinarith [sq_nonneg (v y - w y)]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hv, hw] at hs
  change ∑ i, c i ^ 2 ≤ _
  linarith

lemma symTrial_bessel {B J : Type*} [Fintype B] [DecidableEq B] [Fintype J]
    [DecidableEq J] {p : ℕ} (φ : B → B → ℝ)
    (ho : ∀ k j, ∑ x, φ k x * φ j x = if k = j then 1 else 0)
    (ψ : J → ParticleSet B p → ℝ)
    (hu : ∀ i j, ∑ A, ψ i A * ψ j A = if i = j then 1 else 0)
    (k : Fin p → B) :
    ∑ i, (coeff (modeProduct φ) (labelled (ψ i)) k)^2 ≤ symWeight k := by
  have hp (i j : J) : ∑ x, labelled (ψ i) x * labelled (ψ j) x = if i = j then 1 else 0 := by
    rw [labelled_orth, hu]
  have hh := trial_bessel (symTrial φ k) (fun j => labelled (ψ j)) hp
  simp_rw [symTrial_norm φ ho, symTrial_pair φ k _ (labelled_symm _)] at hh
  exact hh

end SymmetricBessel


section NeumannBounds

lemma board_segment {G : Board} {p : ℕ} (ψ : HSec G p → ℝ) :
    SegmentControl ψ (@nextSite) := by
  intro n f i j hij
  have h := jump_segment ψ f i j hij
  simp only [jump_sq] at h
  exact h

lemma rect_segment {L : Fin 3 → ℕ} {p : ℕ} (ψ : ParticleSet (Rect L) p → ℝ) :
    SegmentControl ψ (@nextSite) := board_segment (G := rectBox L) ψ

lemma rectEdgeSum_eq {L : Fin 3 → ℕ} {p : ℕ} (ψ : ParticleSet (Rect L) p → ℝ) :
    rectEdgeSum ψ (@nextSite) = 4 * dotProduct ψ ((HMat (rectBox L) p).mulVec ψ) := by
  have h := quad_HMat (l := rectBox L) (p := p) ψ
  rw [Fintype.sum_prod_type] at h
  unfold rectEdgeSum
  rw [sum_comm]
  have hq : dotProduct ψ ((HMat (rectBox L) p).mulVec ψ) =
      (1/4 : ℝ) * ∑ x : Rect L, ∑ i, swapEdge ψ x (Function.update x i (nextSite (x i))) := h
  rw [hq, ← mul_assoc]
  norm_num

lemma nBox_highWords_energy {L : Fin 3 → ℕ} {p s : ℕ} (h : ∀ i, s ≤ L i) (hs : 0 < s)
    (ψ : ParticleSet (Rect L) p → ℝ) :
    2 * (s : ℝ) * (∑ k ∈ highWords L s p, (coeff
      (modeProduct (nBoxMode L)) (labelled ψ) k) ^ 2) ≤
      96 * (s : ℝ) ^ 3 * dotProduct ψ ((HMat (rectBox L) p).mulVec ψ) +
        24 * ((p : ℝ) ^ 2 * ∑ A, ψ A ^ 2) := by
  have he := highWords_energy h hs (fun i => nMode (L i))
    (fun i k => ⟨√((if k.val = 0 then 1 else 2) / (L i : ℝ)), fun _ => rfl⟩)
    (fun i => nMode_orth (L i)) ψ (@nextSite) (rect_segment ψ)
  rw [rectEdgeSum_eq] at he
  refine he.trans (le_of_eq ?_)
  ring

end NeumannBounds


section ExitCount

lemma rectLap_diagonal (L : Fin 3 → ℕ) (x : Rect L) : rectLap true L x x = 3 := by
  rw [rectLap_entry]
  norm_num [pathLap, Function.update_eq_self]

private lemma rect_edge_weight (L : Fin 3 → ℕ) (w : Rect L → ℝ) :
    (∑ x, wall (rectLap true L) x * w x) +
      (∑ x, ∑ i, if x = Function.update x i (nextSite (x i)) then (0 : ℝ) else
        (w x + w (Function.update x i (nextSite (x i)))) / 2) = 3 * ∑ x, w x := by
  let f (x y : Rect L) := if x = y then (0 : ℝ) else (w x + w y) / 2
  have h := rectLap_sum true L f (fun x => by simp [f])
    (fun x y => by simp [f, eq_comm, add_comm])
  have hf (x y : Rect L) : rectLap true L x y * f x y =
      (rectLap true L x y * w x + rectLap true L x y * w y) / 2 -
        (if x = y then 3 * w x else 0) := by
    by_cases hxy : x = y
    · subst y; simp [f, rectLap_diagonal]
    simp [f, hxy]; ring
  have hs : (∑ x, ∑ y, rectLap true L x y * w y) =
      ∑ x, ∑ y, rectLap true L x y * w x := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [rectLap_symm]
  simp only [hf, sum_sub_distrib, ← sum_div, sum_add_distrib, sum_ite_eq,
    mem_univ, ↓reduceIte, hs, ← mul_sum] at h
  simp only [wall, sum_mul]
  unfold f at h
  linarith

private lemma indicator_compare {P Q : Prop} {d : Decidable P} {e : Decidable Q}
    {a b c f : ℝ} (h : P ↔ Q) (h1 : a = b) (h2 : c = f) :
    @ite ℝ P d a c = @ite ℝ Q e b f := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp), h1]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp), h2]

lemma rectPenalty_total (L : Fin 3 → ℕ) (A : Config (rectBox L)) :
    rectPenalty true L A + (∑ e : E (rectBox L), if e.1 = tip e then (0 : ℝ)
      else ((if e.1 ∈ A then (1 : ℝ) else 0) + (if tip e ∈ A then 1 else 0)) / 2) =
      3 * A.card := by
  change Finset (Rect L) at A
  let w := fun x : Rect L => if x ∈ A then (1 : ℝ) else 0
  have h := rect_edge_weight L w
  have hw : (∑ x, w x) = (A.card : ℝ) := by
    simp [w]
  have hp : (∑ x, wall (rectLap true L) x * w x) = rectPenalty true L A := by
    rw [rectPenalty_wall]
    simp [w, mul_ite]
  rw [hw, hp] at h
  rw [Fintype.sum_prod_type]
  refine Eq.trans (congrArg (fun z => rectPenalty true L A + z) ?_) h
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  dsimp only [tip, rectBox, w]
  refine indicator_compare Iff.rfl rfl ?_
  refine congrArg (fun z : ℝ => z / 2) (congrArg₂ (· + ·) ?_ ?_)
  · exact indicator_compare Iff.rfl rfl rfl
  · exact indicator_compare Iff.rfl rfl rfl

lemma penalized_rect_pos (L : Fin 3 → ℕ) (t b : ℝ) :
    0 < penalized (rectBox L) (rectPenalty true L) t b := by
  unfold penalized
  refine sum_pos' (fun p _ => mul_nonneg (exp_pos _).le
    (sum_nonneg fun _ _ => (exp_pos _).le)) ?_
  refine ⟨0, by simp, mul_pos (exp_pos _) ?_⟩
  have : Nonempty (HSec (rectBox L) 0) := ⟨⟨∅, by simp⟩⟩
  exact sum_pos (fun _ _ => exp_pos _) univ_nonempty

end ExitCount


section LowerPressureBounds

private lemma choose_dirichlet_scale {b x : ℝ} (hb : 0 < b) (hx : x < pressure b) :
    ∃ F ε : ℝ, 0 < F ∧ 0 < ε ∧ x < 1 / F ^ 3 * (dirichletLog b 1 F - ε) := by
  have ht : Tendsto (fun F : ℝ => dirichletLog b 1 F / F^3) atTop (𝓝 (pressure b)) := by
    simpa using (dirichletLog_limit hb.le zero_lt_one)
  obtain ⟨F,hF,hxF⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually (lt_mem_nhds hx))).exists
  have hh := (lt_div_iff₀ (show 0 < F ^ 3 by positivity)).mp hxF
  refine ⟨F,(dirichletLog b 1 F - x * F^3) / 2,hF,by linarith,?_⟩
  rw [one_div, inv_mul_eq_div]
  exact (lt_div_iff₀ (by positivity)).mpr (by linarith)

private lemma dirichlet_cube {m q l : ℕ} {b t F ε : ℝ}
    (h : BoxCut.Splits (fun L => -Real.log (penalized (rectBox L) (rectPenalty true L) t b)))
    (hT : penalized (rectBox (fun _ => l+3)) (rectPenalty true (fun _ => l+3)) t b ≤
      grand (torus l) t b)
    (hm : 0 < m) (hq : 0 < q) (hs : q * m ≤ l + 3) (hw : l + 3 ≤ q * (m + 1))
    (hd : ∀ L : Fin 3 → ℕ, (∀ i, m ≤ L i ∧ L i ≤ m + 1) →
      dirichletLog b 1 F - ε ≤ Real.log (penalized (rectBox L) (rectPenalty true L) t b)) :
    (q : ℝ)^3 * (dirichletLog b 1 F - ε) ≤ Real.log (grand (torus l) t b) := by
  have he := BoxCut.cube hm hq hs hw h (fun L hL => neg_le_neg (hd L hL))
  rw [mul_neg, neg_le_neg_iff] at he
  exact he.trans (Real.log_le_log (penalized_rect_pos _ _ _) hT)

private lemma lower_scale_eq (l : ℕ) (t : ℝ) (ht : 0 < t) :
    (V (torus l) : ℝ) * t^(-(3:ℝ)/2) = (((l+3:ℕ) : ℝ) / Real.sqrt t)^3 := by
  rw [V_eq_R_pow, div_pow, div_eq_mul_inv (((l+3:ℕ):ℝ)^3), Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast ht.le, neg_div, Real.rpow_neg ht.le]
  norm_num [R]

private lemma lower_cube_ratio {l m q : ℕ} {F ε t b x : ℝ}
    (ht : 0 < t)
    (h : BoxCut.Splits (fun L => -Real.log (penalized (rectBox L) (rectPenalty true L) t b)))
    (hT : penalized (rectBox (fun _ => l+3)) (rectPenalty true (fun _ => l+3)) t b ≤
      grand (torus l) t b)
    (hm : 0 < m) (hq : 0 < q) (hs : q * m ≤ l + 3) (hw : l + 3 ≤ q * (m + 1))
    (hd : ∀ L : Fin 3 → ℕ, (∀ i, m ≤ L i ∧ L i ≤ m + 1) →
      dirichletLog b 1 F - ε ≤ Real.log (penalized (rectBox L) (rectPenalty true L) t b))
    (hx : x < (q : ℝ)^3 / (((l+3:ℕ) : ℝ) / √t)^3 * (dirichletLog b 1 F - ε)) :
    x < Real.log (grand (torus l) t b) / ((V (torus l) : ℝ) * t^(-(3:ℝ)/2)) := by
  rw [lower_scale_eq l t ht]
  rw [div_mul_eq_mul_div] at hx
  exact hx.trans_le (div_le_div_of_nonneg_right (dirichlet_cube h hT hm hq hs hw hd) (by positivity))

theorem grand_lower_of_splits {β : ℕ → ℝ}
    (hp : ∀ l, 0 < β l) (hβ : Tendsto β atTop atTop)
    (hR : Tendsto (fun l => R l / Real.sqrt (β l)) atTop atTop)
    (hl : ∀ t : ℝ, 0 < t → ∀ b : ℝ, 0 < b →
      BoxCut.Splits (fun L => -Real.log (penalized (rectBox L) (rectPenalty true L) t b)))
    (hT : ∀ (l : ℕ) (t b : ℝ), 0 < t → 0 < b →
      penalized (rectBox (fun _ => l+3)) (rectPenalty true (fun _ => l+3)) t b ≤
        grand (torus l) t b) :
    ∀ b : ℝ, 0 < b → ∀ x < pressure b,
      ∀ᶠ l in atTop, x < Real.log (grand (torus l) (β l) b) /
        ((V (torus l) : ℝ) * (β l)^(-(3:ℝ)/2)) := by
  intro b hb x hx
  obtain ⟨F,ε,hF,hε,hxF⟩ := choose_dirichlet_scale hb hx
  let N (l : ℕ) := l + 3
  have hNR : Tendsto (fun l => (N l : ℝ) / Real.sqrt (β l)) atTop atTop := by
    simpa [N, R] using hR
  have hm := Sizing.m_tendsto hβ hNR hF
  have hq := Sizing.q_tendsto hNR hF
  have hr := Sizing.m_ratio hβ hNR hF
  have he := penalized_box_lower_uniform hb.le hF hε hp hβ hm hr
  have ht := (Sizing.q_cube_ratio hNR hF).mul_const (dirichletLog b 1 F - ε)
  filter_upwards [he, ht.eventually (lt_mem_nhds hxF), hm.eventually (eventually_gt_atTop 0),
    hq.eventually (eventually_gt_atTop 0)] with l hd hx' hm' hq'
  exact lower_cube_ratio (m := Sizing.m N β F l) (q := Sizing.q N β F l)
    (l := l) (b := b) (t := β l) (F := F) (ε := ε) (hp l)
    (hl _ (hp l) b hb) (hT l _ _ (hp l) hb) hm' hq'
    (Sizing.q_mul_m_le N β F l)
    (Sizing.le_q_mul_m_succ (N := N) (β := β) (F := F) (l := l) hq') hd hx'

end LowerPressureBounds


section OpenPathKernel

def rectKernel (L : Fin 3 → ℕ) (x y : Rect L) : ℝ :=
  if x = y then 0 else -rectLap false L x y

lemma rectKernel_diag (L : Fin 3 → ℕ) (x : Rect L) : rectKernel L x x = 0 := by
  simp [rectKernel]

lemma rectKernel_symm (L : Fin 3 → ℕ) (x y : Rect L) :
    rectKernel L x y = rectKernel L y x := by
  by_cases h : x = y
  · rw [h]
  simp [rectKernel, h, Ne.symm h, rectLap_symm false L x y]

lemma rectKernel_nonneg (L : Fin 3 → ℕ) (x y : Rect L) :
    0 ≤ rectKernel L x y := by
  unfold rectKernel
  split_ifs with h
  · exact le_rfl
  exact neg_nonneg.mpr (rectLap_offdiag false L x y h)

lemma rectKernel_support {L : Fin 3 → ℕ} {x y : Rect L} (h : rectKernel L x y ≠ 0) :
    rectKernel L x y = 1 / 2 ∧ ∃ i, y = Function.update x i (y i) ∧
      ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val) := by
  have hxy : x ≠ y := by rintro rfl; exact h (rectKernel_diag L x)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have he : rectKernel L x y =
      -(if Function.update x i (y i) = y then nLap (L i) (x i) (y i) else 0) := by
    rw [rectKernel, ite_eq_right hxy, rectLap_entry, sum_eq_single_of_mem i (mem_univ _)]
    · rfl
    intro j _ hji
    apply ite_eq_right
    intro hx
    apply hi
    simpa [Function.update_of_ne hji.symm] using congrFun hx i
  by_cases hstep : Function.update x i (y i) = y
  · have hs : (x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val := by
      by_contra hn
      push Not at hn
      apply h
      simp [he, hstep, nLap, pathLap, hn.1, hn.2, hi]
    refine ⟨?_, i, hstep.symm, hs⟩
    rcases hs with hs | hs
    · have hn : (y i).val + 1 ≠ (x i).val := by omega
      simp [he, hstep, nLap, pathLap, hi, hs, hn]
    · have hn : (x i).val + 1 ≠ (y i).val := by omega
      simp [he, hstep, nLap, pathLap, hi, hs, hn]
  · exact False.elim (h (by simp [he, hstep]))

lemma rectKernel_le (L : Fin 3 → ℕ) (x y : Rect L) : rectKernel L x y ≤ 1 := by
  by_cases h : rectKernel L x y = 0
  · simp [h]
  rw [(rectKernel_support h).1]
  norm_num

lemma rectKernel_row (L : Fin 3 → ℕ) (x : Rect L) :
    ∑ y, rectKernel L x y = rectLap false L x x := by
  have h (y : Rect L) : rectKernel L x y =
      (if x = y then rectLap false L x x else 0) - rectLap false L x y := by
    by_cases he : x = y <;> simp [rectKernel, he]
  have hz : ∑ y, rectLap false L x y = 0 := rectLap_wall false L x
  simp [h, sum_sub_distrib, hz]

lemma rectKernel_row_le (L : Fin 3 → ℕ) (x : Rect L) : ∑ y, rectKernel L x y ≤ 3 := by
  rw [rectKernel_row, rectLap_entry]
  apply le_trans (b := ∑ _i : Fin 3, (1 : ℝ))
  · refine sum_le_sum fun i _ => ?_
    rw [Function.update_eq_self, ite_eq_left rfl, pathLap]
    split_ifs <;> norm_num
  · norm_num

lemma rectKernel_lap (L : Fin 3 → ℕ) : kernelLap (rectKernel L) = rectLap false L := by
  funext x y
  rw [kernelLap, rectKernel_row]
  by_cases h : x = y <;> simp [rectKernel, h]

private lemma HMat_point {G : Board} {p : ℕ} (ψ : HSec G p → ℝ) (A : HSec G p) :
    (HMat G p).mulVec ψ A =
      (∑ e : E G, (ψ A - ψ (permAction (Equiv.swap e.1 (tip e)) A))) / 2 := by
  rw [HMat_eq_sum, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, permMat_swap_mulVec]
  ring

end OpenPathKernel

lemma rectKernel_action (L : Fin 3 → ℕ) (p : ℕ) (ψ : ParticleSet (Rect L) p → ℝ) :
    spinAct (rectKernel L) ψ = (HMat (rectBox L) p).mulVec ψ := by
  funext A
  let f (x y : Rect L) := ψ A - ψ (permuteSet (Equiv.swap x y) A)
  have h0 (x : Rect L) : f x x = 0 := by
    unfold f
    rw [permuteSet_swap_eq A x x Iff.rfl, sub_self]
  have hs (x y : Rect L) : f x y = f y x := by unfold f; rw [Equiv.swap_comm]
  have he (x y : Rect L) : rectKernel L x y * f x y = -(rectLap false L x y * f x y) := by
    by_cases h : x = y <;> simp [rectKernel, h, h0]
  have h := HMat_point (G := rectBox L) (p := p) ψ A
  rw [Fintype.sum_prod_type] at h
  refine Eq.trans ?_ h.symm
  change (∑ x, ∑ y, rectKernel L x y * f x y) / 2 = _
  simp only [he, sum_neg_distrib, rectLap_sum false L f h0 hs, neg_neg]
  rfl


section NeumannUpper
variable {L : Fin 3 → ℕ} {M s p : ℕ}

def topWave (L : Fin 3 → ℕ) (p : ℕ) (i : Fin (kDim (rectBox L) p)) : ParticleSet (Rect L) p → ℝ :=
  (kBasis (rectBox L) p i).val.ofLp

lemma topWave_orth (L : Fin 3 → ℕ) (p : ℕ) (i j : Fin (kDim (rectBox L) p)) :
    ∑ A, topWave L p i A * topWave L p j A = if i = j then 1 else 0 := by
  have h : inner ℝ (kBasis (rectBox L) p i).val (kBasis (rectBox L) p j).val =
      if i = j then 1 else 0 := by
    change inner ℝ (kBasis (rectBox L) p i) (kBasis (rectBox L) p j) = _
    exact (kBasis (rectBox L) p).inner_eq_ite i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  exact h

lemma topWave_zero (i : Fin (kDim (rectBox L) p)) (k : Fin p → Rect L)
    (hk : ∃ r, ∀ j, (k r j).val = 0) :
    coeff (tensorWord (nBoxMode L)) (labelled (topWave L p i)) k = 0 := by
  refine zero_coefficient (nBoxMode L) ?_ (topWave L p i) ?_ k hk
  · intro u hu x
    simp only [nBoxMode, tMode, nMode, nAngle, hu, Nat.cast_zero, zero_mul, zero_div,
      mul_zero, cos_zero]
  · intro q he
    subst p
    have hv : Sp (rectBox L) q (topWave L (q+1) i) = 0 := by
      rcases (kBasis (rectBox L) (q+1) i).2 with ⟨ψ, hψ, heq⟩
      have h : topWave L (q+1) i = ψ := congrArg WithLp.ofLp heq.symm
      rw [h]
      exact hψ
    intro A
    exact congrFun hv A

lemma topWave_residual (i : Fin (kDim (rectBox L) p)) (k : Fin p → Rect L)
    (hk : k ∈ lowWords L M p) (t R δ : ℝ) (hr : 0 ≤ R)
    (hm : (0 : ℝ) < Fintype.card (Rect L)) (hδ : ∀ j, (M : ℝ) * π / L j ≤ δ)
    (hsize : t ^ 2 * (p : ℝ) ^ 4 * 3 * δ ^ 2 * 8 ^ p ≤ (Fintype.card (Rect L) : ℝ) * R ^ 2) :
    |(t * (∑ r, nBoxEig L (k r)) - t * kEval (rectBox L) p i) *
      coeff (tensorWord (nBoxMode L)) (labelled (topWave L p i)) k| ≤ R := by
  refine scaled_residual (rectKernel L) (rectKernel_symm L) (nBoxMode L) k (topWave L p i)
    _ _ ?_ ?_ (symTrial_symm (nBoxMode L) k)
    (symTrial_pair _ _ _ (labelled_symm (topWave L p i)))
    (by simpa using topWave_orth L p i i) 3 (by norm_num) (rectKernel_nonneg L)
    (rectKernel_le L) (rectKernel_row_le L) (rectKernel_diag L) hm (nBoxMode_bound L) δ
    ?_ t R hr hsize
  · intro A
    rw [rectKernel_action]
    exact congrFun (HK_kBasis (rectBox L) p i) A
  · rw [rectKernel_lap]
    exact symTrial_eigen (nBoxMode L) (rectLap false L) (nBoxEig L) (nBoxMode_eigen L) k
  · intro r x y hxy
    obtain ⟨j,hy,hadj⟩ := (rectKernel_support hxy).2
    have h := nBoxMode_lipschitz L (k r) x j (y j) hadj
    rw [← hy] at h
    refine h.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (hδ j)) (by positivity))
    unfold nAngle
    have hk' : (k r j).val < M := ((mem_filter.mp hk).2 r).2 j
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hk'.le)
      Real.pi_pos.le) (by positivity)

lemma nBox_fixed_upper (hs : 0 < s) (hL : ∀ i, s ≤ L i) (hsM : ∀ i, 2 * L i ≤ M * s)
    (hp : 2 * p ≤ V (rectBox L)) (t R δ : ℝ) (ht : 0 < t) (hr : 0 ≤ R)
    (hm : (0 : ℝ) < Fintype.card (Rect L)) (hδ : ∀ i, (M : ℝ) * π / L i ≤ δ)
    (hsize : t ^ 2 * (p : ℝ) ^ 4 * 3 * δ ^ 2 * 8 ^ p ≤ (Fintype.card (Rect L) : ℝ) * R ^ 2) :
    W (rectBox L) t p ≤ (∑ k ∈ lowWords L M p, exp (-t * (∑ r, nBoxEig L (k r))) * symWeight k) +
      lossFactor p s M t R * W (rectBox L) (t / 2) p := by
  rw [W_eq_sum_kEval _ _ hp, W_eq_sum_kEval _ _ hp]
  refine fixed_upper (nBoxMode L) (topWave L p) (kEval (rectBox L) p)
    (fun k => ∑ r, nBoxEig L (k r)) symWeight t R ht hr hs hsM (nBoxMode_orth L)
    (fun i => by simpa using topWave_orth L p i i) (kEval_nonneg _ _) (fun i => topWave_zero i)
    (symTrial_bessel _ (nBoxMode_orth L) _ (topWave_orth L p)) ?_
    (fun i k hk => topWave_residual i k hk t R δ hr hm hδ hsize)
  intro i
  have h := nBox_highWords_energy hL hs (topWave L p i)
  have hu : ∑ A, topWave L p i A * topWave L p i A = 1 := by simpa using topWave_orth L p i i
  have hE : (HMat (rectBox L) p).mulVec (topWave L p i) =
      kEval (rectBox L) p i • topWave L p i := HK_kBasis _ _ _
  have hdot : dotProduct (topWave L p i) ((HMat (rectBox L) p).mulVec (topWave L p i)) =
      kEval (rectBox L) p i := by
    rw [hE, dotProduct_smul, smul_eq_mul, show dotProduct (topWave L p i) (topWave L p i) = 1 from hu,
      mul_one]
  have hsquare : ∑ A, topWave L p i A ^ 2 = 1 := by simpa only [sq] using hu
  rw [hdot, hsquare, mul_one] at h
  exact h

end NeumannUpper

end
end Conjectures.EdgePublic.FerroSingleDeficitEntropy

