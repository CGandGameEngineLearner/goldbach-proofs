import Conjectures.Collatz.InverseOffsetComparison.Base

/- Three forward averages smooth the step function. Every difference
   against a box leaves two short sums over its ends. -/
noncomputable section
open Finset
namespace IOC

private def box (w : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (∑ i ∈ range w, f (x+i)) / w

private def blur (w : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := box w (box w (box w f))

variable {w : ℕ}

private theorem box_const (hw : 0 < w) {f : ℕ → ℝ} {x : ℕ} {c : ℝ}
    (hf : ∀ i < w, f (x+i) = c) : box w f x = c := by
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  rw [box, sum_congr rfl (fun i hi => hf i (mem_range.mp hi)),
    sum_const, card_range, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hp.ne']

private theorem blur_const (hw : 0 < w) {f : ℕ → ℝ} {x : ℕ} {c : ℝ}
    (hf : ∀ y, x ≤ y → y ≤ x + 3*w → f y = c) : blur w f x = c := by
  apply box_const hw
  intro i hi
  apply box_const hw
  intro j hj
  apply box_const hw
  intro k hk
  exact hf _ (by omega) (by omega)

private theorem box_bounds (hw : 0 < w) {f : ℕ → ℝ}
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : ℕ) : 0 ≤ box w f x ∧ box w f x ≤ 1 := by
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  constructor
  · exact div_nonneg (sum_nonneg (fun _ _ => (hf _).1)) hp.le
  · apply (div_le_iff₀ hp).mpr
    simpa using (sum_le_sum (s:=range w) (f:=fun i => f (x+i)) (g:=fun _ => (1:ℝ))
      (fun _ _ => (hf _).2))

private theorem hit_bounds (m x : ℕ) : 0 ≤ hit m x ∧ hit m x ≤ 1 := by
  unfold hit
  split <;> simp

private theorem blur_bounds (hw : 0 < w) (m x : ℕ) :
    0 ≤ blur w (hit m) x ∧ blur w (hit m) x ≤ 1 :=
  box_bounds hw (box_bounds hw (box_bounds hw (hit_bounds m))) x

private theorem diff_box (a w : ℕ) (f : ℕ → ℝ) :
    diff a (box w f) = box w (diff a f) := by
  funext x
  unfold diff box
  simp only [← sub_div, sum_sub_distrib, add_right_comm x a]

private theorem box_ends (a w : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    diff a (box w f) x = (∑ i ∈ range a, (f (x+w+i) - f (x+i))) / w := by
  let g := fun i => f (x+i)
  have he := sum_range_add g a w
  rw [Nat.add_comm a w, sum_range_add g w a] at he
  unfold g at he
  simp only [← Nat.add_assoc] at he
  unfold diff box
  rw [← sub_div, sum_sub_distrib]
  congr 1
  linarith only [he]

private theorem diff_bound (hw : 0 < w) {f : ℕ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ y, |f y| ≤ B) {a : ℕ} (ha : a ≤ 54) (x : ℕ) :
    |diff a (box w f) x| ≤ 108 / (w:ℝ) * B := by
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  have ha' : (a:ℝ) ≤ 54 := by exact_mod_cast ha
  rw [box_ends, abs_div, abs_of_pos hp, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range a, 2 * B := by
      refine sum_le_sum fun i _ => ?_
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (hf _) (hf _))
    _ ≤ 108 * B := by
      rw [sum_const,card_range,nsmul_eq_mul]
      nlinarith

private theorem blur_smooth (hw : 0 < w) (m : ℕ) : Smooth w (blur w (hit m)) := by
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  have he : ∀ y, |hit m y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hit_bounds m y).1]; exact (hit_bounds m y).2
  constructor
  · intro x a ha
    have hi := box_bounds hw (box_bounds hw (hit_bounds m))
    have h : ∀ y, |box w (box w (hit m)) y| ≤ 1 := fun y => by
      rw [abs_of_nonneg (hi y).1]; exact (hi y).2
    simpa only [mul_one] using! diff_bound hw zero_le_one h ha x
  · intro x a b c ha hb hc
    unfold blur
    rw [diff_box c w (box w (box w (hit m))), diff_box c w (box w (hit m)), diff_box b]
    have h1 := diff_bound hw zero_le_one he hc
    have h2 := diff_bound hw (by positivity) h1 hb
    have h3 := diff_bound hw (by positivity) h2 ha x
    exact h3.trans (le_of_eq (by ring))

theorem smoothing (m w : ℕ) (hw : 0 < w) :
    ∃ lo hi : ℕ → ℝ, Smooth w lo ∧ Smooth w hi ∧
      (∀ x, lo x ≤ hit m x ∧ hit m x ≤ hi x) ∧
      (∀ x, hi x - lo x ≤ if m - 3*w ≤ x ∧ x < (m - 3*w) + (6*w+1)
        then (1:ℝ) else 0) := by
  have h1 (n x : ℕ) (h : x + 3*w ≤ n) : blur w (hit n) x = 1 :=
    blur_const hw (fun y _ hy => ite_eq_left (hy.trans h))
  have h0 (n x : ℕ) (h : n < x) : blur w (hit n) x = 0 :=
    blur_const hw (fun y hy _ => ite_eq_right (by omega : ¬ y ≤ n))
  refine ⟨blur w (hit m), blur w (hit (m+3*w)), blur_smooth hw _, blur_smooth hw _, ?_, ?_⟩
  · intro x
    by_cases hx : x ≤ m
    · rw [show hit m x = 1 from ite_eq_left hx, h1 (m+3*w) x (by omega)]
      exact ⟨(blur_bounds hw m x).2,le_rfl⟩
    · rw [show hit m x = 0 from ite_eq_right hx, h0 _ _ (by omega)]
      exact ⟨le_rfl,(blur_bounds hw _ x).1⟩
  · intro x
    split
    · exact sub_le_iff_le_add.mpr
        ((blur_bounds hw _ x).2.trans (le_add_of_nonneg_right (blur_bounds hw m x).1))
    · by_cases h : x < m - 3*w
      · rw [h1 (m+3*w) x (by omega), h1 m x (by omega), sub_self]
      · rw [h0 (m+3*w) x (by omega), h0 m x (by omega), sub_self]

end IOC
end
