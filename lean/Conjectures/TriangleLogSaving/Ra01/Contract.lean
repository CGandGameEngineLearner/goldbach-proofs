import Conjectures.TriangleLogSaving.Ra01.Action

/-!
On the constant line the corrected matrix is an isometry. On the
orthogonal complement we use the centered Frobenius norm of the
correction and the second Gram estimate for the original matrix.
-/

namespace RAOne.LB
noncomputable section
open Finset Real
variable {ι : Type} [Fintype ι]

def mean (x : ι → ℝ) := (∑ i, x i) / Fintype.card ι
def center (F : ι → ι → ℝ) (i j : ι) := F i j - mean (F i)

lemma sub_constant (x : ι → ℝ) (a : ℝ) :
    ∑ i, (x i - a)^2 =
    (∑ i, x i ^ 2) - 2*a*(∑ i, x i) + Fintype.card ι * a^2 := by
  rw [mul_sum, ← sum_sub_distrib, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma centered_size [Nonempty ι] (F : ι → ι → ℝ) :
    size (center F) = size F - (∑ i, rowsum F i ^ 2) / Fintype.card ι := by
  unfold size
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show (∑ j, center F i j ^ 2) = _ from sub_constant (F i) (mean (F i))]
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold mean rowsum
  field_simp
  ring

lemma frob_bound (F : ι → ι → ℝ) (x : ι → ℝ) :
    ∑ j, push F x j ^ 2 ≤ size F * ∑ i, x i ^ 2 := by
  unfold size
  rw [sum_comm (f := fun i j => F i j ^ 2), sum_mul]
  exact sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq univ (fun i => F i j) x

lemma add_norm (x y : ι → ℝ) {R S D : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hx : ∑ i, x i ^ 2 ≤ R * D) (hy : ∑ i, y i ^ 2 ≤ S * D)
    (hu : √R + √S ≤ 1) :
    ∑ i, (x i + y i)^2 ≤ D := by
  have hc := (sum_mul_le_sqrt_mul_sqrt univ x y).trans
    (mul_le_mul (sqrt_le_sqrt hx) (sqrt_le_sqrt hy) (sqrt_nonneg _) (sqrt_nonneg _))
  rw [sqrt_mul hR, sqrt_mul hS, mul_mul_mul_comm, mul_self_sqrt hD] at hc
  have hq : (√R + √S)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (by positivity) hu 2
  rw [add_sq, sq_sqrt hR, sq_sqrt hS] at hq
  simp_rw [add_sq, mul_assoc (2:ℝ), sum_add_distrib, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_right hq hD, hx, hy, hc]

lemma projection (Q F : ι → ι → ℝ) (x : ι → ℝ) (h : ∑ j, push (Q+F) x j = 0) :
    ∑ j, push (Q+F) x j ^ 2 ≤ ∑ j, (push Q x j + push (center F) x j)^2 := by
  let a := ∑ i, mean (F i) * x i
  have he (j) : push Q x j + push (center F) x j = push (Q+F) x j - a := by
    unfold push center a
    simp only [Pi.add_apply, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
    ring
  simp_rw [he]
  rw [sub_constant, h, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (by positivity)

lemma push_sum {W : ι → ι → ℝ} (hw : ∀ i, rowsum W i = 1) (x : ι → ℝ) :
    ∑ j, push W x j = ∑ i, x i := by
  unfold rowsum at hw
  unfold push
  rw [sum_comm]
  simp_rw [← sum_mul, hw, one_mul]

lemma extend_centered [Nonempty ι] {W : ι → ι → ℝ}
    (hr : ∀ i, rowsum W i = 1) (hc : ∀ j, ∑ i, W i j = 1)
    (hs : ∀ x : ι → ℝ, ∑ i, x i = 0 → ∑ j, push W x j ^ 2 ≤ ∑ i, x i ^ 2)
    (x : ι → ℝ) :
    ∑ j, push W x j ^ 2 ≤ ∑ i, x i ^ 2 := by
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have h0 : ∑ i, (x i - mean x) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mean, mul_div_cancel₀ _ hm.ne',
      sub_self]
  have hp (j) : push W (fun i => x i - mean x) j = push W x j - mean x := by
    simp only [push, mul_sub, sum_sub_distrib, ← sum_mul, hc, one_mul]
  have hi := hs _ h0
  simp_rw [hp, sub_constant, push_sum hr] at hi
  exact (sub_le_sub_iff_right _).mp ((add_le_add_iff_right _).mp hi)

lemma contraction [Nonempty ι] (Q F : ι → ι → ℝ)
    (hr : ∀ i, rowsum (Q+F) i = 1) (hc : ∀ j, ∑ i, (Q+F) i j = 1)
    {R S : ℝ} (hR : 0 ≤ R)
    (hq : ∀ x : ι → ℝ, ∑ i, x i = 0 → ∑ j, push Q x j ^ 2 ≤ R * ∑ i, x i ^ 2)
    (hf : size (center F) ≤ S) (hu : √R + √S ≤ 1) :
    ∀ x : ι → ℝ, ∑ j, push (Q+F) x j ^ 2 ≤ ∑ i, x i ^ 2 := by
  apply extend_centered hr hc
  intro x hx
  have hnn : 0 ≤ ∑ i, x i ^ 2 := by positivity
  have hs : 0 ≤ size (center F) := by unfold size; positivity
  refine (projection Q F x ((push_sum hr x).trans hx)).trans ?_
  exact add_norm _ _ hR (hs.trans hf) hnn (hq x hx)
    ((frob_bound (center F) x).trans (mul_le_mul_of_nonneg_right hf hnn)) hu

end
end RAOne.LB
