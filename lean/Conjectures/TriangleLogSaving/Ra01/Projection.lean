import Conjectures.TriangleLogSaving.Ra01.Gram

namespace RAOne.LB
noncomputable section
open Finset Real
variable {ι : Type} [Fintype ι]

structure Blocks (B H : ι → ι → ℝ) : Prop where
  nn : ∀ i l, 0 ≤ H i l
  symm : ∀ i l, H i l = H l i
  avg : ∀ i, rowsum H i = 1
  same : ∀ i l, H i l ≠ 0 → B i = B l

def remove (B : ι → ι → ℝ) (T : ι → ℝ) (i j : ι) := B i j - T j / Fintype.card ι

variable {B H Q : ι → ι → ℝ} {T : ι → ℝ}

lemma Blocks.col (h : Blocks B H) (i : ι) : ∑ l, H l i = 1 := by
  simp_rw [fun l => h.symm l i]
  exact h.avg i

lemma Blocks.forms (h : Blocks B H) (y : ι → ℝ) :
    pairing H (tensor y) ≤ ∑ i, y i ^ 2 := by
  have aux (i l : ι) :
      H i l * tensor y i l ≤ H i l * (y i)^2 / 2 + H i l * (y l)^2 / 2 := by
    unfold tensor
    nlinarith only [mul_nonneg (h.nn i l) (sq_nonneg (y i - y l))]
  refine (sum_le_sum (s := univ) (fun i _ => sum_le_sum
    (s := univ) (fun l _ => aux i l))).trans_eq ?_
  have hr (i) : ∑ l, H i l = 1 := h.avg i
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := fun i l => H i l * (y l)^2 / 2)]
  simp_rw [← sum_div, ← sum_mul, h.col, hr, one_mul]
  ring

lemma Blocks.fixed (h : Blocks B H) (T : ι → ℝ) (j : ι) :
    pairing (tensor (column (remove B T) j)) H = dotCol (remove B T) j j := by
  unfold pairing dotCol tensor column
  refine sum_congr rfl fun i _ => ?_
  have hh (l) : remove B T i j * remove B T l j * H i l =
      remove B T i j * remove B T i j * H i l := by
    by_cases h0 : H i l = 0
    · simp [h0]
    · simp only [remove, h.same i l h0]
  simp_rw [hh, ← mul_sum]
  rw [show ∑ l, H i l = 1 from h.avg i, mul_one]

lemma Blocks.on_center (_h : Blocks B H) {y : ι → ℝ} (hy : ∑ i, y i = 0) :
    pairing (center H) (tensor y) = pairing H (tensor y) := by
  unfold pairing
  refine sum_congr rfl fun i _ => ?_
  simp only [center, sub_mul, sum_sub_distrib, tensor, ← mul_sum, hy, mul_zero, sub_zero]

lemma Blocks.test (h : Blocks B H) {y : ι → ℝ} (hy : ∑ i, y i = 0) :
    pairing (center H) (tensor y) ≤ ∑ i, y i ^ 2 :=
  (h.on_center hy).trans_le (h.forms y)

variable [Nonempty ι]

lemma Blocks.rank (h : Blocks B H) : size (center H) = size H - 1 := by
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [centered_size]
  simp [h.avg, hm.ne']

lemma sum_removed (s : ∀ j, ∑ i, B i j = T j) (j : ι) :
    ∑ i, remove B T i j = 0 := by
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  simp [remove, sum_sub_distrib, s, nsmul_eq_mul, mul_div_cancel₀ _ hm.ne']

lemma Blocks.keeps (h : Blocks B H) (s : ∀ j, ∑ i, B i j = T j) (j : ι) :
    pairing (tensor (column (remove B T) j)) (center H) = dotCol (remove B T) j j := by
  rw [pairing_comm, h.on_center (y := column (remove B T) j) (sum_removed s j), pairing_comm, h.fixed]

lemma Balanced.gram_est (s : Balanced B Q T) (h : Blocks B H)
    (q : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) {y : ι → ℝ} (hy : ∑ i, y i = 0) :
    ∑ j, q j * push B y j ^ 2 ≤
      (a + √(deviation (dotCol (remove B T)) q a (size H - 1))) * ∑ i, y i ^ 2 := by
  have he (j) : push (remove B T) y j = push B y j := by
    simp only [push, remove, sub_mul, sum_sub_distrib, ← mul_sum, hy, mul_zero, sub_zero]
  simpa only [h.rank, he] using gram_bound q ha (h.keeps s.mass) y (h.test hy)

lemma removed_dot (s : ∀ j, ∑ i, B i j = T j) (j l : ι) :
    LB.dotCol (remove B T) j l = LB.dotCol B j l - T j * T l / Fintype.card ι := by
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [LB.dotCol, remove, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, card_univ, nsmul_eq_mul, s]
  field_simp
  ring

end
end RAOne.LB
