import Conjectures.TriangleLogSaving.Ra01.Contract

/-! Centered Gram tests expressed in terms of the inner products
of pairs of columns. The rank term comes from averaging duplicate rows. -/
namespace RAOne.LB
noncomputable section
open Finset Real
variable {ι : Type} [Fintype ι]

def pairing (D F : ι → ι → ℝ) := ∑ i, ∑ l, D i l * F i l
def tensor (y : ι → ℝ) (i l : ι) := y i * y l
def gram (C : ι → ι → ℝ) (q : ι → ℝ) (i l : ι) := ∑ j, q j * (C i j * C l j)
def column (C : ι → ι → ℝ) (j i : ι) := C i j
def dotCol (C : ι → ι → ℝ) (j l : ι) := ∑ i, C i j * C i l

lemma pairing_comm (D F : ι → ι → ℝ) : pairing D F = pairing F D := by
  unfold pairing
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

lemma pairing_self (D : ι → ι → ℝ) : pairing D D = size D := by
  simp only [pairing, size, sq]

lemma pairing_tensor (x y : ι → ℝ) :
    pairing (tensor x) (tensor y) = (∑ i, x i*y i)^2 := by
  unfold pairing tensor
  rw [sq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma pairing_gram (C D : ι → ι → ℝ) (q : ι → ℝ) :
    pairing (gram C q) D = ∑ j, q j * pairing (tensor (column C j)) D := by
  unfold pairing gram column tensor
  simp_rw [sum_mul, mul_sum, mul_assoc]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]

lemma gram_vector (C : ι → ι → ℝ) (q y : ι → ℝ) :
    pairing (gram C q) (tensor y) = ∑ j, q j * push C y j ^ 2 := by
  simp only [pairing_gram, pairing_tensor, column, push]

lemma gram_square (C : ι → ι → ℝ) (q : ι → ℝ) :
    size (gram C q) = ∑ j, ∑ l, q j * q l * dotCol C j l ^ 2 := by
  rw [← pairing_self, pairing_gram]
  refine sum_congr rfl fun j _ => ?_
  rw [pairing_comm, pairing_gram, mul_sum]
  exact sum_congr rfl fun l _ => by
    rw [pairing_tensor]
    unfold column dotCol
    simp only [mul_assoc, mul_comm (C _ l)]

def err (C : ι → ι → ℝ) (q : ι → ℝ) (a : ℝ) (D : ι → ι → ℝ) (i l : ι) :=
  gram C q i l - a * D i l

def deviation (X : ι → ι → ℝ) (q : ι → ℝ) (a r : ℝ) :=
  (∑ j, ∑ l, q j * q l * X j l ^ 2) - 2*a * (∑ j, q j * X j j) + a^2*r

lemma err_size {C D : ι → ι → ℝ} (q : ι → ℝ) (a : ℝ)
    (hf : ∀ j, pairing (tensor (column C j)) D = dotCol C j j) :
    size (err C q a D) = deviation (dotCol C) q a (size D) := by
  have he : pairing (gram C q) D = ∑ j, q j * dotCol C j j := by
    simp_rw [pairing_gram, hf]
  unfold deviation
  rw [← gram_square, ← he]
  unfold size pairing err
  simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma pairing_cauchy (D : ι → ι → ℝ) (y : ι → ℝ) :
    pairing D (tensor y) ≤ √(size D) * ∑ i, y i ^ 2 := by
  have ht : size (tensor y) = (∑ i, y i ^ 2)^2 := by
    rw [← pairing_self, pairing_tensor]
    simp only [sq]
  have h1 := sum_mul_le_sqrt_mul_sqrt univ
    (fun p : ι × ι => D p.1 p.2) (fun p => tensor y p.1 p.2)
  simp only [Fintype.sum_prod_type] at h1
  change pairing D (tensor y) ≤ √(size D) * √(size (tensor y)) at h1
  rwa [ht, sqrt_sq (by positivity)] at h1

theorem gram_bound {C D : ι → ι → ℝ} (q : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ j, pairing (tensor (column C j)) D = dotCol C j j) (y : ι → ℝ)
    (hl : pairing D (tensor y) ≤ ∑ i, y i ^ 2) :
    ∑ j, q j * push C y j ^ 2 ≤
      (a + √(deviation (dotCol C) q a (size D))) * ∑ i, y i ^ 2 := by
  have he : pairing (err C q a D) (tensor y) =
      pairing (gram C q) (tensor y) - a * pairing D (tensor y) := by
    simp only [pairing, err, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  have hb := pairing_cauchy (err C q a D) y
  rw [he, gram_vector, err_size q a hf] at hb
  rw [add_mul]
  linarith only [hb, mul_le_mul_of_nonneg_left hl ha]
end
end RAOne.LB
