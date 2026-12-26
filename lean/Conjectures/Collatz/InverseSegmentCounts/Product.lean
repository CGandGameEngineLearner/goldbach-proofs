import Conjectures.Collatz.InverseSegmentCounts.Layer

/- Sum over intermediate values. Earlier segments must end at a unit if
any earlier prescribed weight is positive. The normalizing factor then
changes by exactly the power of three used by the restricted layer. -/
namespace ISEG
open Finset Branch26

def norm (m h : ℕ → ℕ) (d : ℕ) := factor (size h d) * ∏ j ∈ range d, m j

def lo (m h : ℕ → ℕ) (d : ℕ) := ∏ j ∈ range d, lower (h j) (m j)

def hi (m h : ℕ → ℕ) (d : ℕ) := ∏ j ∈ range d, upper (h j) (m j)

theorem norm_step (m h : ℕ → ℕ) (d : ℕ) :
    norm m h (d+1) = norm m h d * (scale (size h d) (h d) * m d) := by
  rw [norm,norm,size_step,scale_step,prod_range_succ]
  ring

private theorem combine {J : Finset ℕ} {f : ℕ → ℕ} {a b c v l u : ℕ}
    (hJ : ∀ z ∈ J, a ≤ c * f z ∧ c * f z ≤ b)
    (hv : l ≤ v * J.card ∧ v * J.card ≤ u) :
    a * l ≤ c * v * (∑ z ∈ J, f z) ∧
    c * v * (∑ z ∈ J, f z) ≤ b * u := by
  have h1 := sum_le_sum (s:=J) (fun z hz => (hJ z hz).1)
  have h2 := sum_le_sum (s:=J) (fun z hz => (hJ z hz).2)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h1 h2
  constructor
  · calc
      _ ≤ a * (v * J.card) := Nat.mul_le_mul_left a hv.1
      _ = v * (J.card * a) := by ring
      _ ≤ v * (c * ∑ z ∈ J, f z) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  · calc
      _ = v * (c * ∑ z ∈ J, f z) := by ring
      _ ≤ v * (J.card * b) := Nat.mul_le_mul_left _ h2
      _ = b * (v * J.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left b hv.2

theorem product_bound (d : ℕ) (m h : ℕ → ℕ) (hv : ∀ i < d, valid (h i) (m i))
    (y : ℕ) (hy : 0 < y) (hu : 0 < size h d → y % 3 ≠ 0) :
    lo m h d ≤ norm m h d * (family m h d y).card ∧
    norm m h d * (family m h d y).card ≤ hi m h d := by
  induction d generalizing y with
  | zero => simp [lo,hi,norm,factor,family_zero m h hy]
  | succ d ih =>
    rw [size_step] at hu
    let J := layer (size h d) (h d) (m d) y
    have hp : ∀ z ∈ J, lo m h d ≤ norm m h d * (family m h d z).card ∧
        norm m h d * (family m h d z).card ≤ hi m h d := by
      intro z hz
      obtain ⟨hz,_,_,hz'⟩ := mem_layer.mp hz
      exact ih (fun i hi => hv i (by omega)) z hz hz'
    have ht := layer_bound (hv d (by omega)) hy hu
    rw [mul_right_comm (scale _ _) (layer _ _ _ _).card] at ht
    rw [norm_step,recursion,lo,hi,prod_range_succ,prod_range_succ]
    exact combine hp ht

end ISEG
