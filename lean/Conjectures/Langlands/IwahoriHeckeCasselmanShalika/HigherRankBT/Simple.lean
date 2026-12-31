
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.AlcoveLength



namespace LanglandsGroups.HigherRankBT.Weyl
open Finset

variable {n : ℕ} {i j : Fin n}

/-- Directed simple roots: the last-to-first edge is the affine root.
In rank one this predicate is empty. -/
def Simple (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0 ∧ i ≠ j)

/-- The representative has entries π^d and π^(-d) in the two off-diagonal slots,
with d = 1 only at the affine edge. -/
def refl (i j : Fin n) : Extended n :=
  elem (fun k => (if k = j then (if j < i then 1 else 0) else 0) -
    (if k = i then (if j < i then 1 else 0) else 0)) (Equiv.swap i j)

lemma back_refl (i j : Fin n) : back (refl i j) = Equiv.swap i j := Equiv.symm_swap _ _

lemma weight_refl (i j k : Fin n) :
    weight (refl i j) k = (if k = j then (if j < i then 1 else 0) else 0) -
      (if k = i then (if j < i then 1 else 0) else 0) := rfl

theorem Simple.ne (h : Simple i j) : i ≠ j := by unfold Simple at h; omega

theorem refl_affine (i j : Fin n) : refl i j ∈ affine n := by
  simp [mem_affine, weight_refl, sum_sub_distrib]

theorem Simple.mul_self (h : Simple i j) : refl i j * refl i j = 1 := by
  apply SemidirectProduct.ext
  · apply congrArg Multiplicative.ofAdd
    change weight (refl i j * refl i j) = (0 : Fin n → ℤ)
    funext k
    rw [weight_mul, weight_refl, weight_refl, back_refl]
    by_cases hi : k = i
    · subst k; simp [h.ne,h.ne.symm]
    by_cases hj : k = j
    · subst k; simp [h.ne,h.ne.symm]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  · apply Equiv.ext
    intro k
    change Equiv.swap i j (Equiv.swap i j k) = k
    simp

theorem Simple.inv (h : Simple i j) : (refl i j)⁻¹ = refl i j :=
  inv_eq_of_mul_eq_one_right h.mul_self

theorem Simple.offset (h : Simple i j) (a b : Fin n) :
    offset (refl i j) a b = (if a = j ∧ b = i then 1 else 0) -
      (if a = i ∧ b = j then 1 else 0) := by
  have hij := h.ne
  unfold Simple at h
  simp only [Weyl.offset, back_refl, weight_refl]
  rcases eq_or_ne a i with rfl | ha
  · rcases eq_or_ne b a with rfl | hb
    · simp [hij]
    rcases eq_or_ne b j with rfl | hc
    · simp [hij,hij.symm]; split_ifs <;> omega
    simp [hij,hb,hc,Equiv.swap_apply_of_ne_of_ne hb hc]
    split_ifs <;> omega
  rcases eq_or_ne a j with rfl | hc
  · rcases eq_or_ne b i with rfl | hb
    · simp [hij,hij.symm]; split_ifs <;> omega
    rcases eq_or_ne b a with rfl | hd
    · simp [hij.symm]
    simp [hij.symm,hb,hd,Equiv.swap_apply_of_ne_of_ne hb hd]
    split_ifs <;> omega
  rcases eq_or_ne b i with rfl | hb
  · simp [hij,ha,hc,Equiv.swap_apply_of_ne_of_ne ha hc]
    split_ifs <;> omega
  rcases eq_or_ne b j with rfl | hd
  · simp [hij.symm,ha,hc,Equiv.swap_apply_of_ne_of_ne ha hc]
    split_ifs <;> omega
  simp [ha,hb,hc,hd,Equiv.swap_apply_of_ne_of_ne ha hc,Equiv.swap_apply_of_ne_of_ne hb hd]

theorem length_one : length (1 : Extended n) = 0 := (lengthKernel n).one_mem

private theorem twisted_sum (g h : Extended n) :
    (∑ a, ∑ b, (offset h (back g a) (back g b)).natAbs) = length h + length h := by
  rw [twice_length, ← Equiv.sum_comp (back g) (fun a => ∑ b, (offset h a b).natAbs)]
  exact sum_congr rfl fun a _ => Equiv.sum_comp (back g) (fun b => (offset h (back g a) b).natAbs)

theorem length_mul_le (g h : Extended n) : length (g * h) ≤ length g + length h := by
  have e : length (g * h) + length (g * h) ≤ length g + length g + (length h + length h) := by
    rw [twice_length, twice_length, ← twisted_sum g h]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [offset_mul]
    exact Int.natAbs_add_le _ _
  omega

theorem length_mul_zero (g h : Extended n) (hh : length h = 0) :
    length (g * h) = length g := by
  have e := length_mul_le (g * h) h⁻¹
  rw [mul_inv_cancel_right, length_inv] at e
  have := length_mul_le g h
  omega

theorem length_zero_mul (g h : Extended n) (hg : length g = 0) :
    length (g * h) = length h := by
  rw [← length_inv, mul_inv_rev, length_mul_zero _ _ ((length_inv g).trans hg), length_inv]

private theorem step (h : Simple i j) (g : Extended n) (a b : Fin n) :
    ((offset (refl i j * g) a b).natAbs : ℤ) =
    (offset g (back (refl i j) a) (back (refl i j) b)).natAbs +
      (if a = i ∧ b = j then (if 0 ≤ Weyl.offset g i j then 1 else -1) else 0) +
      (if a = j ∧ b = i then (if 0 ≤ Weyl.offset g i j then 1 else -1) else 0) := by
  rw [offset_mul, h.offset]
  by_cases ha : a = i ∧ b = j
  · rcases ha with ⟨rfl, rfl⟩
    simp only [h.ne,h.ne.symm, back_refl, offset_swap g a b, Equiv.swap_apply_left,
      Equiv.swap_apply_right, and_self, ite_true, ite_false, Int.natAbs_neg]
    split <;> omega
  by_cases hb : a = j ∧ b = i
  · rcases hb with ⟨rfl, rfl⟩
    simp only [h.ne,h.ne.symm, back_refl, Equiv.swap_apply_left,
      Equiv.swap_apply_right, and_self, ite_true, ite_false]
    split <;> omega
  simp [ha,hb]

private theorem length_step (h : Simple i j) (g : Extended n) :
    (length (refl i j * g) : ℤ) = length g + (if 0 ≤ Weyl.offset g i j then 1 else -1) := by
  have e := congrArg (Nat.cast : ℕ → ℤ) (twice_length (refl i j * g))
  simp only [Nat.cast_sum, Nat.cast_add, step h, sum_add_distrib, ite_and] at e
  have f := congrArg (Nat.cast : ℕ → ℤ) (twisted_sum (refl i j) g)
  simp only [Nat.cast_sum, Nat.cast_add] at f
  rw [f] at e
  simp only [sum_ite_irrel, sum_ite_eq', sum_const_zero, mem_univ, ite_true] at e
  omega

theorem Simple.ascend (h : Simple i j) (g : Extended n) (hg : 0 ≤ Weyl.offset g i j) :
    length (refl i j * g) = length g + 1 := by
  have e := length_step h g
  rw [ite_eq_left hg] at e
  omega

theorem Simple.descend (h : Simple i j) (g : Extended n) (hg : Weyl.offset g i j < 0) :
    length (refl i j * g) + 1 = length g := by
  have e := length_step h g
  rw [ite_eq_right (not_le.mpr hg)] at e
  omega

theorem Simple.ascend_right (h : Simple i j) (g : Extended n) (hg : 0 ≤ Weyl.offset g⁻¹ i j) :
    length (g * refl i j) = length g + 1 := by
  rw [← length_inv, mul_inv_rev, h.inv, h.ascend _ hg, length_inv]

theorem Simple.descend_right (h : Simple i j) (g : Extended n) (hg : Weyl.offset g⁻¹ i j < 0) :
    length (g * refl i j) + 1 = length g := by
  rw [← length_inv, mul_inv_rev, h.inv, h.descend _ hg, length_inv]

theorem Simple.length (h : Simple i j) : length (refl i j) = 1 := by
  have e := h.ascend 1 (le_of_eq (((length_zero _).mp length_one i j).symm))
  rwa [mul_one, length_one, zero_add] at e

end LanglandsGroups.HigherRankBT.Weyl
