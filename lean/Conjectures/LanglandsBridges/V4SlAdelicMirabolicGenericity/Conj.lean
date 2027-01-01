import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Base
namespace MG
open Matrix
variable {A : Type} [CommRing A] {n : ℕ}

private theorem entry (x y : G A n) (i j : Fin n)
    (h : ∀ k, x.val i k = (1 : Mat A n) i k ∨ y.val k j = (1 : Mat A n) k j) :
    (x*y).val i j = x.val i j + y.val i j - (1 : Mat A n) i j := by
  have eq : ((x.val-1)*(y.val-1)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp only [Matrix.sub_apply]
    rcases h k with t|t <;> rw [t] <;> simp
  rw [sub_mul,mul_sub,one_mul,mul_one,Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply] at eq
  rw [Units.val_mul]
  linear_combination eq

theorem mulN {x y : G A n} (hx : N x) (hy : N y) : N (x*y) := by
  intro i j h
  rw [entry x y i j (fun k => (le_total k i).imp (hx i k) (fun e => hy k j (h.trans e))),
    hx i j h,hy i j h,add_sub_cancel_right]

theorem mulAdj (r : ℕ) {x y : G A n} (hx : N x) (hy : N y) :
    adj r (x*y) = adj r x + adj r y := by
  unfold adj
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split
  next h =>
    rw [entry x y i j (fun k => (show k ≤ i ∨ j ≤ k by omega).imp (hx i k) (hy k j)),
      Matrix.one_apply_ne (show i ≠ j by omega),sub_zero]
  next => simp

theorem invN {x : G A n} (hx : N x) : N x⁻¹ := by
  letI := x.invertible
  have tx : x.val.BlockTriangular id := by
    intro i j h
    change j < i at h
    rw [hx i j h.le,Matrix.one_apply_ne (ne_of_gt h)]
  have ty : (x⁻¹).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular tx
  intro i j h
  have he : (x*x⁻¹).val i j = x.val i j + (x⁻¹).val i j - (1 : Mat A n) i j := by
    apply entry
    intro k
    rcases le_or_gt k i with e|e
    · exact Or.inl (hx i k e)
    · have t := h.trans_lt e
      exact Or.inr ((ty (show id j < id k from t)).trans (Matrix.one_apply_ne (ne_of_gt t)).symm)
  rw [mul_inv_cancel,Units.val_one,hx i j h,add_comm,add_sub_cancel_right] at he
  exact he.symm

theorem conj (r : ℕ) (h : G A n) (hh : Rows r h) (hi : Rows r h⁻¹)
    (x : G A n) (hx : T r x) : T r (h*x*h⁻¹) ∧ adj (r+1) (h*x*h⁻¹) = adj (r+1) x := by
  have e (i j : Fin n) (eij : j.val ≤ r ∨ j ≤ i) :
      (h*x).val i j = h.val i j := by
    have hxj : x.val i j = (1 : Mat A n) i j := by
      rcases eij with t|t
      · exact hx.2 i j (by omega)
      · exact hx.1 i j t
    rw [entry h x i j,hxj,add_sub_cancel_right]
    intro k
    by_cases hk : r ≤ i.val
    · exact Or.inl (hh i k hk)
    · exact Or.inr (hx.2 k j (by omega))
  have small (i j : Fin n) (eij : j.val ≤ r ∨ j ≤ i) :
      (h*x*h⁻¹).val i j = (1 : Mat A n) i j := by
    change ((h*x).val * (h⁻¹).val) i j = _
    have eq : (1 : Mat A n) = h.val * (h⁻¹).val := h.val_inv.symm
    rw [eq, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases ht : k.val ≤ r ∨ k ≤ i
    · rw [e i k ht]
    · rw [hi k j (by omega),Matrix.one_apply_ne (show k ≠ j by omega),mul_zero,mul_zero]
  have big (i j : Fin n) (hir : r ≤ i.val) :
      (h*x*h⁻¹).val i j = x.val i j := by
    rw [entry (h*x) h⁻¹ i j,hi i j hir,add_sub_cancel_right,
      entry h x i j (fun k => Or.inl (hh i k hir)), hh i j hir,add_comm,add_sub_cancel_right]
    intro k
    by_cases ht : r ≤ k.val
    · exact Or.inr (hi k j ht)
    · exact Or.inl ((e i k (by omega)).trans (hh i k hir))
  refine ⟨⟨fun i j hij => small i j (.inr hij),fun i j hij => small i j (.inl (by omega))⟩,?_⟩
  unfold adj
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact big i j (by omega)
  · rfl
end MG