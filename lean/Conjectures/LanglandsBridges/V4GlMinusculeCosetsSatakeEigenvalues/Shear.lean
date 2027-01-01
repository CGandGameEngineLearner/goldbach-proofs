import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Base

namespace Glc

variable {F : Type} [Field F] {O : ValuationSubring F} {p : F} {ord : F → ℤ}
  {T : Finset F} {n : ℕ}

private theorem shear_eq (p : F) {S : Finset (Fin n)} {X : Mat F n}
    (hx : ∀ i j, if i < j ∧ i ∈ S ∧ j ∉ S then X i j ∈ T else X i j = 0) :
    (1 + X) * diag p S = diag p S + X := by
  rw [add_mul,one_mul]
  congr 1
  ext i j
  rw [diag, Matrix.mul_diagonal]
  by_cases hj : j ∈ S
  · have h := hx i j
    rw [if_neg (fun hh => hh.2.2 hj)] at h
    rw [h,zero_mul]
  · rw [idx,if_neg hj,mul_one]

theorem Disc.shear (v : Disc O p ord T) {S : Finset (Fin n)} {X : Mat F n}
    (hx : ∀ i j, if i < j ∧ i ∈ S ∧ j ∉ S then X i j ∈ T else X i j = 0) :
    ∃ u : G F n, K O u ∧ u.val = 1 + X ∧ (u⁻¹).val = 1 - X ∧
      ∃ t : G F n, t.val = u.val * diag p S ∧ Cell p T S t := by
  classical
  have hz (i j : Fin n) (h : ¬(i < j ∧ i ∈ S ∧ j ∉ S)) : X i j = 0 := by
    simpa only [if_neg h] using hx i j
  have hi : Intg O X := by
    intro i j
    by_cases h : i < j ∧ i ∈ S ∧ j ∉ S
    · exact v.intT _ (by simpa only [if_pos h] using hx i j)
    · rw [hz i j h]
      exact zero_mem O
  have hsq : X * X = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ S
    · rw [hz i k (fun h => h.2.2 hk),zero_mul]
    · rw [hz k j (fun h => hk h.2.1),mul_zero]
  let u : G F n := ⟨1+X, 1-X, by
    rw [mul_sub,mul_one,add_mul,one_mul,hsq,add_zero,add_sub_cancel_right], by
    rw [sub_mul,one_mul,mul_add,mul_one,hsq,add_zero,add_sub_cancel_right]⟩
  have hk : K O u := by
    intro i j
    change (1 + X) i j ∈ O ∧ (1 - X) i j ∈ O
    rw [Matrix.add_apply, Matrix.sub_apply]
    exact ⟨add_mem (oneI i j) (hi i j),sub_mem (oneI i j) (hi i j)⟩
  have hd : IsUnit (diag p S).det := by
    rw [diag, Matrix.det_diagonal, isUnit_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [idx]
    split
    · exact v.nz
    · exact one_ne_zero
  let t := u * Matrix.nonsingInvUnit (diag p S) hd
  have ht : t.val = diag p S + X := shear_eq p hx
  refine ⟨u,hk,rfl,rfl,t,rfl,?_,?_⟩
  · intro i
    rw [ht, Matrix.add_apply,diag,Matrix.diagonal_apply_eq,
      hz i i (fun h => lt_irrefl _ h.1),add_zero]
  · intro i j hij
    rw [ht, Matrix.add_apply,diag,Matrix.diagonal_apply_ne _ hij,zero_add]
    exact hx i j

theorem Disc.fromCell (v : Disc O p ord T) {S : Finset (Fin n)} {t : G F n}
    (h : Cell p T S t) : ∃ u : G F n, K O u ∧ t.val = u.val * diag p S := by
  let X := t.val - diag p S
  have hx : ∀ i j, if i < j ∧ i ∈ S ∧ j ∉ S then X i j ∈ T else X i j = 0 := by
    intro i j
    by_cases he : i = j
    · subst j
      simp [X,diag,h.1]
    · have e : X i j = t.val i j := by
        rw [show X = t.val - diag p S from rfl, Matrix.sub_apply,diag,
          Matrix.diagonal_apply_ne _ he,sub_zero]
      rw [e]
      exact h.2 i j he
  obtain ⟨u,hk,hu,_⟩ := v.shear hx
  refine ⟨u,hk,?_⟩
  rw [hu,shear_eq p hx,add_comm]
  exact (sub_add_cancel _ _).symm

end Glc
