import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Conj
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Col

open Matrix
namespace MG
variable {A : Type} [CommRing A] {n : ℕ}

theorem same {r s : ℕ} {x y : G A n} (hx : N x) (hy : N y)
    (hs : ∀ i j : Fin n, j.val < r ∨ (j.val = r ∧ s ≤ i.val) → x.val i j = y.val i j) :
    Layer r s (x*y⁻¹) := by
  refine ⟨mulN hx (invN hy),?_⟩
  intro i j h
  change (x.val * (y⁻¹).val) i j = _
  have he : y.val * (y⁻¹).val = 1 := y.val_inv
  rw [← he, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rcases le_or_gt k j with e|e
  · rw [hs i k (by omega)]
  · rw [invN hy k j e.le, Matrix.one_apply_ne (ne_of_gt e),mul_zero,mul_zero]

theorem comm (j : Fin n) (i : Fin j.val) (a : A) (x : G A n) (hx : N x) :
    Layer j.val i.val ((root j i a * x) * (x * root j i a)⁻¹) := by
  have h : N (root j i a) := colN _ _
  apply same (mulN h hx) (mulN hx h)
  intro u v hv
  rw [Units.val_mul,Units.val_mul,rootVal,add_mul,mul_add,one_mul,mul_one,Matrix.add_apply,Matrix.add_apply]
  congr 1
  have ti : (tag j i).val = i.val := rfl
  by_cases hvj : v = j
  · subst v
    rw [Matrix.mul_single_apply_same,hx u (tag j i) (by omega)]
    by_cases hu : u = tag j i
    · subst u
      rw [Matrix.single_mul_apply_same,hx j j le_rfl,Matrix.one_apply_eq,Matrix.one_apply_eq,
        one_mul,mul_one]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hu,Matrix.one_apply_ne hu,zero_mul]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hvj]
    by_cases hu : u = tag j i
    · subst u
      rw [Matrix.single_mul_apply_same,hx j v (by omega),Matrix.one_apply_ne (Ne.symm hvj),mul_zero]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hu]

theorem peel (j : Fin n) (i : Fin j.val) (x : G A n) (hx : Layer j.val (i.val+1) x) :
    ∃ a, Layer j.val i.val (x * (root j i a)⁻¹) := by
  refine ⟨x.val (tag j i) j,same hx.1 (colN _ _) ?_⟩
  intro u v hv
  change x.val u v = (root j i (x.val (tag j i) j)).val u v
  rw [rootVal,Matrix.add_apply]
  have ti : (tag j i).val = i.val := rfl
  by_cases ht : tag j i = u ∧ j = v
  · obtain ⟨rfl,rfl⟩ := ht
    rw [Matrix.single_apply_same,Matrix.one_apply_ne (show tag j i ≠ j by omega),zero_add]
  · rw [Matrix.single_apply_of_ne _ _ _ _ _ ht,add_zero]
    exact hx.2 u v (by omega)

theorem merge (j : Fin n) (hj : 0 < j.val) (z : G A n) (hz : T (j.val-1) z) :
    ∃ a : Fin j.val → A, ∀ b, T j.val ((col j b*z) * (col j (b+a))⁻¹) := by
  let a := fun i : Fin j.val => z.val (tag j i) j
  refine ⟨a,fun b => same (mulN (colN _ _) hz.1) (colN _ _) ?_⟩
  intro u v hv
  change (Cmat j b * z.val) u v = _
  rw [colVal,Cmat,add_mul,one_mul,vecMulVec_mul,single_vecMul,one_smul,Matrix.add_apply,vecMulVec_apply]
  change z.val u v + pad j b u * z.val j v = _
  rw [hz.1 j v (by omega)]
  by_cases e : v = j
  · subst v
    rw [if_pos rfl,Matrix.one_apply_eq,mul_one]
    by_cases h : u.val < j.val
    · rw [Matrix.one_apply_ne (show u ≠ j by omega),zero_add]
      simp [pad,h,a,tag,add_comm]
    · rw [hz.1 u j (by omega)]
      simp [pad,h]
  · rw [if_neg e,Matrix.one_apply_ne (Ne.symm e),mul_zero,hz.2 u v (by omega)]

end MG