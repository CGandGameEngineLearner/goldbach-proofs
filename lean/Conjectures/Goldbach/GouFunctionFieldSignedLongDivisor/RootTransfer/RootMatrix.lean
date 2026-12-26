import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.RootAction

/-!
# Root and coefficient bases

The columns of rootBasis are minus the products with one factor omitted.
For distinct roots they form a basis, as evaluation gives a diagonal
matrix with nonzero diagonal. The determinant comparison below fixes
the direction of the permutation without choosing its cycle decomposition.
-/

noncomputable section
open scoped Classical BigOperators
open Matrix Finset Polynomial

namespace RootTransfer

variable {K : Type} [Field K] {n : ℕ}

def cofactor (v : Fin n → K) (j : Fin n) := -∏ i ∈ univ.erase j, (X - C (v i))

def rootBasis (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  .of fun i j => (cofactor v j).coeff i.val

def perm (K : Type) [Field K] (τ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) K :=
  .of fun i j => if τ i = j then 1 else 0

def slope (v : Fin n → K) (m : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i => (dPower m).eval (v i)

theorem root_factor (v : Fin n → K) (j : Fin n) :
    rootPoly v = (C (v j) - X) * cofactor v j := by
  rw [rootPoly,cofactor,← mul_prod_erase _ _ (mem_univ j),← neg_sub X,neg_mul_neg]

theorem root_perturb (v : Fin n → K) (j : Fin n) (t : K) :
    rootPoly (Function.update v j (v j + t)) = rootPoly v + C t * cofactor v j := by
  have he : cofactor (Function.update v j (v j+t)) j = cofactor v j := by
    unfold cofactor
    congr 1
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [root_factor _ j,he,Function.update_self,root_factor v j,map_add]
  ring

theorem root_perturb_coeff (v : Fin n → K) (i j : Fin n) (t : K) :
    vecOf n (rootPoly (Function.update v j (v j+t))) i =
      vecOf n (rootPoly v) i + t * rootBasis v i j := by
  rw [vecOf,root_perturb,coeff_add,coeff_C_mul]
  rfl

theorem cofactor_deg (v : Fin n → K) (j : Fin n) : (cofactor v j).degree < n := by
  have hm := fun i (_ : i ∈ univ.erase j) => monic_X_sub_C (v i)
  rw [cofactor,degree_neg,degree_eq_natDegree (monic_prod_of_monic _ _ hm).ne_zero,
    natDegree_prod_of_monic _ _ hm]
  simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,
    card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
  have := j.isLt
  exact_mod_cast show n-1<n by omega

theorem vandermonde_vec (v : Fin n → K) (i : Fin n) (u : Fin n → K) :
    (vandermonde v *ᵥ u) i = (vecPoly u).eval (v i) := by
  rw [vecPoly,eval_finsetSum,Matrix.mulVec,dotProduct]
  exact sum_congr rfl fun j _ => by rw [vandermonde_apply,eval_mul,eval_C,eval_pow,eval_X,mul_comm]

theorem vandermonde_cols (v : Fin n → K) (P : Fin n → K[X])
    (i j : Fin n) : (vandermonde v * cols n (rootPoly v) P) i j = (P j).eval (v i) := by
  change (vandermonde v *ᵥ vecOf n (P j %ₘ rootPoly v)) i = _
  rw [vandermonde_vec,rem_low (rootPoly_deg v)]
  exact sub_eq_zero.mp ((eval_sub _ _ _).symm.trans
    (eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_modByMonic_sub _ _) (rootPoly_eval v i)))

theorem vandermonde_basis (v : Fin n → K) :
    vandermonde v * rootBasis v = diagonal fun i => (cofactor v i).eval (v i) := by
  ext i j
  change (vandermonde v *ᵥ vecOf n (cofactor v j)) i = _
  rw [vandermonde_vec,vecPoly_vecOf (cofactor_deg v j),diagonal_apply]
  split
  · rename_i h
    rw [h]
  · rename_i h
    rw [cofactor,eval_neg,eval_prod,prod_eq_zero (mem_erase.mpr ⟨h,mem_univ i⟩) (by simp),neg_zero]

theorem rootBasis_ne {v : Fin n → K} (hv : Function.Injective v) :
    (rootBasis v).det ≠ 0 := by
  have he : (vandermonde v * rootBasis v).det ≠ 0 := by
    rw [vandermonde_basis,det_diagonal,prod_ne_zero_iff]
    intro i _
    rw [cofactor,eval_neg,neg_ne_zero,eval_prod,prod_ne_zero_iff]
    intro j hj
    rw [eval_sub,eval_X,eval_C,sub_ne_zero]
    exact hv.ne (ne_of_mem_erase hj).symm
  rw [det_mul] at he
  exact right_ne_zero_of_mul he

theorem perm_mul (τ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (perm K τ * A) i j = A (τ i) j := by
  simp [Matrix.mul_apply,perm,ite_mul]

theorem mul_perm (τ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (A * perm K τ) i j = A i (τ.symm j) := by
  have h (a : Fin n) : τ a = j ↔ a = τ.symm j := by rw [Equiv.eq_symm_apply]
  simp [Matrix.mul_apply,perm,mul_ite,h]

theorem rootBasis_perm (τ : Equiv.Perm (Fin n)) (v : Fin n → K) :
    rootBasis (v ∘ τ) * perm K τ = rootBasis v := by
  ext i j
  rw [mul_perm]
  have he : cofactor (v ∘ τ) (τ.symm j) = cofactor v j := by
    have h := rootPoly_perm v τ
    rw [root_factor _ (τ.symm j),root_factor v j,Function.comp_apply,τ.apply_symm_apply] at h
    have hn : C (v j) - X ≠ 0 := by
      rw [← neg_sub,neg_ne_zero]
      exact X_sub_C_ne_zero _
    exact mul_left_cancel₀ hn h
  rw [rootBasis,rootBasis,of_apply,of_apply,he]

theorem vandermonde_power {m : ℕ} {τ : Equiv.Perm (Fin n)} {v : Fin n → K}
    (hτ : ∀ i, v (τ i) = v i ^ m) :
    vandermonde v * powerMap n (rootPoly v) m = perm K τ * vandermonde v := by
  ext i j
  rw [powerMap,action,vandermonde_cols,perm_mul,vandermonde_apply,hτ]
  simp

theorem vandermonde_diff (v : Fin n → K) (m : ℕ) :
    vandermonde v * diffMap n (rootPoly v) m = slope v m * vandermonde v := by
  ext i j
  rw [diffMap,action,vandermonde_cols,slope,diagonal_mul,vandermonde_apply]
  simp

theorem jac_det_identity {m : ℕ} {τ : Equiv.Perm (Fin n)} {v : Fin n → K}
    (hτ : ∀ i, v (τ i) = v i ^ m) (hv : Function.Injective v)
    {J : Matrix (Fin n) (Fin n) K}
    (hJ : J * rootBasis v = rootBasis (fun i => v i ^ m) * slope v m) :
    (powerMap n (rootPoly v) m - diffMap n (rootPoly v) m).det =
      (perm K τ).det * (1-J).det := by
  have he : v ∘ τ = fun i => v i ^ m := funext hτ
  rw [← he] at hJ
  have h1 : (1-J) * rootBasis v = rootBasis (v ∘ τ) * (perm K τ - slope v m) := by
    rw [Matrix.sub_mul,one_mul,hJ,Matrix.mul_sub,rootBasis_perm]
  have h2 : (powerMap n (rootPoly v) m - diffMap n (rootPoly v) m).det =
      (perm K τ - slope v m).det := by
    apply mul_left_cancel₀ (det_vandermonde_ne_zero_iff.mpr hv)
    rw [← det_mul,Matrix.mul_sub,vandermonde_power hτ,vandermonde_diff,
      ← Matrix.sub_mul,det_mul,mul_comm]
  rw [h2,mul_comm]
  apply mul_right_cancel₀ (rootBasis_ne (hv.comp τ.injective))
  rw [mul_comm (perm K τ - _).det,← det_mul,← h1,det_mul,mul_assoc,
    mul_comm (perm K τ).det,← det_mul (rootBasis _) (perm K τ),rootBasis_perm]

end RootTransfer
