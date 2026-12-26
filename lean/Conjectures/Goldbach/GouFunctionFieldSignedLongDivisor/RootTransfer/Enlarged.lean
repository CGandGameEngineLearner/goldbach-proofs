import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.QuotientAction

/-!
# Determinants before division

Adjoin the columns g, Xg, … and make a unitriangular change of columns.
The first n columns of the resulting formula are constant and the other
(p-1)n columns have entries among 0, 1 and the coefficients of g.
-/

noncomputable section
open scoped Classical BigOperators
open Matrix Finset Polynomial

namespace RootTransfer

variable {K : Type} [Field K] {n b m k : ℕ}

def rows (r : ℕ) (d : ℕ) (P : Fin n → K[X]) : Matrix (Fin r) (Fin n) K :=
  .of fun i j => (P j).coeff (d+i.val)

def shifts (b : ℕ) (g : K[X]) : Fin b → K[X] :=
  fun j => X^j.val * g

def large (n b : ℕ) (g : K[X]) (P : Fin n → K[X]) :=
  Matrix.fromBlocks (rows n 0 P) (rows n 0 (shifts b g))
    (rows b n P) (rows b n (shifts b g))

theorem shifts_det {g : K[X]} (hg : g.IsMonicOfDegree n) :
    (rows b n (shifts b g)).det = 1 := by
  have h : (rows b n (shifts b g)).IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    rw [rows,of_apply,shifts,coeff_X_pow_mul',ite_eq_left (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by rw [hg.natDegree_eq]; omega)
  rw [Matrix.det_of_isUpperTriangular h]
  exact Finset.prod_eq_one fun i _ => by
    rw [rows,of_apply,shifts,coeff_X_pow_mul,← hg.natDegree_eq]
    exact hg.monic.coeff_natDegree

theorem rows_mul (r d : ℕ) (g : K[X]) (Q : Fin n → K[X])
    (hq : ∀ j, (Q j).degree < b) :
    rows r d (shifts b g) * rows b 0 Q = rows r d (fun j => g * Q j) := by
  ext i j
  change _ = (g * Q j).coeff _
  have h : g * Q j = ∑ l : Fin b, C ((Q j).coeff l.val) * (X^l.val * g) := by
    conv_lhs => rw [mul_comm,← vecPoly_vecOf (hq j),vecPoly,Finset.sum_mul]
    simp only [vecOf,mul_assoc]
  rw [h,finsetSum_coeff,Matrix.mul_apply]
  exact sum_congr rfl fun l _ => by
    simp only [rows,of_apply,shifts,zero_add,coeff_C_mul]
    rw [mul_comm]

theorem large_det {g : K[X]} (hg : g.IsMonicOfDegree n) {P : Fin n → K[X]}
    (hb : 0 < b) (hp : ∀ j, (P j).natDegree < n+b) :
    (large n b g P).det = (cols n g P).det := by
  let Q := fun j => P j /ₘ g
  have hq : ∀ j, (Q j).degree < b := by
    intro j
    by_cases hz : Q j = 0
    · simp [hz]
    rw [degree_eq_natDegree hz]
    have hl : (Q j).natDegree < b := by
      unfold Q
      rw [natDegree_divByMonic _ hg.monic,hg.natDegree_eq]
      have := hp j
      omega
    exact_mod_cast hl
  have ha : large n b g P =
      fromBlocks (cols n g P) (rows n 0 (shifts b g)) 0 (rows b n (shifts b g)) *
      fromBlocks 1 0 (rows b 0 Q) 1 := by
    simp only [fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,zero_add,
      rows_mul _ _ _ Q hq]
    unfold large
    congr 1
    · ext i j
      simp only [rows,cols,of_apply,Matrix.add_apply,zero_add,← coeff_add,Q,modByMonic_add_div]
    · ext i j
      simp only [rows,of_apply,Q]
      have he : (P j %ₘ g).coeff (n+i.val) = 0 := by
        apply coeff_eq_zero_of_degree_lt
        have hl := degree_modByMonic_lt (P j) hg.monic
        rw [degree_eq_natDegree hg.monic.ne_zero,hg.natDegree_eq] at hl
        exact hl.trans_le (by exact_mod_cast Nat.le_add_right n i.val)
      exact (congrArg (fun f : K[X] => f.coeff (n+i.val)) (modByMonic_add_div (P j) g)).symm.trans
        (by simp only [coeff_add,he,zero_add])
  rw [ha,det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_one,det_one,shifts_det hg]
  simp

def colPow (m : ℕ) (s t : Pick (Fin n) k) (j : Fin n) : ℕ :=
  if j ∈ s.val then m-1+(pickCol s t j).val else m*j.val

theorem colPow_lt (hm : 1 < m) (s t : Pick (Fin n) k) (j : Fin n) :
    colPow m s t j < n+(m-1)*n := by
  have he : n+(m-1)*n = m*n := by
    rw [Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ (by omega))]
  rw [he,colPow]
  split
  · have hn := j.isLt
    have := (pickCol s t j).isLt
    nlinarith [Nat.zero_le ((m-1)*(n-1)),Nat.sub_mul m 1 n]
  · exact Nat.mul_lt_mul_of_pos_left j.isLt (by omega)

theorem step_cols (g : K[X]) (m : ℕ) (s t : Pick (Fin n) k) :
    step n k g m s t =
      (m:K)^k * (cols n g (fun j => X ^ colPow m s t j)).det := by
  let r := fun j : Fin n => if j ∈ s.val then (m:K) else 1
  have hr : (∏ j, r j) = (m:K)^k := by
    simp only [r,prod_ite_mem,univ_inter,prod_const,s.property]
  rw [← hr,← Matrix.det_mul_row]
  unfold step mixed
  rw [of_apply]
  congr 1
  ext i j
  by_cases hj : j ∈ s.val
  · simp only [of_apply,swapColumns,hj,ite_true,diffMap,action,cols,pow_one,r,
      dPower,colPow,pow_add,mul_assoc]
    rw [← smul_eq_C_mul,← modByMonicHom_apply, map_smul,modByMonicHom_apply,smul_eq_C_mul,coeff_C_mul]
  · simp only [of_apply,swapColumns,hj,ite_false,powerMap,action,cols,one_mul,r,colPow,pow_mul]

section Uniform

variable {R S : Type} [CommRing R] [CommRing S]

def fullCoeff (v : Fin n → R) (d : ℕ) : R :=
  if h : d < n then v ⟨d,h⟩ else if d = n then 1 else 0

def rowNum : Fin n ⊕ Fin b → ℕ :=
  Sum.elim Fin.val (fun i => n + i.val)

def wide (m b : ℕ) (v : Fin n → R) (s t : Pick (Fin n) k) :
    Matrix (Fin n ⊕ Fin b) (Fin n ⊕ Fin b) R :=
  .of fun i => Sum.elim
    (fun j => if rowNum i = colPow m s t j then 1 else 0)
    (fun j => if j.val ≤ rowNum i then fullCoeff v (rowNum i - j.val) else 0)

def wideDet (m : ℕ) (v : Fin n → R) (s t : Pick (Fin n) k) : R :=
  (m:R)^k * (wide m ((m-1)*n) v s t).det

theorem map_fullCoeff (f : R →+* S) (v : Fin n → R) (d : ℕ) :
    f (fullCoeff v d) = fullCoeff (f ∘ v) d := by
  unfold fullCoeff
  split <;> simp

theorem map_wideDet (f : R →+* S) (v : Fin n → R) (s t : Pick (Fin n) k) (m : ℕ) :
    f (wideDet m v s t) = wideDet m (f ∘ v) s t := by
  rw [wideDet,wideDet,map_mul,map_pow,map_natCast,RingHom.map_det]
  congr 2
  ext i j
  cases j <;> simp [wide,apply_ite f,map_fullCoeff]

end Uniform

theorem fullCoeff_monicPoly (v : Fin n → K) (d : ℕ) :
    (monicPoly v).coeff d = fullCoeff v d := by
  unfold fullCoeff
  split
  · rename_i h
    exact congrFun (vecOf_monicPoly v) ⟨d,h⟩
  · rename_i h
    rw [monicPoly,coeff_add,coeff_vecPoly_high _ (le_of_not_gt h),add_zero,coeff_X_pow]

theorem wide_large (m b : ℕ) (v : Fin n → K) (s t : Pick (Fin n) k) :
    wide m b v s t = large n b (monicPoly v) (fun j => X ^ colPow m s t j) := by
  ext i j
  cases i <;> cases j <;>
    simp only [wide,of_apply,Sum.elim_inl,Sum.elim_inr,rowNum,large,fromBlocks_apply₁₁,
      fromBlocks_apply₂₁,fromBlocks_apply₁₂,fromBlocks_apply₂₂,rows,shifts,zero_add,
      coeff_X_pow,coeff_X_pow_mul',fullCoeff_monicPoly] <;> rfl

theorem step_wideDet (hn : 0 < n) (hm : 1 < m) (v : Fin n → K) (s t : Pick (Fin n) k) :
    step n k (monicPoly v) m s t = wideDet m v s t := by
  rw [step_cols,wideDet,wide_large,large_det (monicPoly_deg v) (by exact Nat.mul_pos (by omega) hn)]
  intro j
  rw [natDegree_X_pow]
  exact colPow_lt hm s t j

end RootTransfer
