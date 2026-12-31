import Mathlib

open Polynomial
private theorem traceAux {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (r : ℕ) : -(A.charpolyRev.coeff (r+1) * ((r:K) + 1)) =
    ∑ j ∈ Finset.range (r+1), A.charpolyRev.coeff j * (A^(r+1-j)).trace := by
  classical
  let B := (C : K →+* Polynomial K).mapMatrix A
  let D := (1 : Matrix (Fin n) (Fin n) (Polynomial K)) - (X : Polynomial K) • B
  let H := fun m : ℕ => (D.adjugate * B^m).trace
  have hd : derivative D.det = -H 1 := by
    have step (i j : Fin n) : derivative (D i j) = -B i j := by
      simp [D, B, Matrix.one_apply, apply_ite]
    rw [Matrix.det_apply']
    simp only [map_sum, derivative_intCast_mul, derivative_prod_finset, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold H
    rw [pow_one, Matrix.trace, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = -(D.adjugate * B) i i
    have hcr : (D.adjugate * B) i i = D.cramer (fun j => B j i) i := by
      rw [Matrix.cramer_eq_adjugate_mulVec]
      rfl
    rw [hcr, Matrix.cramer_apply, Matrix.det_apply', ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [step, mul_neg, mul_neg, ← Finset.prod_erase_mul _
      (fun j => (D.updateCol i (fun k => B k i)) (σ j) j) (Finset.mem_univ i),
      Matrix.updateCol_self]
    congr 3
    exact Finset.prod_congr rfl fun j hj => (Matrix.updateCol_ne (Finset.mem_erase.mp hj).1).symm
  have step (m : ℕ) : H m = C (A^m).trace * D.det + X * H (m+1) := by
    have hh := congrArg (fun Y => Matrix.trace (Y * B^m)) (Matrix.adjugate_mul D)
    
    have hm : (B^m).trace = C (A^m).trace := by
      unfold B
      rw [← map_pow]
      simp [Matrix.trace, map_sum]
    conv_lhs at hh => arg 1; lhs; rhs; unfold D
    rw [mul_sub, mul_one, Matrix.mul_smul, sub_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.smul_mul, one_mul, Matrix.trace_smul, hm, mul_assoc,
      ← pow_succ', smul_eq_mul, smul_eq_mul] at hh
    exact sub_eq_iff_eq_add.mp (hh.trans (mul_comm _ _))
  have aux (l m : ℕ) : (H m).coeff l =
      ∑ j ∈ Finset.range (l+1), D.det.coeff j * (A^(m+(l-j))).trace := by
    induction l generalizing m with
    | zero =>
      rw [step m]
      simp [mul_comm]
    | succ l ih =>
      rw [step m, coeff_add, coeff_C_mul, coeff_X_mul, ih, Finset.sum_range_succ _ (l+1),
        Nat.sub_self, add_zero, mul_comm, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [show m+1+(l-j) = m+(l+1-j) by have := Finset.mem_range.mp hj; omega]
  have hh := congrArg (fun p : Polynomial K => p.coeff r) hd
  
  rw [coeff_derivative, coeff_neg] at hh
  change -(D.det.coeff (r+1) * _) = _
  rw [hh, neg_neg, aux]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show 1+(r-j) = r+1-j by have := Finset.mem_range.mp hj; omega]
  rfl



theorem Conjectures.LanglandsBridges.BridgeSemisimpleWordTrace : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ)
      (R : Subalgebra k (Matrix (Fin n) (Fin n) k)),
      let stable := fun W : Submodule k (Fin n → k) =>
        ∀ A ∈ R, ∀ x ∈ W, Matrix.mulVec A x ∈ W
      (∀ W, stable W → ∃ U, stable U ∧ IsCompl W U) →
      ∀ A ∈ R, (∀ B ∈ R, Matrix.trace (A * B) = 0) → A = 0) := by
  classical
  intro k _ _ n R stable hs A ha h
  have unit (B : Matrix (Fin n) (Fin n) k) (hb : B ∈ R) : IsUnit (1 - A*B) := by
    let D := A*B
    have powZero (l : ℕ) (hl : 0 < l) : (D^l).trace = 0 := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      rw [pow_succ']
      change (A * B * D ^ m).trace = 0
      rw [mul_assoc]
      exact h _ (R.mul_mem hb (R.pow_mem (R.mul_mem ha hb) _))
    have hpoly : D.charpolyRev = 1 := by
      ext j
      cases j with
      | zero => simp [coeff_zero_eq_eval_zero]
      | succ j =>
        have hh := traceAux D j
        rw [Finset.sum_eq_zero (fun i hi => by rw [powZero _ (by have := Finset.mem_range.mp hi; omega),mul_zero]),neg_eq_zero,mul_eq_zero] at hh
        rw [coeff_one,ite_eq_right (Nat.succ_ne_zero _)]
        exact hh.resolve_right (by exact_mod_cast (Nat.succ_ne_zero j))
    have he := congrArg (eval (1 : k)) hpoly
    change eval 1 D.charpolyRev = eval 1 (1 : Polynomial k) at he
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det,map_one] at he
    have heq : (evalRingHom (1 : k)).mapMatrix (1 - (X : Polynomial k) • D.map C) = 1 - D := by
      ext i j
      simp [Matrix.one_apply, apply_ite]
    rw [heq] at he
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit (1-D).det
    rw [he]
    exact isUnit_one
  apply Matrix.mulVec_injective
  funext x
  let L : R →ₗ[k] (Fin n → k) :=
    ((Matrix.mulVecBilin k k).flip (A.mulVec x)).comp R.val.toLinearMap
  let W := LinearMap.range L
  have hw : stable W := by
    rintro B hb _ ⟨C,rfl⟩
    refine ⟨(⟨B,hb⟩ : R)*C, ?_⟩
    exact (Matrix.mulVec_mulVec (A.mulVec x) B C.val).symm
  obtain ⟨U,hu,hc⟩ := hs W hw
  have hx : x ∈ W ⊔ U := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have hw' : A.mulVec (y+z) ∈ W := ⟨1, Matrix.one_mulVec _⟩
  have hzero : A.mulVec z = 0 := by
    apply Submodule.disjoint_def.mp hc.disjoint _ _ (hu _ ha _ hz)
    rw [Matrix.mulVec_add] at hw'
    exact (W.add_mem_iff_right (hw _ ha _ hy)).mp hw'
  obtain ⟨B,hb⟩ := hy
  change B.val.mulVec (A.mulVec (y+z)) = y at hb
  rw [Matrix.zero_mulVec]
  apply Matrix.mulVec_injective_iff_isUnit.mpr (unit _ B.property)
  rw [Matrix.mulVec_zero,Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,hb,Matrix.mulVec_add,hzero,add_zero,sub_self]


