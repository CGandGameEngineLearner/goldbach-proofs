import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Base

namespace Glc
variable {F : Type} [Field F] {O : ValuationSubring F} {n : ℕ}

theorem permDiag (p : F) {S U : Finset (Fin n)} (h : S.card = U.card) :
    ∃ a b : G F n, K O a ∧ K O b ∧ diag p U = a.val * diag p S * b.val := by
  classical
  let l : {i : Fin n // i ∈ U} ≃ {i : Fin n // i ∈ S} :=
    Fintype.equivOfCardEq (by simpa using h.symm)
  let r : {i : Fin n // i ∉ U} ≃ {i : Fin n // i ∉ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]; simp [h])
  let e := ((Equiv.sumCompl (fun i => i ∈ U)).symm.trans
    (Equiv.sumCongr l r)).trans (Equiv.sumCompl (fun i => i ∈ S))
  have hm (i : Fin n) : idx p S (e i) = idx p U i := by
    by_cases hi : i ∈ U
    · have ht : e i ∈ S := by
        simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hi,Equiv.sumCongr_apply,
          Sum.map_inl,Equiv.sumCompl_apply_inl]
        exact (l ⟨i,hi⟩).property
      simp [idx,hi,ht]
    · have ht : e i ∉ S := by
        simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hi,Equiv.sumCongr_apply,
          Sum.map_inr,Equiv.sumCompl_apply_inr]
        exact (r ⟨i,hi⟩).property
      simp [idx,hi,ht]
  let P (s : Equiv.Perm (Fin n)) : Mat F n := Matrix.of fun i j => if s i = j then 1 else 0
  have act (s : Equiv.Perm (Fin n)) (A : Mat F n) (i j : Fin n) : (P s * A) i j = A (s i) j := by
    simp [P,Matrix.mul_apply]
  have inv (s : Equiv.Perm (Fin n)) : P s * P s.symm = 1 := by
    ext i j
    rw [act]
    simp [P,Matrix.one_apply]
  let w : G F n := ⟨P e,P e.symm,inv e,inv e.symm⟩
  have mem (s : Equiv.Perm (Fin n)) (i j : Fin n) : P s i j ∈ O := by
    simp only [P,Matrix.of_apply]
    split <;> simp
  have hw : K O w := fun i j => ⟨mem e i j,mem e.symm i j⟩
  refine ⟨w,w⁻¹,hw,hw.rev,?_⟩
  change diag p U = P e * diag p S * P e.symm
  rw [Matrix.mul_assoc]
  ext i j
  rw [act]
  simp [diag,Matrix.diagonal_mul,P,hm,Matrix.diagonal_apply,mul_ite]

end Glc