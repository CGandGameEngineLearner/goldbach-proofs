import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

section

noncomputable section

namespace ExplicitBounds

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)

def TotalDegreeCoeffCondition_6 {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop :=
  f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

section subSub

variable {σ : Type} {f g : MvPolynomial σ ℤ} {m n n' : ℕ}

def MonoidHomMrangeCondition (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f ∈ MonoidHom.mrange (monomialOneHom ℤ σ) ∧ f.totalDegree ≤ n

theorem mvPolynomialInProof_897 (x : σ) : MonoidHomMrangeCondition (X x : MvPolynomial σ ℤ) 1 :=
  ⟨⟨Multiplicative.ofAdd (Finsupp.single x 1), rfl⟩, (totalDegree_X x).le⟩

theorem MonoidHomMrangeCondition.mono (hf : MonoidHomMrangeCondition f n) (h : n ≤ n') :
    MonoidHomMrangeCondition f n' :=
  ⟨hf.1, hf.2.trans h⟩

theorem MonoidHomMrangeCondition.mul (hf : MonoidHomMrangeCondition f m) (hg : MonoidHomMrangeCondition g n) :
    MonoidHomMrangeCondition (f * g) (m + n) :=
  ⟨mul_mem hf.1 hg.1, (totalDegree_mul f g).trans (add_le_add hf.2 hg.2)⟩

theorem MonoidHomMrangeCondition.pow (hf : MonoidHomMrangeCondition f n) (e : ℕ) :
    MonoidHomMrangeCondition (f ^ e) (e * n) :=
  ⟨pow_mem hf.1 e, (totalDegree_pow f e).trans (Nat.mul_le_mul_left e hf.2)⟩

theorem MonoidHomMrangeCondition.inlMemInr {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ t, MonoidHomMrangeCondition (F i) n) : MonoidHomMrangeCondition (∏ i ∈ t, F i) (t.card * n) :=
  ⟨prod_mem fun i hi ↦ (h i hi).1, (totalDegree_finsetProd t F).trans <|
    (Finset.sum_le_card_nsmul t _ n fun i hi ↦ (h i hi).2).trans_eq (smul_eq_mul _ _)⟩

private theorem MonoidHomMrangeCondition.monomialToAdd (hf : MonoidHomMrangeCondition f n) (h : n ≤ n') :
    TotalDegreeCoeffCondition_6 f n' 1 := by
  classical
  obtain ⟨⟨s, rfl⟩, hdegImpl⟩ := hf
  refine ⟨hdegImpl.trans h, fun a ↦ ?_⟩
  change |(monomial s.toAdd 1 : MvPolynomial σ ℤ).coeff a| ≤ 1
  rw [coeff_monomial]
  split_ifs <;> simp

end subSub

namespace TotalDegreeCoeffCondition_6

variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

private theorem intermediateFieldGt (hf : TotalDegreeCoeffCondition_6 f n c) (hg : TotalDegreeCoeffCondition_6 g n c') :
    TotalDegreeCoeffCondition_6 (f - g) n (c + c') :=
  ⟨(totalDegree_sub f g).trans (max_le hf.1 hg.1), fun a ↦ by
    rw [MvPolynomial.coeff_sub]; exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))⟩

private theorem mono (hf : TotalDegreeCoeffCondition_6 f n c) (hn : n ≤ n') (hc : c ≤ c') :
    TotalDegreeCoeffCondition_6 f n' c' :=
  ⟨hf.1.trans hn, fun a ↦ (hf.2 a).trans hc⟩

end TotalDegreeCoeffCondition_6

private theorem arithmeticInProof_317 {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) :
    MonoidHomMrangeCondition (Arithmetic.modularFormCard.finrankEqSubmodule r v) (r ^ 4 + r ^ 2) := by
  have := MonoidHomMrangeCondition.inlMemInr (n := r ^ 2) Finset.univ fun j _ ↦
    ((mvPolynomialInProof_897 (Arithmetic.modularFormCard.LtImpl.u v j)).pow (ex r j)).mono
      (by simpa using (mulMemBall hr j).2)
  exact this.mono (le_of_eq (by simp; ring))

private theorem arithmeticMvPolynomial {r : ℕ} (hr : 1 ≤ r) :
    MonoidHomMrangeCondition (Arithmetic.modularFormCard.mvPolynomialInProof_4 r) (3 * (r ^ 4 + r ^ 2)) := by
  have := MonoidHomMrangeCondition.inlMemInr Finset.univ fun v _ ↦
    (MonoidHomMrangeCondition.inlMemInr (n := r ^ 2) Finset.univ fun j _ ↦
      ((mvPolynomialInProof_897 (Arithmetic.modularFormCard.LtImpl.u (r := r) v j)).pow (ex r j - 1)).mono
        (by simpa using (Nat.sub_le _ _).trans (mulMemBall hr j).2))
  exact this.mono (le_of_eq (by simp; ring))

theorem arithmeticRel {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) :
    TotalDegreeCoeffCondition_6 (Arithmetic.modularFormCard.rel r i) (6 * r ^ 4) 3 := by
  have h₂ : r ≤ r ^ 2 := by nlinarith
  have h₄ : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hU := arithmeticInProof_317 (by omega : 1 ≤ r)
  have hX := mvPolynomialInProof_897 (σ := Arithmetic.modularFormCard.LtImpl r)
  have eqnsInProof_3 x := (hX x).monomialToAdd (n' := 6 * r ^ 4) (by omega)
  fin_cases i <;> simp only [Arithmetic.modularFormCard.rel, Fin.reduceFinMk, Matrix.cons_val]
  · rw [mul_add, ← sub_sub]
    exact ((eqnsInProof_3 _).intermediateFieldGt (((hU 0).mul ((hU 2).mul (hX _))).monomialToAdd (by omega))).intermediateFieldGt
      (((hU 0).mul ((((hX _).pow r).mul (hU 1)).mul (hX _))).monomialToAdd (by omega))
  · rw [mul_sub]
    exact (eqnsInProof_3 _).intermediateFieldGt ((((hU 1).mul ((hU 2).mul (hX _))).monomialToAdd (by omega)).intermediateFieldGt
      (((hU 1).mul ((((hX _).pow r).mul (hU 0)).mul (hX _))).monomialToAdd (by omega)))
  · exact ((eqnsInProof_3 _).intermediateFieldGt ((((hX _).pow r).mul (hX _)).monomialToAdd (by omega))).mono le_rfl
      (by norm_num)
  · exact ((eqnsInProof_3 _).intermediateFieldGt ((((hX _).pow r).mul (hX _)).monomialToAdd (by omega))).mono le_rfl
      (by norm_num)
  · rw [← sub_sub]
    exact ((eqnsInProof_3 _).intermediateFieldGt (eqnsInProof_3 _)).intermediateFieldGt (eqnsInProof_3 _)
  · rw [← sub_sub]
    exact ((eqnsInProof_3 _).intermediateFieldGt (((hX _).mul (hX _)).monomialToAdd (by omega))).intermediateFieldGt
      (((hX _).mul (hX _)).monomialToAdd (by omega))
  · exact ((eqnsInProof_3 _).intermediateFieldGt ((arithmeticMvPolynomial (by omega)).monomialToAdd
      (by omega))).mono le_rfl (by norm_num)

end ExplicitBounds
