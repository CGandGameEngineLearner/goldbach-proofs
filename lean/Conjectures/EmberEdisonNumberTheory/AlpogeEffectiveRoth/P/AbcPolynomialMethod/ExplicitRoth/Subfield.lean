import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.PrimeRangeCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Grading
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
def arithmeticRoth_91 (v : elimInr (arithmeticRoth_2 n)) : ℤ := (p : ℤ) ^ v.1.2

def subfieldInProof_93 : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) where
  F N := (weightedHomogeneousSubmodule (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_91 p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (arithmeticRoth_91 p n) (1 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb

theorem subfieldIffIsWeightedHomogeneous {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)} {N : ℤ} :
    P ∈ (subfieldInProof_93 p n).F N ↔ IsWeightedHomogeneous (arithmeticRoth_91 p n) P N := Iff.rfl

omit [Fact p.Prime] in
theorem finsuppIdentity_91 (a : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) :
    asIdealEqP p 1 a = (Finsupp.weight (arithmeticRoth_91 p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [natDegreeBound, arithmeticRoth_91, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Int.cast_mul,
      Int.cast_pow,
    Int.cast_natCast, arithmeticRoth_2]
  ring

theorem pMemSubmoduleDep_8 {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)} {N : ℤ}
    (hP : P ∈ (subfieldInProof_93 p n).F N) :
    P ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (ResidueGeometry.PrimeFieldClosure p) {a | asIdealEqP p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show asIdealEqP p 1 a = _
  rw [finsuppIdentity_91, (subfieldIffIsWeightedHomogeneous p n).1 hP (mem_support_iff.1 ha)]

theorem algebraMapMemSubfield (c : ResidueGeometry.PrimeFieldClosure p) :
    algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) c ∈ (subfieldInProof_93 p n).F 0 := by
  rw [subfieldIffIsWeightedHomogeneous, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _

theorem subfieldAevalIdentity_2 (l : Fin 2) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (subfieldInProof_93 p n) 1 m (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aevalIdentity, WittVector.coeff_mk]; exact dif_pos h
    rw [e, one_mul]
    exact (subfieldIffIsWeightedHomogeneous p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) l).coeff j = 0 := by
      simp only [aevalIdentity, WittVector.coeff_mk]; exact dif_neg h
    rw [e]; exact zero_mem _

end Grading

section Substitution
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def subfieldInProof_87 (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p))) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) :=
  aeval fun v => (WittVectorDegrees.arithmeticActionImpl B (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) v.1.1).coeff v.1.2

variable {p n}

theorem subfieldEqArithmeticAction (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (v : elimInr (arithmeticRoth_2 n)) :
    subfieldInProof_87 p n B (X v) = (WittVectorDegrees.arithmeticActionImpl B (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) v.1.1).coeff v.1.2 := by
  rw [subfieldInProof_87, aeval_X]

theorem aevalIdentityEqElimInr_2 (l : Fin 2) {j : ℕ} (h : j < n) :
    (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [aevalIdentity, WittVector.coeff_mk]; exact dif_pos h

theorem subfieldIdentity_27 (B C : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p))) :
    (subfieldInProof_87 p n B).comp (subfieldInProof_87 p n C) = subfieldInProof_87 p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, subfieldEqArithmeticAction, subfieldEqArithmeticAction, ← WittVectorDegrees.arithmeticActionIdentity_4]
  have hmapImpl : subfieldInProof_87 p n B ((WittVectorDegrees.arithmeticActionImpl C (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) v.1.1).coeff v.1.2) =
      (WittVector.map
          (subfieldInProof_87 p n B : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))
        (WittVectorDegrees.arithmeticActionImpl C (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [hmapImpl, WittVectorDegrees.wittVectorEqArithmeticAction]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map
          (subfieldInProof_87 p n B : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))
        (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) i)) =
      WittVector.truncate n (WittVectorDegrees.arithmeticActionImpl B (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
        aevalIdentityEqElimInr_2 i j.2]
    exact subfieldEqArithmeticAction B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n))
      (WittVectorDegrees.wittVectorIdentity_7 C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

theorem subfieldEqAlgHom : subfieldInProof_87 p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p))) =
    AlgHom.id (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [subfieldEqArithmeticAction, WittVectorDegrees.arithmeticActionEqEval, AlgHom.id_apply, aevalIdentityEqElimInr_2 v.1.1 v.2]
  rfl

theorem injectiveSubfield_3 {B : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p))}
    (hB : IsUnit B.det) :
    Function.Injective (subfieldInProof_87 p n B) := by
  have h : (subfieldInProof_87 p n B⁻¹).comp (subfieldInProof_87 p n B) =
      AlgHom.id (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) := by
    rw [subfieldIdentity_27, Matrix.mul_nonsing_inv _ hB, subfieldEqAlgHom]
  exact Function.LeftInverse.injective (g := subfieldInProof_87 p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q

theorem arithmeticActionMemSubfield (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (v : elimInr (arithmeticRoth_2 n)) :
    (WittVectorDegrees.arithmeticActionImpl B (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) v.1.1).coeff v.1.2 ∈
      (subfieldInProof_93 p n).F (arithmeticRoth_91 p n v) := by
  have h := WittVectorDegrees.AnalyticAtCondition.arithmeticActionImpl (algebraMapMemSubfield p n) B
    (fun i => subfieldAevalIdentity_2 p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h

theorem isWeightedHomogeneousSubfield
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (a : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) (c : ResidueGeometry.PrimeFieldClosure p) :
    IsWeightedHomogeneous (arithmeticRoth_91 p n) (subfieldInProof_87 p n B (monomial a c))
      (Finsupp.weight (arithmeticRoth_91 p n) a) := by
  have hprodImpl := IsWeightedHomogeneous.prod a.support
    (fun v => (WittVectorDegrees.arithmeticActionImpl B (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • arithmeticRoth_91 p n v)
    fun v _ => ((subfieldIffIsWeightedHomogeneous p n).1 (arithmeticActionMemSubfield B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (arithmeticRoth_91 p n) c).mul hprodImpl
  rw [zero_add] at h
  rw [subfieldInProof_87, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h

theorem subfieldMemSubmoduleDep_17 (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p))) {γ : ℝ}
    {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)} (hQ : Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 γ) :
    subfieldInProof_87 p n B Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hdegImpl : asIdealEqP p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := pMemSubmoduleDep_8 p n
    ((subfieldIffIsWeightedHomogeneous p n).2 (isWeightedHomogeneousSubfield B a (Q.coeff a)))
  rwa [← finsuppIdentity_91, hdegImpl] at h

theorem subfieldIdentity_24 (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p))) :
    (subfieldInProof_87 p n B).comp
        (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 0)) =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n)
          (fun _ => WittVectorDegrees.arithmeticActionImpl B (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [aevalIdentityEqElimInr_2 0 w.2]
  exact subfieldEqArithmeticAction B _

theorem arithmeticActionIdentity_128 (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p))) :
    WittVectorDegrees.arithmeticActionImpl B (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) 0 = wittVectorSubfield p n (B 0 0) (B 0 1) := by
  simp only [WittVectorDegrees.arithmeticActionImpl, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, WittVectorDegrees.coeffEqSupport, wittVectorSubfield]

theorem subfieldMemIdealDep (B : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p))) {t : ℝ}
    {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)}
    (hQ : Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 0) t) :
    subfieldInProof_87 p n B Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n (B 0 0) (B 0 1)) t := by
  have hle : idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 0) t ≤
      (idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n (B 0 0) (B 0 1)) t).comap
          (subfieldInProof_87 p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (subfieldIdentity_24 (n := n) B) P
    rw [AlgHom.comp_apply, arithmeticActionIdentity_128] at e
    simpa using e.symm
  exact hle hQ

end Substitution

theorem matrixWittVector_8 : PrimeWittVectorCondition_22 := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨subfieldInProof_87 p n B, injectiveSubfield_3 hB, fun γ Q hQ => subfieldMemSubmoduleDep_17 B hQ,
    fun t Q hQ => subfieldMemIdealDep B hQ⟩

end ExplicitBounds.RothTheorem
