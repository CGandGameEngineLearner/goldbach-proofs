import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section mvPolynomialInProof_91
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def mvPolynomialInProof_91 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem mvPolynomialEqCoeff_4 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (mvPolynomialInProof_91 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [mvPolynomialInProof_91, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem mvPolynomialIdentity_126 (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    mvPolynomialInProof_91 ℓ (F + G) = mvPolynomialInProof_91 ℓ F + mvPolynomialInProof_91 ℓ G := by
  ext b
  simp [mvPolynomialEqCoeff_4]

private theorem mvPolynomialEqMonomial_14 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    mvPolynomialInProof_91 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [mvPolynomialEqCoeff_4, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem mvPolynomialIdentity_243 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    mvPolynomialInProof_91 ℓ (map (algebraMap K L) F * G) = F * mvPolynomialInProof_91 ℓ G := by
  classical
  ext b
  rw [mvPolynomialEqCoeff_4, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, mvPolynomialEqCoeff_4, ← Algebra.smul_def, map_smul, smul_eq_mul]

end mvPolynomialInProof_91

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]

omit [Fact p.Prime] in
private theorem grpOverIdentity_5 (R : Type) [Field R] (c : R) : grpOver p dep R (C c) = C c := by
  rw [grpOver, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem algebraMapEqAevalIdentity (l : ι) :
    map (algebraMap K L) ((aevalIdentity p dep K l).coeff 0) = (aevalIdentity p dep L l).coeff 0 := by
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem algebraMapEqGrpOver (g : MvPolynomial ι K) :
    map (algebraMap K L) (grpOver p dep K g) = grpOver p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [grpOver, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [grpOver, aeval_X, map_pow, algebraMapEqAevalIdentity]

omit [Fact p.Prime] in
private theorem mvPolynomialEqGrpOver_2 (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    mvPolynomialInProof_91 ℓ (grpOver p dep L h) = grpOver p dep K (mvPolynomialInProof_91 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) = C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [mvPolynomialEqMonomial_14, e L c, e K (ℓ c), map_mul, map_mul, grpOverIdentity_5, grpOverIdentity_5]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← algebraMapEqGrpOver, mul_comm, mvPolynomialIdentity_243, ← monomial_zero', mvPolynomialEqMonomial_14, monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, mvPolynomialIdentity_126, hf, hg, mvPolynomialIdentity_126, map_add]

private theorem mvPolynomialMemIdealDep (ℓ : L →ₗ[K] K) {c : ℝ} {Q : idealMvPowerSeries K dep} {x : idealMvPowerSeries L dep}
    (hx : x ∈ idealDep p c (map (algebraMap K L) Q)) : mvPolynomialInProof_91 ℓ x ∈ idealDep p c Q := by
  suffices h : ∀ G : idealMvPowerSeries L dep, mvPolynomialInProof_91 ℓ (G * x) ∈ idealDep p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [mvPolynomialIdentity_45, mul_comm, mvPolynomialIdentity_243]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show mvPolynomialInProof_91 ℓ (0 : idealMvPowerSeries L dep) = 0 by ext b; simp [mvPolynomialEqCoeff_4]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, mvPolynomialIdentity_126]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem algebraicClosureCharP : FactorialConditionMonicCondition_2 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ hExpLeN
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ submoduleDep_2 p _ L 1 γ := by
    rw [submoduleDep_2, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' hExpLeN
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨mvPolynomialInProof_91 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← mvPolynomialEqCoeff_4, e]
    rfl
  · rw [mvPolynomialEqCoeff_4, e, map_zero]
  · rw [← mvPolynomialEqGrpOver_2]
    exact mvPolynomialMemIdealDep ℓ hmem

end Arithmetic.WittCoordinateVanishing
