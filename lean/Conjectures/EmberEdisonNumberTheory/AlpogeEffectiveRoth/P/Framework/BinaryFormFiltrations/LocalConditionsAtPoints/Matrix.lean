module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.RangeEqMul
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {n : ℕ}

abbrev MvPolynomialMatrixCarrier (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def natDegreeNeEval (l : Fin 3 → K) : MvPolynomialMatrixCarrier K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def mvPolynomialMatrix_2 (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : MvPolynomialMatrixCarrier K := ∏ r, natDegreeNeEval (g r) ^ m r
def optionEquivLeftEqZero (K : Type) [Field K] (m : Fin 3 → ℕ) : MvPolynomialMatrixCarrier K := ∏ r, MvPolynomial.X r ^ m r
def matrixInProof_305 {ι : Type} (f : ι → MvPolynomialMatrixCarrier K) (n : ℕ) : Matrix (ProjectiveVarietiesCondition n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem matrixIdentity_376 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : matrixInProof_210 g n = matrixInProof_305 (fun m : ProjectiveVarietiesCondition n => mvPolynomialMatrix_2 g m.1) n :=
  rfl

theorem pEqRange (m : ProjectiveVarietiesCondition n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem mvPolynomialIdentity_25 (m : Fin 3 → ℕ) : optionEquivLeftEqZero K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [optionEquivLeftEqZero]

theorem isHomogeneousInProof_6 (l : Fin 3 → K) : (natDegreeNeEval l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

theorem isHomogeneousInProof_32 (l : Fin 3 → K) (j : ℕ) : (natDegreeNeEval l ^ j).IsHomogeneous j := by
  simpa using (isHomogeneousInProof_6 l).pow j

theorem isHomogeneousInProof_12 (g : Matrix (Fin 3) (Fin 3) K) (m : ProjectiveVarietiesCondition n) : (mvPolynomialMatrix_2 g m.1).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => natDegreeNeEval (g r) ^ m.1 r) m.1
    fun r _ => isHomogeneousInProof_32 (g r) _
  rwa [(Finset.mem_piAntidiag.1 m.2).1] at h

theorem fEqCoeff_2 {F : MvPolynomialMatrixCarrier K} (hF : F.IsHomogeneous n) :
    F = ∑ m : ProjectiveVarietiesCondition n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • optionEquivLeftEqZero K m.1 := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, mvPolynomialIdentity_25, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_eq]
  by_cases hd : d.degree = n
  · have hm : (d : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ n := by
      simpa [Finsupp.degree_eq_sum] using hd
    rw [Finset.sum_eq_single (⟨d, hm⟩ : ProjectiveVarietiesCondition n)
      (fun m _ h => ite_eq_right fun e => h (by exact Subtype.ext e)) (by simp)]
    rw [ite_eq_left (by rfl), Finsupp.equivFunOnFinite_symm_coe]
  · rw [hF.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ?_).symm
    have := (Finset.mem_piAntidiag.1 m.2).1
    rw [e] at this
    simpa [Finsupp.degree_eq_sum] using this

theorem coeffIdentity_89 (T : MvPolynomialMatrixCarrier K →ₗ[K] K) {F : MvPolynomialMatrixCarrier K} (hF : F.IsHomogeneous n) :
    ∑ m : ProjectiveVarietiesCondition n, T (optionEquivLeftEqZero K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [fEqCoeff_2 hF]
  simp [mul_comm]

theorem aevalEqAlgebraMap_8 {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (optionEquivLeftEqZero K m) = ∏ r, f r ^ m r := by
  simp [optionEquivLeftEqZero]

theorem mvPolynomialEqMatrix_3 (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => natDegreeNeEval (γ r)) (natDegreeNeEval l) = natDegreeNeEval (Matrix.vecMul l γ) := by
  simp only [natDegreeNeEval, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem mulIdentity_107 (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : matrixInProof_210 (g * γ) n = matrixInProof_210 γ n * matrixInProof_210 g n := by
  ext m m'
  have h := coeffIdentity_89 ((MvPolynomial.lcoeff K (Finsupp.equivFunOnFinite.symm m.1)) ∘ₗ
    (MvPolynomial.aeval fun r => natDegreeNeEval (γ r)).toLinearMap) (isHomogeneousInProof_12 g m')
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, aevalEqAlgebraMap_8, MvPolynomial.lcoeff_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [mvPolynomialMatrix_2, map_prod, _root_.map_pow, mvPolynomialEqMatrix_3]
  rfl

theorem matrixEqOne_22 (n : ℕ) : matrixInProof_210 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : mvPolynomialMatrix_2 (1 : Matrix (Fin 3) (Fin 3) K) m'.1 = optionEquivLeftEqZero K m'.1 := by
    simp [mvPolynomialMatrix_2, optionEquivLeftEqZero, natDegreeNeEval, Matrix.one_apply, apply_ite MvPolynomial.C]
  rw [matrixIdentity_376, matrixInProof_305, this, mvPolynomialIdentity_25, MvPolynomial.coeff_monomial, Matrix.one_apply]
  exact if_congr ((Equiv.injective _).eq_iff.trans (Subtype.ext_iff.symm.trans eq_comm)) rfl rfl

theorem comapSubmoduleEqBot_10 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    comap (matrixInProof_210 g n) (⊥ : M.Sub (ProjectiveVarietiesCondition n)) = ⊥ :=
  comapSubmoduleEqBot (s := matrixInProof_210 g⁻¹ n) (by rw [← mulIdentity_107, Matrix.mul_nonsing_inv g hg.isUnit, matrixEqOne_22])

theorem sumEqRange_4 (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : ProjectiveVarietiesCondition n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun a ha => ⟨![a.2, a.1 - a.2, n - a.1], ?_⟩) (fun m _ => ?_) (by simp) (fun m _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_three, Finset.mem_univ, implies_true, and_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · have := pEqRange m
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · have := pEqRange m
    ext r
    fin_cases r <;> simp
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨d, j⟩ := a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sigma.mk.injEq, heq_eq_eq, and_true] at ha ⊢
    omega

theorem cardEqAdd_3 (n : ℕ) : (Fintype.card (ProjectiveVarietiesCondition n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  have h := sumEqRange_4 (fun _ => 1) n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_choose_two]
  push_cast
  rw [Finset.sum_add_distrib, rangeEqMul_2]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem subEqAdd_2 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R)
    (hn : 2 * R ≤ n + 1) :
    rank (⊤ : M.Sub (ProjectiveVarietiesCondition n)) - rank (subInProof_63 g z R n) = (n + 1) * onePoint_11 z R - onePoint_10 z R := by
  have h := rangeEqMul hz hn
  rw [← sumEqRange_4 fun j => M.mass - rank (z.step (R - j)), Finset.sum_sub_distrib] at h
  rw [subInProof_63, ComapEqTruncTheory.subInfBotEq (comapSubmoduleEqBot_10 hg n), sumIdentity_7, rank_top_eq_card_mul_mass]
  simpa using h

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
