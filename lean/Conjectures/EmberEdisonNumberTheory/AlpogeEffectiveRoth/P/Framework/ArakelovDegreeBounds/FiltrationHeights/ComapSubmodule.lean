module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PowLeAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ResTrivTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem submoduleSystemEqCard (S T : M.Sub ι) :
    RealValuedLattice.rankDistance (SubmoduleSystem.Sub.pi fun _ : J => S : M.Sub (ι × J)) (SubmoduleSystem.Sub.pi fun _ : J => T) =
      Fintype.card J * RealValuedLattice.rankDistance S T := by
  simp only [RealValuedLattice.rankDistance, FiniteMassSubmoduleSystem.subCardEq, ← subIdentity_10, ← subIdentity_8, FiniteMassSubmoduleSystem.submoduleSystemEqSum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]

theorem subIdentity_125 (S T : M.Sub κ) :
    RealValuedLattice.rankDistance ((⊤ : M.Sub ι).directSum S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).directSum T) = RealValuedLattice.rankDistance S T := by
  simp only [RealValuedLattice.rankDistance, FiniteMassSubmoduleSystem.subCardEq, ← directSumSubmodulesIdentity_5, directSumSubmodulesIdentity_3, FiniteMassSubmoduleSystem.rank_directSum, sup_idem, inf_idem,
    add_sub_add_left_eq_sub]
end Sums

def logInProof (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * lamBinEntropy (m + n)

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {I : Nat.Primes → Type}

structure SubResPrimesWordData (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) : Prop where
  word : A.IsStepGenerated S
  nonneg : ∀ P, 0 ≤ ε P
  sqrtLeAdd : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  isOpenMemTarget : ∀ P i, RealValuedLattice.rankDistance (A.red P S) (X P i) ≤ 2 * ε P

theorem degBoundInProof_12 {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.localImageDefect P t S * Real.log P - logInProof (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (rationalImage t S) + d.deg (restrictedKernel t S) := by
  have integralIdentity := d.evalDistinctLeIntegralIdentity (CharZeroInjectiveCondition.triv A) t hS s (Finset.disjoint_empty_right _)
  have law := d.logCardLe hS (zero_lt_one.trans_le hN) ht
  have rank : FiniteMassSubmoduleSystem.rank (rationalImage t S) ≤ Fintype.card κ :=
    (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top).trans_eq (by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  simp only [d.trivEqDeg, mul_comm (Real.log _) (A.localImageDefect _ _ _)] at integralIdentity
  rw [d.integralIdentityIdentity_4 hS] at law
  rw [logInProof]
  linarith

namespace SubResPrimesWordData
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : SubResPrimesWordData d S X ε β) (le : β ≤ β') : SubResPrimesWordData d S X ε β' :=
  ⟨h.word, h.nonneg, fun s => (h.sqrtLeAdd s).trans le, h.isOpenMemTarget⟩

theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : SubResPrimesWordData d S X ε β) (eq : ∀ P i, X' P i = X P i) :
    SubResPrimesWordData d S X' ε β :=
  ⟨h.word, h.nonneg, h.sqrtLeAdd, fun P i => eq P i ▸ h.isOpenMemTarget P i⟩

theorem degBoundInProof_11 (h : SubResPrimesWordData d S X ε β) : -d.deg S ≤ β := by simpa using h.sqrtLeAdd ∅

theorem infinitePlaceLeLogHeight (h : SubResPrimesWordData d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.sqrtLeAdd s, d.nonpos S h.word]

theorem existsMatrixDiagonal (h : SubResPrimesWordData d S X ε β) (J : Type) [Fintype J] :
    SubResPrimesWordData d (SubmoduleSystem.Sub.pi fun _ : J => S : A.M.Sub (ι × J)) (fun P i => SubmoduleSystem.Sub.pi fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) where
  word := submoduleSystemSub_3 fun _ => h.word
  nonneg P := mul_nonneg (Nat.cast_nonneg _) (h.nonneg P)
  sqrtLeAdd s := by
    simp only [d.subEqDeg fun _ : J => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.sqrtLeAdd s) (Nat.cast_nonneg _)
  isOpenMemTarget P i := by
    rw [redEqSubmoduleSystem, submoduleSystemEqCard, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.isOpenMemTarget P i) (Nat.cast_nonneg _)

theorem subGtRes (h : SubResPrimesWordData d S X ε β) (κ : Type) [Fintype κ] :
    SubResPrimesWordData d (directSumSubspace (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).directSum (X P i)) ε β where
  word := submoduleSystemDirectSumSubmodules subInProof_24 h.word
  nonneg := h.nonneg
  sqrtLeAdd s := by
    rw [d.directSum _ _ subInProof_24 h.word, d.degEqZero_2, zero_add]
    exact h.sqrtLeAdd s
  isOpenMemTarget P i := by
    rw [directSumSubspace, A.red_directSum, redEqTop, subIdentity_125]
    exact h.isOpenMemTarget P i

variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem evalDistinct (h : SubResPrimesWordData d S X ε β) (hN : 1 ≤ N) (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) :
    SubResPrimesWordData d (rationalImage t S) (fun P i => (X P i).map (intMatrixCast _ t)) (fun P => ε P + A.localImageDefect P t S)
      (β + logInProof (Fintype.card ι) (Fintype.card κ) N) where
  word := subInProof_16 _ h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  sqrtLeAdd s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sqrtLeAdd s, degBoundInProof_12 d h.word t hN ht s, d.nonpos _ (subSubmoduleSystem t h.word)]
  isOpenMemTarget P i := by
    linarith [redBound_5 P t S (X P i) (matrixDistinct P (d.summable t S h.word)), h.isOpenMemTarget P i,
      RealValuedLattice.valueNonneg_8 (A.red P (restrictedKernel t S)) (X P i ⊓ comap (intMatrixCast _ t) ⊥)]

theorem cardEqLinearMap (h : SubResPrimesWordData d S X ε β) (hN : 1 ≤ N) (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) :
    SubResPrimesWordData d (restrictedKernel t S) (fun P i => X P i ⊓ comap (intMatrixCast _ t) ⊥) (fun P => ε P + A.localImageDefect P t S)
      (β + logInProof (Fintype.card ι) (Fintype.card κ) N) where
  word := subSubmoduleSystem t h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  sqrtLeAdd s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sqrtLeAdd s, degBoundInProof_12 d h.word t hN ht s, d.nonpos _ (subInProof_16 (intMatrixCast ℚ t) h.word)]
  isOpenMemTarget P i := by
    linarith [redBound_5 P t S (X P i) (matrixDistinct P (d.summable t S h.word)), h.isOpenMemTarget P i,
      RealValuedLattice.valueNonneg_8 (A.red P (ArithmeticGaussianGeometry.rationalImage t S)) ((X P i).map (intMatrixCast _ t) : (A.res P).M.Sub κ)]

theorem comapSubmodule (t : Matrix ι κ ℤ) (h : SubResPrimesWordData d S X ε β) (hN : 1 ≤ N) (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) :
    ∃ ε', SubResPrimesWordData d (S.comap (intMatrixCast ℚ t) : A.M.Sub κ) (fun P i => (X P i).comap (intMatrixCast _ t)) ε'
      (β + logInProof (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        logInProof (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have gate : StepLogCondition_2 (intMatrixCast ℚ (RedDisjointEmptyLeftTheory.evalDistinctElim t)) N := by
    rintro k (i | j)
    · simpa [RedDisjointEmptyLeftTheory.evalDistinctElim] using ht k i
    · by_cases h : k = j
      · simpa [RedDisjointEmptyLeftTheory.evalDistinctElim, h] using hN
      · simpa [RedDisjointEmptyLeftTheory.evalDistinctElim, h] using zero_le_one.trans hN
  have cast : ∀ (R : Type) [CommRing R],
      intMatrixCast R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := fun R _ => by
    ext i (j | j)
    · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · simp
  have proj : StepLogCondition_2 (intMatrixCast ℚ (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ))) 1 := by
    rintro k (i | j)
    · by_cases h : k = i <;> simp [h]
    · simp
  have placeForm := ((h.subGtRes κ).cardEqLinearMap (RedDisjointEmptyLeftTheory.evalDistinctElim t) hN gate).evalDistinct _ le_rfl proj
  simp only [ArithmeticGaussianGeometry.rationalImage, RedDisjointEmptyLeftTheory.topEqMatrix_4, cast, RedDisjointEmptyLeftTheory.oneApplyEq, RedDisjointEmptyLeftTheory.fromColsEqComapSubmodule, Fintype.card_sum] at placeForm
  exact ⟨_, placeForm⟩

end SubResPrimesWordData
end ResTrivTheory
end ArithmeticProofFramework
