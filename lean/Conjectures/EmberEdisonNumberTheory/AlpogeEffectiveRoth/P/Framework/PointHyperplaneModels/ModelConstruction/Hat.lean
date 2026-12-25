module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.InitCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SuppBack
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel

theorem matrixEqZero_31 {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} (h : ∀ t, conePairing (L2Filtration.ofLatticeElement (x.step t)) y = 0)
    (hy : y.firstMoment = 0) : conePairing x y = 0 := by
  simp [L2Filtration.integrableEqStep x y, h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N} {Y : PointHyperplaneModel a} (Φ : ZModTailDistSigData Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem topLeAntisymm : IdealIndRenameBindData (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h₁ := Φ.comapBoundZeroLeOneLe 0 (by norm_num)
  have h₂ := Y.antipodal.matrixNonpos Φ.H₀
  rw [polynomialMvPolynomial_2] at h₁
  exact le_antisymm h₂ (by linarith)
theorem powIdentity_248 : ((p : ℝ) + 1) ^ 2 * radius (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.aevalIdentity_4 -
    2 * p * (p + 1) * ((p + 1) * radius (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * radius (Y.f 0) ^ 2 := by
  have h : conePairing Φ.H₀ (Y.h 0) = -conePairing Φ.H₀ (Y.f 0) := eq_neg_of_add_eq_zero_right (topLeAntisymm Φ)
  rw [hat, powEqMatrix, Φ.powEqAevalIdentity, valuationIdentity_3, matrixIdentity_2, h, Y.matrixEqMatrixEq (eventuallyGtAtTopMono 0), ZModTailDistSigData.g]
  push_cast
  field_simp
  ring
theorem addIdentity_368 (s : OnePoint (ZMod p)) :
    a.smul (valuationEqOne_7 p succSuccInjective (onePointZMod_29 s)) (hat Φ) = Φ.H (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  have h₁ := Φ.hToLinearMapIdentity (onePointZMod_29 s) _ (valueNeZero_3 0)
  have h₂ := Y.smul_H (valuationEqOne_7 p succSuccInjective (onePointZMod_29 s)) _ (eventuallyGtAtTopMono 0)
  rw [onePointZModEq] at h₁
  rw [show _ ∘ₗ _ = _ from finsuppLapplyIdentity_5 succSuccInjective (onePointZMod_29 s) (n := 0) (by simp)] at h₂
  rw [← h₁]
  conv_rhs => rw [h, ← h₂]
  rw [hat, Action.smul, coneIdentity, coneIdentity_2]
  rfl

variable {d : ZModSubAppLeComapData a b} {Y' : PointHyperplaneModel b} (hY : d.NullCondition Y Y')
include hY
theorem comapBoundTopEq {u : N.F} (hu : L2Filtration.PairingsCancelOnSteps (Y'.f 0) (Y'.h 0) u) (h0 : conePairing u (Y'.h 0) = 0) :
    conePairing (d.linearMapIff (hat Φ)) u = conePairing (d.linearMapIff Φ.H₀) u := by
  have h₁ := matrixIdentity_36 d.toLaxHom hY.comapBound ((Y.antipodal.sEqStep _).2 (topLeAntisymm Φ))
  have h₂ : d.linearMapIff (hat Φ) = d.linearMapIff Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y'.h 0 := by
    rw [hY.2, hat, ZModSubAppLeComapData.linearMapIff, antisymmMatrixBoundEq, matrixEq]
    · rfl
    · rw [matrixEq, matrixIdentity_2, matrixIdentity_2, h₁.2.2]
  have h₃ : L2Filtration.PairingsCancelOnSteps (Y'.f 0) (Y'.h 0) (d.linearMapIff Φ.H₀) := by rw [hY.1, hY.2]; exact h₁.1
  have topInProof : Y'.h 0 ⊞₂ Y'.f 0 = 0 := (boxMidIdentityEq _ _).trans Y'.antipodal
  rw [matrixIdentity, h₂, IdealIndRenameBindData.matrixBound (valueEqZero_12 topInProof _) ((IdealIndRenameBindData.symm ((Y'.antipodal.sEqStep _).1 h₃)).stepCondition _)
    ((IdealIndRenameBindData.symm ((Y'.antipodal.sEqStep _).1 hu)).stepCondition _), matrixIdentity_2, h0, mul_zero, add_zero, matrixIdentity]
theorem addIdentity_588 {W : PointHyperplaneModel b} (hW : Compatible W Y') (i : ℕ) :
    conePairing (d.linearMapIff (hat Φ)) (W.f (i + 1)) = conePairing (d.linearMapIff Φ.H₀) (W.f (i + 1)) :=
  comapBoundTopEq Φ hY (hW.impTopSmulEq (eventuallyGtAtTopMono 0) (by simp) (valueNeZero_3 _) (.inl (by simp)))
    ((hW.matrixEqIntegral_2 (eventuallyGtAtTopMono 0) (valueNeZero_3 _)).trans (by simp))
theorem addIdentity_517 {W : PointHyperplaneModel b} (hW : Compatible W Y') (i : ℕ) :
    conePairing (d.linearMapIff (hat Φ)) (W.h (i + 1)) = conePairing (d.linearMapIff Φ.H₀) (W.h (i + 1)) := by
  refine comapBoundTopEq Φ hY (hW.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono 0) (by simp) (eventuallyGtAtTopMono _) (.inl (by simp)))
    (hW.matrixEqZero_29 (eventuallyGtAtTopMono _) (eventuallyGtAtTopMono 0) (LinearIndependent.pair_iff.2 fun s t h => ⟨?_, ?_⟩))
  · simpa using LinearMap.congr_fun h (e p (i + 1))
  · simpa using LinearMap.congr_fun h (e p 0)
theorem powBoundInProof_706 : (p + 1) * radius (Y.f 0) ^ 2 / 2 - Φ.g ≤ conePairing (d.linearMapIff (hat Φ)) (Y'.f 1) := by
  rw [addIdentity_588 Φ hY Y'.topConstSmul 0, ← Φ.matrixIdentity_201, show Y'.f (0 + 1) = _ from hY.F (valueNeZero_3 1)]
  exact matrixBound_10 _ _ _

omit hY
variable [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1)
include hM in
theorem boxGt : (p ^ 2 + p + 1) * (Y.aevalIdentity_4 - p * radius (Y.f 0) ^ 2) ≤
    matrixInProof_54 (existsSubmoduleAnalyticAt (b.comp (valuationEqOne_7 p succSuccInjective)) (d.linearMapIff (hat Φ))) ^ 2 := by
  have h₁ := matrixBound_16 hM d.toLaxHom fun s => Φ.H (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
  have h₂ : existsSubmoduleAnalyticAt (b.comp (valuationEqOne_7 p succSuccInjective)) (d.linearMapIff (hat Φ)) =
      fun s => d.toLaxHom.mapFiltration (Φ.H (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0) := funext fun s => by
    rw [existsSubmoduleAnalyticAt, Action.subAppEq, ← d.zModEq, addIdentity_368, ZModSubAppLeComapData.linearMapIff]
  rw [h₂]
  exact (Φ.finsuppEqAdd.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (valueNonneg _) h₁ 2)

variable {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b} (hX : d.NullCondition X X') (B : SpectralRepresentation X')
  (hK : polynomialMvPolynomial_2 (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem finrankBoundIdentity_36 (δ) : conePairing (d.linearMapIff Φ.H₀) (((B.finrankBound hN succSuccInjective).ofWeight δ).f 1) = 0 ∧
    conePairing (d.linearMapIff Φ.H₀) (((B.finrankBound hN succSuccInjective).ofWeight δ).h 1) = 0 := by
  have signIdentity := fun t => (B.finrankBound hN succSuccInjective).matrixIdentity_400 hN 1 ((d.linearMapIff Φ.H₀).step t) (fun v φ hφ h0 hvImpl => by
    have hv' : zMod_14 succSuccInjective v ≠ 0 := fun h => hvImpl (by rw [← zModIdentity_18 succSuccInjective, h, map_zero])
    have topInProof := X'.valueEqZero_32 (hφ.finsuppLcomapDomain succSuccInjective) (d := zMod_14 succSuccInjective v) (by rwa [zModIdentity_18])
    change L2Filtration.PairingsCancelAt (X'.F (zMod_14 succSuccInjective v)) (X'.H (finsuppLcomapDomain succSuccInjective φ)) _
    rw [hX.F hv', hX.H (hφ.finsuppLcomapDomain succSuccInjective)] at topInProof ⊢
    exact (matrixIdentity_36 d.toLaxHom topInProof (Φ.zModEqZero_7 hK hφ (h0 0 one_pos) hvImpl).1).1 t) δ (e p 1) (coordFunctional p 1)
    (eventuallyGtAtTopMono 1) (fun i hi => by simp [hi.ne']) (by simp)
  exact ⟨matrixEqZero_31 (fun t => (signIdentity t).1) (normIdentity _ (valueNeZero_3 1)),
    matrixEqZero_31 (fun t => (signIdentity t).2) (valueEqZero_89 _ (eventuallyGtAtTopMono 1))⟩

include hM in
theorem powBoundInProof_218 (d : ZModSubAppLeComapData a b) (B₁ : SpectralRepresentation (X'.finrankBound succSuccInjective)) (c) :
    linearIndependentInProof B₁ (existsSubmoduleAnalyticAt (b.comp (valuationEqOne_7 p succSuccInjective)) (d.linearMapIff (hat Φ))) c ≤ p * ((p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 -
      (p + 1) * Φ.g - radius ((B₁.ofWeight c).f 0) ^ 2) := by
  have h₁ := boxGt Φ (d := d) hM
  rw [powIdentity_98, show radius (d.linearMapIff (hat Φ)) = _ from matrixIdentityLipschitzWithEq _ _, powIdentity_248]
  rw [redIdentity_5 hM] at h₁ ⊢
  linarith

variable {γ : BoundedWeight (p := p)} (hγ : d.NullCondition Y (B.ofWeight γ))
include hX hK hγ in
theorem initConditionFinrankBound : InitCondition (B.finrankBound hN succSuccInjective) (d.linearMapIff (hat Φ)) := fun δ => by
  have h := finrankBoundIdentity_36 Φ hN hX B hK δ
  rw [B.finrankBoundIdentity_3, coeffIdentity_10, finrankBoundIdentity_2] at h ⊢
  exact ⟨(addIdentity_588 Φ hγ (B.topBoxCondition δ γ) 1).trans h.1, (addIdentity_517 Φ hγ (B.topBoxCondition δ γ) 1).trans h.2⟩
theorem finrankBoundIdentity_47 (δ) : ((B.finrankBound hN succSuccInjective).ofWeight δ).f 0 = (B.ofWeight δ).f 1 := by rw [B.finrankBoundIdentity_3, coeffIdentity_10]; rfl
include hγ in
theorem finrankBoundIdentity_29 : γ.measureLogbPrime B.m = (p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * pairing ((B.finrankBound hN succSuccInjective).ofWeight γ) ((B.finrankBound hN succSuccInjective).ofWeight γ.primeLogbPrime) +
      2 * radius (((B.finrankBound hN succSuccInjective).ofWeight γ.primeLogbPrime).f 0) ^ 2 := by
  have h : radius (((B.finrankBound hN succSuccInjective).ofWeight γ).f 0) = radius (Y.f 0) := by
    rw [finrankBoundIdentity_47, f, hγ.F (valueNeZero_3 1), ← Y.powIdentity_12 (valueNeZero_3 1)]
    exact matrixIdentityLipschitzWithEq _ _
  rw [← B.finrankBoundIdentity_5 hN succSuccInjective, ← (B.finrankBound hN succSuccInjective).powIdentity_49 hN, ((B.finrankBound hN succSuccInjective).unusedSectionVarsSubMembership hN γ).eq,
    completionIdentityEqPow ((B.finrankBound hN succSuccInjective).topBoxCondition _ _), h]
  ring

include hM hN hX hK hγ
theorem tendstoAtTop_4 : Y.S ^ 2 = γ.measureLogbPrime B.m := by
  refine le_antisymm ?_ ?_
  · rw [← B.powIdentity_49 hN]
    exact pow_le_pow_left₀ (valueNonneg _) (matrixIdentitySetoidLe hM hγ) 2
  · have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h₁ := le_of_mul_le_mul_left
      (((initConditionFinrankBound Φ hN hX B hK hγ).exactsInlIcoSmul hN γ).trans (powBoundInProof_218 Φ hM d (B.finrankBound hN succSuccInjective) γ.primeLogbPrime)) hp
    have h₂ := mul_le_mul_of_nonneg_left (powBoundInProof_706 Φ hγ) (show (0 : ℝ) ≤ p + 1 by positivity)
    rw [← finrankBoundIdentity_47 hN] at h₂
    rw [finrankBoundIdentity_29 hN B hγ]
    linarith

omit hγ in
theorem constEqPow {l : ℝ≥0} (hl : LogbPrimePrimeCondition p B.m l) (hγ : d.NullCondition Y (B.ofWeight (.const l))) :
    radius ((B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 1) ^ 2 ≤ conePairing (d.linearMapIff Φ.H₀) ((B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 1) ∧
      radius ((B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 1) ^ 2 =
        (p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hx := (tendstoAtTop_4 Φ hM hN hX B hK hγ).trans (finrankBoundIdentity_29 hN B hγ)
  have h := (initConditionFinrankBound Φ hN hX B hK hγ).constEqZero_5 hN (l := l) (by rwa [B.finrankBoundIdentity_5])
    (E := (p + 1) * radius (Y.f 0) ^ 2 / 2 - Φ.g -
      pairing ((B.finrankBound hN succSuccInjective).ofWeight (.const l)) ((B.finrankBound hN succSuccInjective).ofWeight (BoundedWeight.const l).primeLogbPrime))
    (by rw [finrankBoundIdentity_47 hN B (.const l)]; linarith [powBoundInProof_706 Φ hγ])
    ((powBoundInProof_218 Φ hM d _ _).trans_eq (by rw [hx]; ring))
  rw [finrankBoundIdentity_47, addIdentity_588 Φ hγ (B.topBoxCondition _ _) 0] at h
  rw [finrankBoundIdentity_47] at hx
  exact ⟨h.1, by linear_combination -hx / 2 - (p + 1) * h.2⟩

end ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
