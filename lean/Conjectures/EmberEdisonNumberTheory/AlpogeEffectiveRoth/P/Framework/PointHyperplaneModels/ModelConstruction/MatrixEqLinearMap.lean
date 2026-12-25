module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SupportLeUniv
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.Approx

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Top
open RadialMetricAction
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} {c : FiniteMassSubmoduleSystem.LaxHom M N} {V' : N.F}

section Shift
variable {V : M.F} (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c V V')
include h
theorem matrixIdentity_731 (x : M.F) : conePairing (c.mapFiltration x) V' = -conePairing x V := by
  linarith [(h.topInProof.sEqStep _).1 (h.comapBound x), h.lowIdentity x]
theorem matrixEqMin_2 (x y : M.F) : conePairing (c.mapFiltration x) (c.mapFiltration y ⊞₂ V') = conePairing (c.mapFiltration x) (c.mapFiltration y) - conePairing x V := by
  rw [h.topInProof.symm.matrixBound (h.comapBound y).symm (h.comapBound x).symm, matrixIdentity_731 h, sub_eq_add_neg]
theorem matrixIdentityTopEq : radius V' = radius V := (matrixIdentity_21 h.topInProof).1.trans (matrixIdentityLipschitzWithEq c V)
theorem matrixEqMin_3 (x y : M.F) :
    conePairing (c.mapFiltration x ⊞₂ V') (c.mapFiltration y ⊞₂ V') = conePairing (c.mapFiltration x) (c.mapFiltration y) - conePairing x V - conePairing y V + radius V ^ 2 := by
  have low := h.topInProof.symm.stepInProof (h.comapBound x).symm h.topInProof.symm.constSmul
  rw [h.topInProof.symm.matrixBound (h.comapBound y).symm low, matrixIdentity, matrixEqMin_2 h, matrixIdentity _ V', boxMidIdentityEq, powIdentity_79, matrixIdentityTopEq h,
    matrixIdentity V', matrixIdentity_731 h, matrixIdentity]
  ring
theorem topStep_2 {n n' x : M.F} (ho : L2Filtration.IsOpposite n n') (hV : L2Filtration.PairingsCancelOnSteps n n' V) (hx : L2Filtration.PairingsCancelOnSteps n n' x) :
    L2Filtration.IsOpposite (c.mapFiltration n) (c.mapFiltration n') ∧ L2Filtration.PairingsCancelOnSteps (c.mapFiltration n) (c.mapFiltration n') (c.mapFiltration x ⊞₂ V') := by
  obtain ⟨topInProof, -, comapBoundZeroLeOneLe⟩ := topDistIdentity h ho hV
  exact ⟨topInProof, topInProof.stepInProof (matrixIdentity_36 c topInProof hx).1 comapBoundZeroLeOneLe⟩
end Shift

variable {p : ℕ} [Fact p.Prime] {a : Action (eventuallyFixingGL p) M} {Q : SubDegLowFlagData a} (hQ : Q.AtTopHQCondition) {E B B' C : submoduleAddSubmonoid p}
  [FiniteDimensional (ZMod p) E] (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c (supportLeUniv Q E) V') {u v : FpSpace p} {φ ψ : FpDual p}
include hQ h

theorem powEqFinrank_2 (le : B ≤ E) :
    radius (c.mapFiltration (supportLeUniv Q B) ⊞₂ V') ^ 2 = sNeMass Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [← matrixEqPow, matrixEqMin_3 h, matrixEqPow, matrixIdentityLipschitzWithEq, powEqFinrank_3 hQ, powEqFinrank_3 hQ, matrixEqFinrank_2 hQ le]
  ring
theorem finrankLeMatrix_2 (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    sNeMass Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      conePairing (c.mapFiltration (supportLeUniv Q B) ⊞₂ V') (c.mapFiltration (supportLeUniv Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [matrixEqMin_3 h, powEqFinrank_3 hQ, matrixEqFinrank_2 hQ le, matrixEqFinrank_2 hQ le']
  linarith [finrankLeMatrix hQ hC hC', matrixBound_10 c (supportLeUniv Q B) (supportLeUniv Q B')]
theorem matrixNonneg_41 (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) : 0 ≤ conePairing (c.mapFiltration (Q.F u)) (c.mapFiltration (supportLeUniv Q B) ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have sub : aevalNeIdeal u ≤ B := (span_singleton_le_iff_mem _ _).2 hu
  rw [matrixEqMin_2 h, ← finiteDimensionalZModEq_2 hQ u0, matrixEqFinrank_2 hQ (sub.trans le), ← matrixEqFinrank_2 hQ sub]
  exact sub_nonneg.2 (matrixBound_10 c _ _)
theorem atTopLow_2 (hu : u ∈ E) (hφ : φ u ≠ 0) :
    L2Filtration.IsOpposite (c.mapFiltration (Q.F u)) (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have out : u ∉ E ⊓ LinearMap.ker φ := fun h => hφ h.2
  have sum : Q.F u ⊞₂ supportLeUniv Q (E ⊓ LinearMap.ker φ) = supportLeUniv Q E := by rw [← epsilonSpecIsomorphicEq hQ out, linearMapEqB hu hφ]
  have zModIdentity : c.mapFiltration (supportLeUniv Q E) = c.mapFiltration (Q.F u) ⊞₂ c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker φ)) := by
    have u0 := dNeZero out
    have sub : aevalNeIdeal u ≤ E := (span_singleton_le_iff_mem _ _).2 hu
    rw [← sum]
    refine L2Filtration.lipschitzWithMatrixEq _ _ _ (h.distIdentity_6 ?_)
    rw [sum, ← finiteDimensionalZModEq_2 hQ u0, matrixEqPow, matrixIdentity _ (supportLeUniv Q (aevalNeIdeal u)), matrixIdentity (supportLeUniv Q E), powEqFinrank_3 hQ,
      matrixEqFinrank_2 hQ sub, matrixEqFinrank_2 hQ inf_le_left, finrank_span_singleton u0, finrankIdentity_14 hu hφ]
    push_cast
    ring
  rw [L2Filtration.IsOpposite, ← h.topInProof.symm.elimShiftEq (h.comapBound _).symm (h.comapBound _).symm, ← zModIdentity]
  exact h.topInProof
theorem matrixIdentity_283 (hu : u ∈ E) (hvImpl : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (c.mapFiltration (Q.F u)) (c.mapFiltration (Q.F v)) = 0 ∧
      conePairing (c.mapFiltration (Q.F u)) (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have h₂ := (atTopLow_2 hQ h hvImpl h₁).matrixNonpos (c.mapFiltration (Q.F u))
  have h₃ := matrixNonneg_41 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left ⟨hu, h₀⟩ u0
  have h₄ := (valueNonneg_95 Q u0 fun e => h₁ (by rw [e, map_zero])).trans (matrixBound_10 c _ (Q.F v))
  constructor <;> linarith
theorem matrixEqLinearMap_3 (hu : u ∈ E) (hvImpl : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂ (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have d₁ := finrankIdentity_14 hu hφ
  have d₂ := finrankIdentity_14 hvImpl h₁
  have d₃ := finrankIdentity_14 (B := E ⊓ LinearMap.ker ψ) ⟨hu, h₀⟩ hφ
  have l₁ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker φ := inf_le_inf_right _ inf_le_left
  have l₂ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker ψ := inf_le_left
  have l₃ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := l₂.trans inf_le_left
  have ge := finrankLeMatrix_2 hQ h inf_le_left inf_le_left l₁ l₂
  have le := (atTopLow_2 hQ h hu hφ).matrixNonpos (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  rw [matrixIdentity, (matrixIdentity_283 hQ h hu hvImpl (fun e => hφ (by rw [e, map_zero])) h₀ h₁).2, zero_add, matrixIdentity] at le
  have n₁ := powEqFinrank_2 hQ h (B := E ⊓ LinearMap.ker φ) inf_le_left
  have n₂ := powEqFinrank_2 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left
  have n₃ := powEqFinrank_2 hQ h l₃
  have p₁ := finrankLeMatrix_2 hQ h l₃ inf_le_left le_rfl l₁
  have p₂ := finrankLeMatrix_2 hQ h l₃ inf_le_left le_rfl l₂
  generalize (finrank (ZMod p) E : ℝ) = m at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker φ) : ℝ) = m₁ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ) : ℝ) = m₂ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ) : ℝ) = m₃ at *
  obtain rfl : m₁ = m₂ := by linarith
  subst d₁ d₃
  have zero := le_antisymm le (by linarith)
  refine ⟨zero, (wIdentity (le_of_sq_le_sq ?_ (valueNonneg _)) ?_).symm⟩ <;> rw [powEqMatrix (_ ⊞₂ V'), zero] <;> linarith

end ArithmeticProofFramework.ResidueGeometry.Top
