module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel PerfectRingInfiniteTheory

theorem xEqY {E : Type*} [MetricSpace E] [RadialMetricAction E] {x y : E} (h : radius x ^ 2 ≤ radius y ^ 2)
    (h' : radius y ^ 2 ≤ conePairing x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [integrableOnEqIoi x y]) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
section IntermediateFieldAlgebraicClosure
variable {X Y A A' C D T : PointHyperplaneModel a}
theorem eqOrNeExacts (h : Compatible X Y) (i j : ℕ) : Y.IsBalancedAt i (X.f j) :=
  h.impTopSmulEq (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij])])
theorem eqOrNeExacts_2 (h : Compatible X Y) (i j : ℕ) : Y.IsBalancedAt i (X.h j) :=
  h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) (by simp) (eventuallyGtAtTopMono j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij.symm])])
theorem valueEqZero_199 (h : Compatible X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.h i) (Y.f j) = 0 := by
  rw [matrixIdentity, h.symm.matrixEqIntegral_2 (eventuallyGtAtTopMono i) (valueNeZero_3 j)]
  simp [hij]
theorem valueEqZero_155 (h : Compatible X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.f i) (Y.f j) = 0 := by
  have h₁ := (eqOrNeElim Y j).matrixIdentity_61 (eqOrNeExacts h j i)
  rw [matrixIdentity, valueEqZero_199 h.symm hij.symm] at h₁
  exact neg_eq_zero.1 h₁.symm
theorem theorEq (hC : IsBoxSum A D C) (hT : IsBoxSum A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := eqOrNeElim D i
  have powEqMul := eqOrNeExacts hC.1 i i
  have hTsubTsubEqMin := eqOrNeExacts_2 hT.1 i i
  rw [f, PointHyperplaneModel.h, hC.F (valueNeZero_3 i), hT.H (eventuallyGtAtTopMono i),
    ← o.symm.elimShiftEq (o.stepInProof powEqMul o.constSmul).symm hTsubTsubEqMin.symm, boxMidIdentityEq _ (A'.h i), ← o.elimShiftEq hTsubTsubEqMin powEqMul,
    o.xIdentity_4 (o.stepInProof hTsubTsubEqMin powEqMul), boxMidIdentityEq]
theorem boxCondition_10 (h : IsBoxSum X Y C) (i : SubAppZModLeComapData a b) : IsBoxSum (X.topNullCondition i) (Y.topNullCondition i) (C.topNullCondition i) :=
  ⟨(iffSetoidMatrix i).2 h.1, (congrArg i.linearMapIff h.2.1).trans (coneIdentity _ _ _ _),
    (congrArg i.linearMapIff h.2.2).trans (coneIdentity _ _ _ _)⟩
theorem nullConditionEq_4 (X : PointHyperplaneModel a) (i : SubAppZModLeComapData a b) : (X.topNullCondition i).V = i.linearMapIff X.V ∧ (X.topNullCondition i).V' = i.linearMapIff X.V' :=
  ⟨(coneIdentity _ _ _ _).symm, (coneIdentity _ _ _ _).symm⟩
theorem tsubTsubEqMinEq {d : ZModSubAppLeComapData a b} {X' : PointHyperplaneModel b} (h : d.NullCondition X X') : d.linearMapIff X.V = X'.V ∧ d.linearMapIff X.V' = X'.V' := by
  have hf := fun i => h.F (valueNeZero_3 i)
  have hh := fun i => h.H (eventuallyGtAtTopMono i)
  constructor
  · rw [V, V, f, f, f, f, hf, hf]
    exact antisymmMatrixBoundEq d.toLaxHom (by rw [X.conePairing_F_F_eq_zero]; exact (hf 0 ▸ hf 1 ▸ X'.conePairing_F_F_eq_zero).le)
  · rw [V', V', PointHyperplaneModel.h, PointHyperplaneModel.h, PointHyperplaneModel.h, PointHyperplaneModel.h, hh, hh]
    exact antisymmMatrixBoundEq d.toLaxHom (by rw [X.conePairing_H_H_eq_zero]; exact (hh 0 ▸ hh 1 ▸ X'.conePairing_H_H_eq_zero).le)
end IntermediateFieldAlgebraicClosure

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : PointHyperplaneModel a} (B : SpectralRepresentation X)
def NegZeroBoxCondition (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.ofWeight δ).IsBalancedAt i u ∧ conePairing u ((B.ofWeight δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem NegZeroBoxCondition.valueEqZero_594 (h : NegZeroBoxCondition B i u) (δ) : conePairing u ((B.ofWeight δ).h i) = 0 := by
  rw [(eqOrNeElim _ i).matrixIdentity_61 (h δ).1, (h δ).2, neg_zero]
theorem NegZeroBoxCondition.box (h : NegZeroBoxCondition B i u) (h' : NegZeroBoxCondition B i v) : NegZeroBoxCondition B i (u ⊞₂ v) := fun δ =>
  ⟨(eqOrNeElim _ i).stepInProof (h δ).1 (h' δ).1, by
    rw [matrixIdentity, (eqOrNeElim _ i).matrixIdentity_15 (h δ).1 (h' δ).1, matrixIdentity _ u, matrixIdentity _ v, (h δ).2, (h' δ).2, add_zero]⟩
theorem NegZeroBoxCondition.smul (h : NegZeroBoxCondition B i u) (t : ℝ≥0) : NegZeroBoxCondition B i (t • u) := fun δ =>
  ⟨(eqOrNeElim _ i).smulStep (h δ).1 t, by rw [matrixIdentity_4, (h δ).2, mul_zero]⟩
theorem subMembershipBox_2 (B : SpectralRepresentation X) (γ) (h : j ≠ i) : NegZeroBoxCondition B i ((B.ofWeight γ).f j) := fun δ =>
  ⟨eqOrNeExacts (B.topBoxCondition γ δ) i j, valueEqZero_155 (B.topBoxCondition γ δ) h⟩
theorem subMembershipBox (B : SpectralRepresentation X) (γ) (h : j ≠ i) : NegZeroBoxCondition B i ((B.ofWeight γ).h j) := fun δ =>
  ⟨eqOrNeExacts_2 (B.topBoxCondition γ δ) i j, valueEqZero_199 (B.topBoxCondition γ δ) h⟩
theorem subMembership_13 (B : SpectralRepresentation X) (γ γ') (h : j ≠ i) : NegZeroBoxCondition B i (B.subMembership γ γ' j) :=
  (subMembershipBox_2 B γ h).box (subMembershipBox B γ' h)
theorem NegZeroBoxCondition.subMembership (h : NegZeroBoxCondition B i u) (γ γ') :
    L2Filtration.PairingsCancelOnSteps (B.subMembership γ γ' i) (B.subMembership γ' γ i) u ∧ conePairing u (B.subMembership γ γ' i) = 0 := by
  have ge : ∀ δ δ', 0 ≤ conePairing u (B.subMembership δ δ' i) := fun δ δ' => by
    simpa only [(h δ).2, h.valueEqZero_594 δ', add_zero, SpectralRepresentation.subMembership] using matrixBound u ((B.ofWeight δ).f i) ((B.ofWeight δ').h i)
  have le := (B.subMembership_7 γ γ' i).matrixNonpos u
  exact ⟨(B.subMembership_7 γ γ' i).comapBoundHA (add_nonneg (ge _ _) (ge _ _)), by linarith [ge γ γ', ge γ' γ]⟩
theorem icoSmul (B : SpectralRepresentation X) (γ : BoundedWeight (p := p)) (i : ℕ) :
    (B.ofWeight γ.primeLogbPrime).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.ofWeight γ).h i = B.subMembership γ.logbPrimeSmul γ.smulLogbPrime i := by
  have hs := (B.smul ((p + 1) / 2) γ (γ.smul ((p + 1) / 2)) fun _ => rfl).H (eventuallyGtAtTopMono i)
  rw [PointHyperplaneModel.h, ← smulEqEq, ← hs]
  refine theorEq (D := B.ofWeight (γ.primeLogbPrime.logbPrime γ.logbPrimeSmul)) (B.add _ _ _ fun μ => ?_) (B.add _ _ _ fun μ => ?_) i
  · exact (add_tsub_cancel_of_le (tsub_le_self : γ.logbPrimeSmul.1 μ ≤ γ.primeLogbPrime.1 μ)).symm
  · change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
theorem existsReflToRingEquiv (B : SpectralRepresentation X) (γ γ') : a.smul (subgroupZMod_5 p 0 1) (B.subMembership γ γ' 1) = B.subMembership γ γ' 0 := by
  rw [SpectralRepresentation.subMembership, coneIdentityActIdentityEq, smul_F _ _ _ (valueNeZero_3 1), smul_H _ _ _ (eventuallyGtAtTopMono 1), equivIdentity_5,
    show _ ∘ₗ _ = _ from equivIdentity_15 0 1 1, Equiv.swap_apply_right, SpectralRepresentation.subMembership]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
