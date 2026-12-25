module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TsubTsubEqMinTsubAddMin
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SigTail

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel PerfectRingInfiniteTheory

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {Y G W Y₁ Y₂ : PointHyperplaneModel a} {Φ : ZModTailDistSigData Y 0}

theorem sigIdentity_3 {ε : ℝ} (h : Y₁ = Y₂) (Φ : ZModTailDistSigData Y₁ ε) : ∃ Ψ : ZModTailDistSigData Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.fromBlocksIdentity = Φ.fromBlocksIdentity := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem sumMatrix {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hn : Y.IsBalancedAt 0 n) (hn' : Y.IsBalancedAt 0 n')
    (hs : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (Y.F (pointVector s))) (h₁ : Φ.ElimInrCondition_2 0 n) (h₂ : Φ.ElimInrCondition_2 0 n') : L2Filtration.PairingsCancelOnSteps n n' Φ.H₀ := by
  have sum : ∑ s, conePairing (Y.F (pointVector s)) n + ∑ s, conePairing (Y.F (pointVector s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => h.evalIffAeval (hs s)
  exact h.comapBoundHA (by linarith [h₁ hn, h₂ hn'])
theorem sumMatrixInl (hc : Compatible G Y) (h₁ : Φ.ElimInrCondition_2 0 (G.f 2)) (h₂ : Φ.ElimInrCondition_2 0 (G.h 2)) : G.IsBalancedAt 2 Φ.H₀ :=
  sumMatrix (eqOrNeElim G 2) (eqOrNeExacts hc 0 2) (eqOrNeExacts_2 hc 0 2)
    (fun s => hc.symm.impTopSmulEq (eventuallyGtAtTopMono 2) (by simp) (valueNeZero_5 s) (.inl (by
      induction s using OnePoint.rec <;> simp [pointVector]))) h₁ h₂
theorem sumMatrixStep (hc : Compatible G Y) (h₁ : Φ.ElimInrCondition_2 0 G.V) (h₂ : Φ.ElimInrCondition_2 0 G.V') : L2Filtration.PairingsCancelOnSteps G.V G.V' Φ.H₀ :=
  sumMatrix G.zeroNeOneSub ((eqOrNeElim Y 0).stepInProof (eqOrNeExacts hc 0 0) (eqOrNeExacts hc 0 1))
    ((eqOrNeElim Y 0).stepInProof (eqOrNeExacts_2 hc 0 0) (eqOrNeExacts_2 hc 0 1)) (fun s => (hc.symm.setoidInProof_5 s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem matrixBoundMatrix {z : M.F} (h₀ : G.IsBalancedAt 0 z) (hV : L2Filtration.PairingsCancelOnSteps G.V G.V' z) : G.IsBalancedAt 1 z := by
  have o := eqOrNeElim G 0
  have h₁ := o.matrixBound (eqOrNeExacts G.topConstSmul 0 1) h₀
  have h₂ := o.symm.matrixBound (eqOrNeExacts_2 G.topConstSmul 0 1).symm h₀.symm
  have h₃ : conePairing z G.V + conePairing z G.V' = 0 := G.zeroNeOneSub.evalIffAeval hV
  rw [V, V', boxMidIdentityEq, boxMidIdentityEq (G.h 0), h₁, h₂] at h₃
  exact (eqOrNeElim G 1).comapBoundHA (by linarith [o.matrixIdentity_61 h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem valueNonpos_11 {i : ℕ} {z : M.F} (h : G.IsBalancedAt i z) : polynomialMvPolynomial_2 (G.f i) (G.h i) z ≤ 0 :=
  (neg_eq_zero.2 ((eqOrNeElim G i).evalIffAeval h)).le

theorem powBoundInProof_319 [IsAlgClosed K] (hM : M.mass = 1) (h₁ : IsBoxSum Y W Y₁) (h₂ : IsBoxSum W Y₂ Y)
    (v₁ : Φ.elimInr 0 Y₁) (v₂ : Φ.elimInr 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * polynomialMvPolynomial_2 (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * radius (W.f 0)) ^ 2 := by
  have o := eqOrNeElim Y 0
  have cW := h₁.1.symm
  have e₂ : Y₂.f 0 ⊞₂ Y.h 0 = W.h 0 := by rw [h₂.differentiableGtEval.1, boxMidIdentityEq (Y.f 0), o.xIdentity_4 (eqOrNeExacts_2 cW 0 0)]
  have w₁ := v₁ (eqOrNeExacts (h₁.topBoxCondition Y.topConstSmul cW) 0 0)
  have w₂ := v₂ (eqOrNeExacts (h₂.topBoxCondition_2 cW Y.topConstSmul) 0 0)
  have n₁ : radius (Y₁.f 0) ^ 2 = _ := h₁.2.1 ▸ powEqMatrix (Y.f 0) (W.f 0)
  have n₂ : radius (Y₂.f 0) ^ 2 = _ := h₂.differentiableGtEval.1 ▸ powEqMatrix (Y.f 0) (W.h 0)
  rw [(eqOrNeElim W 0).matrixIdentity_61 (eqOrNeExacts h₁.1 0 0), (eqOrNeElim W 0).addMonoidAlgebraEqSupport] at n₂
  rw [← h₁.differentiableGtEval.1, redIdentity_5 hM, redIdentity_5 hM, n₁] at w₁
  rw [e₂, redIdentity_5 hM, redIdentity_5 hM, n₂, (eqOrNeElim W 0).addMonoidAlgebraEqSupport] at w₂
  rw [polynomialMvPolynomial_2]
  nlinarith [sq_nonneg (((p : ℝ) + 1) * radius (W.f 0))]

theorem cNonpos {u : ℝ≥0 → ℝ} {c D : ℝ} (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ≥0 => -c + ε * D) (𝓝[>] 0) (𝓝 (-c + (0 : ℝ≥0) * D)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) _) nhdsWithin_le_nhds
  have le := le_of_tendsto_of_tendsto hu lim (by
    filter_upwards [h, self_mem_nhdsWithin] with ε h₁ h₂
    have h₃ : (0 : ℝ) < ε := h₂
    rw [div_le_iff₀ h₃]
    linarith)
  simpa using le

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
