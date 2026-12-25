module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

theorem lamEqFinrankIdentity {a c : (MixedSampleSpace → Γ) → W.M.F} (ha : IsCenteredEquivariant a) (hc : IsCenteredEquivariant c) (flat : Le c c)
    (compl : ∀ E, IsUniformLocal E → a E ⊞₂ c E = entropyFiltration W E) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal (pairVariables E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, IsFixedByStabilizer E v → RadialMetricAction.IdealIndRenameBindData (a E') a' v) ∧
      (∀ x, IsFixedByStabilizer E' x → IsPolarToInvariants x → conePairing x (entropyFiltration W E') ≤ conePairing x (a E') + conePairing x (c E') → RadialMetricAction.IdealIndRenameBindData (a E') a' x) ∧
      ∀ b, IsFixedByStabilizer (fun ω => E ω + E' ω) b → IsPolarToInvariants b →
        conePairing b (entropyFiltration W fun ω => E ω + E' ω) ≤ conePairing b (c fun ω => E ω + E' ω) → RadialMetricAction.IdealIndRenameBindData (a E') a' b := by
  obtain ⟨Z, -, hZImpl⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity hZImpl.symm
  have u₁ := submoduleSubmoduleHA hE
  have lamSubmodule := submoduleHASubmodule hE
  have ind := indepInProof_6 hE
  have hIndepEqMono_15 := indepInProof_6 (addGt_2 hE)
  have ind₂ := indepInProof_6 (addGt_12 hE)
  have u₃ := submoduleHASubmodule (addGt_2 hE)
  have hBoxIdentity : ∀ v : W.M.F, IsFixedByStabilizer E v → B.subringInProof_3 v := fun v hvImpl =>
    (hvImpl.mono (Z' := pairVariables E E') fun _ _ e => congrArg Prod.fst e).on hB.ge
  have hLamIdentity_9 : ∀ v : W.M.F, IsFixedByStabilizer E' v → B.subringInProof_3 v := fun v hvImpl =>
    (hvImpl.mono (Z' := pairVariables E E') fun _ _ e => congrArg Prod.snd e).on hB.ge
  have hBoxIdentity_2 : ∀ v : W.M.F, IsFixedByStabilizer (fun ω => E ω + E' ω) v → B.subringInProof_3 v := fun v hvImpl =>
    (hvImpl.mono (Z' := pairVariables E E') fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e).on hB.ge
  have F₁ := submoduleMatrix_3 (W := W) u₁.1
  have F₂ := submoduleMatrix_3 (W := W) lamSubmodule.1
  have top : B.top W = entropyFiltration W E ⊞₂ entropyFiltration W E' := hB.top.trans (entropyFiltration_pair_and_orthogonal_of_indep ind).1
  have sum : a E' ⊞₂ (entropyFiltration W E ⊞₂ c E') = B.top W := by
    rw [boxMidIdentityEq (a E'), ← (distIdentity_3 ind (matrixCondition u₁.1) F₁ (hc.eqv.aevalEqU lamSubmodule) (ha.eqv.aevalEqU lamSubmodule)).2,
      boxMidIdentityEq (c E'), compl E' lamSubmodule, top]
  obtain ⟨topInProof, -, -, comapBound⟩ := aevalIdentity_5 ⟨ha.isCentered _ lamSubmodule, hLamIdentity_9 _ (ha.eqv.aevalEqU lamSubmodule)⟩
    ⟨(polynomialIffMatrixCondition ind (matrixCondition u₁.1) F₁ (hc.eqv.aevalEqU lamSubmodule)).2 (hc.isCentered _ lamSubmodule),
      (subringIsClosed B).1.box _ (hBoxIdentity _ F₁) _ (hLamIdentity_9 _ (hc.eqv.aevalEqU lamSubmodule))⟩ sum
  have par : ∀ u, B.subringInProof_3 u → conePairing u (entropyFiltration W E ⊞₂ entropyFiltration W E') ≤ conePairing u (a E') + conePairing u (entropyFiltration W E ⊞₂ c E') →
      RadialMetricAction.IdealIndRenameBindData (a E') ((entropyFiltration W E ⊞₂ c E') ⊞₂ B.existsCharZeroIsAlgClosed W) u := fun u hu h =>
    (topInProof.sEqStep u).1 ((comapBound u hu).2 (top ▸ h))
  refine ⟨_, topInProof, fun v hvImpl => par v (hBoxIdentity v hvImpl) ?_, fun x hx hN h => par x (hLamIdentity_9 x hx) ?_,
    fun b hb hN h => par b (hBoxIdentity_2 b hb) ?_⟩
  · rw [boxMidIdentityEq (entropyFiltration W E), boxMidIdentityEq (entropyFiltration W E), matrixIdentity v, matrixIdentity v, matrixIdentity v,
      matrixIdentity_167 ind.symm (matrixCondition lamSubmodule.1) F₂ F₁ hvImpl, matrixIdentity_167 ind.symm (hc.isCentered _ lamSubmodule) (hc.eqv.aevalEqU lamSubmodule) F₁ hvImpl,
      matrixEqZero_3 ind.symm (ha.isCentered _ lamSubmodule) (ha.eqv.aevalEqU lamSubmodule) hvImpl, zero_add]
  · rwa [matrixIdentity x (_ ⊞₂ _), matrixIdentity x (_ ⊞₂ _), matrixIdentity_167 ind (matrixCondition u₁.1) F₁ F₂ hx,
      matrixIdentity_167 ind (matrixCondition u₁.1) F₁ (hc.eqv.aevalEqU lamSubmodule) hx, matrixIdentity _ x, matrixIdentity _ x]
  · have zMod_8 : entropyFiltration W E ⊞₂ c E' = ((c fun ω => E ω + E' ω) ⊞₂ c E') ⊞₂ a E := by
      rw [flat E E' hE, ← compl E u₁, boxMidIdentityEq (a E), boxMidIdentityEq _ (c E'), boxMidIdentityEq _ (c E'),
        (distIdentity_3 ind.symm (hc.isCentered _ lamSubmodule) (hc.eqv.aevalEqU lamSubmodule) (hc.eqv.aevalEqU u₁) (ha.eqv.aevalEqU u₁)).2]
    have h₁ := matrixBound b ((c fun ω => E ω + E' ω) ⊞₂ c E') (a E)
    have h₂ := matrixBound b (c fun ω => E ω + E' ω) (c E')
    rw [matrixEqZero_3 hIndepEqMono_15.symm hN hb (ha.eqv.aevalEqU u₁)] at h₁
    rw [matrixEqZero_3 ind₂.symm hN hb (hc.eqv.aevalEqU lamSubmodule)] at h₂
    rw [← submoduleInProof_68 E E' hE, boxMidIdentityEq, matrixIdentity, matrixIdentity_167 ind₂ (matrixCondition lamSubmodule.1) F₂ (submoduleMatrix_3 u₃.1) hb, matrixIdentity, zMod_8,
      matrixEqZero_3 ind₂.symm hN hb (ha.eqv.aevalEqU lamSubmodule)]
    linarith

theorem addIdentity_56 {a c x b : (MixedSampleSpace → Γ) → W.M.F} (ha : IsCenteredEquivariant a) (hc : IsCenteredEquivariant c) (hx : IsCenteredEquivariant x) (hb : IsCenteredEquivariant b)
    (hxb : IsCenteredEquivariant fun E => x E ⊞₂ b E) (flat : Le c c) (eqvInProof_58 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, IsUniformLocal E → x (fun ω => -E ω) = x E) (compl : ∀ E, IsUniformLocal E → a E ⊞₂ c E = entropyFiltration W E)
    (add : ∀ E, IsUniformLocal E → conePairing (x E) (entropyFiltration W E) ≤ conePairing (x E) (a E) + conePairing (x E) (c E))
    (disjointSpan : ∀ E, IsUniformLocal E → conePairing (b E) (entropyFiltration W E) ≤ conePairing (b E) (c E)) (ϱ : ℝ≥0) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal (pairVariables E E')) :
    projFixedByStabilizer E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', topInProof, hTopFlat_3, hTopFlat, hTopFlat_2⟩ := lamEqFinrankIdentity ha hc flat compl hE
  have u₁ := submoduleSubmoduleHA hE
  have lamSubmodule := submoduleHASubmodule hE
  have hIndepEqMono_15 := indepInProof_6 (addGt_2 hE)
  have ind₂ := indepInProof_6 (addGt_12 hE)
  have u₃ := submoduleHASubmodule (addGt_2 hE)
  set S : MixedSampleSpace → Γ := fun ω => E ω + E' ω with hS
  have aIdentity_69 := (submoduleMatrixIsClosed (X := W.M.F) E').1.smul ϱ _ (ha.eqv.aevalEqU lamSubmodule)
  have split : (x E' ⊞₂ ϱ • a E') ⊞₂ (x S ⊞₂ b S) = (x E' ⊞₂ (x S ⊞₂ b S)) ⊞₂ ϱ • a E' := by
    rw [boxMidIdentityEq, (distIdentity_3 ind₂.symm (hxb.isCentered _ u₃) (hxb.eqv.aevalEqU u₃) (hx.eqv.aevalEqU lamSubmodule) aIdentity_69).2, boxMidIdentityEq _ (x E')]
  have comapBoundZeroLeOneLe : RadialMetricAction.IdealIndRenameBindData (a E') a' (x E' ⊞₂ (x S ⊞₂ b S)) := by
    rw [(distIdentity_3 ind₂ (hx.isCentered _ lamSubmodule) (hx.eqv.aevalEqU lamSubmodule) (hx.eqv.aevalEqU u₃) (hb.eqv.aevalEqU u₃)).2, boxMidIdentityEq (x E'),
      eqvInProof_58 E E' hE]
    exact RadialMetricAction.IdealIndRenameBindData.box topInProof
      (RadialMetricAction.IdealIndRenameBindData.box topInProof (hTopFlat_3 _ (hx.eqv.aevalEqU u₁)) (hTopFlat _ (hx.eqv.aevalEqU lamSubmodule) (hx.isCentered _ lamSubmodule) (add _ lamSubmodule)))
      (hTopFlat_2 _ (hb.eqv.aevalEqU u₃) (hb.isCentered _ u₃) (disjointSpan _ u₃))
  have shift : x E' ⊞₂ (x S ⊞₂ b S) = x E ⊞₂ (x S ⊞₂ b S) := by
    have := le (fun ω => -E ω) S (submoduleIndep (addGt_2 hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
    simpa only [hS, neg_add_cancel_left, neg E u₁] using this
  have cone := submoduleMatrixIsClosed (X := W.M.F) E
  rw [projFixedByStabilizer, projectionToBase_congr cone.1 cone.2 (z' := x E) fun v hvImpl => ?_]
  · exact projEqX (cone.1.projIdentitySmul cone.2) (hx.eqv.aevalEqU u₁)
  · rw [split, matrixIdentity, RadialMetricAction.IdealIndRenameBindData.matrixBound (valueEqZero_12 topInProof ϱ) (comapBoundZeroLeOneLe.stepCondition ϱ) ((hTopFlat_3 v hvImpl).stepCondition ϱ), shift,
      matrixIdentity v, matrixIdentity v, matrixEqZero_3 (indepInProof_6 hE).symm ((ha.isCentered _ lamSubmodule).smul ϱ) aIdentity_69 hvImpl, add_zero, boxMidIdentityEq,
      matrixIdentity_167 hIndepEqMono_15.symm (hxb.isCentered _ u₃) (hxb.eqv.aevalEqU u₃) (hx.eqv.aevalEqU u₁) hvImpl]

end ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
