module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ Θ : Type}

theorem equivOfBijective [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) {f : Γ → Δ} (hf : Function.Bijective f) :
    IsUniformLocal (f ∘ E) := h.comp (uniqueApplySymmApply (Equiv.ofBijective f hf))
theorem dependsOnGt (Z : MixedSampleSpace → Γ) (f : Γ → Δ) : IsDeterminedBy (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem submoduleInjective (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') := fun _ _ e => congrArg Prod.fst e
theorem submoduleInjective_2 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') := fun _ _ e => congrArg Prod.snd e
theorem setoidEqIff {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) : B.Is (f ∘ Z) := by
  rw [FamElimInrDepNilData.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem submoduleSubmoduleMatrix {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : B.Is Z) (h' : IsDeterminedBy Z' Z) : B.SetoidKerCondition Z' := by
  rw [FamElimInrDepNilData.SetoidKerCondition, ← h]
  exact fun a b e => h' a b e
theorem subringInProof_29 {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) {y : W.M.F} (hy : IsFixedByStabilizer Z y) : B.subringInProof_3 y :=
  hy.on (submoduleSubmoduleMatrix h fun _ _ e => e)

structure GeneralPositionImpl [Fintype Γ] (I : Finset MixedAlphabetIndex) (e : MixedSampleSpace → Γ) : Prop where
  valuationIdentity_2 : IsUniformLocal e
  is : (FamElimInrDepNilData.cardLeMul I).Is e

namespace GeneralPositionImpl
variable [Fintype Γ] [Fintype Δ] {I J : Finset MixedAlphabetIndex} {e : MixedSampleSpace → Γ} {w : MixedSampleSpace → Δ}
theorem mvPolynomialEqZero (h : GeneralPositionImpl I e) : DependsOn e (I : Set MixedAlphabetIndex) := dependsOnIffElimInr.2 h.is.ge
theorem pEqZero (h : GeneralPositionImpl I e) (h' : GeneralPositionImpl J w) (hd : Disjoint I J) : Indep e w := indepInProof h.mvPolynomialEqZero h'.mvPolynomialEqZero hd
theorem evalEqZero (h : GeneralPositionImpl I e) (h' : GeneralPositionImpl J w) (hd : Disjoint I J) : GeneralPositionImpl (I ∪ J) (pairVariables e w) :=
  ⟨indepIff.2 ⟨h.valuationIdentity_2, h'.valuationIdentity_2, h.pEqZero h' hd⟩, by
    rw [FamElimInrDepNilData.Is, setoidIdentity_9, h.is, h'.is]; exact (valuationBoundIdentity_3 I J).symm⟩
theorem bijectiveGtSmoothCurve (h : GeneralPositionImpl I e) {f : Γ → Δ} (hf : Function.Bijective f) : GeneralPositionImpl I (f ∘ e) :=
  ⟨equivOfBijective h.valuationIdentity_2 hf, setoidEqIff h.is hf.1⟩
theorem renamingZIdentity (h : GeneralPositionImpl I e) {y : W.M.F} (hy : IsFixedByStabilizer e y) : RenamingDisjointCondition I y := hy.renamingZIdentity h.mvPolynomialEqZero
theorem unionIdentity (h' : GeneralPositionImpl J w) (hd : Disjoint I J) : negCoordinateFiltration W I = entropyFiltration W w ⊞₂ negCoordinateFiltration W (I ∪ J) := by
  have := (arithmeticCondition_8 1 hd).topIdentity (W := W) |>.2.2
  rwa [← FamElimInrDepNilData.cardLeMul, ← FamElimInrDepNilData.cardLeMul, ← FamElimInrDepNilData.cardLeMul, oneSmulDisjointEq, oneSmulDisjointEq, h'.is.top] at this
end GeneralPositionImpl

variable [W.IsDense]
theorem elimHzEq {B : FamElimInrDepNilData} {z : MixedSampleSpace → Γ} {z' : MixedSampleSpace → Δ} (h : Indep z z') (hz : B.SetoidKerCondition z) (hz' : B.SetoidKerCondition z') :
    entropyFiltration W z ⊞₂ (entropyFiltration W z' ⊞₂ B.existsCharZeroIsAlgClosed W) = entropyFiltration W (pairVariables z z') ⊞₂ B.existsCharZeroIsAlgClosed W := by
  rw [(entropyFiltration_pair_and_orthogonal_of_indep h).1, RadialMetricAction.IdealIndRenameBindData.elimInProof (topEqZero B) (topInProof_4 ((submoduleMatrix_3 h.1).on hz)).symm
    (topInProof_4 ((submoduleMatrix_3 h.2.1).on hz')).symm]

theorem boxIdentityElimEq {B : FamElimInrDepNilData} {x y : W.M.F} (hx : B.subringInProof_3 x) (hy : B.subringInProof_3 y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.existsCharZeroIsAlgClosed W) = (x ⊞₂ θ • y) ⊞₂ θ • B.existsCharZeroIsAlgClosed W := by
  rw [boxIdentity, RadialMetricAction.IdealIndRenameBindData.elimInProof (valueEqZero_12 (topEqZero B) θ) ((topInProof_4 hx).symm.stepCondition θ)
    ((topInProof_4 ((subringIsClosed B).1.smul θ _ hy)).symm.stepCondition θ)]

variable [Fintype Γ] [AddCommGroup Γ]
structure SubmoduleSumNegDisjointData (θ : ℝ≥0) (M P : (MixedSampleSpace → Γ) → W.M.F) : Prop where
  powBoundInProof_57 : IsCenteredEquivariant M
  instProperSpaceMatrix : IsCenteredEquivariant P
  sum : ∀ e, IsUniformLocal e → P e ⊞₂ M e = θ • entropyFiltration W e
  le : Le M fun e => θ • entropyFiltration W e
  neg : ∀ e, IsUniformLocal e → M (fun ω => -e ω) = M e

def generalPosition_2 (W : GaussianGeometry K) (I : Finset MixedAlphabetIndex) (e w : MixedSampleSpace → Γ) : W.M.F :=
  entropyFiltration W (fun ω => e ω + w ω) ⊞₂ negCoordinateFiltration W I

variable {θ : ℝ≥0} {M P : (MixedSampleSpace → Γ) → W.M.F} {I J J' : Finset MixedAlphabetIndex} {e w w' : MixedSampleSpace → Γ}

omit [W.IsDense] in
theorem unionIdentity_3 (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hd : Disjoint I J) :
    (∃ B : FamElimInrDepNilData, B.Is e ∧ B.existsCharZeroIsAlgClosed W = generalPosition_2 W (I ∪ J) e w) ∧ ∃ B : FamElimInrDepNilData, B.Is w ∧ B.existsCharZeroIsAlgClosed W = generalPosition_2 W (I ∪ J) e w := by
  have g₁ := (he.evalEqZero hw hd).bijectiveGtSmoothCurve (f := fun x => (x.1, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (add_left_cancel (h₂.trans (congrArg (· + y.2) h₁.symm))))
  have g₂ := (he.evalEqZero hw hd).bijectiveGtSmoothCurve (f := fun x => (x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁)
  obtain ⟨B₁, B₂, s, b₁, b₂⟩ := FamElimInrDepNilData.fEqCoeff (E := e) (E' := fun ω => e ω + w ω) g₁.is g₁.valuationIdentity_2
  obtain ⟨B₃, B₄, s', b₃, b₄⟩ := FamElimInrDepNilData.fEqCoeff (E := w) (E' := fun ω => e ω + w ω) g₂.is g₂.valuationIdentity_2
  exact ⟨⟨B₁, b₁, by rw [s.topIdentity.2.2, b₂.top, oneSmulDisjointEq, generalPosition_2]⟩, B₃, b₃, by
    rw [s'.topIdentity.2.2, b₄.top, oneSmulDisjointEq, generalPosition_2]⟩

omit [W.IsDense] in
theorem isClosedBox (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hd : Disjoint I J) :
    RenamingDisjointCondition (I ∪ J) (generalPosition_2 W (I ∪ J) e w) := by
  have g := he.evalEqZero hw hd
  have f : IsDeterminedBy (fun ω => e ω + w ω) (pairVariables e w) := dependsOnGt (pairVariables e w) fun x => x.1 + x.2
  refine (isClosedInProof _).1.box _ (g.renamingZIdentity ((submoduleMatrix_3 (g.valuationIdentity_2.1.rootSharpMordellConjecture f)).mono f)) _ ?_
  rw [← oneSmulDisjointEq]
  exact subringIff.1 (FamElimInrDepNilData.subringTop _).2

theorem SubmoduleSumNegDisjointData.swap (h : SubmoduleSumNegDisjointData θ M P) (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • generalPosition_2 W (I ∪ J) e w = M w ⊞₂ θ • generalPosition_2 W (I ∪ J) e w := by
  have g := he.evalEqZero hw hd
  have f : IsDeterminedBy (fun ω => e ω + w ω) (pairVariables e w) := dependsOnGt (pairVariables e w) fun x => x.1 + x.2
  have u := indepIff.1 (equivOfBijective g.valuationIdentity_2 (f := fun x => (-x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : x.2 = y.2 := neg_injective h₁
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁) :
    IsUniformLocal (pairVariables (fun ω => -w ω) fun ω => e ω + w ω))
  have tiImpl := addIdentity_10 h.powBoundInProof_57.eqv h.le u.1 u.2.2 id
  have on := subringInProof_29 g.is ((submoduleMatrix_3 (W := W) u.2.1.1).mono f)
  simp only [id, neg_add_cancel_comm_assoc] at tiImpl
  rw [generalPosition_2, ← oneSmulDisjointEq, boxIdentityElimEq (subringInProof_29 g.is ((h.powBoundInProof_57.eqv.aevalEqU he.valuationIdentity_2).mono (submoduleInjective e w))) on,
    boxIdentityElimEq (subringInProof_29 g.is ((h.powBoundInProof_57.eqv.aevalEqU hw.valuationIdentity_2).mono (submoduleInjective_2 e w))) on, ← h.neg w hw.valuationIdentity_2, ← tiImpl]

theorem SubmoduleSumNegDisjointData.topInProof (h : SubmoduleSumNegDisjointData θ M P) (hw : IsUniformLocal w) {B : FamElimInrDepNilData} (hB : B.Is w) :
    (M w ⊞₂ θ • B.existsCharZeroIsAlgClosed W) ⊞₂ P w = 0 ∧ IsPolarToInvariants (M w ⊞₂ θ • B.existsCharZeroIsAlgClosed W) ∧ B.subringInProof_3 (M w ⊞₂ θ • B.existsCharZeroIsAlgClosed W) := by
  have hMonoConditionEqInl := subringInProof_29 hB (h.powBoundInProof_57.eqv.aevalEqU hw)
  have hSubGt_3 := subringInProof_29 hB (h.instProperSpaceMatrix.eqv.aevalEqU hw)
  refine ⟨?_, (matrixCondition_5 B.topInProof ⟨B.topInProof_2.1, B.subringTop.1.monoSubsetUnionLeft⟩ ⟨B.topInProof_2.2, B.subringTop.2.monoSubsetUnionLeft⟩ (h.powBoundInProof_57.isCentered w hw)
    (FamElimInrDepNilData.topInProof_3 hMonoConditionEqInl) θ).2, (subringIsClosed B).1.box _ hMonoConditionEqInl _ ((subringIsClosed B).1.smul θ _ B.subringTop.2)⟩
  rw [boxMidIdentityEq, ← RadialMetricAction.IdealIndRenameBindData.elimInProof (valueEqZero_12 (topEqZero B) θ) ((topInProof_4 hSubGt_3).symm.stepCondition θ)
    ((topInProof_4 hMonoConditionEqInl).symm.stepCondition θ), h.sum w hw, ← hB.top]
  exact valueEqZero_12 B.topInProof θ

theorem SubmoduleSumNegDisjointData.supportIdentity (h : SubmoduleSumNegDisjointData θ M P) (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hw' : GeneralPositionImpl J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (hJImpl : Disjoint J J') :
    conePairing (M e ⊞₂ θ • generalPosition_2 W (I ∪ J') e w') (M e ⊞₂ θ • generalPosition_2 W (I ∪ J) e w) = 0 ∧
      conePairing (M e ⊞₂ θ • generalPosition_2 W (I ∪ J') e w') (P w) = 0 := by
  have d₃ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', hJImpl⟩
  have hDisjointEqDisjointUnionLeft : Disjoint (I ∪ J') J := Finset.disjoint_union_left.2 ⟨hd, hJImpl.symm⟩
  constructor
  · let x : MixedSampleSpace → Γ := fun ω => e ω + w ω + w' ω
    have g : GeneralPositionImpl (I ∪ J ∪ J') (pairVariables w (pairVariables w' x)) := ((he.evalEqZero hw hd).evalEqZero hw' d₃).bijectiveGtSmoothCurve
      (f := fun y => (y.1.2, y.2, y.1.1 + y.1.2 + y.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun y => ((y.2.2 - y.2.1 - y.1, y.1), y.2.1), fun y => by simp, fun y => by simp⟩)
    obtain ⟨torZMod, impMulDivCan, submoduleInProof_59⟩ := indepIff.1 g.valuationIdentity_2
    obtain ⟨B₁, B₂, s, b₁, b₂⟩ := FamElimInrDepNilData.fEqCoeff g.is g.valuationIdentity_2
    obtain ⟨B₃, B₄, s', b₃, b₄⟩ := FamElimInrDepNilData.fEqCoeff b₂ impMulDivCan
    have submoduleInProof_37 := submoduleInjective w (pairVariables w' x)
    have fw' : IsDeterminedBy w' (pairVariables w (pairVariables w' x)) := dependsOnGt (pairVariables w (pairVariables w' x)) fun y => y.2.1
    have fx : IsDeterminedBy x (pairVariables w (pairVariables w' x)) := dependsOnGt (pairVariables w (pairVariables w' x)) fun y => y.2.2
    have subMembership : ∀ {J J' : Finset MixedAlphabetIndex} {w w' : MixedSampleSpace → Γ}, GeneralPositionImpl J w → GeneralPositionImpl J' w' → Disjoint I J → Disjoint (I ∪ J) J' →
        generalPosition_2 W (I ∪ J) e w = entropyFiltration W (pairVariables (fun ω => e ω + w ω + w' ω) w') ⊞₂ negCoordinateFiltration W (I ∪ J ∪ J') := by
      intro J J' w w' hw hw' hd d₃
      have g := (he.evalEqZero hw hd).evalEqZero hw' d₃
      have f : IsDeterminedBy (fun ω => e ω + w ω) (pairVariables e w) := dependsOnGt (pairVariables e w) fun x => x.1 + x.2
      rw [generalPosition_2, hw'.unionIdentity d₃, ← oneSmulDisjointEq, elimHzEq (((he.evalEqZero hw hd).pEqZero hw' d₃).mono f fun _ _ e => e)
        (submoduleSubmoduleMatrix g.is fun a b e => f a b (submoduleInjective _ _ a b e)) (submoduleSubmoduleMatrix g.is (submoduleInjective_2 _ _))]
      congr 1
      refine leAntisymmSetoidBoundEq (fun a b h => ?_) fun a b h => ?_ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      · exact Prod.ext (add_right_cancel (h₁.trans (congrArg _ h₂.symm))) h₂
      · exact Prod.ext (congrArg₂ (· + ·) h₁ h₂) h₂
    have n₁ : B₁.existsCharZeroIsAlgClosed W = generalPosition_2 W (I ∪ J) e w := by
      rw [s.topIdentity.2.2, b₂.top, oneSmulDisjointEq, subMembership hw hw' hd d₃]
      congr 1
      exact leAntisymmSetoidBoundEq (dependsOnGt _ Prod.swap) (dependsOnGt _ Prod.swap)
    have n₃ : B₃.existsCharZeroIsAlgClosed W = generalPosition_2 W (I ∪ J') e w' := by
      rw [s'.topIdentity.2.2, b₄.top, s.symm.topIdentity.2.2, b₁.top,
        elimHzEq (submoduleInProof_59.symm.mono (submoduleInjective_2 w' x) fun _ _ e => e) (submoduleSubmoduleMatrix g.is fx) (submoduleSubmoduleMatrix g.is submoduleInProof_37),
        subMembership hw' hw hd' hDisjointEqDisjointUnionLeft, oneSmulDisjointEq, Finset.union_right_comm]
      simp only [x, add_right_comm]
    rw [h.swap he hw hd, h.swap he hw' hd', ← n₁, ← n₃, matrixIdentity]
    exact matrixEqZero_8 (h.topInProof torZMod b₁).2.1 (h.topInProof torZMod b₁).2.2 (s.subringIffSubmoduleMatrix (s'.on (h.topInProof hw'.valuationIdentity_2 b₃).2.2))
  · rw [matrixIdentity]
    exact matrixEqZero_6 hDisjointEqDisjointUnionLeft.symm (h.instProperSpaceMatrix.isCentered w hw.valuationIdentity_2) (hw.renamingZIdentity (h.instProperSpaceMatrix.eqv.aevalEqU hw.valuationIdentity_2))
      ((isClosedInProof _).1.box _ ((he.renamingZIdentity (h.powBoundInProof_57.eqv.aevalEqU he.valuationIdentity_2)).mono Finset.subset_union_left) _
        ((isClosedInProof _).1.smul θ _ (isClosedBox he hw' hd')))

theorem SubmoduleSumNegDisjointData.grpOver (h : SubmoduleSumNegDisjointData θ M P) (he : GeneralPositionImpl I e) {J : ℕ → Finset MixedAlphabetIndex} {w : ℕ → MixedSampleSpace → Γ}
    (hw : ∀ i, GeneralPositionImpl (J i) (w i)) (hd : ∀ i, Disjoint I (J i)) (hJImpl : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : IsFixedByStabilizer e ξ) (hip : θ * conePairing ξ (entropyFiltration W e) ≤ conePairing ξ (M e)) (n : ℕ) :
    radius (grpOver (fun i => (ξ ⊞₂ M e) ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i)) n) ^ 2 ≤ radius ξ ^ 2 + radius (P e) ^ 2 / (n + 1) ∧
      dist (grpOver (fun i => (ξ ⊞₂ M e) ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤ radius (P e) ^ 2 / (n + 1) := by
  have par : ∀ i {y : W.M.F}, IsFixedByStabilizer e y → RadialMetricAction.IdealIndRenameBindData (generalPosition_2 W (I ∪ J i) e (w i)) (entropyFiltration W e) y ∧
      generalPosition_2 W (I ∪ J i) e (w i) ⊞₂ entropyFiltration W e = 0 := fun i y hy => by
    obtain ⟨B, hB, n⟩ := (unionIdentity_3 (W := W) he (hw i) (hd i)).1
    rw [← n, ← hB.top]
    exact ⟨(topInProof_4 (subringInProof_29 hB hy)).symm, topEqZero B⟩
  have topInProof : ∀ i, (M e ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, n⟩ := (unionIdentity_3 (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← n]
    exact (h.topInProof (hw i).valuationIdentity_2 hB).1
  have assoc : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i) = ξ ⊞₂ (M e ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i)) :=
    fun i => RadialMetricAction.IdealIndRenameBindData.elimInProof (valueEqZero_12 (par i hξ).2 θ) ((par i hξ).1.stepCondition θ)
      ((par i (h.powBoundInProof_57.eqv.aevalEqU he.valuationIdentity_2)).1.stepCondition θ)
  simp only [assoc]
  refine grpOverLeDist topInProof (fun i => ?_) (fun i i' hi => h.supportIdentity he (hw i) (hw i') (hd i) (hd i') (hJImpl i i' hi.symm))
    (fun i => ?_) n
  · have h₁ : conePairing ξ (P (w i)) = 0 := by
      rw [matrixIdentity]
      exact matrixEqZero_3 ((hw i).pEqZero he (hd i).symm) (h.instProperSpaceMatrix.isCentered _ (hw i).valuationIdentity_2) (h.instProperSpaceMatrix.eqv.aevalEqU (hw i).valuationIdentity_2) hξ
    have h₂ := matrixNonpos_2 (topInProof i) ξ
    have h₃ := matrixBound ξ (M e) (θ • generalPosition_2 W (I ∪ J i) e (w i))
    have h₄ : _ + _ = _ := (par i hξ).1
    rw [matrixIdentity_2] at h₃
    exact ⟨le_antisymm (by linarith) (by nlinarith), h₁⟩
  · obtain ⟨g, hg⟩ := conj' he.valuationIdentity_2.1 (hw i).valuationIdentity_2.1 fun c => (he.valuationIdentity_2.2 c).trans ((hw i).valuationIdentity_2.2 c).symm
    rw [← (matrixIdentity_21 (topInProof i)).1, ← hg, ← h.instProperSpaceMatrix.eqv g e he.valuationIdentity_2, ← matrixEqPow, matrixIdentity_11, matrixEqPow]

end ArithmeticProofFramework.ResidueGeometry.LevelLift
