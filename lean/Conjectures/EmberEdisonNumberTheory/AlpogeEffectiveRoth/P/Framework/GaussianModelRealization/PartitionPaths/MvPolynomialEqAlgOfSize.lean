module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.Renaming
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable {Γ Δ Θ : Type}

namespace ExportDependsOnTheory
theorem setoidIff {J : Finset MixedAlphabetIndex} {E : MixedSampleSpace → Γ} : (FamElimInrDepNilData.cardLeMul J).Is E ↔ Setoid.ker E = coordinatePartition J := Iff.rfl

theorem dependsOnInProof_2 {J : Finset MixedAlphabetIndex} {E : MixedSampleSpace → Γ} (h : (FamElimInrDepNilData.cardLeMul J).Is E) : DependsOn E (J : Set MixedAlphabetIndex) :=
  dependsOnIffElimInr.2 (setoidIff.1 h).ge

theorem injInjective [Fintype Γ] {J : Finset MixedAlphabetIndex} {E : MixedSampleSpace → Γ} (h : (FamElimInrDepNilData.cardLeMul J).Is E)
    (card : Fintype.card (SizeCarrier_2 J) = Fintype.card Γ) : IsUniformLocal E := by
  have inj : Function.Injective fun x => E (extendByZero J x) := fun x y e => by
    have : coordinatePartition J (extendByZero J x) (extendByZero J y) := (setoidIff.1 h).le e
    exact (submoduleSizeEqX J x).symm.trans (Eq.trans this (submoduleSizeEqX J y))
  have := submoduleIndep (submoduleSize_4 J) (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))
  simpa only [Equiv.ofBijective_apply, submoduleSizeIdentity (dependsOnInProof_2 h)] using this

theorem cardEqQ {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (SizeCarrier_2 {coordIndex q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {coordIndex q l} fun n => Fintype.card (Fin (CoordinateAlphabet.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq

theorem disjointEqQ (I : Finset MixedAlphabetIndex) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset MixedAlphabetIndex, Disjoint I J ∧ Fintype.card (SizeCarrier_2 J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{coordIndex q l}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem Prod.snd h),
    cardEqQ hq l⟩
end ExportDependsOnTheory

theorem finsuppIdentity (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset MixedAlphabetIndex) :
    ∃ (E : MixedSampleSpace → Γ) (J : Finset MixedAlphabetIndex), Disjoint I J ∧ IsUniformLocal E ∧ (FamElimInrDepNilData.cardLeMul J).Is E := by
  obtain ⟨J, hd, card⟩ := ExportDependsOnTheory.disjointEqQ I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨fun ω => e (submoduleSize J ω), J, hd, ExportDependsOnTheory.submoduleIndep (submoduleSize_4 J) e, Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem isRatLeSqrt (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : MixedSampleSpace → Δ} (h : Loc Z) :
    ∃ E : MixedSampleSpace → Γ, IsUniformLocal E ∧ Indep E Z :=
  let ⟨I, hI⟩ := h
  let ⟨E, _, hd, hE, hJImpl⟩ := finsuppIdentity Γ I
  ⟨E, hE, indepInProof (ExportDependsOnTheory.dependsOnInProof_2 hJImpl) hI hd.symm⟩

namespace ExportDependsOnTheory
theorem mulIdentity_570 {X : Type} [Fintype X] (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x : {x // p x} => q x) * ContinuousDifferentiableCondition.degreeOfEqMinpoly p = ContinuousDifferentiableCondition.degreeOfEqMinpoly fun x => q x ∧ p x := by
  classical
  have pos : (Fintype.card {x // p x} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [← Fintype.card_subtype p, div_mul_div_cancel₀ pos]
  congr 2
  exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [x.2] using hx) (fun _ _ _ _ => Subtype.ext)
    fun x hx => by simpa [and_comm] using hx

theorem disjointIdentity {Z' : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset MixedAlphabetIndex) :
    ∃ (φ : Set.range E → MixedSampleSpace → Δ) (J : Finset MixedAlphabetIndex), Disjoint I J ∧ (∀ e, DependsOn (φ e) (J : Set MixedAlphabetIndex)) ∧
      ∀ e z, eventProbability (fun ω => φ e ω = z) * eventProbability (fun ω => E ω = e) = eventProbability fun ω => Z' ω = z ∧ E ω = e := by
  classical
  obtain ⟨K, hK', hK⟩ := existsDependsOn h' hE
  have := hE.finiteDimensionalFieldRange.fintype
  let fib : Set.range E → Type := fun e => {x : SizeCarrier_2 K // E (extendByZero K x) = e}
  have : ∀ e, Nonempty (fib e) := fun ⟨_, ω, e⟩ => ⟨⟨submoduleSize K ω, (submoduleSizeIdentity hK ω).trans e⟩⟩
  obtain ⟨T, J, hd, hT, hJImpl⟩ := finsuppIdentity (∀ e, fib e) I
  refine ⟨fun e ω => Z' (extendByZero K (T ω e).1), J, hd,
    fun e => dependsOnInProof_3 (dependsOnInProof_2 hJImpl) (dependsOnGt T fun t => Z' (extendByZero K (t e).1)), fun e z => ?_⟩
  rw [filterIdentityUnivGt ((iffCardSubmoduleIndep (E := fun e ω => T ω e)).1 hT |>.1 e) fun x => Z' (extendByZero K x.1) = z,
    submoduleSizeUnivEq (dependsOnInProof_3 hK (dependsOnGt E (· = e.1))),
    submoduleSizeUnivEq (I := K) fun ω ω' eq => congrArg₂ (fun a b => a = z ∧ b = e.1) (hK' eq) (hK eq)]
  exact mulIdentity_570 (fun x => E (extendByZero K x) = e) fun x => Z' (extendByZero K x) = z
end ExportDependsOnTheory

theorem ConditionallyIndependent.algebraicNumbersEqConj {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h : ConditionallyIndependent Z Z' E) (hE : IsDeterminedBy E Z)
    {I : Finset MixedAlphabetIndex} (hI : DependsOn Z (I : Set MixedAlphabetIndex)) : ∃ (g : mixedRenamingGroup) (I₁ : Finset MixedAlphabetIndex), Disjoint I I₁ ∧
      moveVar g Z = Z ∧ IsDeterminedBy (moveVar g Z') (pairVariables E (submoduleSize I₁)) := by
  obtain ⟨hZImpl, hZ', hNormLeMul, cond⟩ := h
  obtain ⟨φ, J, hd, dep, law⟩ := ExportDependsOnTheory.disjointIdentity hZ' hNormLeMul I
  let Y : MixedSampleSpace → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : IsDeterminedBy Y (pairVariables E (submoduleSize J)) := fun ω ω' e => by
    have e₁ : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst e)
    simp only [Y, e₁]
    exact dep _ (ElimCondition.valuationBoundIff.1 (congrArg Prod.snd e))
  have statement_eq_proof_type : SameLaw (pairVariables Z Z') (pairVariables Z Y) := fun ⟨c, z⟩ => by
    simp only [Prod.mk.injEq]
    by_cases hc : ∃ dimInProof_29, Z dimInProof_29 = c
    swap
    · rw [ExportDependsOnTheory.valueEqZero_26 fun ω hω => hc ⟨ω, hω.1⟩, ExportDependsOnTheory.valueEqZero_26 fun ω hω => hc ⟨ω, hω.1⟩]
    obtain ⟨dimInProof_29, rfl⟩ := hc
    have e₁ : eventProbability (fun ω => Z ω = Z dimInProof_29 ∧ Z' ω = z) = eventProbability fun ω => Z ω = Z dimInProof_29 ∧ Z' ω = z ∧ E ω = E dimInProof_29 :=
      ExportDependsOnTheory.propextSubmoduleEq fun ω => and_congr_right fun e => (and_iff_left (hE _ _ e)).symm
    have e₂ : eventProbability (fun ω => Z ω = Z dimInProof_29 ∧ E ω = E dimInProof_29) = eventProbability fun ω => Z ω = Z dimInProof_29 :=
      ExportDependsOnTheory.propextSubmoduleEq fun ω => and_iff_left_of_imp (hE _ _)
    have e₃ : eventProbability (fun ω => Z ω = Z dimInProof_29 ∧ Y ω = z) = eventProbability fun ω => Z ω = Z dimInProof_29 ∧ φ ⟨E dimInProof_29, dimInProof_29, rfl⟩ ω = z :=
      ExportDependsOnTheory.propextSubmoduleEq fun ω => and_congr_right fun e => by
        have : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E dimInProof_29, dimInProof_29, rfl⟩ := Subtype.ext (hE _ _ e)
        simp only [Y, this]
    refine mul_right_cancel₀ (ExportDependsOnTheory.valuePos_22 (A := fun ω => E ω = E dimInProof_29) (hNormLeMul.comp (· = E dimInProof_29)) rfl).ne' ?_
    rw [e₁, cond, e₂, e₃, (indepInProof hI (dep _) hd).2.2, mul_assoc, law]
  obtain ⟨g, hg, hg'⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (hZImpl.evalEqZero hZ') (hZImpl.evalEqZero ((hNormLeMul.evalEqZero (ExportDependsOnTheory.locSubmoduleSize J)).rootSharpMordellConjecture hY)) statement_eq_proof_type
  exact ⟨g, J, hd, hg, hg' ▸ hY⟩

namespace ExportDependsOnTheory
theorem moveLoc {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) (g : mixedRenamingGroup) : (B.move g).Is (moveVar g Z) :=
  congrArg (SamplePartition.move g.1) h
theorem moveLoc_2 {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.SetoidKerCondition Z) (g : mixedRenamingGroup) : (B.move g).SetoidKerCondition (moveVar g Z) :=
  ElimCondition.monotoneElimInr g.1 h
theorem moveLoc_3 {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.LocSetoidCondition Z) (g : mixedRenamingGroup) : (B.move g).LocSetoidCondition (moveVar g Z) :=
  ⟨h.1.locInProof g, ElimCondition.monotoneElimInr g.1 h.2⟩
theorem moveIdentity_10 (B : FamElimInrDepNilData) : B.move B.g⁻¹ = FamElimInrDepNilData.cardLeMul B.I := by
  rw [FamElimInrDepNilData.move, inv_mul_cancel, FamElimInrDepNilData.cardLeMul]

theorem elimConditionDisjointRight {I J : Finset MixedAlphabetIndex} (hd : Disjoint I J) {Z : MixedSampleSpace → Γ} (h : DependsOn Z (J : Set MixedAlphabetIndex)) :
    (FamElimInrDepNilData.cardLeMul I).LocSetoidCondition Z :=
  ⟨⟨J, h⟩, fun _ _ e => h fun n hn => ElimCondition.iffElimCondition.1 e n (Finset.disjoint_right.1 hd hn)⟩

theorem valuationBoundIdentity_29 {I J : Finset MixedAlphabetIndex} (hd : Disjoint I J) : outsidePartition I = coordinatePartition J ⊓ outsidePartition (I ∪ J) := by
  refine le_antisymm (le_inf ?_ (ElimCondition.hnLeInProof Finset.subset_union_left)) ?_
  · exact fun _ _ e => ElimCondition.valuationBoundIff.2 fun n hn => ElimCondition.iffElimCondition.1 e n (Finset.disjoint_right.1 hd hn)
  · rw [← Finset.union_sdiff_cancel_left hd]
    simpa using ElimCondition.hnMemSdiffLe (I := I) (I' := I ∪ J)

theorem locEqMove [Fintype Γ] {I J : Finset MixedAlphabetIndex} (hd : Disjoint I J) {X Y : MixedSampleSpace → Γ}
    (hX : (FamElimInrDepNilData.cardLeMul I).Is X) (hY : (FamElimInrDepNilData.cardLeMul J).Is Y) (eqvInProof_51 : IsUniformLocal X) (setoidInProof_20 : IsUniformLocal Y) :
    ∃ g : mixedRenamingGroup, moveVar g Y = X ∧ (outsidePartition J).move g.1 = outsidePartition I := by
  have dX := dependsOnInProof_2 hX
  have detLaw := dependsOnInProof_2 hY
  have ind := indepInProof dX detLaw hd
  obtain ⟨g, supportEqAlgebraMap, hg⟩ := conj (Finset.union_comm J I ▸ dependsOnInProof detLaw dX) (dependsOnInProof dX detLaw)
    (extIffHE ind.symm ind (bothInProof setoidInProof_20 eqvInProof_51) (bothInProof eqvInProof_51 setoidInProof_20))
  have hXY : moveVar g X = Y := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), ?_⟩
  rw [valuationBoundIdentity_29 hd.symm, SamplePartition.moveIdentity_7, Finset.union_comm J I, supportEqAlgebraMap.valuationBoundIdentity.2, ← setoidIff.1 hX, ← setoidEqElimInr, hXY,
    setoidIff.1 hY, ← valuationBoundIdentity_29 hd]

theorem locEqMove_2 [Fintype Γ] {B B' : FamElimInrDepNilData} {X Y : MixedSampleSpace → Γ} (hX : B.Is X) (hY : B'.Is Y) (eqvInProof_51 : IsUniformLocal X)
    (setoidInProof_20 : IsUniformLocal Y) : ∃ g : mixedRenamingGroup, moveVar g Y = X ∧ (B'.move g).evalEqFderiv = B.evalEqFderiv := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, J, hd, subInProof_14, hE⟩ := finsuppIdentity Γ (B.I ∪ B'.I)
  rw [Finset.disjoint_union_left] at hd
  obtain ⟨g, hg, cg⟩ := locEqMove hd.1 (moveIdentity_10 B ▸ moveLoc hX B.g⁻¹) hE (eqvInProof_51.locInProof _) subInProof_14
  obtain ⟨k, hk, matrixInProof_23⟩ := locEqMove hd.2.symm hE (moveIdentity_10 B' ▸ moveLoc hY B'.g⁻¹) subInProof_14 (setoidInProof_20.locInProof _)
  refine ⟨B.g * (g * (k * B'.g⁻¹)), ?_, ?_⟩
  · rw [locIdentity_4, locIdentity_4, locIdentity_4, hk, hg, zIdentity_4]
  · change SamplePartition.move B.g.1 (SamplePartition.move g.1 (SamplePartition.move k.1 (B'.move B'.g⁻¹).evalEqFderiv)) = _
    rw [moveIdentity_10]
    exact congrArg (SamplePartition.move B.g.1) ((congrArg (SamplePartition.move g.1) matrixInProof_23).trans cg)

theorem valuationBoundIdentity_3 (I J : Finset MixedAlphabetIndex) : coordinatePartition (I ∪ J) = coordinatePartition I ⊓ coordinatePartition J :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, ElimCondition.valuationBoundIff, Finset.forall_mem_union]
end ExportDependsOnTheory

theorem Indep.rangeIdentity {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') : ∃ B : FamElimInrDepNilData, B.SetoidKerCondition Z ∧ B.LocSetoidCondition Z' := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨k, J, hd, hJImpl⟩ := ExportDependsOnTheory.existsDisjointDependsOn h.2.1 I
  have ind := indepInProof hI hJImpl hd
  obtain ⟨g, hg, hg'⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (ind.1.evalEqZero ind.2.1) (h.1.evalEqZero h.2.1)
    (ExportDependsOnTheory.extIffHE ind h (fun _ => rfl) (ExportDependsOnTheory.locInProof_6 h.2.1 k))
  have on : (FamElimInrDepNilData.cardLeMul I).SetoidKerCondition Z := dependsOnIffElimInr.1 hI
  exact ⟨(FamElimInrDepNilData.cardLeMul I).move g, hg ▸ ExportDependsOnTheory.moveLoc_2 on g, hg' ▸ ExportDependsOnTheory.moveLoc_3 (ExportDependsOnTheory.elimConditionDisjointRight hd hJImpl) g⟩

theorem IsUniformLocal.rangeIdentity [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z) :
    ∃ B : FamElimInrDepNilData, B.Is E ∧ B.LocSetoidCondition Z := by
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, hJImpl⟩ := finsuppIdentity Γ I
  have ind := indepInProof (ExportDependsOnTheory.dependsOnInProof_2 hJImpl) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (ind.1.evalEqZero ind.2.1) (h.1.evalEqZero h.2.1)
    (ExportDependsOnTheory.extIffHE ind h (ExportDependsOnTheory.bothInProof u₀ hE) fun _ => rfl)
  exact ⟨(FamElimInrDepNilData.cardLeMul J).move g, hg ▸ ExportDependsOnTheory.moveLoc hJImpl g, hg' ▸ ExportDependsOnTheory.moveLoc_3 (ExportDependsOnTheory.elimConditionDisjointRight hd.symm hI) g⟩

theorem FamElimInrDepNilData.fEqCoeff [Fintype Γ] [Fintype Δ] {B : FamElimInrDepNilData} {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : B.Is (pairVariables E E'))
    (hu : IsUniformLocal (pairVariables E E')) : ∃ B₁ B₂, B.ArithmeticCondition B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, setoidInProof_20, hY⟩ := finsuppIdentity Γ ∅
  obtain ⟨Y', J', hd, hHYFinsuppIdentity, hY'⟩ := finsuppIdentity Δ J
  have hUnionEqBy_2 : (FamElimInrDepNilData.cardLeMul (J ∪ J')).Is (pairVariables Y Y') := by
    rw [ExportDependsOnTheory.setoidIff, ExportDependsOnTheory.valuationBoundIdentity_3, ← ExportDependsOnTheory.setoidIff.1 hY, ← ExportDependsOnTheory.setoidIff.1 hY']
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, evalEqFderiv⟩ := ExportDependsOnTheory.locEqMove_2 h hUnionEqBy_2 hu
    (indepIff.2 ⟨setoidInProof_20, hHYFinsuppIdentity, indepInProof (ExportDependsOnTheory.dependsOnInProof_2 hY) (ExportDependsOnTheory.dependsOnInProof_2 hY') hd⟩)
  have e : moveVar g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e' : moveVar g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ ExportDependsOnTheory.moveLoc hUnionEqBy_2 g), evalEqFderiv.symm⟩,
    e ▸ ExportDependsOnTheory.moveLoc hY g, e' ▸ ExportDependsOnTheory.moveLoc hY' g⟩

theorem FamElimInrDepNilData.Is.detLog {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) : Loc Z :=
  ((ExportDependsOnTheory.locSubmoduleSize B.I).locInProof B.g).rootSharpMordellConjecture fun _ _ e => Eq.ge h e

theorem coordInProof {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (FamElimInrDepNilData.cardLeMul {coordIndex q l}).Is (coordVar q l) := by
  have lt : ∀ ω : MixedSampleSpace, (ω (coordIndex q l) : ℕ) < q := fun ω => (ω (coordIndex q l)).2.trans_eq (Nat.sub_add_cancel hq)
  refine ExportDependsOnTheory.setoidIff.2 (Setoid.ext fun ω ω' => ?_)
  rw [ElimCondition.valuationBoundIff, Setoid.ker_def, coordVar, coordVar, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
    Nat.mod_eq_of_lt (lt ω'), Fin.val_inj]
  simp

theorem coordGt {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsUniformLocal fun ω α => coordVar q (i α) ω :=
  iffCardSubmoduleIndep.2 ⟨fun _ => ExportDependsOnTheory.injInjective (coordInProof hq _) ((ExportDependsOnTheory.cardEqQ hq _).trans (ZMod.card q).symm),
    ExportDependsOnTheory.keyInductionOn (fun α => ExportDependsOnTheory.dependsOnInProof_2 (coordInProof hq (i α))) fun _ _ ne =>
      Finset.disjoint_singleton.2 fun e => ne (i.injective (congrArg Prod.snd e))⟩

theorem FamElimInrDepNilData.mvPolynomialEqAlgOfSize {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {B : FamElimInrDepNilData}
    {E : σ → MixedSampleSpace → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : IsUniformLocal fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : mixedRenamingGroup, (∀ α, moveVar g (coordVar q (i α)) = E α) ∧
      (FamElimInrDepNilData.mk g (Finset.univ.image fun α => coordIndex q (i α))).evalEqFderiv = B.evalEqFderiv := by
  have names : (FamElimInrDepNilData.cardLeMul (Finset.univ.image fun α => coordIndex q (i α))).Is fun ω α => coordVar q (i α) ω := by
    refine ExportDependsOnTheory.setoidIff.2 (Setoid.ext fun ω ω' => ?_)
    rw [ElimCondition.valuationBoundIff, Finset.forall_mem_image, Setoid.ker_def, funext_iff]
    refine forall_congr' fun α => ?_
    have := Setoid.ext_iff.1 (ExportDependsOnTheory.setoidIff.1 (coordInProof hq (i α))) ω ω'
    rw [ElimCondition.valuationBoundIff] at this
    simpa using this
  obtain ⟨g, hg, evalEqFderiv⟩ := ExportDependsOnTheory.locEqMove_2 hB names hE (coordGt hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, evalEqFderiv⟩

end ArithmeticProofFramework.ResidueGeometry
