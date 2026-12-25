module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.ExistsOutPrime
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.VolumeIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticAction
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ExistsLimSig
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}

namespace MatrixMvPolynomialMatrixZeroLocus
variable (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ)
theorem subLeS : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.subInProof_3 (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.MeasurableSetCellCondition S ↔ ∀ E, MeasurableSet E → Sub.subInProof_3 (X.e E) S ≤ S := (submoduleSystemLeS X.C).choose_spec
theorem diffSdiffSubsetLe (P : IdealIndRenameBindData) : X.submoduleMatrix_5 P ≤ X.M P :=
  X.C.cellBound (P.measurableSetSubring.diff P.measurableSetSubring_2) P.measurableSetSubring
    (Filter.Eventually.of_forall fun _ hx => hx.1)
abbrev FlipCondition (P : IdealIndRenameBindData) : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p) := Ω.relDistinctSubmoduleSystem (X.submoduleMatrix_5 P) (X.M P) (X.diffSdiffSubsetLe P)
abbrev algebraicIndependentEqZero (P : IdealIndRenameBindData) (S : Ω.Sub Unit) : (X.FlipCondition P).Sub Unit := subInProof_31 (X.diffSdiffSubsetLe P) Unit S
def mvPolynomialEqZero (P : IdealIndRenameBindData) (D : ℕ) (ω : subringInProof B) (β : B) : ℤ := ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem expLeRange {E F : Set (subringInProof B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cellBound hE hF (Filter.Eventually.of_forall fun _ hx => h hx)

private theorem cellIdentity_13 {E F : Set (subringInProof B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).subInProof_3 (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.subLeS.2.2.2.1 F hF, ← Sub.mulIdentity_15, ← X.subLeS.2.1 E F hE hF, X.subLeS.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toSubmoduleSystem.subalgebraEnd) (E : Set (subringInProof B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).subInProof_3 f ≤ X.C.cell E

variable {X} in
private theorem Stab.aevalIdentity_24 {f : Ω.toSubmoduleSystem.subalgebraEnd} {E F : Set (subringInProof B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.hCellIdentity E F hE.1 hF.1]
  exact le_inf ((ComplSubsetComplComplUnionTheory.monotoneLLe f inf_le_left).trans hE.2) ((ComplSubsetComplComplUnionTheory.monotoneLLe f inf_le_right).trans hF.2)

variable {X} in
private theorem Stab.mvPolynomialNeAeval_2 {f : Ω.toSubmoduleSystem.subalgebraEnd} {E F : Set (subringInProof B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.hCellIdentity_2 E F hE.1 hF.1]
  exact (Sub.galoisConnectionSub f).l_sup.trans_le (sup_le_sup hE.2 hF.2)

private theorem stabMembership {f : Ω.toSubmoduleSystem.subalgebraEnd} {E : B → Set (subringInProof B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.hCellEqTop.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).aevalIdentity_24 ih

private theorem stabMembership_2 {f : Ω.toSubmoduleSystem.subalgebraEnd} {E : B → Set (subringInProof B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.cellEqBot]; exact (Sub.galoisConnectionSub f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).mvPolynomialNeAeval_2 ih

private theorem stabInProof_22 {f : Ω.toSubmoduleSystem.subalgebraEnd} {E : Set (subringInProof B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.subLeS.2.2.2.1 E hE, ← Sub.mulIdentity_15, h.eq]
  exact ComplSubsetComplComplUnionTheory.subBound_9 _ _

omit [Fintype B] [DecidableEq B] in
private theorem measurableGt_24 (β : B) : Measurable fun ω : subringInProof B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
private theorem measurableGt_22 (β : B) : Measurable fun ω : subringInProof B => (ω β).2 := (measurable_pi_apply β).snd

private theorem fMembership_20 (P : IdealIndRenameBindData) {f : Ω.toSubmoduleSystem.subalgebraEnd}
    (hvImpl : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (morGt ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).subInProof_3 f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) := by
  have mvPolynomialInProof_9 : ∀ β (a : ℝ), X.Stab f {ω | a ≤ morGt ω β} := fun β a =>
    have hF : MeasurableSet {v : B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.stabInProof_22 (measurableMorGt hF) (hvImpl _ hF)
  have mvPolynomialBound_2 : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (measurableGt_22 β), hx β a⟩
  have hM : X.Stab f P.subringInProof_28 := by
    convert X.stabMembership (fun β => (mvPolynomialInProof_9 β P.A).aevalIdentity_24 (mvPolynomialBound_2 β 0)) Finset.univ using 1
    ext ω
    simp [IdealIndRenameBindData.subringInProof_28]
  have hK : X.Stab f (P.subringInProof_28 \ P.subringPadicAlgCl) := by
    convert hM.aevalIdentity_24 (X.stabMembership_2 (fun β => (mvPolynomialInProof_9 β (P.A + P.Δ)).mvPolynomialNeAeval_2 (mvPolynomialBound_2 β P.R)) Finset.univ) using 1
    ext ω
    simp only [IdealIndRenameBindData.subringInProof_28, IdealIndRenameBindData.subringPadicAlgCl, IdealIndRenameBindData.subringInProof_49, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩

private theorem univMembership_2 (P : IdealIndRenameBindData) {E : Set (subringInProof B)} (hE : MeasurableSet E) : X.e E ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) :=
  ⟨(X.subLeS.2.2.2.2 _).1 (X.C.cellInProof_2 P.measurableSetSubring) E hE,
    (X.subLeS.2.2.2.2 _).1 (X.C.cellInProof_2 (P.measurableSetSubring.diff P.measurableSetSubring_2)) E hE⟩

private theorem cellBound_2 (P : IdealIndRenameBindData) {E F : Set (subringInProof B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.subringPadicAlgCl ⊆ F) : X.algebraicIndependentEqZero P (X.C.cell E) ≤ X.algebraicIndependentEqZero P (X.C.cell F) := by
  have hM : MeasurableSet (P.subringInProof_28 : Set (subringInProof B)) := P.measurableSetSubring
  have hK := hM.diff P.measurableSetSubring_2
  rw [SumMapRangeIndexPolyTheory.finrankBoundIff, M, submoduleMatrix_5, ← X.C.hCellIdentity _ _ hE hM, ← X.C.hCellIdentity _ _ hF hM,
    ← X.C.hCellIdentity_2 _ _ (hF.inter hM) hK]
  refine X.expLeRange (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.subringPadicAlgCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

private def etaleLam (P : IdealIndRenameBindData) (E : Set (subringInProof B)) : (X.FlipCondition P).toSubmoduleSystem.subalgebraEnd := SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) (X.e E)

private theorem subEqCell_2 (P : IdealIndRenameBindData) {E : Set (subringInProof B)} (hE : MeasurableSet E) :
    Sub.subInProof_3 (X.etaleLam P E) ⊤ = X.algebraicIndependentEqZero P (X.C.cell E) := by
  have hM : MeasurableSet (P.subringInProof_28 : Set (subringInProof B)) := P.measurableSetSubring
  have cut : (X.M P).subInProof_3 (X.e E) = X.C.cell (E ∩ P.subringInProof_28) := X.cellIdentity_13 hE hM
  rw [← SumMapRangeIndexPolyTheory.finrankBoundEqTop (X.diffSdiffSubsetLe P), etaleLam, SumMapRangeIndexPolyTheory.arithmeticActionIdentity_49 (X.univMembership_2 P hE) le_rfl, cut]
  exact le_antisymm (X.cellBound_2 P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.cellBound_2 P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)

private theorem etaleLamEqZero (P : IdealIndRenameBindData) {E : Set (subringInProof B)} (hE : MeasurableSet E) (h : E ∩ P.subringPadicAlgCl ⊆ ∅) : X.etaleLam P E = 0 := by
  rw [← ComplSubsetComplComplUnionTheory.subIff_8, X.subEqCell_2 P hE, ← le_bot_iff, ← botIdentity_5 (X.diffSdiffSubsetLe P) Unit, ← X.C.cellEqBot]
  exact X.cellBound_2 P hE .empty h

private theorem etaleLamIdentity_3 (P : IdealIndRenameBindData) {E F : Set (subringInProof B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    X.etaleLam P (E ∩ F) = X.etaleLam P E * X.etaleLam P F := by
  rw [etaleLam, X.subLeS.2.1 E F hE hF, SumMapRangeIndexPolyTheory.arithmeticActionIdentity (X.univMembership_2 P hE) (X.univMembership_2 P hF), etaleLam, etaleLam]

private theorem etaleLamIdentity (P : IdealIndRenameBindData) {E F : Set (subringInProof B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : X.etaleLam P (E ∪ F) = X.etaleLam P E + X.etaleLam P F := by
  rw [etaleLam, X.subLeS.2.2.1 E F hE hF h, SumMapRangeIndexPolyTheory.arithmeticActionIdentity_5 (X.univMembership_2 P hE) (X.univMembership_2 P hF), etaleLam, etaleLam]

private theorem etaleLamIdentity_2 (P : IdealIndRenameBindData) {E F : Set (subringInProof B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.subringPadicAlgCl = F ∩ P.subringPadicAlgCl) : X.etaleLam P E = X.etaleLam P F := by
  have hR : MeasurableSet (P.subringPadicAlgCl : Set (subringInProof B)) := P.measurableSetSubring_2
  have cut : ∀ E, MeasurableSet E → X.etaleLam P E = X.etaleLam P (E ∩ P.subringPadicAlgCl) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.subringPadicAlgCl]
    rw [X.etaleLamIdentity P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.etaleLamEqZero P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]

variable (p) in
private def ringHomBound (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) : Set (subringInProof B) := {ω | ∃ h ∈ H, ∀ β, mvPolynomialEqZero (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetInProof_21 (D : ℕ) (k : B → ℤ) : MeasurableSet (maxIdentity (p := p) D k) := by
  have m : Measurable fun (ω : subringInProof B) β => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
    Measurable.of_eval fun β => ((measurableGt_24 β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetInProof_20 (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (ringHomBound p P D H) := by
  have m : Measurable (mvPolynomialEqZero (p := p) P D : subringInProof B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurableGt_24 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p) in
private def subMembership (P : IdealIndRenameBindData) (D : ℕ) (h : B → ℕ) : B → ℤ := fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem subMembershipMemSingletonIffEq (P : IdealIndRenameBindData) (D : ℕ) (h : B → ℕ) : ringHomBound p P D {h} = maxIdentity (p := p) D (subMembership p P D h) := by
  ext ω
  simp only [ringHomBound, maxIdentity, subMembership, mvPolynomialEqZero, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem unionIdentity_20 (P : IdealIndRenameBindData) (D : ℕ) (H H' : Set (B → ℕ)) :
    ringHomBound p P D (H ∪ H') = ringHomBound p P D H ∪ ringHomBound p P D H' := by
  ext ω
  simp only [ringHomBound, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem disjointInProof_14 (P : IdealIndRenameBindData) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (ringHomBound p P D H) (ringHomBound p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, singleIdentity⟩ ⟨b, hb, evalIdentity⟩
  obtain rfl : a = b := funext fun β => Nat.cast_injective (R := ℤ) ((singleIdentity β).symm.trans (evalIdentity β))
  exact Set.disjoint_left.1 h ha hb

variable (p B) in
private def box (P : IdealIndRenameBindData) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem boxMembership_4 (P : IdealIndRenameBindData) (D : ℕ) {ω : subringInProof B} (hω : ω ∈ P.subringPadicAlgCl) : ω ∈ ringHomBound p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have normLeEval : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hvImpl := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvImpl
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvImpl.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvImpl.2, hx.1]) hq)⟩
  refine ⟨fun β => (mvPolynomialEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, mvPolynomialEqZero]
    omega
  · have := normLeEval β
    simp only [mvPolynomialEqZero]
    omega

omit [Fact p.Prime] in
private theorem boxEqInter (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) :
    ringHomBound p P D (H ∩ box B p P D) ∩ P.subringPadicAlgCl = ringHomBound p P D H ∩ P.subringPadicAlgCl := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := boxMembership_4 (p := p) P D hω
  obtain rfl : h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩

private theorem etaleLamIdentity_4 (P : IdealIndRenameBindData) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.etaleLam P (ringHomBound p P D {h}) = X.etaleLam P (ringHomBound p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.etaleLamEqZero P (measurableSetInProof_20 P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, unionIdentity_20, X.etaleLamIdentity P
      (measurableSetInProof_20 P D _) (measurableSetInProof_20 P D _) (disjointInProof_14 P D (Set.disjoint_singleton_left.2 hs))]

private theorem hMemBox (P : IdealIndRenameBindData) (D : ℕ) (h : B → ℕ) (ne : X.etaleLam P (ringHomBound p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.etaleLamEqZero P (measurableSetInProof_20 P D _) ?_)
  rw [← boxEqInter]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb

private def measurableSetLeVolume (P : IdealIndRenameBindData) (D : ℕ) : (B → ℕ) →₀ (X.FlipCondition P).toSubmoduleSystem.subalgebraEnd :=
  Finsupp.onFinset (box B p P D) (fun h => X.etaleLam P (ringHomBound p P D {h})) (X.hMemBox P D)

private theorem sumEqOne_7 (P : IdealIndRenameBindData) (D : ℕ) : (X.measurableSetLeVolume P D).sum (fun _ f => f) = 1 := by
  rw [measurableSetLeVolume, Finsupp.onFinset_sum _ fun _ => rfl, etaleLamIdentity_4,
    X.etaleLamIdentity_2 P (measurableSetInProof_20 P D _) .univ, etaleLam, X.subLeS.1, SumMapRangeIndexPolyTheory.arithmeticActionEqEval]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => boxMembership_4 P D

private def matrixMembership (P : IdealIndRenameBindData) (D : ℕ) : SubalgebraEndIdemSupportIdentityData (X.FlipCondition P) (B → ℕ) where
  π := X.measurableSetLeVolume P D
  idem h := (X.etaleLamIdentity_3 P (measurableSetInProof_20 P D _) (measurableSetInProof_20 P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  supportIdentity h h' ne := (X.etaleLamIdentity_3 P (measurableSetInProof_20 P D _) (measurableSetInProof_20 P D _)).symm.trans (by
    rw [(disjointInProof_14 P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.etaleLamEqZero P .empty Set.inter_subset_left)
  total := X.sumEqOne_7 P D

private theorem matrixMembershipEqArithmeticAction (P : IdealIndRenameBindData) (D : ℕ) (h : B → ℕ) :
    (X.matrixMembership P D).π h = SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) (X.e (maxIdentity (p := p) D (subMembership p P D h))) := by
  rw [← subMembershipMemSingletonIffEq]
  rfl

private theorem matrixMembershipEqCell (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) :
    (X.matrixMembership P D).intermediateFieldGt H = X.algebraicIndependentEqZero P (X.C.cell (ringHomBound p P D H)) := by
  classical
  have pr : (X.matrixMembership P D).degreeOfEqMinpoly H = X.etaleLam P (ringHomBound p P D H) := by
    change (X.measurableSetLeVolume P D).sum _ = _
    rw [measurableSetLeVolume, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, etaleLamIdentity_4]
    refine X.etaleLamIdentity_2 P (measurableSetInProof_20 P D _) (measurableSetInProof_20 P D _) ?_
    rw [← boxEqInter P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [SubalgebraEndIdemSupportIdentityData.intermediateFieldGt, pr, X.subEqCell_2 P (measurableSetInProof_20 P D H)]

private theorem existsCommuteStab (P : IdealIndRenameBindData) {D : ℕ} {F : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → Ω.toSubmoduleSystem.subalgebraEnd} (hF : X.SubalgebraEndSupportCondition D F)
    (keep : ∀ ξ, F ξ ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P)) :
    ∃ co : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ (X.FlipCondition P).toSubmoduleSystem.subalgebraEnd, (∀ ξ, SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) (F ξ) = idealSpan co ξ) ∧
      ∀ I h h', (X.matrixMembership P D).π h' * co I * (X.matrixMembership P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + WittCoordinatePolynomials.mapDomainEqDegree p I β := by
  refine SumMapRangeIndexPolyTheory.toRingHomIdentity (X.matrixMembership P D) _ (fun I h h' => ∀ β, h' β * p ^ j β = h β * p ^ j β + WittCoordinatePolynomials.mapDomainEqDegree p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (subMembership p P D h) (subMembership p P D h')
  have m := X.univMembership_2 P (measurableSetInProof_21 (p := p) D (subMembership p P D h))
  have m' := X.univMembership_2 P (measurableSetInProof_21 (p := p) D (subMembership p P D h'))
  have mem : ∀ I, co I ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) :=
    SumMapRangeIndexPolyTheory.rangeNonneg (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ SumMapRangeIndexPolyTheory.arithmeticActionEqZero, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [subMembership] at this
    zify
    linear_combination -this
  · rw [SumMapRangeIndexPolyTheory.idealSpanEqArithmeticAction _ co mem, ← val, SumMapRangeIndexPolyTheory.arithmeticActionIdentity (mul_mem m' (keep ξ)) m, SumMapRangeIndexPolyTheory.arithmeticActionIdentity m' (keep ξ), matrixMembershipEqArithmeticAction, matrixMembershipEqArithmeticAction]

private theorem powPosCastPos_2 {D c : ℕ} {f : Ω.toSubmoduleSystem.subalgebraEnd} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).subInProof_3 f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) : X.e (maxIdentity (p := p) D k') * f * X.e (maxIdentity (p := p) D k) = 0 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have m : ∀ a : ℝ, MeasurableSet {ω : subringInProof B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (measurableGt_24 β)
  have up : X.C.cell (maxIdentity (p := p) D k) ≤ X.C.cell {ω | k β / (p : ℝ) ^ D ≤ (ω β).1} :=
    X.expLeRange (measurableSetInProof_21 D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← ComplSubsetComplComplUnionTheory.subIff_8, Sub.mulIdentity_15, Sub.mulIdentity_15, X.subLeS.2.2.2.1 _ (measurableSetInProof_21 D k),
    ← le_bot_iff]
  refine (ComplSubsetComplComplUnionTheory.monotoneLLe _ ((ComplSubsetComplComplUnionTheory.monotoneLLe f up).trans (hf _))).trans ?_
  rw [X.cellIdentity_13 (measurableSetInProof_21 D k') (m _), ← X.C.cellEqBot]
  refine X.expLeRange ((measurableSetInProof_21 D k').inter (m _)) .empty fun ω hω => ?_
  have low : k β / (p : ℝ) ^ D - c / (p : ℝ) ^ D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have : k β - c ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end MatrixMvPolynomialMatrixZeroLocus

namespace SubalgebraEndPolyMeasurableSetCell
variable {X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ} {D c : ℕ} (u : SubalgebraEndPolyMeasurableSetCell X D c) (P : IdealIndRenameBindData)
private theorem fMembershipMem (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) : (u.U ξ).1 ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) :=
  X.fMembership_20 P (u.measurableSetCommute ξ) fun β a => (u.hCellIdentity_3 ξ β a).le

private theorem detDistinct (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) : (u.U ξ)⁻¹.1 ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) :=
  X.fMembership_20 P (fun F hF => (u.measurableSetCommute ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.hCellIdentity_3 ξ β a]
    rw [← Sub.mulIdentity_15, Units.inv_mul, Sub.aIdentity_4]

private def detDistinct_7 (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) : (X.FlipCondition P).toSubmoduleSystem.subalgebraEndˣ := SumMapRangeIndexPolyTheory.subalgebraEnd_6 (u.U ξ) (u.fMembershipMem P ξ) (u.detDistinct P ξ)

private theorem matrixMembershipEqZero (ξ ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (h h' : B → ℕ) (β : B) (hh : h β + (c + 1) < h' β) :
    (X.matrixMembership P D).π h' * ((u.detDistinct_7 P ε)⁻¹ * (u.detDistinct_7 P ξ)⁻¹ * u.detDistinct_7 P (ξ + ε)).1 * (X.matrixMembership P D).π h = 0 := by
  have m := fun h => X.univMembership_2 P (MatrixMvPolynomialMatrixZeroLocus.measurableSetInProof_21 (p := p) D (MatrixMvPolynomialMatrixZeroLocus.subMembership p P D h))
  have hProductInSubring := mul_mem (u.detDistinct P ε) (u.detDistinct P ξ)
  have matrixInProof_8 := mul_mem hProductInSubring (u.fMembershipMem P (ξ + ε))
  have eq : ((u.detDistinct_7 P ε)⁻¹ * (u.detDistinct_7 P ξ)⁻¹ * u.detDistinct_7 P (ξ + ε)).1 =
      SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) ((u.U ε)⁻¹.1 * (u.U ξ)⁻¹.1 * (u.U (ξ + ε)).1) := by
    rw [SumMapRangeIndexPolyTheory.arithmeticActionIdentity hProductInSubring (u.fMembershipMem P _), SumMapRangeIndexPolyTheory.arithmeticActionIdentity (u.detDistinct P ε) (u.detDistinct P ξ)]
    rfl
  rw [eq, MatrixMvPolynomialMatrixZeroLocus.matrixMembershipEqArithmeticAction, MatrixMvPolynomialMatrixZeroLocus.matrixMembershipEqArithmeticAction, ← SumMapRangeIndexPolyTheory.arithmeticActionIdentity (m h') matrixInProof_8, ← SumMapRangeIndexPolyTheory.arithmeticActionIdentity (mul_mem (m h') matrixInProof_8) (m h),
    ← Units.val_mul, ← Units.val_mul, X.powPosCastPos_2 (u.castGtDistinct ξ ε β) (by simp only [MatrixMvPolynomialMatrixZeroLocus.subMembership]; omega), SumMapRangeIndexPolyTheory.arithmeticActionEqZero]
end SubalgebraEndPolyMeasurableSetCell

theorem primeLeIcc {X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ} {D c : ℕ} (u : SubalgebraEndPolyMeasurableSetCell X D c) (P : IdealIndRenameBindData) :
    ∃ w : SubReadSurjReadData (X.FlipCondition P) j (c + 1),
      (∀ H : Set (B → ℕ), w.G.intermediateFieldGt H = X.algebraicIndependentEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.algebraicIndependentEqZero P S).subInProof_3 (w.U ξ).1 = X.algebraicIndependentEqZero P (S.subInProof_3 (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.existsCommuteStab P u.poly (u.fMembershipMem P)
  obtain ⟨optionEquivLeftCoeff, val', hom'⟩ := X.existsCommuteStab P u.hGt_5 (u.detDistinct P)
  have zero : u.detDistinct_7 P 0 = 1 := Units.ext ((congrArg (fun v : Ω.toSubmoduleSystem.subalgebraEndˣ => SumMapRangeIndexPolyTheory.arithmeticActionImpl _ v.1) u.zero).trans SumMapRangeIndexPolyTheory.arithmeticActionEqEval)
  exact ⟨⟨X.matrixMembership P D, u.detDistinct_7 P, zero, co, optionEquivLeftCoeff, val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.matrixMembershipEqZero P⟩, X.matrixMembershipEqCell P D, fun ξ S hS => SumMapRangeIndexPolyTheory.arithmeticActionIdentity_49 (u.fMembershipMem P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem castSubCastNatCast (P : IdealIndRenameBindData) (D : ℕ) {ω : subringInProof B} {β : B} {h : ℕ} (e : MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', IdealIndRenameBindData.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem powBoundInProof_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ comapInProof p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (comapInProof p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [comapInProof, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem oneLeCastOut (P : IdealIndRenameBindData) {D s : ℕ} (hs : s ≤ p ^ D) {ω : subringInProof B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - comapInProof p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ comapInProof p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundInProof_448 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : comapInProof p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : comapInProof p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [comapInProof, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castSubCastNatCast P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace LiftSubLiftInfCellData
variable {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c s : ℕ} {w : SubReadSurjReadData M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CompleteRankLattice.aEqBot (L := g.N.Sub Unit) ((g.logLePow ⊥).trans_eq (by rw [FiniteMassSubmoduleSystem.rank_bot, mul_zero]))
end LiftSubLiftInfCellData

private theorem MatrixMvPolynomialMatrixZeroLocus.oneBound_117 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (S : Ω.Sub Unit) : rank (X.algebraicIndependentEqZero P S) ≤ 1 := by
  have top : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁ : rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictMono_rank.monotone le_top
  have h₂ : 0 ≤ rank (S ⊓ X.submoduleMatrix_5 P) := ENNReal.toReal_nonneg
  rw [SumMapRangeIndexPolyTheory.finrankBoundIdentity]
  linarith

private theorem sumIdentity_180 (T : Finset B) (ω : subringInProof B) : natDegreeNeEval (aevalIdentity_3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [natDegreeNeEval, aevalIdentity_3, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ} {P : IdealIndRenameBindData} {D c s : ℕ} {η : ℝ} {w : SubReadSurjReadData (X.FlipCondition P) j (c + 1)} (g : LiftSubLiftInfCellData w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.intermediateFieldGt H = X.algebraicIndependentEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.subringPadicAlgCl ∩ {ω : subringInProof B | ∀ β, |P.y ω β - comapInProof p j D d β| ≤ 2}) := by
  refine P.measurableSetSubring_2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurableSubring).sub_const _).abs measurable_const

include hw
private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (subringInProof B)} (hF : MeasurableSet F)
    (h : MatrixMvPolynomialMatrixZeroLocus.ringHomBound p P D H ∩ P.subringPadicAlgCl ⊆ F) : w.G.intermediateFieldGt H ≤ X.algebraicIndependentEqZero P (X.C.cell F) :=
  (hw H).trans_le (X.cellBound_2 P (MatrixMvPolynomialMatrixZeroLocus.measurableSetInProof_20 P D H) hF h)

private theorem liftBound_2 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.intermediateFieldGt {d} ≤ g.lift (X.algebraicIndependentEqZero P (X.C.cell (P.subringPadicAlgCl ∩ {ω | ∀ β, |P.y ω β - comapInProof p j D d β| ≤ 2}))) := by
  refine (g.liftBound d).trans (g.mono (cellBound_4 hw (measurableSetBound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => oneLeCastOut P hs (e β) (hh β)⟩

private theorem liftLeComap (hs : s ≤ p ^ D) (E : Set (subringInProof B)) (hE : MeasurableSet E) : g.lift (X.algebraicIndependentEqZero P (X.C.cell E)) ≤
    g.a.G.intermediateFieldGt {d | ∃ ω ∈ E ∩ P.subringPadicAlgCl, ∀ β, |P.y ω β - comapInProof p j D d β| ≤ 2} := by
  have cover : X.algebraicIndependentEqZero P (X.C.cell E) ≤ w.G.intermediateFieldGt {h | ∃ ω ∈ E ∩ P.subringPadicAlgCl, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.cellBound_2 P hE (MatrixMvPolynomialMatrixZeroLocus.measurableSetInProof_20 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := MatrixMvPolynomialMatrixZeroLocus.boxMembership_4 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.liftLePow _).trans (g.a.G.sBoundSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => oneLeCastOut P hs (e β) (hd β)⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : comapInProof p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.subringPadicAlgCl ∩ {ω : subringInProof B | ∀ β, |P.y ω β - comapInProof p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, isOpenMemTarget⟩ => ?_
    have h₁ := (abs_le.1 (isOpenMemTarget β)).1
    have h₂ := (hω.1 β).1
    simp only [IdealIndRenameBindData.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := liftBound_2 g hw hs d
  rw [empty, X.C.cellEqBot, MatrixMvPolynomialMatrixZeroLocus.algebraicIndependentEqZero, botIdentity_5, g.liftEqSucc, le_bot_iff, SubalgebraEndIdemSupportIdentityData.intermediateFieldGt, SubalgebraEndIdemSupportIdentityData.inlIdentitySumEqSingleEq,
    ComplSubsetComplComplUnionTheory.subIff_8] at this
  exact hd this

private theorem move (u : SubalgebraEndPolyMeasurableSetCell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algebraicIndependentEqZero P S).subInProof_3 (w.U ξ).1 = X.algebraicIndependentEqZero P (S.subInProof_3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapInProof p j D d β)) :
    (g.a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan g.a.T (WittCoordinatePolynomials.wittVector_2 p (intermediateFieldAlgebraicClosure p) z)) ≤ g.lift (X.algebraicIndependentEqZero P (X.Y z (aevalIdentity_3 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (aevalIdentity_3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [aevalIdentity_3], X.oneIdentity_7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sumIdentity_180] using ha)
    rw [this, MatrixMvPolynomialMatrixZeroLocus.algebraicIndependentEqZero, topIdentity_6, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.subringInProof_28 : Set (subringInProof B)) := P.measurableSetSubring
  have hL : MeasurableSet {ω : subringInProof B | a + c / (p : ℝ) ^ D ≤ natDegreeNeEval (aevalIdentity_3 T) 0 ω} :=
    measurableSet_le measurable_const (measurableInProof_4 _ _)
  have cover : w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.algebraicIndependentEqZero P (X.M P ⊓ X.Y 0 (aevalIdentity_3 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (aevalIdentity_3 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.subringInProof_28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ natDegreeNeEval (aevalIdentity_3 T) 0 ω}) := by
      rw [X.oneIdentity_7]
      exact (X.C.hCellIdentity _ _ hM hL).symm
    rw [cut]
    refine cellBound_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - comapInProof p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h₂ := powBoundInProof_448 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ comapInProof p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [IdealIndRenameBindData.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sumIdentity_180]
    linarith
  refine (g.move _ d).trans (g.mono ((ComplSubsetComplComplUnionTheory.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (subInProof_31 _ Unit).mono ((ComplSubsetComplComplUnionTheory.monotoneLLe _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

theorem atTopInProof_4 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) {P : IdealIndRenameBindData} (hP : P.SubringLamCondition j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (SubalgebraEndPolyMeasurableSetCell X D c) → Nonempty (distLeAdd X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.factorialBound])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D boundedDegree_140 hComputableGt ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := primeLeIcc u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.algebraicIndependentEqZero P S)
    mono := g.mono.comp (subInProof_31 (X.diffSdiffSubsetLe P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, MatrixMvPolynomialMatrixZeroLocus.algebraicIndependentEqZero, leInfSubmoduleSystemEq _ ((Sub.nIdentity _).trans_le h)]
    hLiftIdentity S := congrArg g.lift (SumMapRangeIndexPolyTheory.leAntisymmInfLeLeftEq _ S)
    lift_top := by rw [MatrixMvPolynomialMatrixZeroLocus.algebraicIndependentEqZero, topIdentity_6, g.lift_top]
    hLiftBound S := (SumMapRangeIndexPolyTheory.finrankBoundIdentity _ S).ge.trans (g.hLiftBound _)
    logLePow S := by
      rw [← SumMapRangeIndexPolyTheory.finrankBoundIdentity (X.diffSdiffSubsetLe P)]
      refine (g.logLePow _).trans ?_
      nlinarith [X.oneBound_117 P S]
    top := top g hw (boundedDegree_140.trans pow)
    liftBound_2 := liftBound_2 g hw (boundedDegree_140.trans pow)
    liftLeComap := liftLeComap g hw (boundedDegree_140.trans pow)
    move := move g hw u (hComputableGt.trans pow) hU }⟩

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
