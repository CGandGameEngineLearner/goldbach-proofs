import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ExistsLimSig
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticAction

open MeasureTheory
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}

private def subringInProof_292 (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) : Set (subringInProof B) :=
  {ω | ∃ h ∈ H, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β}

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem existsToNatMorGt (P : IdealIndRenameBindData) (D : ℕ) {ω : subringInProof B} (hω : ω ∈ P.subringPadicAlgCl) :
    ∃ h : B → ℕ, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β := by
  refine ⟨fun β => (MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β).toNat, fun β => ?_⟩
  have hvImpl := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [morGt] at hvImpl
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero]
  omega

private theorem submoduleMatrixMembership_6 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) {E : Set (subringInProof B)}
    (hE : MeasurableSet E) :
    X.e E ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) :=
  ⟨(X.subLeS.2.2.2.2 _).1 (X.C.cellInProof_2 P.measurableSetSubring) E hE,
    (X.subLeS.2.2.2.2 _).1 (X.C.cellInProof_2 (P.measurableSetSubring.diff P.measurableSetSubring_2)) E hE⟩

private def subalgebraEnd_12 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (E : Set (subringInProof B)) : (X.FlipCondition P).toSubmoduleSystem.subalgebraEnd :=
  SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) (X.e E)

private theorem subEqCell_3 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) {E : Set (subringInProof B)}
    (hE : MeasurableSet E) :
    Sub.subInProof_3 (subalgebraEnd_12 X P E) ⊤ = X.algebraicIndependentEqZero P (X.C.cell (E ∩ P.subringInProof_28)) := by
  have hM : MeasurableSet (P.subringInProof_28 : Set (subringInProof B)) := P.measurableSetSubring
  have cut : (X.M P).subInProof_3 (X.e E) = X.C.cell (E ∩ P.subringInProof_28) := by
    rw [MatrixMvPolynomialMatrixZeroLocus.M, ← X.subLeS.2.2.2.1 P.subringInProof_28 hM, ← Sub.mulIdentity_15, ← X.subLeS.2.1 E P.subringInProof_28 hE hM,
      X.subLeS.2.2.2.1 _ (hE.inter hM)]
  rw [← SumMapRangeIndexPolyTheory.finrankBoundEqTop (X.diffSdiffSubsetLe P), subalgebraEnd_12,
    SumMapRangeIndexPolyTheory.arithmeticActionIdentity_49 (submoduleMatrixMembership_6 X P hE) le_rfl, cut]

private theorem subalgebraEndBound (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) {S : Ω.Sub Unit}
    (hS : X.C.MeasurableSetCellCondition S) {E : Set (subringInProof B)} (hE : MeasurableSet E) :
    (X.algebraicIndependentEqZero P S).subInProof_3 (subalgebraEnd_12 X P E) ≤ X.algebraicIndependentEqZero P S := by
  have hM : MeasurableSet (P.subringInProof_28 : Set (subringInProof B)) := P.measurableSetSubring
  have key : ∀ T : Ω.Sub Unit, X.C.MeasurableSetCellCondition T → T.subInProof_3 (X.e E) ≤ T := fun T hT =>
    (X.subLeS.2.2.2.2 T).1 hT E hE
  have hMk : (X.M P).subInProof_3 (X.e E) ≤ X.M P := key _ (X.C.cellInProof_2 hM)
  have hKBound_3 : (X.submoduleMatrix_5 P).subInProof_3 (X.e E) ≤ X.submoduleMatrix_5 P :=
    key _ (X.C.cellInProof_2 (hM.diff P.measurableSetSubring_2))
  have hSM : (S ⊓ X.M P).subInProof_3 (X.e E) ≤ S ⊓ X.M P :=
    le_inf ((ComplSubsetComplComplUnionTheory.monotoneLLe _ inf_le_left).trans (key S hS))
      ((ComplSubsetComplComplUnionTheory.monotoneLLe _ inf_le_right).trans hMk)
  rw [MatrixMvPolynomialMatrixZeroLocus.algebraicIndependentEqZero, ← SumMapRangeIndexPolyTheory.leAntisymmInfLeLeftEq (X.diffSdiffSubsetLe P) S, subalgebraEnd_12,
    SumMapRangeIndexPolyTheory.arithmeticActionIdentity_49 (submoduleMatrixMembership_6 X P hE) (sup_le inf_le_right (X.diffSdiffSubsetLe P))]
  exact (subInProof_31 (X.diffSdiffSubsetLe P) Unit).mono
    ((Sub.galoisConnectionSub (X.e E)).l_sup.trans_le (sup_le_sup hSM hKBound_3))

theorem measurableSetSubring_7 : PrimeCellCondition := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM : MeasurableSet (P.subringInProof_28 : Set (subringInProof B)) := P.measurableSetSubring
  have hK : MeasurableSet (P.subringInProof_28 \ P.subringPadicAlgCl : Set (subringInProof B)) := hM.diff P.measurableSetSubring_2
  have hDepPos_3 : Measurable (MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D : subringInProof B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have hSLeUniv : ∀ H : Set (B → ℕ), MeasurableSet (subringInProof_292 (p := p) P D H) := fun H =>
    hDepPos_3 (MeasurableSet.of_discrete (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
  set E := subringInProof_292 (p := p) P D {i}
  set F := subringInProof_292 (p := p) P D {i}ᶜ
  have hE : MeasurableSet E := hSLeUniv _
  have hF : MeasurableSet F := hSLeUniv _
  have one : subalgebraEnd_12 X P E + subalgebraEnd_12 X P Eᶜ = 1 := by
    rw [subalgebraEnd_12, subalgebraEnd_12,
      ← SumMapRangeIndexPolyTheory.arithmeticActionIdentity_5 (submoduleMatrixMembership_6 X P hE) (submoduleMatrixMembership_6 X P hE.compl),
      ← X.subLeS.2.2.1 _ _ hE hE.compl disjoint_compl_right, Set.union_compl_self, X.subLeS.1,
      SumMapRangeIndexPolyTheory.arithmeticActionEqEval]
  have hSubEqBy_6 : Sub.subInProof_3 (subalgebraEnd_12 X P E) ⊤ ≤ G.intermediateFieldGt {i} := by
    rw [subEqCell_3 X P hE, hG]
    exact (subInProof_31 (X.diffSdiffSubsetLe P) Unit).mono
      (X.C.cellBound (hE.inter hM) hE (LE.le.eventuallySubset Set.inter_subset_left))
  have sub : Eᶜ ∩ P.subringInProof_28 ⊆ F ∩ P.subringInProof_28 ∪ P.subringInProof_28 \ P.subringPadicAlgCl := by
    rintro ω ⟨hω, hMulEqMulNonneg_22⟩
    by_cases hR : ω ∈ P.subringPadicAlgCl
    · obtain ⟨h, submoduleGt_4⟩ := existsToNatMorGt (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, submoduleGt_4⟩, hMulEqMulNonneg_22⟩
      rw [submoduleGt_4 β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨hMulEqMulNonneg_22, hR⟩
  have cells : X.C.cell (Eᶜ ∩ P.subringInProof_28) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ X.submoduleMatrix_5 P := by
    rw [MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.submoduleMatrix_5, ← X.C.hCellIdentity _ _ hF hM, ← X.C.hCellIdentity_2 _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (X.C.cellBound (hE.compl.inter hM) ((hF.inter hM).union hK) (LE.le.eventuallySubset sub))
  have submoduleGt_45 : Sub.subInProof_3 (subalgebraEnd_12 X P Eᶜ) ⊤ ≤ G.intermediateFieldGt {i}ᶜ := by
    rw [subEqCell_3 X P hE.compl, hG, SumMapRangeIndexPolyTheory.finrankBoundIff]
    exact cells
  have emptyEqZero : G.degreeOfEqMinpoly ∅ = 0 := by simp [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly]
  have valueEqZero_320 : G.π i * subalgebraEnd_12 X P Eᶜ = 0 := by
    rw [← ComplSubsetComplComplUnionTheory.subIff_8, ← le_bot_iff, Sub.mulIdentity_15]
    refine (ComplSubsetComplComplUnionTheory.monotoneLLe _ submoduleGt_45).trans (le_of_eq ?_)
    rw [SubalgebraEndIdemSupportIdentityData.intermediateFieldGt, ← Sub.mulIdentity_15, ← G.inlIdentitySumEqSingleEq, G.mulEqInter, Set.inter_compl_self, emptyEqZero,
      ComplSubsetComplComplUnionTheory.subIff_8]
  have hSubalgebraEndIdentity : G.degreeOfEqMinpoly {i}ᶜ * subalgebraEnd_12 X P E = 0 := by
    rw [← ComplSubsetComplComplUnionTheory.subIff_8, ← le_bot_iff, Sub.mulIdentity_15]
    refine (ComplSubsetComplComplUnionTheory.monotoneLLe _ hSubEqBy_6).trans (le_of_eq ?_)
    rw [SubalgebraEndIdemSupportIdentityData.intermediateFieldGt, ← Sub.mulIdentity_15, G.mulEqInter, Set.compl_inter_self, emptyEqZero,
      ComplSubsetComplComplUnionTheory.subIff_8]
  have split : G.π i + G.degreeOfEqMinpoly {i}ᶜ = 1 := by
    rw [← G.inlIdentitySumEqSingleEq, ← G.unionEqAdd disjoint_compl_right, Set.union_compl_self, G.univEqOne_2]
  have eq : G.π i = subalgebraEnd_12 X P E :=
    calc G.π i = G.π i * (subalgebraEnd_12 X P E + subalgebraEnd_12 X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i * subalgebraEnd_12 X P E := by rw [mul_add, valueEqZero_320, add_zero]
      _ = (G.π i + G.degreeOfEqMinpoly {i}ᶜ) * subalgebraEnd_12 X P E := by rw [add_mul, hSubalgebraEndIdentity, add_zero]
      _ = subalgebraEnd_12 X P E := by rw [split, one_mul]
  rw [eq]
  exact subalgebraEndBound X P hS hE

end Arithmetic.AbcPolynomialMethod
