module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ElimDistinctLeP
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.AckMembershipIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

abbrev MatrixCarrier_4 (I : Finset BinaryIndex) : Type := {x : PartitionPath BinaryIndex // TagCondition I x}
abbrev MatrixMatrixCarrierCarrier (I : Finset BinaryIndex) : Type := {p : PartitionPath BinaryIndex × ℝ // TagCondition I p.1 ∧ 0 < valuationBound_22 I p.1}
abbrev SubmoduleFinrankBoundCondition_2 (I : Finset BinaryIndex) : Type := MatrixCarrier_4 I ⊕ MatrixMatrixCarrierCarrier I

open Classical in
def extendCond (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : SubmoduleFinrankBoundCondition_2 I := .inl (if h : TagCondition I x then ⟨x, h⟩ else ⟨PartitionPath.zero, aevalIff_10 I⟩)

open Classical in
def inrExtendCond_2 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (b : ℝ) : SubmoduleFinrankBoundCondition_2 I :=
  if h : TagCondition I x ∧ 0 < valuationBound_22 I x then .inr ⟨(x, b), h⟩ else extendCond I PartitionPath.zero

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex}

theorem extendCondEqExtend (hx : TagCondition I x) : extendCond I x = .inl ⟨x, hx⟩ := by rw [extendCond, dite_eq_left hx]

theorem inrIdentity_7 (hx : TagCondition I x) (hσ : 0 < valuationBound_22 I x) (b : ℝ) : inrExtendCond_2 I x b = .inr ⟨(x, b), hx, hσ⟩ :=
  dite_eq_left (And.intro hx hσ)

abbrev ValuationBoundUltrafilterCarrier : Type := ℕ × ℕ × ℕ
abbrev valuationBound_6 : Ultrafilter ValuationBoundUltrafilterCarrier := isHomogeneousEqMatrix elimDistinct (isHomogeneousEqMatrix elimDistinct elimDistinct)
abbrev dualNumber_2 : Ultrafilter (ℕ × ValuationBoundUltrafilterCarrier) := isHomogeneousEqMatrix elimDistinct valuationBound_6

theorem valuationBoundFilter_3 {p : ValuationBoundUltrafilterCarrier → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ), p (n, Ξ, j)) : ∀ᶠ σ in (valuationBound_6 : Filter ValuationBoundUltrafilterCarrier), p σ :=
  filterIff_3.2 ((h.filter_mono elimDistinctLeAtTop_2).mono fun _ hn => filterIff_3.2 (hn.filter_mono elimDistinctLeAtTop_2))

theorem dualNumberFilter_3 {p : ℕ × ValuationBoundUltrafilterCarrier → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)), p z :=
  filterIff_3.2 (Eventually.of_forall fun m => valuationBoundFilter_3 (h m))

theorem tendstoGtValuationBound_3 : Tendsto (fun σ : ValuationBoundUltrafilterCarrier => σ.2.2) valuationBound_6 elimDistinct :=
  (tendstoFilter_5 elimDistinct elimDistinct).comp (tendstoFilter_5 elimDistinct (isHomogeneousEqMatrix elimDistinct elimDistinct))

theorem tendstoGtDualNumber : Tendsto (fun z : ℕ × ValuationBoundUltrafilterCarrier => z.2.2.2) dualNumber_2 elimDistinct :=
  tendstoGtValuationBound_3.comp (tendstoFilter_5 elimDistinct valuationBound_6)

theorem tendstoGtValuationBound_2 : Tendsto (fun σ : ValuationBoundUltrafilterCarrier => σ.2.2) valuationBound_6 atTop := tendstoGtValuationBound_3.mono_right elimDistinctLeAtTop_2

theorem tendstoGtDualNumber_2 : Tendsto (fun z : ℕ × ValuationBoundUltrafilterCarrier => z.2.2.2) dualNumber_2 atTop :=
  tendstoGtDualNumber.mono_right elimDistinctLeAtTop_2

theorem dualNumberFilter_2 (I : Finset BinaryIndex) : ∀ᶠ z in (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)), #I ≤ z.2.2.2 :=
  tendstoGtDualNumber_2.eventually (eventually_ge_atTop #I)

theorem addMemIoc (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (le_add_of_nonneg_left m.cast_nonneg) (by positivity)⟩

def cMFieldProperties_6 (F : Flat) (I : Finset BinaryIndex) (p : MatrixMatrixCarrierCarrier I) (σ : ValuationBoundUltrafilterCarrier) : mvPolynomialMatrix (UniformDyadicSample I σ.2.2) :=
  cMFieldProperties F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def evalEqZero_3 (F : Flat) (I : Finset BinaryIndex) : SubmoduleFinrankBoundCondition_2 I → ∀ z : ℕ × ValuationBoundUltrafilterCarrier, mvPolynomialMatrix (UniformDyadicSample I z.2.2.2)
  | .inl y, z => cMFieldProperties_2 I z.2.2.2 y
  | .inr p, z => injectiveEqAlgebraMap (cMFieldProperties_6 F I) p z

def cMFieldProperties_4 (F : Flat) (I : Finset BinaryIndex) (c : SubmoduleFinrankBoundCondition_2 I) (z : ℕ × ValuationBoundUltrafilterCarrier) : mvPolynomialMatrix (UniformDyadicSample I z.2.2.2) := (evalEqZero_3 F I c z).matrixGeneralLinearGroup

theorem extendCondIdentity (hx : TagCondition I x) (z : ℕ × ValuationBoundUltrafilterCarrier) : evalEqZero_3 F I (extendCond I x) z = cMFieldProperties_2 I z.2.2.2 x := by
  rw [extendCondEqExtend hx, evalEqZero_3]

theorem extendCondEqv (hx : TagCondition I x) (z : ℕ × ValuationBoundUltrafilterCarrier) : (cMFieldProperties_4 F I (extendCond I x) z).Eqv (cMFieldProperties_2 I z.2.2.2 x) := by
  rw [cMFieldProperties_4, extendCondIdentity hx]
  exact eqvInProof_12

theorem extendCondAevalIff (z : ℕ × ValuationBoundUltrafilterCarrier) : (evalEqZero_3 F I (extendCond I PartitionPath.zero) z).MvPolynomialLenData := by
  rw [extendCondIdentity (aevalIff_10 I)]
  exact aevalIff_13

theorem extendCondAevalIff_4 (z : ℕ × ValuationBoundUltrafilterCarrier) : (cMFieldProperties_4 F I (extendCond I PartitionPath.zero) z).MvPolynomialLenData := eqvEEqv (extendCondAevalIff z)

theorem eIdentityEq (c : SubmoduleFinrankBoundCondition_2 I) (z : ℕ × ValuationBoundUltrafilterCarrier) : (cMFieldProperties_4 F I c z).matrixGeneralLinearGroup = evalEqZero_3 F I c z := eIdentity_4 _

theorem valuationBoundFilter_2 : IdealMembershipCondition (valuationBound_6 : Filter ValuationBoundUltrafilterCarrier) (cMFieldProperties_6 F I) := fun p =>
  ⟨3, valuationBoundFilter_3 (Eventually.of_forall fun n => Eventually.of_forall fun Ξ =>
    ((idealMembershipLeAdd (addMemIoc n).1.le Ξ).filter_mono elimDistinctLeAtTop_2).mono fun _ hj =>
      hj.trans (by linarith [(addMemIoc n).2]))⟩

theorem dualNumberFilter : TendstoIdealMembershipCondition (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)) (evalEqZero_3 F I)
  | .inl y => (tendstoGtAtTop_12 I y).comp tendstoGtDualNumber_2
  | .inr p => valuationBoundFilter_2.arithmeticEffectiveForm_3 p

theorem dualNumberFilter_4 : TendstoIdealMembershipCondition (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)) (cMFieldProperties_4 F I) := fun c => by
  simpa only [cMFieldProperties_4, mvPolynomialMatrix.iSupCongrEuclideanSpaceEq] using dualNumberFilter c

theorem inrNonpos (hF : F.IsPositivelyHomogeneous) (p : MatrixMatrixCarrierCarrier I) :
    ∀ᶠ z in (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)), (evalEqZero_3 F I (.inr p) z).mvPolynomialInProof_4 F ≤ 0 :=
  (dualNumberFilter_2 I).mono fun z hz => (evalIffEqZero hF (addMemIoc z.1).1.le _ hz).le

theorem dualNumberBound (hF : F.IsPositivelyHomogeneous) (k : SubmoduleFinrankBoundCondition_2 I) : ∃ y, TagCondition I y ∧ ∀ᶠ z in (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)),
    ∀ u, (evalEqZero 1 (evalEqZero_3 F I k z) u).ex F 1 ≤ (evalEqZero 1 (cMFieldProperties_2 I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, Eventually.of_forall fun _ _ => le_rfl⟩
  · refine ⟨PartitionPath.zero, aevalIff_10 I, (inrNonpos hF p).mono fun z hz u => (shiftUnfoldLe one_pos hz u).trans ?_⟩
    exact (leAntisymmMatrixEq one_pos aevalIff_13 (eqvInProof_2 u)).ge

theorem dualNumberLeB (hm : ExpMulCondition F F') (hF : F.IsPositivelyHomogeneous) (hF' : F'.IsPositivelyHomogeneous) (c k : SubmoduleFinrankBoundCondition_2 I) :
    ∃ B : ℝ, ∀ᶠ z in (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)), (evalEqZero 1 (evalEqZero_3 F I k z) (cMFieldProperties_4 F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := dualNumberBound hF k
  obtain ⟨x, hx, hc⟩ := dualNumberBound hF' c
  obtain ⟨B, hB⟩ := atTopLeB F' hy hx one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendstoGtDualNumber_2.eventually hB] with z hk hc hB
  calc (evalEqZero 1 (evalEqZero_3 F I k z) (cMFieldProperties_4 F' I c z)).ex F 1
      ≤ (evalEqZero 1 (cMFieldProperties_2 I z.2.2.2 y) (evalEqZero_3 F' I c z).matrixGeneralLinearGroup).ex F 1 := hk _
    _ = (evalEqZero 1 (evalEqZero_3 F' I c z) (cMFieldProperties_2 I z.2.2.2 y).matrixGeneralLinearGroup).ex F' 1 := transposeIdentityMatrixEq hm _ _
    _ ≤ (evalEqZero 1 (cMFieldProperties_2 I z.2.2.2 x) (cMFieldProperties_2 I z.2.2.2 y).matrixGeneralLinearGroup).ex F' 1 := hc _
    _ = (evalEqZero 1 (cMFieldProperties_2 I z.2.2.2 x) (cMFieldProperties_2 I z.2.2.2 y)).ex F' 1 := leAntisymmMatrixEq one_pos (eqvInProof_2 _) eqvInProof_12
    _ ≤ B := hB

abbrev DualNumberFilterCondition (F F' : Flat) (I : Finset BinaryIndex) (r : CardMonoCondition (SubmoduleFinrankBoundCondition_2 I) (SubmoduleFinrankBoundCondition_2 I)) : Prop :=
  TagMatrixCondition_3 F (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)) 1 (cMFieldProperties_4 F' I) (evalEqZero_3 F I) r

theorem existsDualNumberOnePos (hm : ExpMulCondition F F') (hF : F.IsPositivelyHomogeneous) (hF' : F'.IsPositivelyHomogeneous) (I : Finset BinaryIndex) :
    ∃ r, DualNumberFilterCondition F F' I r ∧ r.LocSubmoduleCondition_2 :=
  existsDataAtToNNReal F dualNumber_2 one_pos _ _ dualNumberFilter_4 dualNumberFilter (dualNumberLeB hm hF hF')

theorem DualNumberFilterCondition.matrixGeneralLinearGroup (hm : ExpMulCondition F F') {r : CardMonoCondition (SubmoduleFinrankBoundCondition_2 I) (SubmoduleFinrankBoundCondition_2 I)} (h : DualNumberFilterCondition F F' I r) :
    DualNumberFilterCondition F' F I r.matrixGeneralLinearGroup := by
  have h' : TagMatrixCondition_3 F' (dualNumber_2 : Filter (ℕ × ValuationBoundUltrafilterCarrier)) 1 (cMFieldProperties_4 F I) (fun c z => (cMFieldProperties_4 F' I c z).matrixGeneralLinearGroup) r.matrixGeneralLinearGroup :=
    TagMatrixCondition_3.matrixGeneralLinearGroup hm @h
  rwa [funext₂ eIdentityEq] at h'

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
