module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.RankDimensionComparison.FinrankBound

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CompleteRankLattice L] {C : MeasurableSpaceMeasureFinCellData Ω L} {g : L ≃o L}
variable (C g) in
def ArithmeticAbelianHeightsCondition_2 (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem ArithmeticAbelianHeightsCondition_2.aevalIdentity_24 {E F : Set Ω} (hE : ArithmeticAbelianHeightsCondition_2 C g E) (hF : ArithmeticAbelianHeightsCondition_2 C g F) : ArithmeticAbelianHeightsCondition_2 C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.hCellIdentity E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem ArithmeticAbelianHeightsCondition_2.mvPolynomialNeAeval_2 {E F : Set Ω} (hE : ArithmeticAbelianHeightsCondition_2 C g E) (hF : ArithmeticAbelianHeightsCondition_2 C g F) : ArithmeticAbelianHeightsCondition_2 C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.hCellIdentity_2 E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem ArithmeticAbelianHeightsCondition_2.memIInter {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, ArithmeticAbelianHeightsCondition_2 C g (E β)) : ArithmeticAbelianHeightsCondition_2 C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.hCellEqTop, g.map_top]⟩ (fun _ a _ b => a.aevalIdentity_24 b)
    fun β _ => h β
theorem ArithmeticAbelianHeightsCondition_2.indicatorInProof_2 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, ArithmeticAbelianHeightsCondition_2 C g (E β)) : ArithmeticAbelianHeightsCondition_2 C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.cellEqBot, g.map_bot]⟩ (fun _ a _ b => a.mvPolynomialNeAeval_2 b)
    fun β _ => h β
end Fixed

section mEInProof
variable {B : Type} [Fintype B] [DecidableEq B]
theorem singleEqMorGt (β : B) (ω : subringInProof B) : natDegreeNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  rw [natDegreeNeEval, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [morGt]
theorem singleIdentity_52 (β : B) (ω : subringInProof B) : natDegreeNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [natDegreeNeEval, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem sumIdentity_406 (t : B → ℝ≥0) (ω : subringInProof B) : natDegreeNeEval 0 t ω = ∑ β, t β * (ω β).2 := by simp [natDegreeNeEval]
omit [DecidableEq B] in
theorem sumIdentity_175 (s : B → ℝ≥0) (ω : subringInProof B) : natDegreeNeEval s 0 ω = ∑ β, s β * (ω β).1 := by simp [natDegreeNeEval]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ} (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData)

theorem zModIdentity_3 (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, rank (g S) = rank S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.idealMvPowerSeries P) = X.idealMvPowerSeries P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → ArithmeticAbelianHeightsCondition_2 X.C g {ω | c ≤ natDegreeNeEval s t ω} := fun s t c h =>
    ⟨measurableSetBound_2 s t c, by rw [← X.oneIdentity_7, hg, X.fix z s t c h]⟩
  have v : ∀ β c, ArithmeticAbelianHeightsCondition_2 X.C g {ω | c ≤ morGt ω β} := fun β c => by
    simpa only [singleEqMorGt] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, ArithmeticAbelianHeightsCondition_2 X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [singleIdentity_52] using level 0 (Pi.single β 1) 0 zero_le
  have sum : ArithmeticAbelianHeightsCondition_2 X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [sumIdentity_406] using level 0 1 P.N zero_le
  have M : ArithmeticAbelianHeightsCondition_2 X.C g P.subringInProof_28 := by
    rw [IdealIndRenameBindData.subringInProof_28, Set.ofPred_forall]
    exact .memIInter fun β => (v β P.A).aevalIdentity_24 (x β)
  have out : ArithmeticAbelianHeightsCondition_2 X.C g {ω | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .indicatorInProof_2 fun β => v β _
  exact ⟨g, len, hg, M.2, (M.aevalIdentity_24 (out.mvPolynomialNeAeval_2 sum)).2⟩

theorem cellEqFIff {E : Set (subringInProof B)} (hE : MeasurableSet E) : rank (X.C.cell E) = (existsCastSubmatrix j κ).real E := by
  rw [← X.law]
  exact X.C.hCellEqReal E hE

theorem realIdentity_14 (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y 0 s t c ⊔ X.idealMvPowerSeries P) = (existsCastSubmatrix j κ).real (P.subringInProof_28 ∩ {ω | c ≤ natDegreeNeEval s t ω} ∪ P.subringInProof_50) := by
  have inter := P.measurableSetSubring.inter (measurableSetBound_2 s t c)
  rw [← cellEqFIff X (inter.union P.measurableSetSubring_3), X.C.hCellIdentity_2 _ _ inter P.measurableSetSubring_3,
    X.C.hCellIdentity _ _ P.measurableSetSubring (measurableSetBound_2 s t c), X.oneIdentity_7]
  rfl

theorem realIdentity_7 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y z s t c ⊔ X.idealMvPowerSeries P) = (existsCastSubmatrix j κ).real (P.subringInProof_28 ∩ {ω | c ≤ natDegreeNeEval s t ω} ∪ P.subringInProof_50) := by
  obtain ⟨g, len, hg, hM, hO⟩ := zModIdentity_3 X P z
  rw [← realIdentity_14 X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.idealMvPowerSeries P), g.map_sup, g.map_inf, hg, hM, hO]

omit [DecidableEq B] in
theorem subringStrictBound_2 {ω : subringInProof B} (h : ω ∈ P.subringInProof_28) (h' : ω ∉ P.subringInProof_50) :
    ω ∈ P.subringInProof_49 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩

theorem aevalIdentityLeReal (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    rank (X.M P ⊓ X.Y z (aevalIdentity_3 T) 0 (T.card * P.A - θ) ⊔ X.idealMvPowerSeries P) - rank (X.idealMvPowerSeries P) ≤
      (existsCastSubmatrix j κ).real (P.subringInProof_55 (CoeffEvalCondition (fun β => aevalIdentity_3 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [realIdentity_7, MatrixMvPolynomialMatrixZeroLocus.idealMvPowerSeries, cellEqFIff X P.measurableSetSubring_3, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.subringInProof_50
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := subringStrictBound_2 P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, sumIdentity_175, aevalIdentityEqSum] at hω
  have powNeZero := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [morGt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at powNeZero
  rw [aevalIdentityEqSum]
  linarith

theorem subLeAnalyticAt (t : B → ℝ≥0) (γ : ℝ) : rank (X.M P ⊓ X.Y 0 0 t γ ⊔ X.idealMvPowerSeries P) - rank (X.idealMvPowerSeries P) ≤
    X.analyticAtInProof P - (existsCastSubmatrix j κ).real (P.subringInProof_55 (CoeffEvalCondition (fun β => t β) (γ - 1) P.N)) := by
  have le : X.idealMvPowerSeries P ≤ X.M P :=
    X.C.cellBound P.measurableSetSubring_3 P.measurableSetSubring
      (Filter.Eventually.of_forall fun _ hω => hω.1)
  have disjointSpan : Disjoint (P.subringInProof_28 ∩ {ω | γ ≤ natDegreeNeEval 0 t ω} ∪ P.subringInProof_50) (P.subringInProof_55 (CoeffEvalCondition (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, sumIdentity_406] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.subringInProof_28 ∩ {ω | γ ≤ natDegreeNeEval 0 t ω} ∪ P.subringInProof_50 ∪ P.subringInProof_55 (CoeffEvalCondition (fun β => t β) (γ - 1) P.N) ⊆ P.subringInProof_28 :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := existsCastSubmatrix j κ) sub
  rw [measureReal_union disjointSpan (P.measurableSetSubring_6 (measurableSetInProof_3 _ _ _))] at add
  rw [realIdentity_7, MatrixMvPolynomialMatrixZeroLocus.analyticAtInProof, RealValuedLattice.rel, inf_eq_right.2 le, subCardEq, subCardEq, MatrixMvPolynomialMatrixZeroLocus.M, cellEqFIff X P.measurableSetSubring]
  linarith
end mEInProof

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
