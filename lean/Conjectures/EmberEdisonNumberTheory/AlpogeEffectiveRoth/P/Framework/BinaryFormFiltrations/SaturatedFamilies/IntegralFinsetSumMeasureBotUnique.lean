module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.StepGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.CeilSubIntCastStep

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
theorem IsL2Filtration.lowInt {L : Type*} [CompleteRankLattice L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    IsL2Filtration f := by
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := L2Filtration.integrableOnGtIoi anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c - ε / 2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le

namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section
variable {J : Type} [Fintype J]
theorem iffEquivIdentity (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (piSubspace A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  FiniteMassSubmoduleSystem.iffIInfLeOfFinite.trans (forall_congr' fun j => SubmoduleSystem.Sub.comapSubmoduleIff_2 (f := fun _ : Unit => j))
theorem sumIdentity_7 (A : J → M.Sub Unit) : FiniteMassSubmoduleSystem.rank (piSubspace A) = ∑ j, FiniteMassSubmoduleSystem.rank (A j) := by
  have e : piSubspace A = (SubmoduleSystem.Sub.pi A).comap (selImpl K (Equiv.uniqueProd J Unit)) := SubmoduleSystem.Sub.ext fun x => by
    rw [iffEquivIdentity, SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.submoduleSystemIff]
    rfl
  rw [e, FiniteMassSubmoduleSystem.comapSubmoduleSel, FiniteMassSubmoduleSystem.submoduleSystemEqSum]
theorem submoduleSystemSubGt (A B : J → M.Sub Unit) : piSubspace A ⊓ piSubspace B = piSubspace fun j => A j ⊓ B j := SubmoduleSystem.Sub.ext fun x =>
  ((and_congr (iffEquivIdentity A x) (iffEquivIdentity B x)).trans forall_and.symm).trans (iffEquivIdentity (fun j => A j ⊓ B j) x).symm
theorem subTopUniqueLe {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : piSubspace A ≤ piSubspace B :=
  fun x hx => (iffEquivIdentity B x).2 fun j => h j ((iffEquivIdentity A x).1 hx j)
theorem subEqTop : piSubspace (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (iffEquivIdentity _ x).2 fun _ => trivial
theorem subEqBot_6 : piSubspace (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((iffEquivIdentity _ x).1 hx j) ()
theorem stepGt_11 (x : J → M.F) : IsL2Filtration fun a => piSubspace fun j => (x j).step a :=
  L2Filtration.stepGt_4 (f := piSubspace) (fun _ _ => subTopUniqueLe) subEqTop subEqBot_6
    (fun U V _ => by simp only [FiniteMassSubmoduleSystem.subCardEq, sumIdentity_7, Finset.sum_sub_distrib, le_refl]) x
def subInProof_42 (x : J → M.F) : L2Filtration (M.Sub J) := (stepGt_11 x).toL2Filtration
private theorem stepIdentity_82 (x : J → M.F) (a : ℝ) : (subInProof_42 x).step a = piSubspace fun j => (x j).step a := rfl
private theorem sumIdentity_361 (x y : J → M.F) : L2Filtration.jointRankMeasure (subInProof_42 x) (subInProof_42 y) = ∑ j, L2Filtration.jointRankMeasure (x j) (y j) :=
  L2Filtration.measureIdentity _ _ fun a b => by
    rw [stepIdentity_82, stepIdentity_82, submoduleSystemSubGt, FiniteMassSubmoduleSystem.subCardEq, sumIdentity_7, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => L2Filtration.jointRankMeasure_Ici_prod_Ici (x j) (y j) a b
private theorem sumIdentity_208 (x : J → M.F) : (subInProof_42 x).firstMoment = ∑ j, (x j).firstMoment := by
  simp only [fun j => L2Filtration.measureIdentity_7 (x j) (x j), L2Filtration.measureIdentity_7 (subInProof_42 x) (subInProof_42 x), sumIdentity_361]
  exact integral_finsetSum_measure fun j _ => L2Filtration.integrableGt_2 _ _
theorem matrixIdentity_142 (x y : J → M.F) : conePairing (subInProof_42 x) (subInProof_42 y) = ∑ j, conePairing (x j) (y j) := by
  simp only [L2Filtration.lowIdentity, sumIdentity_361]
  exact integral_finsetSum_measure fun j _ => L2Filtration.integrableGtMeasure_4 _ _
theorem stepIdentitySumIdentityGt (x y : J → M.F) : subInProof_42 x ⊞₂ subInProof_42 y = subInProof_42 fun j => x j ⊞₂ y j := by
  refine L2Filtration.zIdentity_6 (fun a b => ?_) ?_
  · rw [stepIdentity_82, stepIdentity_82, submoduleSystemSubGt]
    exact subTopUniqueLe fun j => L2Filtration.stepBoundInProof_3 _ _ a b
  · simp only [sumIdentity_208, L2Filtration.addIdentity, Finset.sum_add_distrib, le_refl]
theorem stepIdentityExactsGt (c : ℝ≥0) (x : J → M.F) : c • subInProof_42 x = subInProof_42 fun j => c • x j := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [stepIdentity_82, L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.zModEqCone, L2Filtration.constEqBot]
  split_ifs
  exacts [subEqTop.symm, subEqBot_6.symm, rfl]
end

private theorem IsIntegerStepWithin.computableGtRange {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) : z.LowStepFtopData R := CeilAddLeCeilSubIntCastTheory.StepCondition_6.existsComputableEffectiveCase h.1 h.2.1 h.2.2
private theorem lowNegLeNeg_2 {z : M.F} {R : ℕ} (h : CeilAddLeCeilSubIntCastTheory.StepCondition_6 z) {r : ℝ} (hr : z.LowStepFtopData r) (le : r ≤ R) :
    IsIntegerStepWithin z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
private theorem stepIdentity_15 (R : ℕ) (z : M.F) (a : ℝ) : (roundedTruncation R z).step a = (z.truncate R).step (⌈a⌉ : ℤ) := by
  simp only [roundedTruncation, L2Filtration.inlBoundEqStep, sub_zero, div_one, one_mul, zero_add]
theorem rangeStepIdentity (R : ℕ) (z : M.F) : IsIntegerStepWithin (roundedTruncation R z) R := by
  have range := L2Filtration.lowIteEqLeft z R
  refine ⟨fun a => by rw [stepIdentity_15, stepIdentity_15, Int.ceil_intCast], ?_, ?_⟩ <;> rw [stepIdentity_15]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
theorem IsIntegerStepWithin.zIdentity {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) : roundedTruncation R z = z :=
  L2Filtration.ext (funext fun a => by rw [stepIdentity_15, L2Filtration.LowStepFtopData.lamIdentity_2 (R := R) h.computableGtRange, ← h.1 a])
theorem IsIntegerStepWithin.mono {z : M.F} {R R' : ℕ} (h : IsIntegerStepWithin z R) (hR : R ≤ R') : IsIntegerStepWithin z R' :=
  lowNegLeNeg_2 h.1 h.computableGtRange (Nat.cast_le.2 hR)
theorem IsIntegerStepWithin.aevalIff : IsIntegerStepWithin (0 : M.F) 0 :=
  ⟨CeilAddLeCeilSubIntCastTheory.StepCondition_6.aevalIff, L2Filtration.constEqTop_2 (by simp), L2Filtration.constEqBot_3 (by simp)⟩
theorem IsIntegerStepWithin.box {z z' : M.F} {R R' : ℕ} (h : IsIntegerStepWithin z R) (h' : IsIntegerStepWithin z' R') : IsIntegerStepWithin (z ⊞₂ z') (R + R') :=
  lowNegLeNeg_2 (CeilAddLeCeilSubIntCastTheory.StepCondition_6.box h.1 h'.1) (CeilAddLeCeilSubIntCastTheory.sumConst h.computableGtRange h'.computableGtRange) (Nat.cast_add R R').ge
theorem IsIntegerStepWithin.stepEqIcc {z z' : M.F} {R R' : ℕ} (h : IsIntegerStepWithin z R) (h' : IsIntegerStepWithin z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [CeilAddLeCeilSubIntCastTheory.StepCondition_6.stepEqIcc h.1 h'.1, Int.ceil_intCast]
theorem IsIntegerStepWithin.smul {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (n : ℕ) : IsIntegerStepWithin ((n : ℝ≥0) • z) (n * R) :=
  lowNegLeNeg_2 (CeilAddLeCeilSubIntCastTheory.StepCondition_6.smul h.1 n) (h.computableGtRange.smul n) (by simp)
theorem IsIntegerStepWithin.natAbsInProof {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (q : ℤ) : IsIntegerStepWithin (z.shift q) (R + q.natAbs) := by
  have abs : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨CeilAddLeCeilSubIntCastTheory.StepCondition_6.natAbsInProof h.1 q, h.computableGtRange.low _ ?_, h.computableGtRange.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q : ℝ)]
  · linarith [le_abs_self (q : ℝ)]
theorem IsIntegerStepWithin.addEqRange {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) :
    z.firstMoment + R * M.mass = ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (z.step (R - i)) :=
  CeilAddLeCeilSubIntCastTheory.StepCondition_6.addEqRange h.1 h.computableGtRange
theorem IsIntegerStepWithin.powEqFinrank {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) :
    radius z ^ 2 = R ^ 2 * M.mass + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FiniteMassSubmoduleSystem.rank (z.step (R - i)) :=
  CeilAddLeCeilSubIntCastTheory.StepCondition_6.powEqFinrank h.1 h.computableGtRange
theorem IsIntegerStepWithin.matrixEqRange_2 {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (S : M.Sub Unit) :
    conePairing (L2Filtration.ofLatticeElement S) z + R * FiniteMassSubmoduleSystem.rank S = ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ z.step (R - i)) :=
  CeilAddLeCeilSubIntCastTheory.StepCondition_6.matrixEqRange_2 h.1 h.computableGtRange S

end BinaryForms
end ArithmeticProofFramework
