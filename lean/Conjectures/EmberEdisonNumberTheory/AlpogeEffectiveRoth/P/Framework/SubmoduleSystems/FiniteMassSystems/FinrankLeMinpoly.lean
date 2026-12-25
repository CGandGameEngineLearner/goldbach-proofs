module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.QuotientAndGradedSystems.SubLeS
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.GenXIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]
open RadialMetricAction
theorem iccIff {x x' : M.F} (h : L2Filtration.IsOpposite x x') (a : ℝ) (ha : x.rankMeasure {a} = 0) :
    ∃ e : M.toSubmoduleSystem.subalgebraEnd, e * e = e ∧ SubmoduleSystem.Sub.subInProof_3 e ⊤ = x.step a ∧ SubmoduleSystem.Sub.subInProof_3 (1 - e) ⊤ = x'.step (-a) :=
  SubmoduleSystem.mulEqSub (h.isComplLinearMap ha)
theorem sEqStep {x x' : M.F} (h : L2Filtration.IsOpposite x x') (_hm : x.firstMoment = 0) (S : M.Sub Unit) : L2Filtration.PairingsCancelAt x x' S ↔
    ∀ a, x.rankMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := h.sEqStep_2 S
def finrankLeMinpoly (f : M.toSubmoduleSystem.subalgebraEnd) : ℝ := rank (SubmoduleSystem.Sub.subInProof_3 f (⊤ : M.Sub Unit))
theorem valueNonneg_36 (f : M.toSubmoduleSystem.subalgebraEnd) : 0 ≤ finrankLeMinpoly f := ENNReal.toReal_nonneg
theorem iffSubIffSub_2 {f : M.toSubmoduleSystem.subalgebraEnd} : finrankLeMinpoly f = 0 ↔ f = 0 :=
  ⟨fun h => ComplSubsetComplComplUnionTheory.subIff_8.1 (CompleteRankLattice.aEqBot (L := M.Sub Unit) h.le),
    fun h => by rw [finrankLeMinpoly, ComplSubsetComplComplUnionTheory.subIff_8.2 h, rank_bot]⟩
theorem addLeS (f g : M.toSubmoduleSystem.subalgebraEnd) : finrankLeMinpoly (f + g) ≤ finrankLeMinpoly f + finrankLeMinpoly g :=
  (powLePowLeftSuccLeSuccLe (SubmoduleSystem.Sub.addBound_11 f g ⊤)).trans (ComplSubsetComplComplUnionTheory.addBound_38 _ _)
theorem subBoundSubmoduleSystemEq (f : M.toSubmoduleSystem.subalgebraEnd) : finrankLeMinpoly (-f) = finrankLeMinpoly f := by rw [finrankLeMinpoly, ComplSubsetComplComplUnionTheory.negMemLeAntisymmEq, finrankLeMinpoly]
theorem mulBoundInProof_19 (f g : M.toSubmoduleSystem.subalgebraEnd) : finrankLeMinpoly (f * g) ≤ finrankLeMinpoly f ∧ finrankLeMinpoly (f * g) ≤ finrankLeMinpoly g :=
  ⟨powLePowLeftSuccLeSuccLe (ComplSubsetComplComplUnionTheory.subBound_9 f g), by rw [finrankLeMinpoly, SubmoduleSystem.Sub.mulIdentity_15]; exact ComplSubsetComplComplUnionTheory.valueNonneg_51 f _⟩
theorem addIdentity_145 {e e' : M.toSubmoduleSystem.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : finrankLeMinpoly (e + e') = finrankLeMinpoly e + finrankLeMinpoly e' := by
  obtain ⟨sup, inf⟩ := ComplSubsetComplComplUnionTheory.subIdentity_71 (ι := Unit) he heImpl h h'
  rw [finrankLeMinpoly, finrankLeMinpoly, finrankLeMinpoly, ← rank_sup_add_rank_inf, ← sup, inf, rank_bot, add_zero]
theorem subLeCard (f g : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) :
    RealValuedLattice.rankDistance (S.subInProof_3 f : M.Sub ι) (S.subInProof_3 g) ≤ 2 * Fintype.card ι * finrankLeMinpoly (f - g) := by
  have h₁ : _ ≤ _ * finrankLeMinpoly (f - g) := ComplSubsetComplComplUnionTheory.relLeCard f g S
  have h₂ : _ ≤ _ * finrankLeMinpoly (g - f) := ComplSubsetComplComplUnionTheory.relLeCard g f S
  rw [← neg_sub, subBoundSubmoduleSystemEq] at h₂
  rw [RealValuedLattice.relIdentity_2]
  linarith
theorem tendstoGtSubmoduleSystem_2 (f : ℕ → M.toSubmoduleSystem.subalgebraEnd)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, rank (SubmoduleSystem.Sub.subInProof_3 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleSystem.subalgebraEnd, Tendsto (fun n => rank (SubmoduleSystem.Sub.subInProof_3 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  ComplSubsetComplComplUnionTheory.existsLimSig f h
private def addGroupSeminorm (M : FiniteMassSubmoduleSystem.{u} R) : AddGroupSeminorm M.toSubmoduleSystem.subalgebraEnd where
  toFun := finrankLeMinpoly
  map_zero' := iffSubIffSub_2.2 rfl
  add_le' := addLeS
  neg' := subBoundSubmoduleSystemEq
theorem tendstoGtAtTop_16 {J : Type*} (f : J → M.toSubmoduleSystem.subalgebraEnd) (h : Summable fun j => finrankLeMinpoly (f j)) :
    ∃ g : M.toSubmoduleSystem.subalgebraEnd, Tendsto (fun s : Finset J => finrankLeMinpoly (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let := (addGroupSeminorm M).toSeminormedAddCommGroup
  have : CompleteSpace M.toSubmoduleSystem.subalgebraEnd := Metric.complete_of_cauchySeq_tendsto fun a ha => by
    simp only [Metric.cauchySeq_iff, dist_eq_norm] at ha
    exact (tendstoGtSubmoduleSystem_2 a ha).imp fun g hg => tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem appIdentity_12 (f : M.toSubmoduleSystem.subalgebraEndˣ) :
    ∃ φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem, SubAppCondition φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.subInProof_3 f.1 := by
  obtain ⟨φ, hφ⟩ := SubmoduleSystem.appIdentity_12 f
  have inj : Function.Injective f.1.1 :=
    Function.LeftInverse.injective fun w => LinearMap.congr_fun (congrArg Subtype.val f.inv_mul) w
  exact ⟨φ, fun ι _ A => by rw [hφ, ComplSubsetComplComplUnionTheory.addZero_2 inj], hφ⟩
theorem submoduleSystemLeS {Ω : Type*} [MeasurableSpace Ω] (C : MeasurableSpaceMeasureFinCellData Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toSubmoduleSystem.subalgebraEnd, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → SubmoduleSystem.Sub.subInProof_3 (e E) ⊤ = C.cell E) ∧
      ∀ S, C.MeasurableSetCellCondition S ↔ ∀ E, MeasurableSet E → SubmoduleSystem.Sub.subInProof_3 (e E) S ≤ S := by
  obtain ⟨e, he⟩ := ComplSubsetComplComplUnionTheory.subalgebraEndEqSub C
  exact ⟨e, ComplSubsetComplComplUnionTheory.univEqOne_3 he, fun _ _ => ComplSubsetComplComplUnionTheory.interEqMul he, fun _ _ => ComplSubsetComplComplUnionTheory.unionEqAdd_4 he, fun E hE => (he E hE).2.1,
    ComplSubsetComplComplUnionTheory.subLeS_2 he⟩
theorem genXIdentity {x x' : M.F} (h : L2Filtration.IsOpposite x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, L2Filtration.PairingsCancelAt x x' U)
    {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) : L2Filtration.PairingsCancelAt (subInProof_49 ι x) (subInProof_49 ι x') S := ComplSubsetComplComplUnionTheory.genXIdentity h h𝒰 hS
theorem xIdentity_28 (x : M.F) : subInProof_49 Unit x = x := ComplSubsetComplComplUnionTheory.xIdentity_28 x
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
