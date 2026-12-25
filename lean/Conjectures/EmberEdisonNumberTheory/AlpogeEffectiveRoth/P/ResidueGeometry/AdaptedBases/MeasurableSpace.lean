module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule

@[expose] public section

open MeasureTheory
noncomputable section
namespace ArithmeticProofFramework
variable {L : Type*} [CompleteRankLattice L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem L2Filtration.IsOpposite.botTop_2 {x x' : L2Filtration L} (h : L2Filtration.IsOpposite x x') : TopBotSupIInfSubtypeData {S | L2Filtration.PairingsCancelAt x x' S} :=
  let ⟨bot, top, sup, inf, lim⟩ := h.supClosedInclusion
  ⟨top, bot, fun _ ha _ hb => sup ha hb, fun _ ha _ hb => inf ha hb, fun _ ha => lim ha⟩

namespace TopBotSupIInfSubtypeData
variable (h : TopBotSupIInfSubtypeData 𝒟) (C : MeasurableSpaceMeasureFinCellData Ω L)

@[reducible] def measurableSpaceInProof_2 : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨.empty, C.cellEqBot ▸ h.bot, by rw [Set.compl_empty, C.hCellEqTop]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := by
    refine ⟨.iUnion fun i => (hE i).1, ?_, ?_⟩
    · rw [C.cellIdentity_2 fun i => (hE i).1]
      exact h.limSupMem fun i => (hE i).2.1
    · rw [Set.compl_iUnion, C.cellIdentity fun i => (hE i).1.compl]
      exact h.limInfMem fun i => (hE i).2.2

theorem measurableMeasurableSpace {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (totalDegreeIffEval : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.measurableSpaceInProof_2 C] g := by
  refine @measurable_of_Ici _ _ _ _ _ (h.measurableSpaceInProof_2 C) _ _ _ g fun a => ⟨hg measurableSet_Ici, up a, ?_⟩
  have below : (g ⁻¹' Set.Ici a)ᶜ = ⋃ n : ℕ, {ω | -a + 1 / (n + 1) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun lt => ?_, fun ⟨n, le⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
      exact ⟨n, by linarith⟩
    · linarith [(Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1))]
  rw [below, C.cellIdentity_2 fun n => measurableSet_le measurable_const hg.fun_neg]
  exact h.limSupMem fun n => totalDegreeIffEval _

include h in
theorem cellMembership {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (totalDegreeIffEval : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟) {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have measurableGtENNReal : Measurable[h.measurableSpaceInProof_2 C] g := @Measurable.of_eval _ _ _ (h.measurableSpaceInProof_2 C) _ g fun i =>
    h.measurableMeasurableSpace C ((measurable_pi_apply i).comp hg) (up i) (totalDegreeIffEval i)
  exact (measurableGtENNReal hF).2.1
end TopBotSupIInfSubtypeData

end ArithmeticProofFramework
