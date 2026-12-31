import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroTotalRowCoordinateTransfer
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroExtensionality


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_order_zero_small_diagonal_measured_avoid_l
    {ω μ K X R U Y f D : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (hDX : M.mem D X)
    (hDread : ∀ ξ, M.mem ξ D ↔ M.mem ξ μ ∧ Rd_entry_d ξ ξ f)
    (hDsmall : ¬ M.mem D U) :
    ∃ A, M.mem A U ∧ ∀ ξ, M.mem ξ A → ¬ Rd_entry_d ξ ξ f := by
  obtain_dep ⟨c, sourceModel⟩ := owner.code
  let ρ : Env M 1 := ⟨fun _ => D, fun _ => D⟩
  let φ : BinarySchema 1 := { code := closedₛ
    (.neg (.mem (.bound 1) (.bound 2))) }
  have hφ : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .neg (.mem (.bound 1) (.bound 2))
  have sat ξ : φ.denote ρ ξ ξ ↔ ¬ M.mem ξ D := by
    simp only [schema_eval, φ, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
    rfl
  have hρ : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases hDX (fun i => Fin.elim0 i)
  obtain_dep ⟨A, hAX, read⟩ := js_source_diagonal_subset_l Z owner.omega
    owner.transitive sourceModel owner.theory owner.cardinal_mem φ hφ ρ hρ
  have readA ξ : M.mem ξ A ↔ M.mem ξ μ ∧ ¬ M.mem ξ D := by
    simpa only [sat, true_and] using read ξ
  have hAμ : M.MemberSubset A μ := fun ξ hξ => ((readA ξ).mp hξ).1
  have hDμ : M.MemberSubset D μ := fun ξ hξ => ((hDread ξ).mp hξ).1
  have hAU : M.mem A U := by
    rcases cert.ultra.decides D A hDX hDμ hAX readA with hDU | hAU
    · exact (hDsmall hDU).elim
    · exact hAU
  refine ⟨A, hAU, ?_⟩
  intro ξ hξA hdiag
  exact ((readA ξ).mp hξA).2 ((hDread ξ).mpr ⟨hAμ ξ hξA, hdiag⟩)

theoremₛ js_order_zero_small_diagonal_measured_seed_excludes_l
    {ω μ K X R U Y μ' n a γ zero i b f D : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U cert.p cert.F cert.C n a γ zero)
    (ha : Fn0_d n cert.C a) (hi : M.mem i n) (hib : Rd_entry_d i b a)
    (hif : Rd_entry_d i f data.originals)
    (hDX : M.mem D X)
    (hDread : ∀ ξ, M.mem ξ D ↔ M.mem ξ μ ∧ Rd_entry_d ξ ξ f)
    (hDsmall : ¬ M.mem D U) :
    ¬ Rd_entry_d i μ γ := by
  obtain_dep ⟨A, hAU, avoid⟩ :=
    js_order_zero_small_diagonal_measured_avoid_l Z owner cert hDX hDread hDsmall
  exact js_order_zero_measured_coordinate_excludes_seed_l Z owner cert data
    ha hi hib hif ⟨A, hAU, avoid⟩

/-- On an actual order-zero measure, an ordinal bound on the values of a
source representative supplies a measure-one avoidance set. -/
theoremₛ js_order_zero_bounded_coordinate_measured_avoid_l
    {ω μ K X R U P f α : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (lim : M.IsLimitOrdinal μ) (hP : M.mem P X) (power : Source_d X μ P)
    (measure : Js_phalanx_normal_measure_d X μ U)
    (hα : M.mem α μ) (ordinal : M.IsOrdinal α)
    (bounded : ∀ ξ x, Rd_entry_d ξ x f → M.mem x α) :
    ∃ A, M.mem A U ∧ ∀ ξ, M.mem ξ A → ¬ Rd_entry_d ξ ξ f := by
  obtain_dep ⟨_, _, _, _, tails⟩ :=
    js_collapsing_order_zero_ultrapower_map_l Z owner lim hP power measure
  obtain_dep ⟨A, hAU, above⟩ := tails α hα
  refine ⟨A, hAU, ?_⟩
  intro ξ hξ diagonal
  have hξα := bounded ξ ξ diagonal
  exact KP.mem_irrefl_d (ZF.modelsKP Z) α
    (ordinal.transitive ξ hξα α (above ξ hξ))

/-- Exclude a seed coordinate using the range bound of its original
representative and the tails of the same normal measure. -/
theoremₛ js_order_zero_bounded_coordinate_measured_seed_excludes_l
    {ω μ K X R U Y μ' n a γ zero i b f α P : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U cert.p cert.F cert.C n a γ zero)
    (ha : Fn0_d n cert.C a) (hi : M.mem i n) (hib : Rd_entry_d i b a)
    (hif : Rd_entry_d i f data.originals)
    (lim : M.IsLimitOrdinal μ) (hP : M.mem P X) (power : Source_d X μ P)
    (measure : Js_phalanx_normal_measure_d X μ U)
    (hα : M.mem α μ) (ordinal : M.IsOrdinal α)
    (bounded : ∀ ξ x, Rd_entry_d ξ x f → M.mem x α) :
    ¬ Rd_entry_d i μ γ := by
  have avoid := js_order_zero_bounded_coordinate_measured_avoid_l Z owner
    lim hP power measure hα ordinal bounded
  exact js_order_zero_measured_coordinate_excludes_seed_l Z owner cert data ha hi hib hif avoid

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
