import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_AmbientCofinalityFromBoundedGraphPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceCofinalGraphPrefixes

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The shortest source-internal domain and its target have the same ambient cofinality. -/
theoremₛ js_source_shortest_domain_has_ambient_cofinality_l
    {ω c X R μ η τ : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hηX : M.mem η X) (cf : Js_internal_cofinality_d X μ η)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η) : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ := by
  have limit := js_source_shortest_domain_limit_l Z hω hX hm theory hηX cf
  obtain_dep ⟨f, hfX, cofinal⟩ := cf.cofinal
  obtain_dep ⟨σ, hσ⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z limit
  have same := js_cofinal_map_ambient_cofinality_eq_l Z limit cf.limit.1 cofinal
    (fun d hd => (js_source_shortest_prefix_bounded_l Z hω hX hm theory hηX hfX cf
      cofinal d hd).imp fun b hb => ⟨hb.1, fun i y hi iy => Or.inr (hb.2 i y hi iy)⟩) σ τ hσ ambient
  exact same ▸ hσ

/-- A forbidden ambient cofinality for the critical point rules out discontinuity
    of this successor ultrapower at a source limit of that cofinality. -/
theoremₛ js_source_ultrapower_continuous_of_ambient_cofinality_l
    {ω κ K L X R F c d Y S j κ' η Γ τ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (family : Em_source_d ω κ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ') (hη : M.mem η X) (limit : M.IsLimitOrdinal η)
    (image : Rd_entry_d η Γ j) (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η)
    (forbidden : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ κ) :
    ∀ x, M.mem x Γ → ∃ b y, M.mem b η ∧ Rd_entry_d b y j ∧ M.mem x y := by
  apply Classical.byContradiction
  intro gap
  have cf := js_source_ultrapower_discontinuity_internal_cf_l Z source mx my family
    actual crit hη limit image gap
  exact forbidden (js_source_shortest_domain_has_ambient_cofinality_l Z source.omega
    source.transitive mx source.theory hη cf ambient)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
