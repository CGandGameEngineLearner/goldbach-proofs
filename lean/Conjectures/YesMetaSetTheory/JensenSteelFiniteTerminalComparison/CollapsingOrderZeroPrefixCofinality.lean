import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CollapsingOrderZeroOmegaPrefix
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceCofinalGraphPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_AmbientCofinalityFromBoundedGraphPrefixes


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Restrict the image of the old cofinal graph to the old critical point.
Its values are the corresponding ordinal images below the old largest
cardinal. Acceptability puts the restriction in the actual Jensen initialSegment. -/
theoremₛ js_order_zero_omega_prefix_cofinal_graph_l
    {ω Ω E₁ α Y b B X R S c d j μ μ' γ Γ : M.Domain}
    (hω : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (oα : M.IsOrdinal α) (full : Ja_value_d E₁ α Y)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α) (ΩY : M.mem Ω Y)
    (ba : M.mem b α) (level : Ja_value_d E₁ b B) (height : Ra_height_d Ω B)
    (trX : M.TransitiveSet X) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (theoryX : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (theoryY : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y S)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ μ') (image : Rd_entry_d γ Γ j)
    (inside : Js_internal_cofinality_d X μ γ) (μγ : M.mem μ γ) (γΩ : M.mem γ Ω)
    (lowImages : ∀ x y, M.mem x γ → Rd_entry_d x y j → M.mem y γ) :
    ∃ s t g, M.mem s X ∧ Js_cofinal_map_d s μ γ ∧ Rd_entry_d s t j ∧
      M.mem g B ∧ Js_cofinal_map_d g μ γ ∧
      (∀ i y, Rd_entry_d i y g ↔ M.mem i μ ∧ Rd_entry_d i y t) ∧
      ∀ a, M.mem a μ → ∃ h, M.mem h γ ∧
        ∀ i y, M.mem i a → Rd_entry_d i y g → M.mem y h := by
  have trY := ja_value_trans_l (ZF.models_kpi_l Z) full
  have γX := map.1.1.input_mem_of_pairMember image
  have ΓY := map.1.1.output_mem_of_pairMember image
  have μY := trY Ω ΩY μ (card.1.transitive γ γΩ μ μγ)
  obtain_dep ⟨s, sX, cs⟩ := inside.cofinal
  obtain_dep ⟨t, tY, st⟩ := map.1.1.2.2 s sX
  have ct := (js_cofinal_graph_image_l Z hω trX trY mx my map st crit.image image).mp cs
  have μsub := map.ordinal_le_l Z hω trX trY mx my crit.image crit.ordinal
  obtain_dep ⟨g, gY, gΓ, restrict⟩ :=
    js_source_prefix_graph_l Z hω trY my theoryY μY ΓY tY μsub ct.1
  have point {i x y : M.Domain} (hi : M.mem i μ)
      (ix : Rd_entry_d i x s) (xy : Rd_entry_d x y j) : Rd_entry_d i y g :=
    (restrict i y).mpr ⟨hi, (map.entry_l Z hω trX trY mx my (crit.fixed i hi) xy st).mp ix⟩
  have entryLow i y (iy : Rd_entry_d i y g) : M.mem y γ := by
    have hi := (gΓ.bound_l iy).1
    obtain_dep ⟨x, xγ, ix⟩ := cs.1.2.1 i hi
    obtain_dep ⟨v, _, xv⟩ := map.1.1.2.2 x (trX γ γX x xγ)
    have eq := (fn0_function_l (ZF.modelsKP Z) gΓ).1.2 i v y (point hi ix xv) iy
    exact eq ▸ lowImages x v xγ xv
  have gγ : Fn0_d μ γ g := gΓ.retarget_l entryLow
  have bounded : Ra_bounded_d γ g := Or.inr fun p pg => by
    obtain_dep ⟨i, iμ, y, yγ, pair⟩ := gγ.1 p pg
    exact ⟨i, inside.limit.1.transitive μ μγ i iμ, y, yγ, pair⟩
  have gB := js_order_zero_omega_prefix_graph_l Z hω card oα full acc ΩY
    ba level height γΩ inside.limit gY bounded
  refine ⟨s, t, g, sX, cs, st, gB, ⟨gγ, ?_⟩, restrict, ?_⟩
  · intro a aγ
    obtain_dep ⟨i, iμ, x, xγ, ix, ax⟩ := cs.2 a aγ
    obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x (trX γ γX x xγ)
    exact ⟨i, iμ, y, lowImages x y xγ xy, point iμ ix xy,
      map.ordinal_le_l Z hω trX trY mx my xy (inside.limit.1.mem xγ) a ax⟩
  · intro a aμ
    obtain_dep ⟨h, hγ, bound⟩ :=
      js_source_shortest_prefix_bounded_l Z hω trX mx theoryX γX sX inside cs a aμ
    obtain_dep ⟨k, _, hk⟩ := map.1.1.2.2 h (trX γ γX h hγ)
    refine ⟨k, lowImages h k hγ hk, fun i y ia iy => ?_⟩
    have iμ := inside.ordinal.transitive a aμ i ia
    obtain_dep ⟨x, xγ, ix⟩ := cs.1.2.1 i iμ
    obtain_dep ⟨v, _, xv⟩ := map.1.1.2.2 x (trX γ γX x xγ)
    have eq := (fn0_function_l (ZF.modelsKP Z) gγ).1.2 i v y (point iμ ix xv) iy
    exact eq ▸ (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my map xv hk).mp (bound i x ia ix)

/-- The same retained segment has least internal cofinal domain `μ` when
it is contained in the old source. Read the witness from the actual
ultrapower graph and use its proper initialSegment bounds to transfer the ambient
cofinality of `γ` to `μ`. -/
theoremₛ js_order_zero_omega_prefix_internal_cofinality_l
    {ω Ω E₁ α Y b B X R S c d L F j μ μ' γ Γ τ : M.Domain}
    (hω : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (oα : M.IsOrdinal α) (full : Ja_value_d E₁ α Y)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α) (ΩY : M.mem Ω Y)
    (ba : M.mem b α) (level : Ja_value_d E₁ b B) (height : Ra_height_d Ω B)
    (trX : M.TransitiveSet X) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (theoryX : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (theoryY : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ μ') (image : Rd_entry_d γ Γ j)
    (inside : Js_internal_cofinality_d X μ γ) (μγ : M.mem μ γ) (γΩ : M.mem γ Ω)
    (lowImages : ∀ x y, M.mem x γ → Rd_entry_d x y j → M.mem y γ)
    (retained : M.MemberSubset B X) (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ γ) :
    ∃ s t g, M.mem s X ∧ Js_cofinal_map_d s μ γ ∧ Rd_entry_d s t j ∧
      M.mem g B ∧ Js_cofinal_map_d g μ γ ∧
      (∀ i y, Rd_entry_d i y g ↔ M.mem i μ ∧ Rd_entry_d i y t) ∧
      Js_internal_cofinality_d B μ γ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ := by
  have map := actual.elementary_l Z mx.1 my.1
  obtain_dep ⟨s, t, g, sX, cs, st, gB, cg, restrict, bounded⟩ :=
    js_order_zero_omega_prefix_cofinal_graph_l Z hω card oα full acc ΩY ba level height
      trX mx my map theoryX theoryY crit image inside μγ γΩ lowImages
  have μΩ := card.1.transitive γ γΩ μ μγ
  have insideB : Js_internal_cofinality_d B μ γ :=
    ⟨inside.ordinal, ((height μ).mp μΩ).1, inside.limit, ⟨g, gB, cg⟩,
      fun a f aμ fB => inside.least a f aμ (retained f fB)⟩
  have γX := map.1.1.input_mem_of_pairMember image
  have limμ := js_source_shortest_domain_limit_l Z hω trX mx theoryX γX inside
  obtain_dep ⟨σ, hσ⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z limμ
  have same := js_cofinal_map_ambient_cofinality_eq_l Z limμ inside.limit.1 cg
    (fun a aμ => (bounded a aμ).imp fun h hh =>
      ⟨hh.1, fun i y ia iy => Or.inr (hh.2 i y ia iy)⟩) σ τ hσ ambient
  exact ⟨s, t, g, sX, cs, st, gB, cg, restrict, insideB, same ▸ hσ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
