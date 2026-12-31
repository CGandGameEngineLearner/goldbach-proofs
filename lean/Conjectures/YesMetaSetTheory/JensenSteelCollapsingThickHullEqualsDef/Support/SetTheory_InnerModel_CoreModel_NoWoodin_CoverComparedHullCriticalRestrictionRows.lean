import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullCommonCriticalCopyStep
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.FunctionSemantics
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_common_critical_shift_function_restriction_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K' Y C σ f f' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X R)
    (hXOwner : M.mem X OwnerX)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (hσ : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π C)
    (hValues : ∀ i x, M.mem i D → Rd_entry_d i x f → M.mem x C)
    (graphImage : Rd_entry_d f f' π) :
    Js_cover_common_critical_shift_function_d D σ f f' := by
  have fnF := hf.at_l Z.1 hD
  have fnF' := hf'.at_l Z.1 hD
  have hDX := source.space_mem_l Z hnω hD
  have hDOwner := owner.transitive X hXOwner D hDX
  have fixed := js_cover_common_critical_space_and_supports_fixed_l Z owner targetTransitive
    ownerModel targetModel compare critical κBelowHigh hnω hDOwner hD
  have transfer (i x y : M.Domain) (hii : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i i π)
      (hxy : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y π) :
      Rd_entry_d i x f ↔ Rd_entry_d i y f' := by
    have tr := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive targetTransitive
      ownerModel targetModel compare (n := 3)
      (rd_entry0_m (.bound 2) (.bound 1) .newest)
      (by simp -implicitDefEqProofs)
      (rd_entry0_delta_l ..)
      ⟨Fin.cases f (Fin.cases x (fun _ => i)), fun _ => i⟩
      ⟨Fin.cases f' (Fin.cases y (fun _ => i)), fun _ => i⟩
      (Fin.cases graphImage (Fin.cases hxy (fun _ => hii)))
    simp only [schema_eval, rd_entry0_sat_l Z.1] at tr
    exact tr
  refine ⟨?_, ?_⟩
  · intro i x hi hix
    have hxX := (fnF.bound_l hix).2
    have hxOwner := owner.transitive X hXOwner x hxX
    obtain_dep ⟨y, _, hxy⟩ := compare.1.1.2.2 x hxOwner
    have hxyσ := (hσ.2 x y).mpr ⟨hValues i x hi hix, hxy⟩
    exact ⟨y, hxyσ, (transfer i x y (fixed.2.1 i hi) hxy).mp hix⟩
  · intro i y hi hiy
    obtain_dep ⟨x, hxX, hix⟩ := fnF.2.1 i hi
    have hxOwner := owner.transitive X hXOwner x hxX
    obtain_dep ⟨z, _, hxz⟩ := compare.1.1.2.2 x hxOwner
    have hxzσ := (hσ.2 x z).mpr ⟨hValues i x hi hix, hxz⟩
    have hiz := (transfer i x z (fixed.2.1 i hi) hxz).mp hix
    have zy : z = y := (fn0_function_l (ZF.modelsKP Z) fnF').1.2 i z y hiz hiy
    exact ⟨x, zy ▸ hxzσ, hix⟩

theoremₛ js_cover_common_critical_shift_function_graph_image_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K' Y f f' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X R)
    (hXOwner : M.mem X OwnerX)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (graphImage : Rd_entry_d f f' π) :
    Js_cover_common_critical_shift_function_d D π f f' := by
  have fnF := hf.at_l Z.1 hD
  have hπrestriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) π π OwnerX := by
    refine ⟨compare.1.1.1.1, fun x y => ?_⟩
    exact ⟨fun h => ⟨compare.1.1.input_mem_of_pairMember h, h⟩, And.right⟩
  exact js_cover_common_critical_shift_function_restriction_l Z owner targetTransitive
    ownerModel targetModel compare critical κBelowHigh source hXOwner hnω hD hf hf'
    hπrestriction
    (fun i x hi hix => owner.transitive X hXOwner x (fnF.bound_l hix).2)
    graphImage

theoremₛ js_cover_common_critical_repr_eq_of_function_graph_images_l
    {ω κ μ K K' OwnerK OwnerX OwnerR c d OwnerY OwnerS π high highImage
      L L' X R Y S F F' J O Zg A p T V q C W J' O' Zg' A' p' T' V' q' C' W'
      a a' n D f g f' g' E H E' H' U U' N N' σ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ OwnerK OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hXOwner : M.mem X OwnerX)
    (family : Em_source_d ω κ L X F)
    (family' : Em_source_d ω κ L' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Zg A p T V)
    (limit : Di_limit_d A p T V q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L' Y S F' J' O' Zg' A' p' T' V')
    (limit' : Di_limit_d A' p' T' V' q' C' W')
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (ha : Fn0_d n L a) (ha' : Fn0_d n L' a')
    (haU : Rd_entry_d a U F) (haU' : Rd_entry_d a' U' F')
    (hUU' : Rd_entry_d U U' π)
    (hf : Ep_fun_d κ X n f) (hg : Ep_fun_d κ X n g)
    (hf' : Ep_fun_d κ Y n f') (hg' : Ep_fun_d κ Y n g')
    (he : Ep_repr_d q a f E) (hh : Ep_repr_d q a g H)
    (he' : Ep_repr_d q' a' f' E') (hh' : Ep_repr_d q' a' g' H')
    (hσ : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) σ N N')
    (hσπ : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π N)
    (hXN : M.mem X N)
    (hNTransitive : M.TransitiveSet N)
    (graphImageF : Rd_entry_d f f' π)
    (graphImageG : Rd_entry_d g g' π) :
    E = H ↔ E' = H' := by
  have fnF := hf.at_l Z.1 hD
  have fnG := hg.at_l Z.1 hD
  have valuesF : ∀ i x, M.mem i D → Rd_entry_d i x f → M.mem x N := by
    intro _ x _ hix
    exact hNTransitive X hXN x (fnF.bound_l hix).2
  have valuesG : ∀ i x, M.mem i D → Rd_entry_d i x g → M.mem x N := by
    intro _ x _ hix
    exact hNTransitive X hXN x (fnG.bound_l hix).2
  have shiftF := js_cover_common_critical_shift_function_restriction_l Z owner targetTransitive
    ownerModel targetModel compare critical κBelowHigh source hXOwner hnω hD hf hf'
    hσπ valuesF graphImageF
  have shiftG := js_cover_common_critical_shift_function_restriction_l Z owner targetTransitive
    ownerModel targetModel compare critical κBelowHigh source hXOwner hnω hD hg hg'
    hσπ valuesG graphImageG
  exact js_cover_common_critical_repr_eq_l Z owner targetTransitive ownerModel targetModel compare
    critical κBelowHigh source target hXOwner family family' system limit system' limit' hnω hD
    ha ha' haU haU' hUU' hf hg hf' hg' he hh he' hh' hσ shiftF shiftG

theoremₛ js_cover_common_critical_repr_eq_of_comparison_graph_images_l
    {ω κ μ K K' OwnerK OwnerX OwnerR c d OwnerY OwnerS π high highImage
      L L' X R Y S F F' J O Zg A p T V q C W J' O' Zg' A' p' T' V' q' C' W'
      a a' n D f g f' g' E H E' H' U U' N N' σ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ OwnerK OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hXOwner : M.mem X OwnerX)
    (family : Em_source_d ω κ L X F)
    (family' : Em_source_d ω κ L' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Zg A p T V)
    (limit : Di_limit_d A p T V q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L' Y S F' J' O' Zg' A' p' T' V')
    (limit' : Di_limit_d A' p' T' V' q' C' W')
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (ha : Fn0_d n L a) (ha' : Fn0_d n L' a')
    (haU : Rd_entry_d a U F) (haU' : Rd_entry_d a' U' F')
    (hUU' : Rd_entry_d U U' π)
    (hf : Ep_fun_d κ X n f) (hg : Ep_fun_d κ X n g)
    (hf' : Ep_fun_d κ Y n f') (hg' : Ep_fun_d κ Y n g')
    (he : Ep_repr_d q a f E) (hh : Ep_repr_d q a g H)
    (he' : Ep_repr_d q' a' f' E') (hh' : Ep_repr_d q' a' g' H')
    (hσeq : σ = π) (hNeq : N = OwnerX) (hN'eq : N' = OwnerY)
    (graphImageF : Rd_entry_d f f' π)
    (graphImageG : Rd_entry_d g g' π) :
    E = H ↔ E' = H' := by
  subst σ
  subst N
  subst N'
  have hπ : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) π OwnerX OwnerY := compare.1
  have shiftF := js_cover_common_critical_shift_function_graph_image_l Z owner targetTransitive
    ownerModel targetModel compare critical κBelowHigh source hXOwner hnω hD hf hf' graphImageF
  have shiftG := js_cover_common_critical_shift_function_graph_image_l Z owner targetTransitive
    ownerModel targetModel compare critical κBelowHigh source hXOwner hnω hD hg hg' graphImageG
  exact js_cover_common_critical_repr_eq_l Z owner targetTransitive ownerModel targetModel compare
    critical κBelowHigh source target hXOwner family family' system limit system' limit' hnω hD
    ha ha' haU haU' hUU' hf hg hf' hg' he hh he' hh' hπ shiftF shiftG

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
