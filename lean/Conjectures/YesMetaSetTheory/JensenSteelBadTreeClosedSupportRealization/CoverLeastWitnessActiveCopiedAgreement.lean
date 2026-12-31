import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessBackgroundFullComparison

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Recover background comparison by reflection and use the same literal
short support graph for both native ultrapowers and their common image layer. -/
theoremₛ js_least_witness_active_copied_two_sided_agreement_l
    {ω κ ν L K K' J J' E α X X' R R' Yshift shift zero one A l
      Ftop TopSpace G' κt Lt Kt Yt St N N' R₀ R₁ Ft cX cY b b' π σ
      sideCode : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (sideFamily : Em_source_d ω κ L X' Ftop)
    (sideCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X' Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d E)
    (commonRank : ∃ V β, M.mem V X ∧ M.mem V X' ∧
      Vr_d X β V ∧ Vr_d X' β V ∧ M.IsLimitOrdinal β ∧ M.mem ν V)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κt Kt Yt St)
    (targetFamily : Em_source_d ω κt Lt Yt Ft)
    (targetCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κt Lt Yt Ft)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) cY Yt St)
    (hπ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cX cY X Yt π) (hκ : Rd_entry_d κ κt π)
    (owner : M.TransitiveSet N) (owner' : M.TransitiveSet N')
    (h₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N R₀) (h₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' R₁)
    (hσ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N R₀) (hωN : M.mem ω N)
    (hL : Rd_entry_d L Lt σ) (hF : Rd_entry_d Ftop Ft σ)
    (agree : Ea_maps_d ω κ X π σ)
    (targetComparison : Ep_limit_d Z ω κt Lt Yt St Ft)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) cX X R)
    (sideComparison : Ep_limit_d Z ω κ L X' R' Ftop)
    (hm' : Smem_d (kp_pair_l (ZF.modelsKP Z)) sideCode X' R')
    (cutG' : Momega_support_cut_d ω ν Ftop G') :
    ∃ q c C W q' c' C' W' r H G τ i i' d j d' j' Y S Y' S' B₀ B₁,
      Ep_limit_d Z ω κ L X R Ftop ∧
      Ec_limit_d Z ω cX X cY Yt π σ q q' c C W c' C' W' ∧
      M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      M.mem G X ∧ Momega_support_cut_d ω ν H G ∧
      Momega_support_cut_d ω ν Ftop G ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H) ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U Ftop) ∧
      (∀ G₀, Momega_support_cut_d ω ν Ftop G₀ → G = G₀) ∧
      Em_source_d ω κ ν X G ∧
      Momega_active_measure_d ω X A one ν G ∧
      G = G' ∧
      Em_source_d ω κ ν X' G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X' G ∧
      Ea_agree_d ω ν X X' ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' C C' τ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cX c X C i ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cY c' Yt C' i' ∧
      (∀ B E, Rd_entry_d B E τ ↔
        M.mem B C ∧ ∃ u, Rd_entry_d u B q ∧ Ec_node_d π σ q' u E) ∧
      (∀ x x' B E, Rd_entry_d x x' π → Rd_entry_d x B i →
        (Rd_entry_d B E τ ↔ Rd_entry_d x' E i')) ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G cX d j ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G sideCode d' j' ∧
      It_source_d Z ω d ∧ It_source_d Z ω d' ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S' ∧
      Rd_entry_d ν B₀ j ∧ Rd_entry_d ν B₁ j' ∧ B₀ = B₁ ∧
      (∀ x y, M.mem x ν → (Rd_entry_d x y j ↔ Rd_entry_d x y j')) ∧
      (∀ x y, M.mem x B₀ → M.mem y B₀ →
        (Rd_entry_d x y S ↔ Rd_entry_d x y S')) := by
  obtain_dep ⟨comparison, ⟨q, c, C, W, q', c', C', W', copyGraph⟩,
      ⟨r, H, G, rX, rE, row, gX, fullCut, topCut, rowEntry, topEntry,
        unique, shortFamily, measure, ⟨d, j, ultra, newSource⟩⟩⟩ :=
    js_least_witness_active_background_full_comparison_l Z oa lev source shiftMap top family
      topCoherent active ne zeroX oneX oL κν νL wide.cardinal_mem νl activeAt indexed
      target targetFamily targetCoherent targetCode hπ hκ owner owner' h₀ h₁ hσ theory
      hωN hL hF agree targetComparison hm
  have copyRows := copyGraph
  obtain_dep ⟨τ, i, i', τmap, sourceMap, targetMap, copied, square, _, _⟩ := copyRows
  have sameGraph : G = G' := topCut.unique_l Z.1 cutG'
  have below : M.MemberSubset ν L := oL.transitive ν νL
  have shortFamily' : Em_source_d ω κ ν X' G :=
    Momega_support_cut_d.source_family_l Z sideFamily below topCut
  have shortCoherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X' G :=
    js_least_witness_active_cut_coherence_l Z sideCoherent below topCut
  obtain_dep ⟨qg', cg', Cg', Vg', ⟨cert'⟩⟩ :=
    js_least_witness_active_canonical_ultrapower_l Z source' shortFamily' shortCoherent'
  obtain_dep ⟨d', j', ultra', newSource'⟩ :=
    js_least_witness_active_limit_it_ultra_l Z source' sideFamily sideCoherent below topCut
      sideComparison cert' hm'
  obtain_dep ⟨Y, S, hn, _⟩ := ultra.target_mem_l Z
  obtain_dep ⟨Y', S', hn', _⟩ := ultra'.target_mem_l Z
  obtain_dep ⟨B₀, _, image⟩ :=
    (ultra.elementary_l Z hm.1 hn.1).1.1.2.2 ν wide.cardinal_mem
  obtain_dep ⟨B₁, _, image'⟩ :=
    (ultra'.elementary_l Z hm'.1 hn'.1).1.1.2.2 ν wide'.cardinal_mem
  obtain_dep ⟨V, β, hVX, hVX', rank, rank', hβ, hν⟩ := commonRank
  have initial : Ea_agree_d ω ν X X' :=
    js_least_witness_common_rank_finite_agreement_l Z wide wide' hVX rank hVX' rank' hβ hν
  obtain ⟨sameImage, sameEdges, sameRelation⟩ :=
    js_least_witness_active_index_initial_segment_ultrapower_l Z source source' wide wide'
      shortFamily initial oν κν hm hm' hn hn' ultra ultra' image image'
  refine ⟨q, c, C, W, q', c', C', W', r, H, G, τ, i, i', d, j, d', j', Y, S,
    Y', S', B₀, B₁, comparison, copyGraph, rX, rE, row, gX, fullCut, topCut,
    rowEntry, topEntry, unique, shortFamily, measure, sameGraph, shortFamily',
    shortCoherent', initial, τmap, sourceMap, targetMap, copied, square, ultra,
    ultra', newSource, newSource', hn, hn', image, image', sameImage, sameEdges,
    sameRelation⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
