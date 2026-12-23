import Conjectures.YesMetaSetTheory.SharpNondomesticConsecutiveCriticalBlocks.TopExtenderBlockCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitCopyCoherence.TopExtenderLimitCopyGraph

/-! # 原顶测度与临界秩段在极限复制中的相容性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Along the two covering cones of a single top iteration, compatible copies
carry the limit critical point, support length, measure table and rank cut.
On earlier critical cuts the limit graph contains the same rows. -/
theoremₛ Nd_top_prefix_family_d.limit_copy_coherence_l
    {ω c₀ α T Q G E C β T' Q' G' E' C' d N W P d' Y S P' H U
      ν J Λ F A ν' J' Λ' F' A'}
    (history : Nd_top_prefix_family_d Z ω c₀)
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (h' : Nd_top_predicate_history_d Z ω c₀ β T' Q' G' E' C')
    (lim : M.IsLimitOrdinal α) (lim' : M.IsLimitOrdinal β)
    (left : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (right : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω β Q' G' d' Y S P')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y S)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (dst : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν' J' Y S)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν) (cof' : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C' β ν')
    (family : Em_source_d ω ν Λ N F) (family' : Em_source_d ω ν' Λ' Y F')
    (trace : Nd_top_predicate_d N F A) (trace' : Nd_top_predicate_d Y F' A')
    (sub : M.MemberSubset Λ N) (sub' : M.MemberSubset Λ' Y)
    (read : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (read' : ∀ z, M.mem z A' ↔ M.mem z Y ∧ Nd_top_limit_accept_d E' P' z)
    (rows : ∀ a V, Rd_entry_d a V F → Nd_top_limit_row_d N A a V)
    (rows' : ∀ a V, Rd_entry_d a V F' → Nd_top_limit_row_d Y A' a V)
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (fn' : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F')
    (stages : ∀ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val α → Rd_entry_d i.val (history.stage i).code Q ∧
      Rd_entry_d i.val (history.stage i).critical C ∧ Rd_entry_d i.val (history.stage i).move E)
    (stages' : ∀ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val β → Rd_entry_d i.val (history.stage i).code Q' ∧
      Rd_entry_d i.val (history.stage i).critical C' ∧ Rd_entry_d i.val (history.stage i).move E')
    (indices : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) H α β) (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) U)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α U)
    (copies : ∀ (i k : {i : M.Domain // M.IsOrdinal i}) s, Rd_entry_d i.val k.val H → Rd_entry_d i.val s U →
      Nd_top_payload_copy_d Z (history.stage i) (history.stage k) s)
    (squares : ∀ i j k l f s t, It_map_d G i j f → Rd_entry_d i k H → Rd_entry_d j l H →
      Rd_entry_d i s U → Rd_entry_d j t U → ∃ g, It_map_d G' k l g ∧
        ∀ x y a b, Rd_entry_d x y f → Rd_entry_d x a s → Rd_entry_d y b t → Rd_entry_d a b g) :
    ∃ t V V', Nd_top_limit_copy_d Z ω d N d' Y P P' H U t ∧
      Rd_entry_d ν ν' t ∧ Rd_entry_d Λ Λ' t ∧ Rd_entry_d F F' t ∧
      Nd_rank_cut_d N ν V ∧ Nd_rank_cut_d Y ν' V' ∧ Rd_entry_d V V' t ∧
      (∀ x, M.mem x V ↔ ∃ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val α ∧ M.mem x (history.cut Z i)) ∧
      ∀ (i k : {i : M.Domain // M.IsOrdinal i}) s x y, Rd_entry_d i.val k.val H → Rd_entry_d i.val s U →
        M.mem x (history.cut Z i) → M.mem y (history.cut Z k) → Rd_entry_d x y s → Rd_entry_d x y t := by
  have diagram : Nd_top_copy_diagram_d Z ω α β Q G Q' G' H U := by
    refine ⟨indices, function, domain, ?_, squares⟩
    intro i k s c X R b Y₀ S₀ ik row ic kb mx my₀
    have hi := indices.input_mem_of_pairMember ik
    have hk := indices.output_mem_of_pairMember ik
    let a : {i : M.Domain // M.IsOrdinal i} := ⟨i, lim.1.mem hi⟩
    let b₀ : {i : M.Domain // M.IsOrdinal i} := ⟨k, lim'.1.mem hk⟩
    have e := h.tree.diagram.model_function.2 i c (history.stage a).code ic (stages a hi).1
    have e' := h'.tree.diagram.model_function.2 k b (history.stage b₀).code kb (stages' b₀ hk).1
    subst c b
    obtain ⟨eX, eR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx (history.stage a).model.1
    obtain ⟨eY, eS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my₀ (history.stage b₀).model.1
    subst X R Y₀ S₀
    exact (copies a b₀ s ik row).map
  obtain_dep ⟨t, copy⟩ := h.limit_copy_graph_l Z h' lim left right diagram
  obtain_dep ⟨η, V, _, _, _, _, cut, _, leftCover, leftRead⟩ :=
    history.prefix_cut_l Z lim h left mn src.transitive stages
  obtain_dep ⟨η', V', _, _, _, _, cut', _, _, rightRead⟩ :=
    history.prefix_cut_l Z lim' h' right my dst.transitive stages'
  obtain_dep ⟨i, hi⟩ := lim.2.1
  obtain_dep ⟨k, hk, ik⟩ := indices.2.2 i hi
  obtain_dep ⟨s, hs⟩ := (domain i).mp hi
  obtain_dep ⟨f, hf⟩ := (left.domain i).mp hi
  obtain_dep ⟨g, hg⟩ := (right.domain k).mp hk
  let i₀ : {i : M.Domain // M.IsOrdinal i} := ⟨i, lim.1.mem hi⟩
  let k₀ : {i : M.Domain // M.IsOrdinal i} := ⟨k, lim'.1.mem hk⟩
  let a := history.stage i₀
  let b := history.stage k₀
  obtain ⟨ic, iκ, ip⟩ := stages i₀ hi
  obtain ⟨kd, kκ, kp⟩ := stages' k₀ hk
  have copy₀ := copies i₀ k₀ s ik hs
  obtain_dep ⟨L, L', B, B', pay, pay', length, measure⟩ := copy₀.payload
  have fMap := left.elementary i f a.code a.carrier a.relation hf ic a.model.1
  have gMap := right.elementary k g b.code b.carrier b.relation hg kd b.model.1
  have cν := (h.limit_critical_legs_l Z lim left mn src.transitive cof
    i a.critical f a.code a.carrier a.relation iκ hf ic a.model a.source.transitive a.source.cardinal_mem).image
  have cν' := (h'.limit_critical_legs_l Z lim' right my dst.transitive cof'
    k b.critical g b.code b.carrier b.relation kκ hg kd b.model b.source.transitive b.source.cardinal_mem).image
  obtain_dep ⟨cη, Ulimit, _, _, _, _⟩ := leftRead i₀ hi f hf
  obtain_dep ⟨cη', Ulimit', _, _, _, _⟩ := rightRead k₀ hk g hg
  have sameν := fMap.1.1.1.2 a.critical η ν cη.image cν
  have sameν' := gMap.1.1.1.2 b.critical η' ν' cη'.image cν'
  subst η η'
  have limits := (h.limit_owned_measure_on_leg_l Z lim left mn src cof family trace sub
    read rows fn iκ hf ip pay).2
  have limits' := (h'.limit_owned_measure_on_leg_l Z lim' right my dst cof' family' trace' sub'
    read' rows' fn' kκ hg kp pay').2
  obtain_dep ⟨Bcut, rank, cutMap⟩ := (history.cut_rank_l Z i₀).image_l Z h.tree.omega
    a.source.transitive b.source.transitive a.model b.model copy₀.map copy₀.critical
  have rightCut := history.cut_rank_l Z k₀
  have sameCut := rank.hierarchy.unique_l Z b.source.transitive rank.member rightCut.member rightCut.hierarchy
  have cutImage : Rd_entry_d (history.cut Z i₀) (history.cut Z k₀) s := sameCut ▸ cutMap
  have ofRow {x y x' y'} (xx : Rd_entry_d x x' f) (xy : Rd_entry_d x y s)
      (yy : Rd_entry_d y y' g) : Rd_entry_d x' y' t :=
    (copy.rows x' y').mpr ⟨i, k, f, g, s, x, y, ik, hs, hf, hg, xx, xy, yy⟩
  refine ⟨t, V, V', copy, ofRow cν copy₀.critical cν', ofRow limits.1 length limits'.1,
    ofRow limits.2 measure limits'.2, cut, cut', ofRow Ulimit cutImage Ulimit', leftCover, ?_⟩
  intro i k s x y ik hs hx hy xy
  have hi := indices.input_mem_of_pairMember ik
  have hk := indices.output_mem_of_pairMember ik
  obtain_dep ⟨f, hf⟩ := (left.domain i.val).mp hi
  obtain_dep ⟨g, hg⟩ := (right.domain k.val).mp hk
  obtain_dep ⟨_, _, _, lf, _, _⟩ := leftRead i hi f hf
  obtain_dep ⟨_, _, _, rg, _, _⟩ := rightRead k hk g hg
  exact (copy.rows x y).mpr ⟨i.val, k.val, f, g, s, x, y, ik, hs, hf, hg,
    (lf x x hx).mpr rfl, xy, (rg y y hy).mpr rfl⟩

/-- Extension of the internal stage tables preserves the entire earlier limit
cut graph. Coverage places each input in a particular earlier cut. Its image
belongs to the corresponding target cut, where both limit graphs keep it. -/
theoremₛ Nd_top_prefix_family_d.limit_copy_restriction_l
    {ω c₀ α β H U H' U' d N e Y P R t d' N' e' Y' P' R' t' V}
    (history : Nd_top_prefix_family_d Z ω c₀)
    (lim' : M.IsOrdinal β)
    (small : Nd_top_limit_copy_d Z ω d N e Y P R H U t)
    (large : Nd_top_limit_copy_d Z ω d' N' e' Y' P' R' H' U' t')
    (cover : ∀ x, M.mem x V ↔ ∃ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val α ∧ M.mem x (history.cut Z i))
    (indices : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) H α β) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α U)
    (keepIndices : ∀ i k, Rd_entry_d i k H → Rd_entry_d i k H')
    (keepRows : ∀ i s, Rd_entry_d i s U → Rd_entry_d i s U')
    (copies : ∀ (i k : {i : M.Domain // M.IsOrdinal i}) s, Rd_entry_d i.val k.val H → Rd_entry_d i.val s U →
      Nd_top_payload_copy_d Z (history.stage i) (history.stage k) s)
    (keeps : ∀ (i k : {i : M.Domain // M.IsOrdinal i}) s x y, Rd_entry_d i.val k.val H → Rd_entry_d i.val s U →
      M.mem x (history.cut Z i) → M.mem y (history.cut Z k) → Rd_entry_d x y s → Rd_entry_d x y t)
    (keeps' : ∀ (i k : {i : M.Domain // M.IsOrdinal i}) s x y, Rd_entry_d i.val k.val H' → Rd_entry_d i.val s U' →
      M.mem x (history.cut Z i) → M.mem y (history.cut Z k) → Rd_entry_d x y s → Rd_entry_d x y t') :
    ∀ x y, M.mem x V → (Rd_entry_d x y t ↔ Rd_entry_d x y t') := by
  intro x y hx
  obtain_dep ⟨i, hi, xi⟩ := (cover x).mp hx
  obtain_dep ⟨k, hk, ik⟩ := indices.2.2 i.val hi
  obtain_dep ⟨s, hs⟩ := (domain i.val).mp hi
  let k₀ : {i : M.Domain // M.IsOrdinal i} := ⟨k, lim'.mem hk⟩
  let a := history.stage i
  let b := history.stage k₀
  have copy := copies i k₀ s ik hs
  have cut := history.cut_rank_l Z i
  have cut' := history.cut_rank_l Z k₀
  obtain_dep ⟨W, rank, moved⟩ := cut.image_l Z a.source.omega a.source.transitive b.source.transitive
    a.model b.model copy.map copy.critical
  have eq := rank.hierarchy.unique_l Z b.source.transitive rank.member cut'.member cut'.hierarchy
  have cuts : Rd_entry_d (history.cut Z i) (history.cut Z k₀) s := eq ▸ moved
  obtain_dep ⟨z, _, xz⟩ := copy.map.1.1.2.2 x (a.source.transitive _ cut.member x xi)
  have zk := (copy.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z a.source.omega a.model b.model xz cuts).mp xi
  have before := keeps i k₀ s x z ik hs xi zk xz
  have after := keeps' i k₀ s x z (keepIndices i.val k ik) (keepRows i.val s hs) xi zk xz
  exact ⟨fun xy => small.map.1.1.1.2 x z y before xy ▸ after,
    fun xy => large.map.1.1.1.2 x z y after xy ▸ before⟩

end YesMetaZFC.SetTheory.LargeCardinal
