import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoverLeastWitnessUpperOpponentRows
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHistoryLocal

/-! # Claim 5.4 的原比较入腿与共同 Jensen 截口 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原直接极限的一个代表沿原过渡腿进入指定共尾枝的每一条更晚入腿。 -/
private theoremₛ js_cover_upper_cut_packet_on_original_tail_l
    {ω α s T Q G D d X R p : M.Domain}
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G) (limit : M.IsLimitOrdinal s)
    (cover : It_limit_d T Q G s) (top : Rd_entry_d s d Q) (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (cofinal : ∀ i, M.mem i s → ∃ j, M.mem j D ∧ M.mem j s ∧ M.mem i j)
    (hp : M.mem p X) :
    ∃ D', M.MemberSubset D' D ∧
      (∀ i, M.mem i s → ∃ j, M.mem j D' ∧ M.mem j s ∧ M.mem i j) ∧
      ∀ i f, M.mem i D' → It_map_d G i s f → ∃ p₀, Rd_entry_d p₀ p f := by
  obtain_dep ⟨h, hs, hTop, e, fromH, x, xp⟩ := cover d X R top target.1 p hp
  obtainₛ D', later := ⟪j ∈ D | h ∈ j⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨D', fun i hi => ((later i).mp hi).1, ?_, ?_⟩
  · intro i hi
    rcases limit.1.compare_eq_l Z.1 hi hs with eq | ih | h_i
    · obtain_dep ⟨j, jD, js, ij⟩ := cofinal i hi
      exact ⟨j, (later j).mpr ⟨jD, eq ▸ ij⟩, js, ij⟩
    · obtain_dep ⟨j, jD, js, hj⟩ := cofinal h hs
      exact ⟨j, (later j).mpr ⟨jD, hj⟩, js, (limit.1.mem js).transitive h hj i ih⟩
    · obtain_dep ⟨j, jD, js, ij⟩ := cofinal i hi
      exact ⟨j, (later j).mpr ⟨jD, (limit.1.mem js).transitive i ij h h_i⟩, js, ij⟩
  · intro i f hi fromI
    have h_i := ((later i).mp hi).2
    have iTop := diagram.map_bound_l Z fromI
    have hiTree : Rd_entry_d h i T := by
      rcases diagram.order.chain h i s hTop iTop with edge | reverse
      · exact edge
      · rcases diagram.order.forward i h reverse with eq | ih
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h (eq ▸ h_i)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h ((limit.1.mem hs).transitive i ih h h_i)).elim
    obtain_dep ⟨g, middle⟩ := diagram.map_l Z hiTree
    obtain ⟨hIn, iIn⟩ := diagram.order.bound h i hiTree
    obtain_dep ⟨c, Y, S, hRow, source⟩ := diagram.model_l Z hIn
    obtain_dep ⟨b, W, P, iRow, stage⟩ := diagram.model_l Z iIn
    have first := diagram.elementary h s e c Y S d X R fromH hRow top source target
    have next := diagram.elementary h i g c Y S b W P middle hRow iRow source stage
    have last := diagram.elementary i s f b W P d X R fromI iRow top stage target
    obtain_dep ⟨z, hz, xz⟩ := next.1.1.2.2 x (first.1.1.input_mem_of_pairMember xp)
    obtain_dep ⟨p', _, zp'⟩ := last.1.1.2.2 z hz
    have eq := first.1.1.1.2 x p' p
      (diagram.comp h i s g f e middle fromI fromH x z p' xz zp') xp
    exact ⟨z, eq ▸ zp'⟩

private theoremₛ js_cover_upper_cut_history_preimage_l
    {ω c d Y S X R f P b W F B τ V H : M.Domain}
    (omega : M.IsOmega ω) (ty : M.TransitiveSet Y) (tx : M.TransitiveSet X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (leg : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d Y X f)
    (pred : Rd_entry_d P B f) (index : Rd_entry_d b τ f)
    (carrier : Rd_entry_d W V f) (graph : Rd_entry_d F H f)
    (history : Ra_history_d B τ V H) : Ra_history_d P b W F := by
  let env (A a U G : M.Domain) : Env M 4 :=
    ⟨Fin.cases G (Fin.cases U (Fin.cases a (fun _ => A))), fun _ => A⟩
  let φ : Formula 1 4 := ra_history_m (.bound 3) (.bound 2) (.bound 1) .newest
  have read (A a U G : M.Domain) : Formula.satisfies (env A a U G) φ ↔ Ra_history_d A a U G :=
    ra_history_sat_l (ZF.modelsKP Z) (env A a U G) (.bound 3) (.bound 2) (.bound 1) .newest
  have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z omega ty tx source target leg φ
    (ra_history_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (ra_history_delta_l ..)
    (env P b W F) (env B τ V H) (Fin.cases graph (Fin.cases carrier (Fin.cases index (fun _ => pred))))
  exact (read P b W F).mp (move.mpr ((read B τ V H).mpr history))

private theoremₛ js_cover_upper_cut_ordinal_iff_l
    {ω c d Y S X R f x y : M.Domain}
    (omega : M.IsOmega ω) (ty : M.TransitiveSet Y) (tx : M.TransitiveSet X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (leg : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d Y X f) (edge : Rd_entry_d x y f) :
    M.IsOrdinal x ↔ M.IsOrdinal y := by
  let env (z : M.Domain) : Env M 1 := ⟨fun _ => z, fun _ => z⟩
  have read (z : M.Domain) : Formula.satisfies (env z) (KP.ord0_m .newest) ↔ M.IsOrdinal z :=
    KP.ord0_sat_l (ZF.modelsKP Z) (env z) .newest
  have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z omega ty tx source target leg
    (KP.ord0_m (.newest : Term 1)) (by simp -implicitDefEqProofs) (KP.ord0_delta_l _)
    (env x) (env y) (fun _ => edge)
  exact (read x).symm.trans (move.trans (read y))

/-- 原末截口的载体、谓词迹、高度和有界历史共同落在原极限的一条入腿上。
    原过渡腿把这份记录搬到更晚的指定阶段。反射历史并用同腿的原标记识别
    旧拥有者序列，得到同一末层的实际源 Jensen 截口。 -/
theoremₛ js_cover_upper_jensen_cuts_of_original_limit_l
    {ω a t c₀ s D d X R A B τ τ₀ V θ : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (tree : It_tree_core_d Z ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4))
    (hs : M.mem s (v 0)) (limit : M.IsLimitOrdinal s)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (cofinal : ∀ i, M.mem i s → ∃ j, M.mem j D ∧ M.mem j s ∧ M.mem i j)
    (ownerBound : ∀ i c C Y S, M.mem i D → Rd_entry_d i c (v 2) →
      Rd_entry_d i C (v 10) → Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S → M.MemberSubset C Y)
    (ownerMark : ∀ i f x y, M.mem i D → It_map_d (v 3) i s f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (v 10) i x ↔ M.mem y A))
    (ord : M.IsOrdinal τ) (level : Ja_value_d A τ X)
    (earlier : M.mem τ₀ τ) (low : Ja_value_d A τ₀ V)
    (height : Ra_height_d θ V) (terminalCut : Ra_cut_d A V B)
    (indexedA : Je_seq_indexed_d A) :
    ∃ D', M.MemberSubset D' D ∧
      (∀ i, M.mem i s → ∃ j, M.mem j D' ∧ M.mem j s ∧ M.mem i j) ∧
      ∀ i f, M.mem i D' → It_map_d (v 3) i s f → ∃ C P W b θ₀,
        Rd_entry_d i C (v 10) ∧ Rd_entry_d W V f ∧ Rd_entry_d P B f ∧ Rd_entry_d θ₀ θ f ∧
        M.IsOrdinal b ∧ Ja_value_d C b W ∧ Ra_height_d θ₀ W ∧ Ra_cut_d C W P ∧ Je_seq_indexed_d C := by
  have oτ := ord.mem earlier
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) level
  have closed := ja_value_closed_l (ZF.models_kpi_l Z) ord level
  have hV := ja_value_mem_l (ZF.models_kpi_l Z) earlier low level
  have hB := closed.2 V hV B terminalCut
  have hτ := ja_value_ordinals_l (ZF.models_kpi_l Z) ord level τ₀ earlier
  obtain_dep ⟨η, hη, readη⟩ := ja_ordinal_part_l Z ord level hV
  have eqη := Z.1.eq_of_same_members η θ (fun x => (readη x).trans (height x).symm)
  have hθ : M.mem θ X := eqη ▸ hη
  have boundedLevel := ja_value_trace_l (ZF.models_kpi_l Z) oτ low terminalCut
  obtain_dep ⟨H, hH, history⟩ := ra_history_local_l Z oτ boundedLevel hV tx
    (closed.1.with_pred_l (ZF.modelsKP Z) hB)
  have pairMem {x y p : M.Domain} (hx : M.mem x X) (hy : M.mem y X) (tag : KPair_d M p x y) :
      M.mem p X := closed.1 .opair x y x hx hy hx p (rd_opair_value_l Z.1 tag)
  obtain_dep ⟨q, qTag⟩ := (kp_pair_l (ZF.modelsKP Z)).total V B
  obtain_dep ⟨r, rTag⟩ := (kp_pair_l (ZF.modelsKP Z)).total τ₀ H
  obtain_dep ⟨u, uTag⟩ := (kp_pair_l (ZF.modelsKP Z)).total θ r
  obtain_dep ⟨p, pTag⟩ := (kp_pair_l (ZF.modelsKP Z)).total q u
  have hp := pairMem (pairMem hV hB qTag) (pairMem hθ (pairMem hτ hH rTag) uTag) pTag
  obtain_dep ⟨D', sub, cofinal', preimages⟩ := js_cover_upper_cut_packet_on_original_tail_l Z
    tree.diagram limit (tree.limits s hs limit) top target.1 cofinal hp
  refine ⟨D', sub, cofinal', ?_⟩
  intro i f hi incoming
  obtain_dep ⟨p₀, pp⟩ := preimages i f hi incoming
  have old := sub i hi
  have iIn := (side.tree.order.bound i s (side.tree.map_order i s f incoming)).1
  obtain_dep ⟨c, sourceRow⟩ := (side.tree.model_domain i).mp iIn
  obtain_dep ⟨Y, S, source, ty⟩ := side.literal i c sourceRow
  obtain_dep ⟨C, predRow⟩ := (side.predicates.2.2 i).mp iIn
  have leg := tree.diagram.elementary i s f c Y S d X R incoming sourceRow top source.1 target.1
  have omega := tree.omega
  obtain_dep ⟨q₀, u₀, _, _, _, qq, uu⟩ := leg.kpair_preimage_l Z omega ty tx source target pp pTag
  obtain_dep ⟨W, P, _, _, _, WV, PB⟩ := leg.kpair_preimage_l Z omega ty tx source target qq qTag
  obtain_dep ⟨θ₀, r₀, _, _, _, θθ, rr⟩ := leg.kpair_preimage_l Z omega ty tx source target uu uTag
  obtain_dep ⟨b, F, _, _, _, bτ, FH⟩ := leg.kpair_preimage_l Z omega ty tx source target rr rTag
  have mark {x y : M.Domain} (xy : Rd_entry_d x y f) : M.mem x C ↔ M.mem y A := by
    refine ⟨fun hx => (ownerMark i f x y old incoming xy).mp ⟨C, predRow, hx⟩, ?_⟩
    intro hy
    obtain_dep ⟨C', row, hx⟩ := (ownerMark i f x y old incoming xy).mpr hy
    exact side.predicates.2.1.2 i C' C row predRow ▸ hx
  have sourceCut : Ra_cut_d C W P := by
    apply ra_cut_iff_l.mpr
    intro x
    have read (hx : M.mem x Y) : M.mem x P ↔ M.mem x W ∧ M.mem x C := by
      obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x hx
      exact (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z omega source target xy PB).trans
        (((ra_cut_iff_l.mp terminalCut) y).trans
          (and_congr (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z omega source target xy WV).symm (mark xy).symm))
    have inSource {D₀ D₁ : M.Domain} (edge : Rd_entry_d D₀ D₁ f) (hx : M.mem x D₀) :
        M.mem x Y := ty D₀ (leg.1.1.input_mem_of_pairMember edge) x hx
    exact ⟨fun hx => (read (inSource PB hx)).mp hx, fun hx => (read (inSource WV hx.1)).mpr hx⟩
  have sourceHistory := js_cover_upper_cut_history_preimage_l Z omega ty tx source target leg
    PB bτ WV FH history
  have sourceLevel := ja_value_congr_l (ZF.models_kpi_l Z) sourceHistory.1 (ra_history_sound_l Z sourceHistory).1
    (fun x hx => ((ra_cut_iff_l.mp sourceCut) x).trans (and_iff_right hx))
  have sourceHeight : Ra_height_d θ₀ W := by
    intro x
    have read (hx : M.mem x Y) : M.mem x θ₀ ↔ M.mem x W ∧ M.IsOrdinal x := by
      obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x hx
      exact (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z omega source target xy θθ).trans ((height y).trans
        (and_congr (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z omega source target xy WV).symm
          (js_cover_upper_cut_ordinal_iff_l Z omega ty tx source target leg xy).symm))
    exact ⟨fun hx => (read (ty θ₀ (leg.1.1.input_mem_of_pairMember θθ) x hx)).mp hx,
      fun hx => (read (ty W (leg.1.1.input_mem_of_pairMember WV) x hx.1)).mpr hx⟩
  have sourceIndexed : Je_seq_indexed_d C := by
    intro x hx
    obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x (ownerBound i c C Y S old sourceRow predRow source x hx)
    obtain_dep ⟨l, κ, E, ol, q, inside, outside⟩ := indexedA y ((mark xy).mp hx)
    obtain_dep ⟨l₀, q₀, _, _, outer₀, ll, qq⟩ := leg.kpair_preimage_l Z omega ty tx source target xy outside
    obtain_dep ⟨κ₀, E₀, _, _, inner₀, _, _⟩ := leg.kpair_preimage_l Z omega ty tx source target qq inside
    exact ⟨l₀, κ₀, E₀, (js_cover_upper_cut_ordinal_iff_l Z omega ty tx source target leg ll).mpr ol,
      q₀, inner₀, outer₀⟩
  exact ⟨C, P, W, b, θ₀, predRow, WV, PB, θθ, sourceHistory.1, sourceLevel, sourceHeight, sourceCut,
    sourceIndexed⟩

/-- 在原比较的更晚共尾枝上共同反射截口。旧首次分歧把已同步且有界的原
    对手行识别为反射所得的谓词迹。原选行和原对手表直接进入末主动步使用的档案。 -/
theoremₛ js_cover_upper_comparison_archive_of_reflected_jensen_cuts_l
    {ω a t c₀ s D d X R A B opponents selected τ τ₀ V θ l : M.Domain}
    {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (tree : It_pnice_d Z ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 7))
    (hs : M.mem s (v 0)) (limit : M.IsLimitOrdinal s)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (cofinal : ∀ i, M.mem i s → ∃ j, M.mem j D ∧ M.mem j s ∧ M.mem i j)
    (legs : ∀ i, M.mem i D → ∃ f, It_map_d (v 3) i s f)
    (active : ∀ i, M.mem i D → ∃ μ, Rd_entry_d i μ (v 7))
    (indexed : Steel_indexed_moves_d Z ω (v 2) (v 4) (v 10) selected)
    (ownerBound : ∀ i c C Y S, M.mem i D → Rd_entry_d i c (v 2) →
      Rd_entry_d i C (v 10) → Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S → M.MemberSubset C Y)
    (ownerMark : ∀ i f x y, M.mem i D → It_map_d (v 3) i s f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (v 10) i x ↔ M.mem y A))
    (oldFirst : ∀ i C P m, M.mem i D → Rd_entry_d i C (v 10) → Rd_entry_d i P opponents →
      Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i m →
      Js_cover_first_disagreement_d C P m ∧ Js_cover_single_index_d C m ∧ Js_cover_single_index_d P m)
    (rows : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) opponents)
    (opponentRows : ∀ i, M.mem i D → ∃ P, Rd_entry_d i P opponents ∧ Je_seq_indexed_d P)
    (synchronizedBound : ∀ i f m P W θ₀, M.mem i D → It_map_d (v 3) i s f →
      Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i m → Rd_entry_d i P opponents →
      Rd_entry_d W V f → Rd_entry_d θ₀ θ f → M.MemberSubset θ₀ m ∧ M.MemberSubset P W)
    (ord : M.IsOrdinal τ) (level : Ja_value_d A τ X)
    (earlier : M.mem τ₀ τ) (low : Ja_value_d A τ₀ V)
    (height : Ra_height_d θ V) (below : M.MemberSubset θ l)
    (indexedA : Je_seq_indexed_d A) (indexedB : Je_seq_indexed_d B)
    (bounded : M.MemberSubset B V) (first : Js_cover_first_disagreement_d A B l) :
    ∃ D', M.MemberSubset D' D ∧ Js_cover_upper_limit_opponents_d Z s D' B opponents v ∧
      Js_cover_upper_comparison_archive_d Z ω s D' A B opponents selected v := by
  obtain_dep ⟨_, P, _, _, _, traceA, traceB, _, _⟩ :=
    stacking_shared_passive_prefix_l Z (ord.mem earlier) low height below indexedA indexedB
      (fun i κ E r hi tag => first.below i r κ E hi tag)
  have boundedTrace {W Q : M.Domain} (sub : M.MemberSubset Q W) : Ra_cut_d Q W Q :=
    ra_cut_iff_l.mpr fun x => ⟨fun hx => ⟨sub x hx, hx⟩, And.right⟩
  have same := ra_cut_unique_l Z.1 traceB (boundedTrace bounded)
  have terminalCut : Ra_cut_d A V B := same ▸ traceA
  have core := tree.tree.toIt_tree_core_d
  obtain_dep ⟨D', sub, cofinal', sourceCuts⟩ := js_cover_upper_jensen_cuts_of_original_limit_l Z
    side core hs limit top target cofinal ownerBound ownerMark ord level earlier low height terminalCut indexedA
  have cutRows (i f : M.Domain) (hi : M.mem i D') (incoming : It_map_d (v 3) i s f) :
      ∃ C B₀ W, Rd_entry_d i C (v 10) ∧ Rd_entry_d i B₀ opponents ∧ Rd_entry_d W V f ∧
        Ra_cut_d C W B₀ ∧ Rd_entry_d B₀ B f := by
    have old := sub i hi
    obtain_dep ⟨C, Q, W, b, θ₀, sourceRow, WV, QB, θθ, ob, sourceLevel,
      sourceHeight, sourceCut, indexedC⟩ := sourceCuts i f hi incoming
    obtain_dep ⟨B₀, opponentRow, indexedB₀⟩ := opponentRows i old
    obtain_dep ⟨μ, length⟩ := active i old
    obtain_dep ⟨p, κ, F, move, payload⟩ := (tree.levels i μ).mp length
    obtain_dep ⟨m, application⟩ := indexed.total i p κ μ F move payload
    obtain ⟨θm, bound⟩ := synchronizedBound i f m B₀ W θ₀ old incoming application opponentRow WV θθ
    have stageFirst := (oldFirst i C B₀ m old sourceRow opponentRow application).1
    obtain_dep ⟨_, T, _, _, _, cutC, cutOpponent, _, _⟩ :=
      stacking_shared_passive_prefix_l Z ob sourceLevel sourceHeight θm indexedC indexedB₀
        (fun j k E r hj tag => stageFirst.below j r k E hj tag)
    have sameT := ra_cut_unique_l Z.1 cutOpponent (boundedTrace bound)
    have sameQ := ra_cut_unique_l Z.1 sourceCut (sameT ▸ cutC)
    exact ⟨C, B₀, W, sourceRow, opponentRow, WV, sameQ ▸ sourceCut, sameQ ▸ QB⟩
  have hV := ja_value_mem_l (ZF.models_kpi_l Z) earlier low level
  have onTail (i : M.Domain) (hi : M.mem i D') := legs i (sub i hi)
  have data := js_cover_upper_limit_opponents_of_comparison_cut_rows_l Z side core hs limit top target
    hV terminalCut cofinal' onTail rows (fun i f hi incoming => by
      obtain_dep ⟨C, B₀, W, pred, opp, image, cut, _⟩ := cutRows i f hi incoming
      exact ⟨C, B₀, W, pred, opp, image, cut⟩) (fun i f x y hi => ownerMark i f x y (sub i hi))
  refine ⟨D', sub, data, ⟨cofinal', onTail, fun i hi => active i (sub i hi), indexed,
    fun i c C Y S hi => ownerBound i c C Y S (sub i hi),
    fun i f x y hi => ownerMark i f x y (sub i hi), ?_,
    fun i C P m hi => oldFirst i C P m (sub i hi)⟩⟩
  intro i f hi incoming
  obtain_dep ⟨_, B₀, _, _, opp, _, _, image⟩ := cutRows i f hi incoming
  exact ⟨B₀, opp, image⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
