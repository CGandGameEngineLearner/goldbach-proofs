import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroLengthFromNativeRow
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeArchiveImage


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel Stacking ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- An old sequence row is read in an original transitive owner. Its local
short graph supplies edges of the completed graph in the row. -/
def Js_order_zero_premouse_archive_geometry_d (ω A₀ : M.Domain) : Prop :=
  ∀ r ν κ F, M.mem r A₀ → Rd_triple_d r ν κ F →
    ∃ P S d L G, M.TransitiveSet P ∧ Rd_closed_d P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S ∧
      It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P S κ L G ∧
      (∀ a V, Rd_entry_d a V G → Rd_entry_d a V F)

/-- Test the same Kuratowski singleton support used by the archive length
formula, using just bounded quantifiers over the original graph and its pairs. -/
private set_predicate Js_order_zero_candidate_singleton_column_d /
    js_order_zero_candidate_singleton_column_m (F x) in M :=
  ⟪∃ p ∈ F, ∃ s ∈ p, ∃ a ∈ s, ∃ t ∈ p, ∃ V ∈ t,
    kpair0_sat_l(p, a, V) ∧
    (∃ q ∈ a, ∃ u ∈ q, ∃ z ∈ u, kpair0_sat_l(q, z, x) ∧
      (∀ w ∈ z, ¬ (w = w)) ∧ (∀ q' ∈ a, kpair0_sat_l(q', z, x)))⟫

private theorem js_order_zero_candidate_singleton_column_delta_l {n} (F x : Term n) :
    (js_order_zero_candidate_singleton_column_m F x).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  refine .conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (.existsMem _ ?_)))
  exact .conj (kpair0_delta_l ..)
    (.conj (.forallMem _ (.neg (.atom _ _ _))) (.forallMem _ (kpair0_delta_l ..)))

private theoremₛ js_order_zero_candidate_singleton_column_read_l {F x : M.Domain} :
    Js_order_zero_candidate_singleton_column_d F x ↔
      ∃ zero a V, (∀ w, ¬ M.mem w zero) ∧
        Js_order_zero_singleton_index_d zero x a ∧ Rd_entry_d a V F := by
  constructor
  · rintro ⟨p, hp, s, _, a, _, t, _, V, _, pair, q, hq, u, _, z, _, tag, empty, single⟩
    exact ⟨z, a, V, fun w hw => empty w hw (fun _ => Iff.rfl),
      ⟨⟨q, hq, tag⟩, single⟩, ⟨p, pair, hp⟩⟩
  · rintro ⟨z, a, V, empty, ⟨⟨q, hq, tag⟩, single⟩, ⟨p, pair, hp⟩⟩
    obtain_dep ⟨s, hs, ha⟩ := (kpair_union_l M pair a).mpr (Or.inl rfl)
    obtain_dep ⟨t, ht, hV⟩ := (kpair_union_l M pair V).mpr (Or.inr rfl)
    obtain_dep ⟨u, hu, hz⟩ := (kpair_union_l M tag z).mpr (Or.inl rfl)
    exact ⟨p, hp, s, hs, a, ha, t, ht, V, hV, pair, q, hq, u, hu, z, hz, tag,
      fun w hw _ => empty w hw, single⟩

include Z in
private theoremₛ js_order_zero_candidate_local_singleton_column_l
    {ω κ P S d L G : M.Domain} (hω : M.IsOmega ω) (tr : M.TransitiveSet P)
    (closed : Rd_closed_d P) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P S κ L G) :
    Js_order_zero_candidate_singleton_column_d G κ := by
  obtain_dep ⟨hωP, hκP, hLP, hGP, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨d, model⟩).mp loc
  let hn : Nonempty {x // M.mem x P} := ⟨⟨ω, hωP⟩⟩
  let N := rt_model_l P hn
  have pair x y (hx : M.mem x P) (hy : M.mem y P) :
      ∃ p, M.mem p P ∧ Pair_d M p x y := closed.exists_l (ZF.modelsKP Z) .pair hx hy hx
  have union x (hx : M.mem x P) : ∃ y, M.mem y P ∧ M.IsUnionOf y x :=
    closed.exists_l (ZF.modelsKP Z) .union hx hx hx
  let J := rt_pair_l tr hn Z.1 pair
  let w : N.Domain := ⟨ω, hωP⟩
  let k : N.Domain := ⟨κ, hκP⟩
  let l : N.Domain := ⟨L, hLP⟩
  let g : N.Domain := ⟨G, hGP⟩
  let ρ : Env N 4 := ⟨Fin.cases g (Fin.cases l (Fin.cases k (fun _ => w))), fun _ => w⟩
  have short : Ex_short_d J w k l g :=
    (ex_short_sat_l J (rt_model_ext_l Z.1 tr hn) ρ
      (.bound 3) (.bound 2) (.bound 1) .newest).mp sat
  have criticalBelow : M.mem κ L := short.above
  obtain_dep ⟨one, ⟨zero, empty, succ⟩, oneMem⟩ := hω.exists_ordinalOne_mem
  obtainₛ a, fn, read := ⟪one ↦ κ⟫ using (kp_pair_l (ZF.modelsKP Z)) via criticalBelow
  have support : Fn0_d one L a := fn0_of_function_l (ZF.modelsKP Z) fn
  have anchor : Rd_entry_d zero κ a := (read zero κ).mpr ⟨succ.predecessor_mem, rfl⟩
  have single : Js_order_zero_singleton_index_d zero κ a := by
    obtain_dep ⟨p, tag, hp⟩ := anchor
    refine ⟨⟨p, hp, tag⟩, ?_⟩
    intro q hq
    obtain_dep ⟨i, hi, x, _, tag'⟩ := support.1 q hq
    have sameIndex : i = zero := ((succ i).mp hi).elim
      (fun h => (empty i h).elim) (Z.1.eq_of_same_members i zero)
    subst i
    have sameValue := fn.1.2 zero x κ ⟨q, tag', hq⟩ ⟨p, tag, hp⟩
    exact sameValue ▸ tag'
  have haP := sc_finite_function_l (ZF.modelsKP Z) hω tr pair union hωP (tr L hLP) oneMem support
  let n : N.Domain := ⟨one, tr ω hωP one oneMem⟩
  let a' : N.Domain := ⟨a, haP⟩
  obtain_dep ⟨V, edge⟩ := short.measures.total n a' oneMem ((rt_fn_l tr hn Z.1 n l a').mpr support)
  exact js_order_zero_candidate_singleton_column_read_l.mpr
    ⟨zero, a, V.val, empty, single, (rt_entry_l tr hn Z.1 a' V g).mp edge⟩

private set_predicate Js_order_zero_candidate_archive_columns_d /
    js_order_zero_candidate_archive_columns_m (A) in M :=
  ⟪∀ r ∈ A, ∀ s ∈ r, ∀ ν ∈ s, ∀ t ∈ r, ∀ q ∈ t,
    ∀ u ∈ q, ∀ κ ∈ u, ∀ v ∈ q, ∀ F ∈ v,
      kpair0_sat_l(r, ν, q) → kpair0_sat_l(q, κ, F) →
      Js_order_zero_candidate_singleton_column_d(F, κ)⟫

private theorem js_order_zero_candidate_archive_columns_delta_l {n} (A : Term n) :
    (js_order_zero_candidate_archive_columns_m A).IsDelta0 := by
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_))))
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_)))
  exact .imp (kpair0_delta_l ..) (.imp (kpair0_delta_l ..)
    (js_order_zero_candidate_singleton_column_delta_l ..))

private theoremₛ js_order_zero_candidate_archive_columns_read_l {A : M.Domain} :
    Js_order_zero_candidate_archive_columns_d A ↔
      ∀ r ν κ F, M.mem r A → Rd_triple_d r ν κ F → Js_order_zero_candidate_singleton_column_d F κ := by
  constructor
  · intro columns r ν κ F hr tag
    obtain_dep ⟨q, tail, head⟩ := tag
    obtain_dep ⟨s, hs, hν⟩ := (kpair_union_l M head ν).mpr (Or.inl rfl)
    obtain_dep ⟨t, ht, hq⟩ := (kpair_union_l M head q).mpr (Or.inr rfl)
    obtain_dep ⟨u, hu, hκ⟩ := (kpair_union_l M tail κ).mpr (Or.inl rfl)
    obtain_dep ⟨v, hv, hF⟩ := (kpair_union_l M tail F).mpr (Or.inr rfl)
    exact columns r hr s hs ν hν t ht q hq u hu κ hκ v hv F hF head tail
  · intro columns r hr s _ ν _ t _ q _ u _ κ _ v _ F _ head tail
    exact columns r ν κ F hr ⟨q, tail, head⟩

include Z in
private theoremₛ js_order_zero_candidate_image_columns_l
    {ω X E₀ A₀ Y E₁ B₀ j : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (archiveEdge : Rd_entry_d A₀ B₀ j)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀) :
    Js_order_zero_candidate_archive_columns_d B₀ := by
  have old : Js_order_zero_candidate_archive_columns_d A₀ := by
    apply js_order_zero_candidate_archive_columns_read_l.mpr
    intro r ν κ F hr tag
    obtain_dep ⟨P, S, d, L, G, tr, closed, model, loc, included⟩ := sourceGeometry r ν κ F hr tag
    obtain_dep ⟨zero, a, V, empty, singleton, edge⟩ := js_order_zero_candidate_singleton_column_read_l.mp
      (js_order_zero_candidate_local_singleton_column_l Z hω tr closed model loc)
    exact js_order_zero_candidate_singleton_column_read_l.mpr
      ⟨zero, a, V, empty, singleton, included a V edge⟩
  let ρ (A : M.Domain) : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let φ : Formula 1 1 := js_order_zero_candidate_archive_columns_m .newest
  have closed : φ.FreeClosed := js_order_zero_candidate_archive_columns_m_freeClosed _ rfl
  have sat (A : M.Domain) : Formula.satisfies (ρ A) φ ↔ Js_order_zero_candidate_archive_columns_d A :=
    js_order_zero_candidate_archive_columns_sat_l Z.1 (ρ A) .newest
  have transfer := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω emb trX trY φ closed
    (js_order_zero_candidate_archive_columns_delta_l .newest) (ρ A₀) (ρ B₀) (fun _ => archiveEdge)
  exact (sat B₀).mp (transfer.mp ((sat A₀).mpr old))

/-- The retained row supplies the full length and its critical singleton.
The short graph is used only in the original owner of an old archive row. -/
theoremₛ js_order_zero_total_candidate_geometry_l
    {ω Ω μ X E₀ A₀ Y E₁ B₀ A P j α row ν F ℓ : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (archiveEdge : Rd_entry_d A₀ B₀ j)
    (cut : Je_seq_passive_cut_d B₀ Ω A) (oα : M.IsOrdinal α) (level : Ja_value_d P α Y)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀)
    (rowMem : M.mem row A) (tag : Rd_triple_d row ν μ F) (family : Em_source_d ω μ ℓ Y F) :
    M.mem row Y ∧ M.mem ν Y ∧ M.mem F Y ∧ M.mem ℓ Y ∧ M.mem μ ℓ := by
  have rowImage := ((cut row).mp rowMem).1
  have trY := ja_value_trans_l (ZF.models_kpi_l Z) level
  have rowY : M.mem row Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact trY B₀ (map.1.1.output_mem_of_pairMember archiveEdge) row rowImage
  obtain ⟨νY, _, FY⟩ := rd_triple_mem_l tag trY rowY
  have columns := js_order_zero_candidate_image_columns_l Z hω trX trY emb archiveEdge sourceGeometry
  obtain_dep ⟨zero, a, V, _, singleton, edge⟩ := js_order_zero_candidate_singleton_column_read_l.mp
    (js_order_zero_candidate_archive_columns_read_l.mp columns row ν μ F rowImage tag)
  obtain_dep ⟨p, hp, pair⟩ := singleton.1
  obtain_dep ⟨_, _, _, support, _, _⟩ := family.measure a V edge
  exact ⟨rowY, νY, FY, js_order_zero_full_native_column_length_mem_l Z hω oα level FY family,
    (support.bound_l (show Rd_entry_d zero μ a from ⟨p, pair, hp⟩)).2⟩

/-- Use the given representatives when the original archive itself belongs to
X. The geometry and measure graph use the same native archive image and cut. -/
theoremₛ js_order_zero_total_candidate_source_graph_from_native_archive_l
    {ω Ω μ K X R U Y A₀ B₀ A j α frow fν fF row ν F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j) (hA₀X : M.mem A₀ X) (hU : M.mem U X)
    (cut : Je_seq_passive_cut_d B₀ Ω A) (oα : M.IsOrdinal α) (level : Ja_value_d A α Y)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ b, Rd_entry_d frow b cert.p ∧ Rd_entry_d b row cert.F)
    (νValue : ∃ b, Rd_entry_d fν b cert.p ∧ Rd_entry_d b ν cert.F)
    (FValue : ∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F)
    (rowMem : M.mem row A) (tag : Rd_triple_d row ν μ F) (family : Em_source_d ω μ ℓ Y F) :
    ∃ D zero graph, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      (∀ z, ¬ M.mem z zero) ∧
      Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph ∧
      ∀ ξ G, M.mem ξ D → Rd_entry_d ξ G fF →
        ∃ L, M.mem L X ∧ M.mem ξ L ∧ Js_archive_column_length_d G L := by
  have archiveEdge := js_order_zero_native_archive_image_l Z owner cert realizer emb hA₀X
  obtain ⟨_, _, _, lengthY, criticalBelow⟩ :=
    js_order_zero_total_candidate_geometry_l Z owner.omega owner.transitive emb archiveEdge
      cut oα level sourceGeometry rowMem tag family
  exact js_order_zero_total_row_source_family_readback_l Z owner cert collapse realizer hU
    archiveEdge cut hrowG hνG hFG rowValue νValue FValue rowMem tag lengthY criticalBelow family

private theoremₛ js_order_zero_candidate_representative_l
    {μ U X Y x : M.Domain} (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F) (hx : M.mem x Y) :
    ∃ f, M.mem f cert.G ∧ ∃ b, Rd_entry_d f b cert.p ∧ Rd_entry_d b x cert.F := by
  obtain_dep ⟨b, hb, value⟩ := collapse.onto x hx
  obtain_dep ⟨f, edge⟩ := (cert.stage.model.map.range b).mp hb
  exact ⟨f, cert.stage.model.map.projection.input_mem_of_pairMember edge, b, edge, value⟩

/-- A source-internal transitive enclosure of the row representative has an
image containing the actual target row. The pointwise test holds on all of μ. -/
private theoremₛ js_order_zero_candidate_reached_window_l
    {ω μ U X E₀ Y E₁ j β row frow b : M.Domain}
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (sourceLevel : Ja_value_d E₀ β X)
    (hrowG : M.mem frow cert.G) (hb : Rd_entry_d frow b cert.p)
    (value : Rd_entry_d b row cert.F) :
    ∃ W W', M.mem W X ∧ Rd_entry_d W W' j ∧ M.mem row W' := by
  obtain_dep ⟨hfX, hfFn⟩ := (cert.stage.functions frow).mp hrowG
  obtain_dep ⟨W, hWX, trW, hfW⟩ := ja_transitive_enclosure_l Z sourceLevel hfX
  obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
  obtain_dep ⟨W', _, windowEdge⟩ := map.1.1.2.2 W hWX
  obtain_dep ⟨_, c, ⟨fW, hfc, constant⟩, windowValue⟩ := (realizer W W').mp windowEdge
  have hfWG := cert.stage.model.map.projection.input_mem_of_pairMember hfc
  obtain_dep ⟨hfWX, hfWFn⟩ := (cert.stage.functions fW).mp hfWG
  let rowRep : Js_order_zero_rep_m X μ := ⟨frow, hfX, hfFn⟩
  let windowRep : Js_order_zero_rep_m X μ := ⟨fW, hfWX, hfWFn⟩
  have rel := (cert.stage.entry_mem_l Z (f := rowRep) (g := windowRep) hb hfc).mpr
    ⟨μ, cert.ultra.base.top, fun ξ hξ => by
      obtain_dep ⟨r, _, hr⟩ := hfFn.2.1 ξ hξ
      exact ⟨r, W, hr, constant ξ hξ, (rd_entry_transitive_l trW hfW hr).2⟩⟩
  obtain_dep ⟨hbC, hrowY⟩ := collapse.function.bound_l value
  obtain_dep ⟨hcC, hW'Y⟩ := collapse.function.bound_l windowValue
  exact ⟨W, W', hWX, windowEdge,
    (collapse.member b hbC c hcC row hrowY W' hW'Y value windowValue).mp rel⟩

/-- Apply the archive measure-graph producer to an arbitrary retained total
row. The original source sequence is traced on a window that reaches the row
through the same ultrapower, even when the full predicate is external to X. -/
theoremₛ js_order_zero_total_candidate_source_graph_l
    {ω Ω μ K X R U Y E₀ E₁ A j β α row ν F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (hU : M.mem U X)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (cut : Je_seq_passive_cut_d E₁ Ω A) (oα : M.IsOrdinal α) (level : Ja_value_d A α Y)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω E₀)
    (rowMem : M.mem row A) (tag : Rd_triple_d row ν μ F) (family : Em_source_d ω μ ℓ Y F) :
    ∃ W A₀ B₀ frow fν fF,
      M.mem A₀ X ∧ Ra_cut_d E₀ W A₀ ∧ Rd_entry_d A₀ B₀ j ∧ M.mem row B₀ ∧
      M.mem frow cert.G ∧ M.mem fν cert.G ∧ M.mem fF cert.G ∧
      (∃ b, Rd_entry_d frow b cert.p ∧ Rd_entry_d b row cert.F) ∧
      (∃ b, Rd_entry_d fν b cert.p ∧ Rd_entry_d b ν cert.F) ∧
      (∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F) ∧
      ∃ D zero graph, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
        (∀ z, ¬ M.mem z zero) ∧
        Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph ∧
        ∀ ξ G, M.mem ξ D → Rd_entry_d ξ G fF →
          ∃ L, M.mem L X ∧ M.mem ξ L ∧ Js_archive_column_length_d G L := by
  obtain_dep ⟨rowImage, below⟩ := (cut row).mp rowMem
  have rowY : M.mem row Y := by
    obtain_dep ⟨_, _, _, _, _, target, _⟩ := emb
    exact target.2.1 row rowImage
  obtain_dep ⟨frow, hrowG, rowValue⟩ := js_order_zero_candidate_representative_l Z cert collapse rowY
  obtain_dep ⟨b, hb, value⟩ := rowValue
  obtain_dep ⟨W, W', hWX, windowEdge, reached⟩ :=
    js_order_zero_candidate_reached_window_l Z cert collapse realizer emb sourceLevel hrowG hb value
  obtain_dep ⟨A₀, sourceTrace⟩ := ra_cut_exists_l (ZF.modelsKP Z) E₀ W
  have hA₀X : M.mem A₀ X := (ja_value_closed_l (ZF.models_kpi_l Z) oβ sourceLevel).2 W hWX A₀ sourceTrace
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1
  obtain_dep ⟨B₀, _, archiveEdge⟩ := fn.2.2 A₀ hA₀X
  have trace := spred_trace_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb cert.transitive windowEdge archiveEdge
    (ra_cut_iff_l.mp sourceTrace)
  have rowB₀ := (trace row).mpr ⟨reached, rowImage⟩
  obtainₛ A', read := ⟪p ∈ B₀ | Je_seq_index_below_d(p, Ω)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have localCut : Je_seq_passive_cut_d B₀ Ω A' := read
  have rowLocal := (localCut row).mpr ⟨rowB₀, below⟩
  have windowGeometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀ := by
    intro r i κ G hr tag'
    exact sourceGeometry r i κ G ((sourceTrace.1 r hr).2) tag'
  obtain ⟨_, νY, FY, lengthY, criticalBelow⟩ :=
    js_order_zero_total_candidate_geometry_l Z owner.omega owner.transitive emb archiveEdge
      localCut oα level windowGeometry rowLocal tag family
  obtain_dep ⟨fν, hνG, νValue⟩ := js_order_zero_candidate_representative_l Z cert collapse νY
  obtain_dep ⟨fF, hFG, FValue⟩ := js_order_zero_candidate_representative_l Z cert collapse FY
  exact ⟨W, A₀, B₀, frow, fν, fF, hA₀X, sourceTrace, archiveEdge, rowB₀,
    hrowG, hνG, hFG, ⟨b, hb, value⟩, νValue, FValue,
    js_order_zero_total_row_source_family_readback_l Z owner cert collapse realizer hU
      archiveEdge localCut hrowG hνG hFG ⟨b, hb, value⟩ νValue FValue rowLocal tag lengthY criticalBelow family⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
