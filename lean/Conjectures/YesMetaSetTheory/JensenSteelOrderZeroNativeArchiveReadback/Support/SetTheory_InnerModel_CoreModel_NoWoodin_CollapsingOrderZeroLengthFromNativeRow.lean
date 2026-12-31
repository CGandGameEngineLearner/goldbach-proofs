import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSourceFamilyReadback
import Conjectures.YesMetaSetTheory.SharpMomegaBoundedSequenceGraph.IndexedTreeCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel Stacking ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ js_order_zero_full_column_coordinates_l
    {ω μ ℓ Y F : M.Domain} (hω : M.IsOmega ω)
    (family : Em_source_d ω μ ℓ Y F) (x : M.Domain) :
    M.mem x ℓ ↔ ∃ a V i, Rd_entry_d a V F ∧ Rd_entry_d i x a := by
  constructor
  · intro hx
    obtain_dep ⟨one, ⟨zero, _, succ⟩, oneMem⟩ := hω.exists_ordinalOne_mem
    obtainₛ a, fn, read := ⟪one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
    obtain_dep ⟨V, edge⟩ := family.total one a oneMem (fn0_of_function_l (ZF.modelsKP Z) fn)
    exact ⟨a, V, zero, edge, (read zero x).mpr ⟨succ.predecessor_mem, rfl⟩⟩
  · rintro ⟨a, V, i, edge, point⟩
    obtain_dep ⟨_, _, _, support, _, _⟩ := family.measure a V edge
    exact (support.bound_l point).2

private set_predicate Js_order_zero_bounded_column_coordinate_d /
    js_order_zero_bounded_column_coordinate_m (B F x) in M :=
  ⟪∃ a ∈ B, ∃ V ∈ B, ∃ i ∈ B,
    rd_entry0_sat_l(a, V, F) ∧ rd_entry0_sat_l(i, x, a)⟫

private theorem js_order_zero_bounded_column_coordinate_delta_l {n} (B F x : Term n) :
    (js_order_zero_bounded_column_coordinate_m B F x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

include Z in
/-- Bounded separation in the target Jensen level recovers the exact support
length of the original completed graph from its finite support coordinates. -/
theoremₛ js_order_zero_full_native_column_length_mem_l
    {ω μ ℓ Y F A α : M.Domain} (hω : M.IsOmega ω) (oα : M.IsOrdinal α)
    (level : Ja_value_d A α Y) (hFY : M.mem F Y) (family : Em_source_d ω μ ℓ Y F) :
    M.mem ℓ Y := by
  obtain_dep ⟨B, hBY, trB, hFB⟩ := ja_transitive_enclosure_l Z level hFY
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ js_order_zero_bounded_column_coordinate_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ js_order_zero_bounded_column_coordinate_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases B (fun _ => F), fun _ => F⟩
  have sat x : φ.toUnarySchema.denote ρ x ↔
      ∃ a, M.mem a B ∧ ∃ V, M.mem V B ∧ ∃ i, M.mem i B ∧
        Rd_entry_d a V F ∧ Rd_entry_d i x a := by
    simp only [φ, schema_eval, js_order_zero_bounded_column_coordinate_sat_l Z.1] <;> rfl
  obtain_dep ⟨L, hLY, read⟩ := ja_separation_l Z oα level hBY φ ρ
    (Fin.cases hBY (fun _ => hFY))
  have same : L = ℓ := Z.1.eq_of_same_members L ℓ fun x => by
    constructor
    · intro hx
      obtain_dep ⟨a, _, V, _, i, _, edge, point⟩ := (sat x).mp ((read x).mp hx).2
      exact (js_order_zero_full_column_coordinates_l Z hω family x).mpr ⟨a, V, i, edge, point⟩
    · intro hx
      obtain_dep ⟨a, V, i, edge, point⟩ := (js_order_zero_full_column_coordinates_l Z hω family x).mp hx
      have av := rd_entry_transitive_l trB hFB edge
      have ix := rd_entry_transitive_l trB av.1 point
      exact (read x).mpr ⟨ix.2, (sat x).mpr ⟨a, av.1, V, av.2, i, ix.1, edge, point⟩⟩
  exact same ▸ hLY

include Z in
private theoremₛ js_order_zero_native_local_critical_coordinate_l
    {ω μ L G Y S d : M.Domain} (hω : M.IsOmega ω) (trY : M.TransitiveSet Y)
    (closed : Rd_closed_d Y) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Y S μ L G) :
    ∃ a V i, Rd_entry_d a V G ∧ Rd_entry_d i μ a := by
  obtain_dep ⟨hωY, hμY, hLY, hGY, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨d, model⟩).mp locality
  let nx : Nonempty {x // M.mem x Y} := ⟨⟨ω, hωY⟩⟩
  let N := rt_model_l Y nx
  have pair a b (ha : M.mem a Y) (hb : M.mem b Y) :
      ∃ p, M.mem p Y ∧ Pair_d M p a b := closed.exists_l (ZF.modelsKP Z) .pair ha hb ha
  have union a (ha : M.mem a Y) : ∃ b, M.mem b Y ∧ M.IsUnionOf b a :=
    closed.exists_l (ZF.modelsKP Z) .union ha ha ha
  let J := rt_pair_l trY nx Z.1 pair
  let w : N.Domain := ⟨ω, hωY⟩
  let k : N.Domain := ⟨μ, hμY⟩
  let l : N.Domain := ⟨L, hLY⟩
  let g : N.Domain := ⟨G, hGY⟩
  let ρ : Env N 4 := ⟨Fin.cases g (Fin.cases l (Fin.cases k (fun _ => w))), fun _ => w⟩
  have short : Ex_short_d J w k l g :=
    (ex_short_sat_l J (rt_model_ext_l Z.1 trY nx) ρ
      (.bound 3) (.bound 2) (.bound 1) .newest).mp sat
  have hμL : M.mem μ L := short.above
  obtain_dep ⟨one, ⟨zero, _, succ⟩, oneMem⟩ := hω.exists_ordinalOne_mem
  obtainₛ a, fn, read := ⟪one ↦ μ⟫ using (kp_pair_l (ZF.modelsKP Z)) via hμL
  have support : Fn0_d one L a := fn0_of_function_l (ZF.modelsKP Z) fn
  have haY := sc_finite_function_l (ZF.modelsKP Z) hω trY pair union hωY (trY L hLY) oneMem support
  let n : N.Domain := ⟨one, trY ω hωY one oneMem⟩
  let a' : N.Domain := ⟨a, haY⟩
  obtain_dep ⟨V, edge⟩ := short.measures.total n a' oneMem
    ((rt_fn_l trY nx Z.1 n l a').mpr support)
  exact ⟨a, V.val, zero, (rt_entry_l trY nx Z.1 a' V g).mp edge,
    (read zero μ).mpr ⟨succ.predecessor_mem, rfl⟩⟩

/-- Read the original application at the retained row. A coordinate edge of
its applied graph is an edge of the same completed graph in both application cases. -/
theoremₛ js_order_zero_native_application_full_row_length_l
    {ω μ ℓ Y S d A α ν F row root δ T Q maps E owners rows i p L G : M.Domain}
    (hω : M.IsOmega ω) (oα : M.IsOrdinal α) (level : Ja_value_d A α Y)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (tree : It_tree_core_d Z ω root δ T Q maps E)
    (ownersFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) owners)
    (indexed : Steel_indexed_moves_d Z ω Q E owners rows)
    (modelRow : Rd_entry_d i d Q) (ownerRow : Rd_entry_d i A owners)
    (selectedRow : Rd_entry_d i row rows)
    (operation : Rd_entry_d i p E) (payload : It_payload_d p μ L G)
    (targetTag : Rd_triple_d row ν μ F) (hFY : M.mem F Y)
    (family : Em_source_d ω μ ℓ Y F) :
    M.mem row A ∧ M.mem ℓ Y ∧ M.mem μ ℓ := by
  obtain_dep ⟨index, application⟩ := indexed.total i p μ L G operation payload
  have sameIndex : index = ν := by
    obtain_dep ⟨_, _, r, _, _, _, _, _, _, _, hr, _, tag, _⟩ := application
    have sameRow := indexed.row_function.2 i r row hr selectedRow
    subst r
    exact (rd_triple_injective_l tag targetTag).1
  subst index
  obtain_dep ⟨_, _, c, _, _, _, p₀, κ, L₀, G₀, B, r, full,
    _, _, _, hc, _, _, _, hp, payload₀, active, hB, hr, rowB, tag, restriction⟩ :=
    application.original_step_l Z tree
  have sameModel := tree.diagram.model_function.2 i c d hc modelRow
  have sameOperation := tree.move_function.2 i p₀ p hp operation
  have sameOwner := ownersFunction.2 i B A hB ownerRow
  have sameRow := indexed.row_function.2 i r row hr selectedRow
  subst c p₀ B r
  obtain ⟨samePoint, sameLength, sameAppliedGraph⟩ := payload₀.unique_l payload
  subst κ L₀ G₀
  have sameFullGraph := (rd_triple_injective_l tag targetTag).2.2
  subst full
  have trY := ja_value_trans_l (ZF.models_kpi_l Z) level
  have closed := (ja_value_closed_l (ZF.models_kpi_l Z) oα level).1
  have locality := active.local_mem_l Z hω trY model payload
  obtain_dep ⟨a, V, k, edge, coordinate⟩ :=
    js_order_zero_native_local_critical_coordinate_l Z hω trY closed model locality
  have fullEdge : Rd_entry_d a V F := by
    rcases restriction with ⟨_, same⟩ | ⟨_, short⟩
    · exact same ▸ edge
    · exact ((short a V).mp edge).2
  exact ⟨rowB, js_order_zero_full_native_column_length_mem_l Z hω oα level hFY family,
    (js_order_zero_full_column_coordinates_l Z hω family μ).mpr ⟨a, V, k, fullEdge, coordinate⟩⟩

/-- Use the native target row to supply the length inputs to the source
family readback and obtain its original source-owned measure graph. -/
theoremₛ js_order_zero_total_row_source_graph_from_native_application_l
    {ω Ω μ K X R U Y A₀ imageArchive A j frow fν fF row ν F ℓ
      S d α root δ T Q maps E owners rows i p L appliedGraph : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X) (archiveEdge : Rd_entry_d A₀ imageArchive j)
    (cut : Je_seq_passive_cut_d imageArchive Ω A)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ b, Rd_entry_d frow b cert.p ∧ Rd_entry_d b row cert.F)
    (νValue : ∃ b, Rd_entry_d fν b cert.p ∧ Rd_entry_d b ν cert.F)
    (FValue : ∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F)
    (targetTag : Rd_triple_d row ν μ F) (family : Em_source_d ω μ ℓ Y F)
    (oα : M.IsOrdinal α) (level : Ja_value_d A α Y) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (tree : It_tree_core_d Z ω root δ T Q maps E)
    (ownersFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) owners)
    (indexed : Steel_indexed_moves_d Z ω Q E owners rows)
    (modelRow : Rd_entry_d i d Q) (ownerRow : Rd_entry_d i A owners)
    (selectedRow : Rd_entry_d i row rows)
    (operation : Rd_entry_d i p E) (payload : It_payload_d p μ L appliedGraph) :
    ∃ D zero graph, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      (∀ z, ¬ M.mem z zero) ∧
      Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph ∧
      ∀ ξ G, M.mem ξ D → Rd_entry_d ξ G fF →
        ∃ L, M.mem L X ∧ M.mem ξ L ∧ Js_archive_column_length_d G L := by
  have hFY : M.mem F Y := by
    obtain_dep ⟨_, _, edge⟩ := FValue
    exact (cert.collapse_function.bound_l edge).2
  obtain_dep ⟨rowMem, lengthMem, criticalBelow⟩ :=
    js_order_zero_native_application_full_row_length_l Z owner.omega oα level model tree
      ownersFunction indexed modelRow ownerRow selectedRow operation payload targetTag hFY family
  exact js_order_zero_total_row_source_family_readback_l Z owner cert collapse realizer hU
    archiveEdge cut hrowG hνG hFG rowValue νValue FValue rowMem targetTag lengthMem criticalBelow family

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
