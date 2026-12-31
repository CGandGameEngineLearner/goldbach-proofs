import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroTotalCandidateGeometry
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasureGraphObstruction


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel Stacking ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The nonprincipality test bounds both the candidate singleton and its point. -/
private set_predicate Js_native_total_free_d / js_native_total_free_m (V) in M :=
  ⟪∀ A ∈ V, ∀ x ∈ A, ¬ (∀ y ∈ A, y = x)⟫

private theorem js_native_total_free_delta_l {n} (V : Term n) :
    (js_native_total_free_m V).IsDelta0 :=
  .forallMem _ (.forallMem _ (.neg (.forallMem _ (.atom _ _ _))))

include Z in
private theoremₛ js_native_total_free_read_l {V : M.Domain} :
    Js_native_total_free_d V ↔ Ed_nonprincipal_d V := by
  constructor
  · intro free x A single hA
    refine free A hA x ((single x).mpr rfl) (fun y hy => ?_)
    have equal := (single y).mp hy
    subst y
    exact fun _ => Iff.rfl
  · intro free A hA x hx all
    apply free x A (fun y => ⟨fun hy => Z.1.eq_of_same_members y x (all y hy),
      fun eq => eq.symm ▸ hx⟩) hA

private set_predicate Js_native_total_free_column_d / js_native_total_free_column_m (F x) in M :=
  ⟪∃ p ∈ F, ∃ s ∈ p, ∃ a ∈ s, ∃ t ∈ p, ∃ V ∈ t,
    kpair0_sat_l(p, a, V) ∧
    (∃ q ∈ a, ∃ u ∈ q, ∃ z ∈ u, kpair0_sat_l(q, z, x) ∧
      (∀ w ∈ z, ¬ (w = w)) ∧ (∀ q' ∈ a, kpair0_sat_l(q', z, x))) ∧
    Js_native_total_free_d(V)⟫

private theorem js_native_total_free_column_delta_l {n} (F x : Term n) :
    (js_native_total_free_column_m F x).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  refine .conj (kpair0_delta_l ..) (.conj ?_ (js_native_total_free_delta_l ..))
  exact .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (.forallMem _ (.neg (.atom _ _ _))) (.forallMem _ (kpair0_delta_l ..))))))

include Z in
private theoremₛ js_native_total_free_column_read_l {F x : M.Domain} :
    Js_native_total_free_column_d F x ↔
      ∃ zero a V, (∀ w, ¬ M.mem w zero) ∧
        Js_order_zero_singleton_index_d zero x a ∧ Rd_entry_d a V F ∧ Ed_nonprincipal_d V := by
  constructor
  · rintro ⟨p, hp, s, _, a, _, t, _, V, _, pair, ⟨q, hq, u, _, z, _, tag, empty, single⟩, free⟩
    exact ⟨z, a, V, fun w hw => empty w hw (fun _ => Iff.rfl),
      ⟨⟨q, hq, tag⟩, single⟩, ⟨p, pair, hp⟩, (js_native_total_free_read_l Z).mp free⟩
  · rintro ⟨z, a, V, empty, ⟨⟨q, hq, tag⟩, single⟩, ⟨p, pair, hp⟩, free⟩
    obtain_dep ⟨s, hs, ha⟩ := (kpair_union_l M pair a).mpr (Or.inl rfl)
    obtain_dep ⟨t, ht, hV⟩ := (kpair_union_l M pair V).mpr (Or.inr rfl)
    obtain_dep ⟨u, hu, hz⟩ := (kpair_union_l M tag z).mpr (Or.inl rfl)
    exact ⟨p, hp, s, hs, a, ha, t, ht, V, hV, pair,
      ⟨q, hq, u, hu, z, hz, tag, fun w hw _ => empty w hw, single⟩,
      (js_native_total_free_read_l Z).mpr free⟩

include Z in
private theoremₛ js_native_total_old_short_free_l
    {ω κ P R d L G : M.Domain} (hω : M.IsOmega ω) (tr : M.TransitiveSet P)
    (closed : Rd_closed_d P) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L G) :
    ∃ zero a V, (∀ w, ¬ M.mem w zero) ∧
      Js_order_zero_singleton_index_d zero κ a ∧ Rd_entry_d a V G ∧ Ed_nonprincipal_d V := by
  obtain_dep ⟨hωP, hκP, hLP, hGP, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨d, model⟩).mp locality
  let nx : Nonempty {x // M.mem x P} := ⟨⟨ω, hωP⟩⟩
  let N := rt_model_l P nx
  have pair x y (hx : M.mem x P) (hy : M.mem y P) :
      ∃ p, M.mem p P ∧ Pair_d M p x y := closed.exists_l (ZF.modelsKP Z) .pair hx hy hx
  have union x (hx : M.mem x P) : ∃ y, M.mem y P ∧ M.IsUnionOf y x :=
    closed.exists_l (ZF.modelsKP Z) .union hx hx hx
  let J := rt_pair_l tr nx Z.1 pair
  let w : N.Domain := ⟨ω, hωP⟩
  let k : N.Domain := ⟨κ, hκP⟩
  let l : N.Domain := ⟨L, hLP⟩
  let g : N.Domain := ⟨G, hGP⟩
  let ρ : Env N 4 := ⟨Fin.cases g (Fin.cases l (Fin.cases k (fun _ => w))), fun _ => w⟩
  have short : Ex_short_d J w k l g :=
    (ex_short_sat_l J (rt_model_ext_l Z.1 tr nx) ρ
      (.bound 3) (.bound 2) (.bound 1) .newest).mp sat
  have criticalBelow : M.mem κ L := short.above
  obtain_dep ⟨one, ⟨zero, empty, succ⟩, h1ω⟩ := hω.exists_ordinalOne_mem
  obtainₛ a, fn, read := ⟪one ↦ κ⟫ using (kp_pair_l (ZF.modelsKP Z)) via criticalBelow
  have support : Fn0_d one L a := fn0_of_function_l (ZF.modelsKP Z) fn
  have anchor : Rd_entry_d zero κ a := (read zero κ).mpr ⟨succ.predecessor_mem, rfl⟩
  have singleton : Js_order_zero_singleton_index_d zero κ a := by
    obtain_dep ⟨p, tag, hp⟩ := anchor
    refine ⟨⟨p, hp, tag⟩, ?_⟩
    intro q hq
    obtain_dep ⟨i, hi, x, _, other⟩ := support.1 q hq
    have sameIndex : i = zero := ((succ i).mp hi).elim
      (fun h => (empty i h).elim) (Z.1.eq_of_same_members i zero)
    subst i
    have sameValue := fn.1.2 zero x κ ⟨q, other, hq⟩ ⟨p, tag, hp⟩
    exact sameValue ▸ other
  have haP := sc_finite_function_l (ZF.modelsKP Z) hω tr pair union hωP (tr L hLP) h1ω support
  let n : N.Domain := ⟨one, tr ω hωP one h1ω⟩
  let z : N.Domain := ⟨zero, tr one n.property zero succ.predecessor_mem⟩
  let a' : N.Domain := ⟨a, haP⟩
  obtain_dep ⟨V, edge⟩ := short.measures.total n a' h1ω ((rt_fn_l tr nx Z.1 n l a').mpr support)
  have free := short.nonprincipal a' V z k edge
    ((rt_entry_l tr nx Z.1 z k a').mpr anchor) (KP.mem_irrefl_d (ZF.modelsKP Z) κ)
  refine ⟨zero, a, V.val, empty, singleton, (rt_entry_l tr nx Z.1 a' V g).mp edge, ?_⟩
  intro x A single hA
  let A' : N.Domain := ⟨A, tr V.val V.property A hA⟩
  let x' : N.Domain := ⟨x, tr A A'.property x ((single x).mpr rfl)⟩
  exact free x' A' (fun y => ⟨fun hy => Subtype.ext ((single y.val).mp hy),
    fun eq => (single y.val).mpr (congrArg Subtype.val eq)⟩) hA

private set_predicate Js_native_total_free_archive_d / js_native_total_free_archive_m (A) in M :=
  ⟪∀ r ∈ A, ∀ s ∈ r, ∀ ν ∈ s, ∀ t ∈ r, ∀ q ∈ t,
    ∀ u ∈ q, ∀ κ ∈ u, ∀ v ∈ q, ∀ F ∈ v,
      kpair0_sat_l(r, ν, q) → kpair0_sat_l(q, κ, F) → Js_native_total_free_column_d(F, κ)⟫

private theorem js_native_total_free_archive_delta_l {n} (A : Term n) :
    (js_native_total_free_archive_m A).IsDelta0 := by
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_))))
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_)))
  exact .imp (kpair0_delta_l ..) (.imp (kpair0_delta_l ..) (js_native_total_free_column_delta_l ..))

private theoremₛ js_native_total_free_archive_read_l {A : M.Domain} :
    Js_native_total_free_archive_d A ↔
      ∀ r ν κ F, M.mem r A → Rd_triple_d r ν κ F → Js_native_total_free_column_d F κ := by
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
private theoremₛ js_native_total_free_image_l
    {ω X E₀ A₀ Y E₁ B₀ j : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (archiveEdge : Rd_entry_d A₀ B₀ j)
    (geometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀) :
    Js_native_total_free_archive_d B₀ := by
  have old : Js_native_total_free_archive_d A₀ := by
    apply js_native_total_free_archive_read_l.mpr
    intro r ν κ F hr tag
    obtain_dep ⟨P, R, d, L, G, tr, closed, model, locality, included⟩ := geometry r ν κ F hr tag
    obtain_dep ⟨zero, a, V, empty, singleton, edge, free⟩ :=
      js_native_total_old_short_free_l Z hω tr closed model locality
    exact (js_native_total_free_column_read_l Z).mpr
      ⟨zero, a, V, empty, singleton, included a V edge, free⟩
  let env (A : M.Domain) : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let φ : Formula 1 1 := js_native_total_free_archive_m .newest
  have closed : φ.FreeClosed := js_native_total_free_archive_m_freeClosed _ rfl
  have sat (A : M.Domain) : Formula.satisfies (env A) φ ↔ Js_native_total_free_archive_d A :=
    js_native_total_free_archive_sat_l Z.1 (env A) .newest
  have transfer := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω emb trX trY φ closed
    (js_native_total_free_archive_delta_l .newest) (env A₀) (env B₀) (fun _ => archiveEdge)
  exact (sat B₀).mp (transfer.mp ((sat A₀).mpr old))

include Z in
private theoremₛ js_native_total_singleton_index_eq_l {z w κ a b : M.Domain}
    (hz : ∀ x, ¬ M.mem x z) (hw : ∀ x, ¬ M.mem x w)
    (ha : Js_order_zero_singleton_index_d z κ a) (hb : Js_order_zero_singleton_index_d w κ b) :
    a = b := by
  have hzw := Z.1.eq_of_same_members z w (fun x => iff_of_false (hz x) (hw x))
  subst w
  obtain_dep ⟨p, hp, pair⟩ := ha.1
  obtain_dep ⟨q, hq, pair'⟩ := hb.1
  exact Z.1.eq_of_same_members a b (fun t =>
    ⟨fun ht => kpair_unique_l M Z.1 pair' (ha.2 t ht) ▸ hq,
      fun ht => kpair_unique_l M Z.1 pair (hb.2 t ht) ▸ hp⟩)

include Z in
private theoremₛ js_native_total_singleton_data_index_l {ω μ ℓ Y F : M.Domain}
    (hω : M.IsOmega ω) (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F) :
    (∀ x, ¬ M.mem x data.zero) ∧ Js_order_zero_singleton_index_d data.zero μ data.a := by
  have oOne := (hω.isOrdinal (ZF.modelsKP Z)).mem data.one_mem
  refine ⟨fun x hx => ?_, ?_⟩
  · have hOne := oOne.transitive data.zero data.zero_mem x hx
    exact KP.mem_irrefl_d (ZF.modelsKP Z) data.zero (data.singleton x hOne ▸ hx)
  · obtain_dep ⟨p, hp, hpa⟩ := data.support_zero
    refine ⟨⟨p, hpa, hp⟩, fun q hq => ?_⟩
    obtain_dep ⟨i, hi, x, _, hqx⟩ := data.support.1 q hq
    have eq := data.singleton i hi
    subst i
    have eq := (fn0_function_l (ZF.modelsKP Z) data.support).1.2 data.zero x μ ⟨q, hqx, hq⟩ ⟨p, hp, hpa⟩
    exact eq ▸ hqx

/-- On any retained total row the actual selection graph has a nonprincipal
critical singleton value. The original short fragments supply the bounded test. -/
theoremₛ js_order_zero_native_total_row_graph_nonprincipal_l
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
    M.mem μ ℓ ∧ ∃ graph imageGraph, Rd_entry_d graph imageGraph j ∧
      ∀ data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F,
        Rd_entry_d μ data.V imageGraph ∧ Ed_nonprincipal_d data.V := by
  obtain_dep ⟨W, A₀, B₀, frow, fν, fF, _, trace, archiveEdge, rowB₀, _, _, hFG, _, _, FValue,
    D, zero, graph, hDU, hDX, hDμ, empty, selection, _⟩ :=
    js_order_zero_total_candidate_source_graph_l Z owner cert collapse realizer emb hU
      oβ sourceLevel cut oα level sourceGeometry rowMem tag family
  have geometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀ := by
    intro r v κ G hr tagged
    exact sourceGeometry r v κ G ((trace.1 r hr).2) tagged
  have freeArchive :=
    js_native_total_free_image_l Z owner.omega owner.transitive cert.transitive emb archiveEdge geometry
  obtain_dep ⟨zero', a', V', empty', canonical', measure', free⟩ :=
    (js_native_total_free_column_read_l Z).mp
      (js_native_total_free_archive_read_l.mp freeArchive row ν μ F rowB₀ tag)
  obtain_dep ⟨p, hp, pair⟩ := canonical'.1
  obtain_dep ⟨_, _, _, support, _, _⟩ := family.measure a' V' measure'
  have below := (support.bound_l (show Rd_entry_d zero' μ a' from ⟨p, pair, hp⟩)).2
  obtain_dep ⟨imageGraph, V, a, image, value, canonical, measure⟩ :=
    js_order_zero_measure_graph_target_edge_l Z owner cert collapse realizer
      hDU hDX hDμ empty selection hFG FValue
  refine ⟨below, graph, imageGraph, image, ?_⟩
  intro data
  obtain ⟨emptyData, canonicalData⟩ := js_native_total_singleton_data_index_l Z owner.omega data
  have sameGraphSupport := js_native_total_singleton_index_eq_l Z empty emptyData canonical canonicalData
  have sameFreeSupport := js_native_total_singleton_index_eq_l Z empty' emptyData canonical' canonicalData
  have graphValue := family.function data.a V data.V (sameGraphSupport ▸ measure) data.measure
  have freeValue := family.function data.a V' data.V (sameFreeSupport ▸ measure') data.measure
  exact ⟨graphValue ▸ value, freeValue ▸ free⟩

/-- A resident relative ultrafilter determines every relative subset by taking
its own members and their complements in the measured space. -/
theoremₛ js_order_zero_native_total_component_power_l
    {ω K Y S D V : M.Domain} (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (hD : M.mem D Y) (hV : M.mem V Y) (ultra : Sf_ultra_d Y D V) :
    ∃ P, M.mem P Y ∧ Source_d Y D P := by
  obtain_dep ⟨_, code⟩ := target.code
  let algebra := target.algebra_l (ZF.modelsKP Z)
  let tr := target.transitive
  let φ : BinarySchema 0 := { code := closedₛ .neg (.mem (.bound 1) .newest) }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => D⟩
  have read x B : φ.denote ρ x B ↔ ¬ M.mem x B := by
    rw [BinarySchema.denote_iff]
    rfl
  obtain_dep ⟨G, hG, _, graph⟩ := sc_relation_source_l Z target.omega tr code target.theory φ
    (by simp only [schema_read, φ]; exact .neg (.mem ..)) ρ (fun i => Fin.elim0 i) hD hV
  have entry x B : Rd_entry_d x B G ↔ M.mem x D ∧ M.mem B V ∧ ¬ M.mem x B :=
    (graph x B).trans (and_congr_right fun _ => and_congr_right fun _ => read x B)
  obtain_dep ⟨C, hC, fibers⟩ := algebra.fibers G V hG hV
  obtain_dep ⟨T, hT, pair⟩ := algebra.pair V C hV hC
  obtain_dep ⟨P, hP, union⟩ := algebra.union T hT
  have members B : M.mem B P ↔ M.mem B V ∨ M.mem B C := by
    refine (union B).trans ⟨?_, ?_⟩
    · rintro ⟨A, hA, hB⟩
      rcases (pair A).mp hA with rfl | rfl
      · exact Or.inl hB
      · exact Or.inr hB
    · rintro (hB | hB)
      · exact ⟨V, (pair V).mpr (Or.inl rfl), hB⟩
      · exact ⟨C, (pair C).mpr (Or.inr rfl), hB⟩
  refine ⟨P, hP, fun B => ⟨?_, ?_⟩⟩
  · intro hB
    refine ⟨tr P hP B hB, ?_⟩
    rcases (members B).mp hB with h | h
    · exact ultra.base.bounds B h
    · obtain_dep ⟨A, _, fiber⟩ := (fibers B).mp h
      exact fun x hx => ((entry x A).mp ((fiber x).mp hx)).1
  · rintro ⟨hB, sub⟩
    let ψ : UnarySchema 1 := { code := closedₛ .neg (.mem .newest (.bound 1)) }
    let η : Env M 1 := ⟨fun _ => B, fun _ => D⟩
    have test x : ψ.denote η x ↔ ¬ M.mem x B := by
      simp only [ψ, schema_eval, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff] <;> rfl
    obtain_dep ⟨A, hA, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega tr code target.theory ψ
      (by simp only [schema_read, ψ]; exact .neg (.mem ..)) η (fun _ => hB) hD
    have complement x : M.mem x A ↔ M.mem x D ∧ ¬ M.mem x B :=
      (spec x).trans (and_congr_right fun _ => test x)
    rcases ultra.decides B A hB sub hA complement with hBV | hAV
    · exact (members B).mpr (Or.inl hBV)
    · refine (members B).mpr (Or.inr ((fibers B).mpr ⟨A, hAV, fun x => ⟨?_, ?_⟩⟩))
      · intro hx
        exact (entry x A).mpr ⟨sub x hx, hAV, fun h => ((complement x).mp h).2 hx⟩
      · intro hx
        obtain ⟨hxD, _, notA⟩ := (entry x A).mp hx
        exact Classical.byContradiction (fun no => notA ((complement x).mpr ⟨hxD, no⟩))

private theoremₛ js_native_total_relative_maximal_l
    {ω K Y S D V : M.Domain} (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (nx : Nonempty {x // M.mem x Y}) (hD : M.mem D Y) (hV : M.mem V Y)
    (ultra : Sf_ultra_d Y D V) :
    Maximal_d (ℳ := rt_model_l Y nx) ⟨D, hD⟩ ⟨V, hV⟩ := by
  obtain_dep ⟨_, code⟩ := target.code
  let N := rt_model_l Y nx
  let D' : N.Domain := ⟨D, hD⟩
  let V' : N.Domain := ⟨V, hV⟩
  let tr := target.transitive
  have subset (A B : N.Domain) : N.MemberSubset A B ↔ M.MemberSubset A.val B.val :=
    ⟨fun h x hx => h ⟨x, tr A.val A.property x hx⟩ hx, fun h x hx => h x.val hx⟩
  have isFilter : IsFilter_d (ℳ := N) D' V' := by
    refine ⟨fun A hA => (subset A D').mpr (ultra.base.bounds A.val hA), ultra.base.top, ?_, ?_⟩
    · intro A B hA inc hBD
      exact ultra.upward A.val B.val hA B.property ((subset B D').mp hBD) ((subset A B).mp inc)
    · intro A B hA hB
      obtain_dep ⟨C, hC, hCA, hCB⟩ := ultra.base.meet A.val B.val hA hB
      let C' : N.Domain := ⟨C, tr V hV C hC⟩
      exact ⟨C', hC, (subset C' A).mpr hCA, (subset C' B).mpr hCB⟩
  have proper : Proper_d (ℳ := N) V' := by
    intro A hA
    obtain_dep ⟨x, hx⟩ := ultra.proper A.val hA
    exact ⟨⟨x, tr A.val A.property x hx⟩, hx⟩
  refine ⟨isFilter, proper, ?_⟩
  intro H hH properH inc A hA
  let φ : UnarySchema 1 := { code := closedₛ .neg (.mem .newest (.bound 1)) }
  let ρ : Env M 1 := ⟨fun _ => A.val, fun _ => D⟩
  have read x : φ.denote ρ x ↔ ¬ M.mem x A.val := by
    simp only [φ, schema_eval, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff] <;> rfl
  obtain_dep ⟨B, hB, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega tr code target.theory φ
    (by simp only [schema_read, φ]; exact .neg (.mem ..)) ρ (fun _ => A.property) hD
  have complement x : M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A.val :=
    (spec x).trans (and_congr_right fun _ => read x)
  rcases ultra.decides A.val B A.property ((subset A D').mp (hH.1 A hA)) hB complement with hAV | hBV
  · exact hAV
  · let B' : N.Domain := ⟨B, hB⟩
    obtain_dep ⟨C, hC, ca, cb⟩ := hH.2.2.2 A B' hA (inc B' hBV)
    obtain_dep ⟨x, hx⟩ := properH C hC
    exact (((complement x.val).mp (cb x hx)).2 (ca x hx)).elim

/-- Project the actual value of the selection graph. Target totality supplies
the relative ultrafilter and the old short fragments supply nonprincipality. -/
theoremₛ js_order_zero_native_total_row_projected_nonprincipal_l
    {ω Ω μ K K' X R U Y S E₀ E₁ A j k β α row ν F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (hU : M.mem U X)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (cut : Je_seq_passive_cut_d E₁ Ω A) (oα : M.IsOrdinal α) (level : Ja_value_d A α Y)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω E₀)
    (rowMem : M.mem row A) (tag : Rd_triple_d row ν μ F) (family : Em_source_d ω μ ℓ Y F) :
    ∃ graph imageGraph Q, ∃ data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F,
      ∃ W, ∃ hμ : M.mem μ Y, ∃ hW : M.mem W Y,
        Rd_entry_d graph imageGraph j ∧ Rd_entry_d μ data.V imageGraph ∧
        M.mem Q Y ∧ Source_d Y μ Q ∧ Ed_push_d data.D μ data.V data.π W ∧
        Maximal_d (ℳ := rt_model_l Y ⟨⟨μ, hμ⟩⟩) ⟨μ, hμ⟩ ⟨W, hW⟩ ∧
        Ed_nonprincipal_d (M := rt_model_l Y ⟨⟨μ, hμ⟩⟩) ⟨W, hW⟩ := by
  obtain_dep ⟨below, graph, imageGraph, image, value⟩ :=
    js_order_zero_native_total_row_graph_nonprincipal_l Z owner cert collapse realizer emb hU
      oβ sourceLevel cut oα level sourceGeometry rowMem tag family
  have rowY : M.mem row Y := by
    obtain_dep ⟨_, _, _, _, _, targetPred, _⟩ := emb
    exact targetPred.2.1 row ((cut row).mp rowMem).1
  obtain ⟨_, hμ, hFY⟩ := rd_triple_mem_l tag target.transitive rowY
  obtain_dep ⟨data⟩ := js_order_zero_singleton_coordinate_data_exists_l Z owner.omega below family
  obtain ⟨imageValue, freeV⟩ := value data
  obtain_dep ⟨_, code⟩ := target.code
  have ωμ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive crit
  obtain_dep ⟨_, ownerμ⟩ := target.rebase_l hμ (crit.ordinal.transitive ω ωμ)
    (sc_ordinal_small_l Z target.omega target.transitive code target.theory hμ crit.ordinal)
  have hD := ownerμ.space_mem_l Z data.one_mem data.space
  have hπ := js_order_zero_singleton_projection_source_owned_l Z ownerμ data
  have hV := (rd_entry_transitive_l target.transitive hFY data.measure).2
  let nx : Nonempty {x // M.mem x Y} := ⟨⟨μ, hμ⟩⟩
  have component := family.at_l Z.1 data.measure data.support data.space
  have maximal := js_native_total_relative_maximal_l Z target nx hD hV component
  have free : Ed_nonprincipal_d (M := rt_model_l Y nx) ⟨data.V, hV⟩ := by
    intro x B single hB
    refine freeV x.val B.val ?_ hB
    intro y
    refine ⟨fun hy => ?_, fun eq => eq.symm ▸ (single x).mpr rfl⟩
    let y' : (rt_model_l Y nx).Domain := ⟨y, target.transitive B.val B.property y hy⟩
    exact congrArg Subtype.val ((single y').mp hy)
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) data.π data.D μ := by
    refine ⟨⟨data.projection, data.projection_injective⟩, ?_⟩
    intro x hx
    obtainₛ s, hs, read := ⟪data.one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
    have hsD := (data.space s).mpr (fn0_of_function_l (ZF.modelsKP Z) hs)
    exact ⟨s, hsD, (data.projection_read s x).mpr
      ⟨hsD, (read data.zero x).mpr ⟨data.zero_mem, rfl⟩⟩⟩
  obtain_dep ⟨P, hP, powerP⟩ := js_order_zero_native_total_component_power_l Z target hD hV component
  obtain_dep ⟨Q, hQ, powerQ⟩ := js_phalanx_project_power_l Z target.omega target.transitive
    code target.theory hμ hD hπ bij hP powerP
  obtain_dep ⟨W, hW, push, ultra⟩ := js_phalanx_project_ultra_l Z target.omega target.transitive
    code target.theory hμ hD hπ bij hV hP powerP hQ powerQ maximal
  have freeW := js_phalanx_project_nonprincipal_l Z target.transitive hμ hD hV hW bij push maximal free
  exact ⟨graph, imageGraph, Q, data, W, hμ, hW, image, imageValue, hQ, powerQ, push, ultra, freeW⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
