import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasureFunctionFromArchive
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel Stacking ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The sole support pair has coordinates `0,x`. The empty set is read from
that pair, so the formula needs no representative for zero. -/
private set_predicate Js_archive_one_support_d / js_archive_one_support_m (a x) in M :=
  ⟪∃ q ∈ a, ∃ t ∈ q, ∃ z ∈ t, kpair0_sat_l(q, z, x) ∧
    (∀ w ∈ z, ¬ (w = w)) ∧ (∀ p ∈ a, kpair0_sat_l(p, z, x))⟫

private theorem js_archive_one_support_delta_l {n} (a x : Term n) :
    (js_archive_one_support_m a x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (.forallMem _ (.neg (.atom _ _ _))) (.forallMem _ (kpair0_delta_l ..))))))

include Z in
private theoremₛ js_archive_one_support_read_l {a x zero : M.Domain}
    (empty : ∀ w, ¬ M.mem w zero) :
    Js_archive_one_support_d a x ↔ Js_order_zero_singleton_index_d zero x a := by
  constructor
  · rintro ⟨q, hq, t, _, z, _, pair, hz, all⟩
    have eq : z = zero := Z.1.eq_of_same_members z zero fun w =>
      ⟨fun hw => (hz w hw (fun _ => Iff.rfl)).elim, fun hw => (empty w hw).elim⟩
    subst z
    exact ⟨⟨q, hq, pair⟩, all⟩
  · rintro ⟨⟨q, hq, pair⟩, all⟩
    obtain_dep ⟨t, htq, hzt⟩ := (kpair_union_l M pair zero).mpr (Or.inl rfl)
    exact ⟨q, hq, t, htq, zero, hzt, pair, fun w hw _ => empty w hw, all⟩

private set_predicate Js_archive_one_column_d / js_archive_one_column_m (G x) in M :=
  ⟪∃ p ∈ G, ∃ s ∈ p, ∃ a ∈ s, ∃ t ∈ p, ∃ V ∈ t,
    kpair0_sat_l(p, a, V) ∧ Js_archive_one_support_d(a, x)⟫

private theorem js_archive_one_column_delta_l {n} (G x : Term n) :
    (js_archive_one_column_m G x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (js_archive_one_support_delta_l ..))))))

private theoremₛ js_archive_one_column_read_l {G x : M.Domain} :
    Js_archive_one_column_d G x ↔
      ∃ a V, Rd_entry_d a V G ∧ Js_archive_one_support_d a x := by
  constructor
  · rintro ⟨p, hp, s, _, a, _, t, _, V, _, pair, support⟩
    exact ⟨a, V, ⟨p, pair, hp⟩, support⟩
  · rintro ⟨a, V, ⟨p, pair, hp⟩, support⟩
    obtain_dep ⟨s, hs, ha⟩ := (kpair_union_l M pair a).mpr (Or.inl rfl)
    obtain_dep ⟨t, ht, hV⟩ := (kpair_union_l M pair V).mpr (Or.inr rfl)
    exact ⟨p, hp, s, hs, a, ha, t, ht, V, hV, pair, support⟩

/-- Read the length by testing exactly the coordinates that occur as singleton
supports in the original extender column. The backward inclusion only has to
test labels found inside an original support pair. -/
set_predicate Js_archive_column_length_d / js_archive_column_length_m (G L) in M :=
  ⟪(∀ x ∈ L, Js_archive_one_column_d(G, x)) ∧
    (∀ p ∈ G, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ V ∈ t, ∀ q ∈ a, ∀ v ∈ q, ∀ x ∈ v,
      kpair0_sat_l(p, a, V) → Js_archive_one_support_d(a, x) → x ∈ L)⟫

private theorem js_archive_column_length_delta_l {n} (G L : Term n) :
    (js_archive_column_length_m G L).IsDelta0 := by
  refine .conj (.forallMem _ (js_archive_one_column_delta_l ..)) ?_
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_)))
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_)))
  exact .imp (kpair0_delta_l ..) (.imp (js_archive_one_support_delta_l ..) (.mem _ _))

private theoremₛ js_archive_column_length_read_l {G L : M.Domain} :
    Js_archive_column_length_d G L ↔ ∀ x, M.mem x L ↔ Js_archive_one_column_d G x := by
  constructor
  · intro length x
    refine ⟨length.1 x, ?_⟩
    rintro ⟨p, hp, s, hs, a, ha, t, ht, V, hV, pair, support⟩
    have probe := support
    obtain_dep ⟨q, hq, _, _, _, _, tag, _, _⟩ := probe
    obtain_dep ⟨v, hv, hx⟩ := (kpair_union_l M tag x).mpr (Or.inr rfl)
    exact length.2 p hp s hs a ha t ht V hV q hq v hv x hx pair support
  · intro read
    refine ⟨fun x hx => (read x).mp hx, ?_⟩
    intro p hp s hs a ha t ht V hV q _ v _ x _ pair support
    exact (read x).mpr ⟨p, hp, s, hs, a, ha, t, ht, V, hV, pair, support⟩

include Z in
theoremₛ js_archive_column_length_iff_l {G L zero : M.Domain}
    (empty : ∀ w, ¬ M.mem w zero) :
    Js_archive_column_length_d G L ↔ ∀ x, M.mem x L ↔
      ∃ a V, Js_order_zero_singleton_index_d zero x a ∧ Rd_entry_d a V G := by
  have column x : Js_archive_one_column_d G x ↔
      ∃ a V, Js_order_zero_singleton_index_d zero x a ∧ Rd_entry_d a V G := by
    refine js_archive_one_column_read_l.trans ⟨?_, ?_⟩
    · rintro ⟨a, V, edge, support⟩
      exact ⟨a, V, (js_archive_one_support_read_l Z empty).mp support, edge⟩
    · rintro ⟨a, V, support, edge⟩
      exact ⟨a, V, edge, (js_archive_one_support_read_l Z empty).mpr support⟩
  exact js_archive_column_length_read_l.trans
    ⟨fun h x => (h x).trans (column x), fun h x => (h x).trans (column x).symm⟩

include Z in
private theoremₛ js_archive_family_column_length_l {ω μ L Y F : M.Domain}
    (hω : M.IsOmega ω) (family : Em_source_d ω μ L Y F) :
    Js_archive_column_length_d F L := by
  obtain_dep ⟨one, ⟨zero, empty, succ⟩, h1ω⟩ := hω.exists_ordinalOne_mem
  have hz1 : M.mem zero one := succ.predecessor_mem
  apply (js_archive_column_length_iff_l Z empty).mpr
  intro x
  constructor
  · intro hxL
    obtainₛ a, ha, read := ⟪one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hxL
    have hsupport : Fn0_d one L a := fn0_of_function_l (ZF.modelsKP Z) ha
    have hzx : Rd_entry_d zero x a := (read zero x).mpr ⟨hz1, rfl⟩
    obtain_dep ⟨p, hp, hpA⟩ := hzx
    have canonical : Js_order_zero_singleton_index_d zero x a := by
      refine ⟨⟨p, hpA, hp⟩, ?_⟩
      intro q hq
      obtain_dep ⟨i, hi, y, _, hpair⟩ := hsupport.1 q hq
      have ei : i = zero := ((succ i).mp hi).elim (fun h => (empty i h).elim)
        (Z.1.eq_of_same_members i zero)
      subst i
      have ey := ha.1.2 zero y x ⟨q, hpair, hq⟩ ⟨p, hp, hpA⟩
      exact ey ▸ hpair
    obtain_dep ⟨V, edge⟩ := family.total one a h1ω hsupport
    exact ⟨a, V, canonical, edge⟩
  · rintro ⟨a, V, support, edge⟩
    obtain_dep ⟨p, hpA, hp⟩ := support.1
    obtain_dep ⟨_, _, _, fn, _, _⟩ := family.measure a V edge
    exact (fn.bound_l ⟨p, hp, hpA⟩).2

/-- Assemble the singleton coordinate with the original support and measure.
Only the finite power and its projection are constructed in the background. -/
private theoremₛ js_archive_singleton_data_l {ω ξ L X G : M.Domain}
    (hω : M.IsOmega ω) (hξL : M.mem ξ L)
    (length : Js_archive_column_length_d G L) :
    Nonempty (Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω ξ L X G) := by
  obtain_dep ⟨one, ⟨zero, empty, succ⟩, h1ω⟩ := hω.exists_ordinalOne_mem
  have hz1 : M.mem zero one := succ.predecessor_mem
  have singleton i (hi : M.mem i one) : i = zero :=
    ((succ i).mp hi).elim (fun h => (empty i h).elim) (Z.1.eq_of_same_members i zero)
  obtain_dep ⟨a, V, canonical, edge⟩ :=
    ((js_archive_column_length_iff_l Z empty).mp length ξ).mp hξL
  obtain_dep ⟨p, hpA, hp⟩ := canonical.1
  have support_zero : Rd_entry_d zero ξ a := ⟨p, hp, hpA⟩
  have support : Fn0_d one L a := by
    refine ⟨fun q hq => ⟨zero, hz1, ξ, hξL, canonical.2 q hq⟩, ?_, ?_⟩
    · intro i hi
      exact ⟨ξ, hξL, (singleton i hi).symm ▸ support_zero⟩
    · intro i _ x _ y _ hx hy
      obtain_dep ⟨q, hq, hqa⟩ := hx
      obtain_dep ⟨r, hr, hra⟩ := hy
      exact (kpair_injective_l M hq (canonical.2 q hqa)).2.trans
        (kpair_injective_l M hr (canonical.2 r hra)).2.symm
  have index : Ei_d ω L a :=
    ⟨one, h1ω, support, fun i j x hi hj =>
      (singleton i (support.bound_l hi).1).trans (singleton j (support.bound_l hj).1).symm⟩
  obtainₛ D, hD := ⟪one ⟶ ξ⟫ using (kp_pair_l (ZF.modelsKP Z))
  have space : Ep_space_d ξ one D := fun s => (hD s).trans
    ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩
  obtainₛ π, hπ, read := ⟪s ∈ D ↦ x ∈ ξ | Rd_entry_d(zero, x, s)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro s hs
    obtain_dep ⟨x, _, row⟩ := ((space s).mp hs).2.1 zero hz1
    exact ⟨x, row⟩
  case unique =>
    intro s hs x y hx hy
    exact (fn0_function_l (ZF.modelsKP Z) ((space s).mp hs)).1.2 zero x y hx hy
  case bound =>
    intro s x hs hx
    exact ((space s).mp hs).bound_l hx |>.2
  have readπ s x : Rd_entry_d s x π ↔ M.mem s D ∧ Rd_entry_d zero x s := read s x
  refine ⟨⟨one, zero, hz1, h1ω, singleton, a, D, V, π, index, support, support_zero,
    space, edge, hπ, readπ, ?_⟩⟩
  intro s t x hs ht
  obtain_dep ⟨hsD, hsx⟩ := (readπ s x).mp hs
  obtain_dep ⟨htD, htx⟩ := (readπ t x).mp ht
  apply ((space s).mp hsD).ext_l Z.1 ((space t).mp htD)
  intro i hi
  have hi0 := singleton i hi
  subst i
  exact ⟨x, hsx, htx⟩

private set_predicate Js_archive_label_length_d / js_archive_label_length_m (G x L) in M :=
  ⟪x ∈ L ∧ Js_archive_column_length_d(G, L)⟫

private theorem js_archive_label_length_delta_l {n} (G x L : Term n) :
    (js_archive_label_length_m G x L).IsDelta0 :=
  .conj (.mem _ _) (js_archive_column_length_delta_l ..)

/-- The length of the actual target extender has a representative in the
selected quotient. Its point values read the exact singleton range of the
original source extender column. -/
private theoremₛ js_archive_source_length_large_l
    {ω μ K X R U Y fF F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (hFG : M.mem fF cert.G) (hℓY : M.mem ℓ Y) (hμℓ : M.mem μ ℓ)
    (FValue : ∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F)
    (family : Em_source_d ω μ ℓ Y F) :
    ∃ B, M.mem B U ∧ ∀ ξ G, M.mem ξ B → Rd_entry_d ξ G fF →
      ∃ L, M.mem L X ∧ M.mem ξ L ∧ Js_archive_column_length_d G L := by
  obtain_dep ⟨_, sourceCode⟩ := owner.code
  have relChange (f g : M.Domain) :
      Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U cert.E f g ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g := by
    constructor
    · rintro ⟨A, hAU, hA⟩
      refine ⟨A, hAU, fun ξ hξ => ?_⟩
      obtain_dep ⟨x, hx, y, hy, hfx, hgy, hxy⟩ := hA ξ hξ
      exact ⟨x, hx, y, hy, hfx, hgy,
        (sourceCode.2 x y).mpr ⟨hx, hy, ((cert.stage.membership x y).mp hxy).2.2⟩⟩
    · rintro ⟨A, hAU, hA⟩
      refine ⟨A, hAU, fun ξ hξ => ?_⟩
      obtain_dep ⟨x, hx, y, hy, hfx, hgy, hxy⟩ := hA ξ hξ
      exact ⟨x, hx, y, hy, hfx, hgy,
        (cert.stage.membership x y).mpr ⟨hx, hy, ((sourceCode.2 x y).mp hxy).2.2⟩⟩
  have modelR : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) μ X U R cert.c cert.G cert.p cert.C cert.T := {
    map := cert.stage.model.map
    code := cert.stage.model.code
    relation := by
      intro f g B E hf hg
      exact (cert.stage.model.relation f g B E hf hg).trans (relChange f g) }
  obtain_dep ⟨d, S, targetModel, readS⟩ :=
    smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨μ, (cert.collapse_function.bound_l cert.identity_value).2⟩
  have targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S := ⟨targetModel, readS⟩
  have collapseMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cert.c d cert.C Y cert.F :=
    js_order_zero_measured_collapse_smap_l Z owner.omega
      cert.stage.model.code targetModel readS collapse
  obtain_dep ⟨b, hb, hbℓ⟩ := collapse.onto ℓ hℓY
  obtain_dep ⟨fℓ, hfℓb⟩ := (cert.stage.model.map.range b).mp hb
  have hfℓG := cert.stage.model.map.projection.input_mem_of_pairMember hfℓb
  have hfℓ : Fn0_d μ X fℓ := ((cert.stage.functions fℓ).mp hfℓG).2
  have hidG := (cert.stage.functions cert.id.graph).mpr ⟨cert.id.member, cert.id.function⟩
  let φ : Formula 1 3 := js_archive_label_length_m .newest (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := js_archive_label_length_m_freeClosed _ _ _ rfl rfl rfl
  let f : Fin 3 → M.Domain := Fin.cases fF (Fin.cases cert.id.graph (fun _ => fℓ))
  let env (g x L : M.Domain) : Env M 3 :=
    ⟨Fin.cases g (Fin.cases x (fun _ => L)), fun _ => g⟩
  have sat (g x L : M.Domain) : Formula.satisfies (env g x L) φ ↔
      M.mem x L ∧ Js_archive_column_length_d g L :=
    js_archive_label_length_sat_l Z.1 (env g x L) .newest (.bound 1) (.bound 2)
  have targetSat := (sat F μ ℓ).mpr ⟨hμℓ, js_archive_family_column_length_l Z owner.omega family⟩
  have hf : ∀ i, M.mem (f i) cert.G := Fin.cases hFG (Fin.cases hidG (fun _ => hfℓG))
  have values : ∀ i, ∃ c, Rd_entry_d (f i) c cert.p ∧
      Rd_entry_d c ((env F μ ℓ).bound i) cert.F :=
    Fin.cases FValue (Fin.cases ⟨cert.a, cert.ida, cert.identity_value⟩ (fun _ => ⟨b, hfℓb, hbℓ⟩))
  obtain_dep ⟨B, _, hBU, hBμ, holds⟩ :=
    (rs_delta_image_l Z owner.omega owner.transitive sourceCode
      owner.theory (Sc_collection_d.uniform_l (kp_pair_l (ZF.modelsKP Z)) owner.collection owner.cardinal_small)
      owner.cardinal_mem cert.ultra cert.stage.functions modelR cert.transitive
      targetCode collapseMap φ closed (js_archive_label_length_delta_l ..)
      f hf (env F μ ℓ) values).mp targetSat
  refine ⟨B, hBU, ?_⟩
  intro ξ G hξ hG
  have hξμ := hBμ ξ hξ
  obtain_dep ⟨L, hLX, hL⟩ := hfℓ.2.1 ξ hξμ
  have entries : ∀ i, Rd_entry_d ξ ((env G ξ L).bound i) (f i) :=
    Fin.cases hG (Fin.cases (cert.identity ξ hξμ) (fun _ => hL))
  exact ⟨L, hLX, (sat G ξ L).mp (holds ξ hξ (env G ξ L) entries)⟩

/-- Filter the actual old archive by the column length and the critical label
just read through Łoś. The existing source separation consumes the resulting
singleton data and produces its measure graph inside the original source. -/
theoremₛ js_order_zero_total_row_source_family_readback_l
    {ω Ω μ K X R U Y A₀ imageArchive A j frow fν fF row ν F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : Rd_entry_d A₀ imageArchive j)
    (cut : Je_seq_passive_cut_d imageArchive Ω A)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ b, Rd_entry_d frow b cert.p ∧ Rd_entry_d b row cert.F)
    (νValue : ∃ b, Rd_entry_d fν b cert.p ∧ Rd_entry_d b ν cert.F)
    (FValue : ∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F)
    (rowMem : M.mem row A) (targetTag : Rd_triple_d row ν μ F)
    (hℓY : M.mem ℓ Y) (hμℓ : M.mem μ ℓ)
    (family : Em_source_d ω μ ℓ Y F) :
    ∃ D zero graph, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      (∀ z, ¬ M.mem z zero) ∧
      Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph ∧
      ∀ ξ G, M.mem ξ D → Rd_entry_d ξ G fF →
        ∃ L, M.mem L X ∧ M.mem ξ L ∧ Js_archive_column_length_d G L := by
  have rowInImage := ((cut row).mp rowMem).1
  obtain_dep ⟨B, hBU, _, _, archive⟩ :=
    js_order_zero_total_row_image_archive_large_set_l Z owner cert collapse realizer hU
      archiveEdge rowInImage hrowG hνG hFG rowValue νValue FValue targetTag
  obtain_dep ⟨C, hCU, readLength⟩ :=
    js_archive_source_length_large_l Z owner cert collapse hFG hℓY hμℓ FValue family
  obtain_dep ⟨H, hHU, _, _, functional⟩ :=
    js_order_zero_extender_column_functional_large_set_l Z owner cert collapse hFG FValue family
  obtain_dep ⟨E, hEU, hEB, hEC⟩ := cert.ultra.base.meet B C hBU hCU
  obtain_dep ⟨D, hDU, hDE, hDH⟩ := cert.ultra.base.meet E H hEU hHU
  have hDX := owner.transitive U hU D hDU
  have hDμ := cert.ultra.base.bounds D hDU
  have lengthAt ξ G (hξ : M.mem ξ D) (hG : Rd_entry_d ξ G fF) :=
    readLength ξ G (hEC ξ (hDE ξ hξ)) hG
  obtainₛ A₁, read := ⟪r ∈ A₀ | ∃ ξ ∈ D, ∃ G v L,
    rd_entry0_sat_l(ξ, r, frow) ∧ rd_entry0_sat_l(ξ, G, fF) ∧
      rd_triple0_sat_l(r, v, ξ, G) ∧ L ∈ X ∧ ξ ∈ L ∧
      Js_archive_column_length_d(G, L)⟫ via Z
  have filter r : M.mem r A₁ ↔ M.mem r A₀ ∧ ∃ ξ, M.mem ξ D ∧ ∃ G v L,
      Rd_entry_d ξ r frow ∧ Rd_entry_d ξ G fF ∧ Rd_triple_d r v ξ G ∧
        M.mem L X ∧ M.mem ξ L ∧ Js_archive_column_length_d G L := read r
  have archive₁ ξ (hξ : M.mem ξ D) r v G
      (hr : Rd_entry_d ξ r frow) (hv : Rd_entry_d ξ v fν) (hG : Rd_entry_d ξ G fF) :
      M.mem r A₁ ∧ Rd_triple_d r v ξ G := by
    obtain ⟨hrA₀, tag⟩ := archive ξ (hEB ξ (hDE ξ hξ)) r v G hr hv hG
    obtain_dep ⟨L, hLX, hξL, length⟩ := lengthAt ξ G hξ hG
    exact ⟨(filter r).mpr ⟨hrA₀, ξ, hξ, G, v, L, hr, hG, tag, hLX, hξL, length⟩, tag⟩
  have readback₁ : Js_order_zero_pointwise_source_measure_readback_d (kp_pair_l (ZF.modelsKP Z)) ω X A₁ := by
    intro ξ r v G hr tag
    obtain_dep ⟨_, ξ', _, G', v', L, _, _, tag', _, hξ'L, length⟩ := (filter r).mp hr
    obtain ⟨_, hξeq, hGeq⟩ := rd_triple_injective_l tag' tag
    subst ξ' G'
    exact ⟨L, hξ'L, js_archive_singleton_data_l Z owner.omega hξ'L length⟩
  have functional₁ ξ r v G (hr : M.mem r A₁) (tag : Rd_triple_d r v ξ G) :
      ∀ a V W, Rd_entry_d a V G → Rd_entry_d a W G → V = W := by
    obtain_dep ⟨_, ξ', hξ'D, G', v', _, _, hG', tag', _, _, _⟩ := (filter r).mp hr
    obtain ⟨_, hξeq, hGeq⟩ := rd_triple_injective_l tag' tag
    subst ξ' G'
    exact functional ξ G (hDH ξ hξ'D) hG'
  obtain_dep ⟨hfFX, hFFn⟩ := (cert.stage.functions fF).mp hFG
  obtain_dep ⟨zero, graph, empty, selected⟩ :=
    js_order_zero_source_measure_graph_on_l Z owner hDX hDμ
      ((cert.stage.functions frow).mp hrowG).2 ((cert.stage.functions fν).mp hνG).2
      hFFn hfFX archive₁ readback₁ functional₁
  refine ⟨D, zero, graph, hDU, hDX, hDμ, empty, ?_, lengthAt⟩
  refine ⟨selected.member, selected.function, selected.edges, ?_⟩
  intro ξ V hV
  obtain_dep ⟨r, v, G, L, hr, hv, hG, hA₁, tag, hξL, data, hData⟩ :=
    selected.source ξ V hV
  exact ⟨r, v, G, L, hr, hv, hG, ((filter r).mp hA₁).1,
    tag, hξL, data, hData⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
