import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroTotalRowCoordinateTransfer
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxNormalMeasureReturn.PhalanxMeasureReturn


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private def orderZeroQueryEnv (x ξ v : M.Domain) : Env M 3 :=
  ⟨Fin.cases v (Fin.cases ξ (fun _ => x)), fun _ => x⟩

/-- Separate actual bounded tests of one collapsed value on a source-owned
set. A parameter from the separation domain is evaluated at its (j)-image.
The other arguments are the canonical seed and the chosen collapsed value. -/
private theoremₛ js_order_zero_old_query_separation_l
    {ω μ K X R U Y j B y f b : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X) (hBX : M.mem B X)
    (hfG : M.mem f cert.G) (hfb : Rd_entry_d f b cert.p) (hby : Rd_entry_d b y cert.F)
    (φ : Formula 1 3) (closed : φ.FreeClosed) (delta : φ.IsDelta0) :
    ∃ C, M.mem C X ∧ M.MemberSubset C B ∧
      ∀ x x', M.mem x B → Rd_entry_d x x' j →
        (M.mem x C ↔ Formula.satisfies (orderZeroQueryEnv x' μ y) φ) := by
  obtain_dep ⟨c, sourceCode⟩ := owner.code
  obtain_dep ⟨hfX, ff⟩ := (cert.stage.functions f).mp hfG
  obtain_dep ⟨E, hEX, bound⟩ := js_source_value_envelope_l Z owner hfX
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases E (fun _ => U)), fun _ => μ⟩
  let e : Fin 3 → Fin 7 := Fin.cases 0 (Fin.cases 1 (fun _ => 3))
  let ψ : UnarySchema 3 := {
    code := closedₛ[by
      simp only [Formula.existsMem, Formula.forallMem, Definitional.Formula.FreeClosed,
        Definitional.Formula.freeClosed_rename, closed]
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
        rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, trivial⟩]
      Formula.existsMem (.bound 3) (Formula.forallMem .newest
        (Formula.existsMem (.bound 4)
          (.conj (rd_entry0_m (.bound 1) .newest (.bound 4)) (φ.rename e)))) }
  have renamed (x T ξ v : M.Domain) :
      Formula.satisfies ((((ρ.push x).push T).push ξ).push v) (φ.rename e) ↔
        Formula.satisfies (orderZeroQueryEnv x ξ v) φ := by
    rw [Formula.satisfies_rename]
    exact Formula.closed_env_l φ closed (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  have read (x : M.Domain) :
      ψ.denote ρ x ↔ ∃ T, M.mem T U ∧ ∀ ξ, M.mem ξ T →
        ∃ v, M.mem v E ∧ Rd_entry_d ξ v f ∧
          Formula.satisfies (orderZeroQueryEnv x ξ v) φ := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1, renamed]
    rfl
  obtain_dep ⟨C, hCX, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive
    sourceCode owner.theory ψ (by
      simp only [schema_read, ψ]
      exact .existsMem _ (.forallMem _ (.existsMem _
        (.conj (rd_entry0_delta_l ..) (delta.rename_l e)))))
    ρ (Fin.cases hfX (Fin.cases hEX (fun _ => hU))) hBX
  have relChange (g h : M.Domain) :
      Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U cert.E g h ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R g h := by
    constructor
    · rintro ⟨T, hTU, localTruth⟩
      refine ⟨T, hTU, fun ξ hξ => ?_⟩
      obtain_dep ⟨s, hs, t, ht, gs, hh, st⟩ := localTruth ξ hξ
      exact ⟨s, hs, t, ht, gs, hh,
        (sourceCode.2 s t).mpr ⟨hs, ht, ((cert.stage.membership s t).mp st).2.2⟩⟩
    · rintro ⟨T, hTU, localTruth⟩
      refine ⟨T, hTU, fun ξ hξ => ?_⟩
      obtain_dep ⟨s, hs, t, ht, gs, hh, st⟩ := localTruth ξ hξ
      exact ⟨s, hs, t, ht, gs, hh,
        (cert.stage.membership s t).mpr ⟨hs, ht, ((sourceCode.2 s t).mp st).2.2⟩⟩
  have modelR : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) μ X U R cert.c cert.G cert.p cert.C cert.T := {
    map := cert.stage.model.map
    code := cert.stage.model.code
    relation := fun g h A D gA hD =>
      (cert.stage.model.relation g h A D gA hD).trans (relChange g h) }
  obtain_dep ⟨d, S, targetModel, readS⟩ :=
    smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨μ, (cert.collapse_function.bound_l cert.identity_value).2⟩
  have targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S := ⟨targetModel, readS⟩
  have collapseMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cert.c d cert.C Y cert.F :=
    js_order_zero_measured_collapse_smap_l Z owner.omega cert.stage.model.code
      targetModel readS collapse
  refine ⟨C, hCX, fun x hx => ((spec x).mp hx).1, ?_⟩
  intro x x' hx edge
  obtain_dep ⟨_, a, ⟨g, ga, constant⟩, ax⟩ := (realizer x x').mp edge
  have hgG := cert.stage.model.map.projection.input_mem_of_pairMember ga
  have gg := ((cert.stage.functions g).mp hgG).2
  have hidG := (cert.stage.functions cert.id.graph).mpr ⟨cert.id.member, cert.id.function⟩
  let reps : Fin 3 → M.Domain := Fin.cases f (Fin.cases cert.id.graph (fun _ => g))
  have inGraph : ∀ i, M.mem (reps i) cert.G :=
    Fin.cases hfG (Fin.cases hidG (fun _ => hgG))
  have values : ∀ i, ∃ a, Rd_entry_d (reps i) a cert.p ∧
      Rd_entry_d a ((orderZeroQueryEnv x' μ y).bound i) cert.F :=
    Fin.cases ⟨b, hfb, hby⟩
      (Fin.cases ⟨cert.a, cert.ida, cert.identity_value⟩ (fun _ => ⟨a, ga, ax⟩))
  have los := rs_delta_image_l Z owner.omega owner.transitive sourceCode owner.theory
    (Sc_collection_d.uniform_l (kp_pair_l (ZF.modelsKP Z)) owner.collection owner.cardinal_small)
    owner.cardinal_mem cert.ultra cert.stage.functions modelR cert.transitive
    targetCode collapseMap φ closed delta reps inGraph (orderZeroQueryEnv x' μ y) values
  refine ((spec x).trans (and_iff_right hx)).trans ((read x).trans ?_)
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hTU, truth⟩
    have sub := cert.ultra.base.bounds T hTU
    refine los.mpr ⟨T, owner.transitive U hU T hTU, hTU, sub, ?_⟩
    intro ξ hξ η entries
    obtain_dep ⟨v, _, hv, valid⟩ := truth ξ hξ
    have hηv : η.bound 0 = v :=
      (fn0_function_l (ZF.modelsKP Z) ff).1.2 ξ _ v (entries 0) hv
    have hηξ : η.bound 1 = ξ :=
      (fn0_function_l (ZF.modelsKP Z) cert.id.function).1.2 ξ _ ξ (entries 1) (cert.identity ξ (sub ξ hξ))
    have hηx : η.bound 2 = x :=
      (fn0_function_l (ZF.modelsKP Z) gg).1.2 ξ _ x (entries 2) (constant ξ (sub ξ hξ))
    exact (Formula.closed_env_l φ closed
      (funext (Fin.cases hηv (Fin.cases hηξ
        (Fin.cases hηx (fun i => Fin.elim0 i)))))).mpr valid
  · intro sat
    obtain_dep ⟨T, _, hTU, sub, truth⟩ := los.mp sat
    refine ⟨T, hTU, fun ξ hξ => ?_⟩
    obtain_dep ⟨v, _, hv⟩ := ff.2.1 ξ (sub ξ hξ)
    have entries : ∀ i, Rd_entry_d ξ ((orderZeroQueryEnv x ξ v).bound i) (reps i) :=
      Fin.cases hv (Fin.cases (cert.identity ξ (sub ξ hξ)) (fun _ => constant ξ (sub ξ hξ)))
    exact ⟨v, bound ξ v hv, hv, truth ξ hξ (orderZeroQueryEnv x ξ v) entries⟩

/-- Any subset of the seed in the selected collapse is the source set obtained
by separating the fixed ordinal queries on the actual seed. -/
theoremₛ js_order_zero_selected_seed_subset_source_l
    {ω μ K X R U Y j k A : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k) (hU : M.mem U X)
    (hAY : M.mem A Y) (sub : M.MemberSubset A μ) :
    M.mem A X := by
  obtain_dep ⟨b, hb, hba⟩ := collapse.onto A hAY
  obtain_dep ⟨f, hfb⟩ := (cert.stage.model.map.range b).mp hb
  have fG := cert.stage.model.map.projection.input_mem_of_pairMember hfb
  let φ : Formula 1 3 := .mem (.bound 2) .newest
  obtain_dep ⟨C, hCX, bounded, tests⟩ :=
    js_order_zero_old_query_separation_l Z owner cert collapse realizer hU
      owner.cardinal_mem fG hfb hba φ ⟨rfl, rfl⟩ (.mem _ _)
  have same : C = A := Z.1.eq_of_same_members C A fun x => by
    constructor
    · intro hx
      have hxμ := bounded x hx
      exact (tests x x hxμ (crit.fixed x hxμ)).mp hx
    · intro hx
      have hxμ := sub x hx
      exact (tests x x hxμ (crit.fixed x hxμ)).mpr hx
  exact same ▸ hCX

private set_predicate Js_order_zero_seed_trace_in_d / js_order_zero_seed_trace_in_m (A s W) in M :=
  ⟪∃ a ∈ W, (∀ z ∈ a, z ∈ A ∧ z ∈ s) ∧ (∀ z ∈ s, z ∈ A → z ∈ a)⟫

private theorem js_order_zero_seed_trace_in_delta_l {n : Nat} (A s W : Term n) :
    (js_order_zero_seed_trace_in_m A s W).IsDelta0 :=
  .existsMem _ (.conj (.forallMem _ (.conj (.mem _ _) (.mem _ _)))
    (.forallMem _ (.imp (.mem _ _) (.mem _ _))))

/-- The old internal power of the seed bounds the candidate members of the
projected measure. Separating the trace tests recovers that very measure. -/
theoremₛ js_order_zero_selected_seed_measure_source_l
    {ω μ K X R U Y A₀ B₀ j k P W : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (hU : M.mem U X) (hPX : M.mem P X) (power : Source_d X μ P)
    (hWY : M.mem W Y) (bounds : ∀ A, M.mem A W → M.MemberSubset A μ) :
    M.mem W X := by
  have hj : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1
  obtain_dep ⟨b, hb, hbw⟩ := collapse.onto W hWY
  obtain_dep ⟨f, hfb⟩ := (cert.stage.model.map.range b).mp hb
  have fG := cert.stage.model.map.projection.input_mem_of_pairMember hfb
  let φ : Formula 1 3 := js_order_zero_seed_trace_in_m (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := js_order_zero_seed_trace_in_m_freeClosed _ _ _ rfl rfl rfl
  obtain_dep ⟨C, hCX, bounded, tests⟩ :=
    js_order_zero_old_query_separation_l Z owner cert collapse realizer hU
      hPX fG hfb hbw φ closed (js_order_zero_seed_trace_in_delta_l ..)
  have compare (A : M.Domain) (hAP : M.mem A P) : M.mem A C ↔ M.mem A W := by
    obtain_dep ⟨hAX, sub⟩ := (power A).mp hAP
    obtain_dep ⟨A', _, edge⟩ := hj.2.2 A hAX
    have points (x : M.Domain) (hx : M.mem x μ) : M.mem x A ↔ M.mem x A' :=
      ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive cert.transitive (crit.fixed x hx) edge
    have sat : Formula.satisfies (orderZeroQueryEnv A' μ W) φ ↔
        Js_order_zero_seed_trace_in_d A' μ W := by
      simp only [φ, js_order_zero_seed_trace_in_sat_l
        (orderZeroQueryEnv A' μ W) (.bound 2) (.bound 1) .newest]
      rfl
    refine (tests A A' hAP edge).trans (sat.trans ⟨?_, ?_⟩)
    · rintro ⟨a, haW, lower, upper⟩
      have same : a = A := Z.1.eq_of_same_members a A fun x =>
        ⟨fun hx => (points x (lower x hx).2).mpr (lower x hx).1,
          fun hx => upper x (sub x hx) ((points x (sub x hx)).mp hx)⟩
      exact same ▸ haW
    · intro hAW
      exact ⟨A, hAW, fun x hx => ⟨(points x (sub x hx)).mp hx, sub x hx⟩,
        fun x hx h => (points x hx).mpr h⟩
  have same : C = W := Z.1.eq_of_same_members C W fun A => by
    constructor
    · intro hAC
      exact (compare A (bounded A hAC)).mp hAC
    · intro hAW
      have hAY := cert.transitive W hWY A hAW
      have sub := bounds A hAW
      have hAX := js_order_zero_selected_seed_subset_source_l Z owner cert collapse realizer crit hU hAY sub
      exact (compare A ((power A).mpr ⟨hAX, sub⟩)).mpr hAW
  exact same ▸ hCX

/-- Every finite seed tuple is fixed by the actual embedding, because its
length and every value lie below the critical point. Separate the corresponding
trace of the image of a source subset in the target finite power. -/
private theoremₛ js_order_zero_critical_finite_subset_cover_l
    {ω μ K K' X R Y S A₀ B₀ j k : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' Y S)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k) :
    Ea_subset_d ω μ X Y := by
  have hj : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1
  obtain_dep ⟨d, targetCode⟩ := target.code
  intro n D A hn space sub hAX
  have hDX := owner.space_mem_l Z hn space
  have hDY := target.space_mem_l Z hn space
  obtain_dep ⟨a, haY, edge⟩ := hj.2.2 A hAX
  have fixed (s : M.Domain) (hs : M.mem s D) : Rd_entry_d s s j := by
    obtain_dep ⟨t, _, st⟩ := hj.2.2 s (owner.transitive D hDX s hs)
    have ff := (space s).mp hs
    have ft := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive
      (crit.fixed n (owner.below n hn)) crit.image st).mp ff
    have same := ft.ext_l Z.1 ff fun i hi => by
      obtain_dep ⟨x, hx, ix⟩ := ff.2.1 i hi
      have hiμ := owner.below i (owner.omega.transitive (ZF.modelsKP Z) n hn i hi)
      exact ⟨x, (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive
        (crit.fixed i hiμ) (crit.fixed x hx) st).mp ix, ix⟩
    exact same ▸ st
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  let ψ : UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1) }
  have read (s : M.Domain) : ψ.denote ρ s ↔ M.mem s a := by
    simp only [ψ, schema_eval, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨C, hCY, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega target.transitive
    targetCode target.theory ψ (by simp only [schema_read, ψ]; exact .mem _ _)
    ρ (fun _ => haY) hDY
  have same : C = A := Z.1.eq_of_same_members C A fun s => by
    rw [spec s, read s]
    exact ⟨fun ⟨hs, hsa⟩ =>
      (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive (fixed s hs) edge).mpr hsa,
      fun hs => ⟨sub s hs, (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive
        (fixed s (sub s hs)) edge).mp hs⟩⟩
  exact same ▸ hCY

/-- Transfer all tests for the original projected measure with both endpoint
residencies proved from the source power and the selected collapse. -/
theoremₛ js_order_zero_selected_measure_tests_old_source_l
    {ω μ K K' X R U Y S A₀ B₀ j k P Q W : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' Y S)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (hU : M.mem U X) (hPX : M.mem P X) (powerP : Source_d X μ P)
    (hQY : M.mem Q Y) (powerQ : Source_d Y μ Q)
    (normal : Js_phalanx_normal_measure_d Y μ W) :
    Js_phalanx_normal_measure_d X μ W := by
  obtain_dep ⟨hμY, hWY, normalY⟩ := normal
  have bounds (A : M.Domain) (hAW : M.mem A W) : M.MemberSubset A μ := by
    let a : (rt_model_l Y ⟨⟨μ, hμY⟩⟩).Domain := ⟨A, target.transitive W hWY A hAW⟩
    intro x hx
    let b : (rt_model_l Y ⟨⟨μ, hμY⟩⟩).Domain := ⟨x, target.transitive A a.property x hx⟩
    exact normalY.ultra.1.1 a hAW b hx
  have hWX := js_order_zero_selected_seed_measure_source_l Z owner cert collapse realizer
    emb crit hU hPX powerP hWY bounds
  have forward := js_order_zero_critical_finite_subset_cover_l Z owner target emb crit
  exact ⟨owner.cardinal_mem, hWX,
    js_phalanx_measure_test_transfer_l Z target owner forward crit.ordinal (fun _ h => h)
      hμY owner.cardinal_mem hQY powerQ hWY hWX normalY⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
