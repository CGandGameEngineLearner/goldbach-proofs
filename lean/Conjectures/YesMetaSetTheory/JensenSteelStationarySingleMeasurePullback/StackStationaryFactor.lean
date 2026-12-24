import Conjectures.YesMetaSetTheory.JensenSteelStationarySingleMeasurePullback.StackStationaryHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace

/-! # Jensen–Steel 4.11 的实际可数图因子

原可数图的像被一个平稳壳覆盖。把原图与该壳的坍塌复合，所得带谓词
Σ₁ 初等图以 W 的同谓词初段为目标，逆坍塌之后逐点恢复原图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}}

section Factor
variable (Z : M.Models ZF)

/-- Factor the original graph through the collapse of a core containing its image.
    The intermediate map compares the same formulas and the same parameters on
    the two sides of the original inverse collapse. -/
theoremₛ js_stack_factor_through_core_l
    {ω A a C γ p H B D j b X P e : M.Domain}
    (core : Ra_c1_d (ZF.modelsKP Z) ω A a C γ p H B D j b)
    (embed : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) X P C A e)
    (cover : ∀ x y, Rd_entry_d x y e → M.mem y H) :
    ∃ f, Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) X P B D f ∧
      (∀ x z, Rd_entry_d x z f ↔ ∃ y, Rd_entry_d x y e ∧ Rd_entry_d z y j) ∧
      (∀ x y, Rd_entry_d x y e ↔ ∃ z, Rd_entry_d x z f ∧ Rd_entry_d z y j) := by
  obtain_dep ⟨src, RX, dst, RC, sx, sc, map⟩ := embed
  obtain_dep ⟨sm, RB, dst', RC', sb, sc', undo⟩ := core.embedding
  obtain ⟨sameCode, sameRelation⟩ := spred_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 sc sc'
  subst dst' RC'
  obtain_dep ⟨g, collapse, reverse, _⟩ := core.collapse
  have intoHull := fn0_function_l (ZF.modelsKP Z) ((fn0_of_function_l (ZF.modelsKP Z) map.inject.1).retarget_l cover)
  obtain_dep ⟨f, fn, graph⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) intoHull (fn0_function_l (ZF.modelsKP Z) collapse.function)
  have read x z : Rd_entry_d x z f ↔ ∃ y, Rd_entry_d x y e ∧ Rd_entry_d z y j := by
    apply (graph x z).trans
    exact ⟨fun ⟨_, y, xy, yz⟩ => ⟨y, xy, (reverse y z).mpr yz⟩,
      fun ⟨y, xy, zy⟩ => ⟨intoHull.input_mem_of_pairMember xy, y, xy, (reverse y z).mp zy⟩⟩
  have inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X B := by
    refine ⟨fn, ?_⟩
    intro x x' z xz x'z
    obtain ⟨u, xu, zu⟩ := (read x z).mp xz
    obtain ⟨v, x'v, zv⟩ := (read x' z).mp x'z
    have eq := undo.inject.1.1.2 z u v zu zv
    exact map.inject.2 x x' u xu (eq.symm ▸ x'v)
  refine ⟨f, ⟨src, RX, sm, RB, sx, sb, ⟨inj, ?_⟩⟩, read, ?_⟩
  · intro n φ hf hs ρ σ pairs
    have witnesses (i : Fin n) := (read (ρ.bound i).val (σ.bound i).val).mp (pairs i)
    let middle (i : Fin n) := Classical.choose (witnesses i)
    have steps (i : Fin n) := Classical.choose_spec (witnesses i)
    obtain_dep ⟨z, hz⟩ := sc.1.2.1
    let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := RC) sc.1.2.1) n :=
      ⟨fun i => ⟨middle i, map.inject.1.output_mem_of_pairMember (steps i).1⟩, fun _ => ⟨z, hz⟩⟩
    exact (map.source φ hf hs ρ η (fun i => (steps i).1)).trans
      (undo.source φ hf hs σ η (fun i => (steps i).2)).symm
  · intro x y
    constructor
    · intro xy
      obtain_dep ⟨z, _, xz⟩ := fn.2.2 x (intoHull.input_mem_of_pairMember xy)
      obtain ⟨u, xu, zu⟩ := (read x z).mp xz
      exact ⟨z, xz, intoHull.1.2 x u y xu xy ▸ zu⟩
    · rintro ⟨z, xz, zy⟩
      obtain ⟨u, xu, zu⟩ := (read x z).mp xz
      exact undo.inject.1.1.2 z u y zu zy ▸ xu

end Factor

variable (V : M.Models ZFC)

/-- The degree-one good-hull condition of 4.11(3) factors a specified countable
    embedding through a proper initial segment of the specified `W`.
    The factor respects the original predicate and recovers the original graph. -/
theoremₛ js_stack_stationary_initial_factor_l
    {ω Ω S lowBound A a C c R p T β L F w W X P e : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (stationary : Oc_stationary_d Ω S) (lowΩ : M.mem lowBound Ω)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a C) (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c C A R)
    (oβ : M.IsOrdinal β) (order : Ra_order_value_d A β C L)
    (seed : ∀ z, M.mem z T ↔ M.mem z Ω ∨ z = p)
    (generated : Ra_sw_hull_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A C L T C)
    (base : Ja_value_d F w W)
    (good : ∀ γ H B D j b, M.mem γ S → Ra_c1_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A a C γ p H B D j b →
      M.mem b w ∧ Ra_cut_d F B D)
    (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X ω) (embed : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X P C A e) :
    ∃ γ H B D j b f, M.mem γ S ∧ M.mem lowBound γ ∧ Ra_c1_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A a C γ p H B D j b ∧
      M.mem b w ∧ Ja_value_d F b B ∧ M.mem B W ∧ Ra_cut_d F B D ∧ Spred_s1_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X P B D f ∧
      (∀ x z, Rd_entry_d x z f ↔ ∃ y, Rd_entry_d x y e ∧ Rd_entry_d z y j) ∧
      (∀ x y, Rd_entry_d x y e ↔ ∃ z, Rd_entry_d x z f ∧ Rd_entry_d z y j) := by
  have image : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e X C := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := embed
    exact map.inject.1
  obtain_dep ⟨γ, H, B, D, j, b, γS, lowγ, core, cover⟩ := js_stack_stationary_countable_hull_l V
    hw wΩ regular stationary lowΩ oa level model oβ order seed generated count image
  obtain ⟨bw, trace⟩ := good γ H B D j b γS core
  have initial : Ja_value_d F b B :=
    ja_value_congr_l (ZF.models_kpi_l (ZFC.models_zf_l V)) core.level.1 core.level.2.1 (fun x hx =>
      ⟨fun hd => (trace.1 x hd).2, trace.2 x hx⟩)
  have inside := ja_value_mem_l (ZF.models_kpi_l (ZFC.models_zf_l V)) bw initial base
  obtain_dep ⟨f, factor, read, compose⟩ := js_stack_factor_through_core_l (ZFC.models_zf_l V) core embed cover
  exact ⟨γ, H, B, D, j, b, f, γS, lowγ, core, bw, initial, inside, trace, factor, read, compose⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
