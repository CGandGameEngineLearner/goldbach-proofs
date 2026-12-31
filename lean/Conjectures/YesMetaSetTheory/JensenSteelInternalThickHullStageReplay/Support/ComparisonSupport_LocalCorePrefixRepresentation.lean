import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_LocalCorePrefixSplice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClass

/-! # 局部 weasel 可定义性前缀的集合表示

对同一内部公式，在背景模型中分离前缀，并在含有载体的相对 Jensen 层
读回同一个集合。原迭代图的像点落在由目标参数分离得到的前缀中。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

noncomputable def js_local_core_prefix_s : UnarySchema 5 := {
  code := closedₛ js_weasel_def_at_m kpair_convention_l (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest }

def js_local_core_prefix_env_l (ω X T K U : M.Domain) : Env M 5 :=
  ⟨fun i => [U, K, T, X, ω].get i, fun _ => X⟩

/-- 在原载体上读取同一厚种子壳谓词。 -/
theoremₛ js_local_core_prefix_schema_l (ω X T K U x : M.Domain) :
    M.mem x X ∧ js_local_core_prefix_s.denote (js_local_core_prefix_env_l ω X T K U) x ↔
      Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U x := by
  let ρ := js_local_core_prefix_env_l (M := M) ω X T K U
  have read : js_local_core_prefix_s.denote ρ x ↔ Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U x := by
    rw [js_local_core_prefix_s, UnarySchema.read_open]
    exact js_weasel_def_at_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (ρ.push x) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  exact (and_congr_right fun _ => read).trans ⟨And.right, fun h => ⟨h.1, h⟩⟩

/-- 以载体为分离域，构造局部前缀的实际集合。 -/
theoremₛ js_local_core_prefix_representation_exists_l {ω X T K U : M.Domain} :
    ∃ P, Js_local_core_prefix_spec_d Z ω X T K U P := by
  obtain ⟨P, separated⟩ := ZF.separation_exists_d Z js_local_core_prefix_s
    (js_local_core_prefix_env_l ω X T K U) X
  exact ⟨P, ⟨fun x => (separated x).trans (js_local_core_prefix_schema_l Z ω X T K U x)⟩⟩

/-- 若载体是此相对 Jensen 层的成员，背景中的前缀表示就是同层的谓词截迹。 -/
theoremₛ js_local_core_prefix_representation_in_jensen_l
    {ω X T K U α Y P : M.Domain} (oa : M.IsOrdinal α)
    (level : Jp_value_d js_local_core_prefix_s (js_local_core_prefix_env_l ω X T K U) α Y)
    (carrier : M.mem X Y) (spec : Js_local_core_prefix_spec_d Z ω X T K U P) :
    M.mem P Y := by
  let h := ZF.models_kpi_l Z
  obtain_dep ⟨A, value, read⟩ := level
  obtain ⟨Q, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) A X
  have QY := (ja_value_closed_l h oa value).2 X carrier Q cut
  have transitive := ja_value_trans_l h value
  have traceSpec : Js_local_core_prefix_spec_d Z ω X T K U Q := by
    refine ⟨fun x => ((ra_cut_iff_l.mp cut) x).trans ?_⟩
    exact (and_congr_right fun hx => read x (transitive X carrier x hx)).trans
      (js_local_core_prefix_schema_l Z ω X T K U x)
  have same := js_local_core_prefix_unique_l Z traceSpec spec
  exact same ▸ QY

/-- 从原迭代图及像点构造两端前缀，并读出目标集合的成员证据。 -/
theoremₛ js_local_core_prefix_representation_splice_l
    {ω c d R S e X Y U V T D F K D' K' μ μ' ν π Wbar : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e) (pointMap : M.PairMember (kp_pair_l (ZF.modelsKP Z)) μ μ' e)
    (sourceSeeds : ∀ A, M.mem A U → M.MemberSubset A X)
    (refineSeed : ∀ B, M.mem B V →
      ∃ A B', M.mem A U ∧ M.MemberSubset B' B ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B')
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e)
    (definable : Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U μ)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (μWbar : M.mem μ Wbar)
    (bridge : Js_local_core_prefix_bridge_d Z ν μ μ' π Wbar tbar abar μWbar) :
    ∃ P Q, Js_local_core_prefix_spec_d Z ω X T K U P ∧
      Js_local_core_prefix_spec_d Z ω Y T K' V Q ∧ M.mem μ P ∧ M.mem μ' Q := by
  obtain ⟨P, source⟩ := js_local_core_prefix_representation_exists_l Z
    (ω := ω) (X := X) (T := T) (K := K) (U := U)
  obtain ⟨Q, target⟩ := js_local_core_prefix_representation_exists_l Z
    (ω := ω) (X := Y) (T := T) (K := K') (U := V)
  have sourcePoint := (source.member_iff μ).mpr definable
  have targetPoint := js_local_core_prefix_splice_iteration_l Z hω tX sourceModel targetModel
    arrow pointMap sourceSeeds refineSeed sourceGraph targetGraph tuples tableDomain rows
    source target sourcePoint tbar abar μWbar bridge
  exact ⟨P, Q, source, target, sourcePoint, targetPoint⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
