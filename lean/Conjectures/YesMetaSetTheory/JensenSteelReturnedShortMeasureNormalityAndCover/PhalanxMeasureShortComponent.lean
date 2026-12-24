import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureShortCoordinates
import YesMetaZFC.Model.SetTheory.Source.Field

/-! # 同一正规测度的实际有限支撑分量

在原节点的相对幂集中分离由同一 `U` 判定的分量。投影函数和逆像在
原节点中构造，用源内相对幂集核对分量的超滤条件。
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_measure_test_d / js_measure_test_m (κ L n a A x) in M :=
  ⟪∃ t ∈ A, Fn0_d(n, κ, t) ∧ Js_measure_patch_d(κ, L, n, a, x, t)⟫

theoremₛ js_measure_test_delta_l {d} (κ L n a A x : Term d) :
    (js_measure_test_m κ L n a A x).IsDelta0 :=
  .existsMem _ (.conj (fn0_delta_l ..) (js_measure_patch_delta_l ..))

set_predicate Js_measure_preimage_d / js_measure_preimage_m (κ L n a A B) in M :=
  ⟪B ⊆ κ ∧ ∀ x ∈ κ, x ∈ B ↔ Js_measure_test_d(κ, L, n, a, A, x)⟫

theoremₛ js_measure_preimage_delta_l {d} (κ L n a A B : Term d) :
    (js_measure_preimage_m κ L n a A B).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (js_measure_test_delta_l ..)))

/-- 测度分量须测量原节点内部的每个合法测试集。 -/
noncomputable def Js_measure_component_d (X κ L n a U D V : M.Domain) : Prop :=
  ∀ A, M.mem A V ↔ M.mem A X ∧ M.MemberSubset A D ∧
    ∃ B, M.mem B U ∧ Js_measure_preimage_d κ L n a A B

include Z in
private theoremₛ js_measure_component_pull_l {X κ L n a U D V f A B : M.Domain}
    (test : Js_measure_component_d X κ L n a U D V)
    (graph : ∀ x t, Rd_entry_d x t f ↔ M.mem x κ ∧ Fn0_d n κ t ∧ Js_measure_patch_d κ L n a x t)
    (hA : M.mem A X) (sub : M.MemberSubset A D) (pre : Pull_d κ f A B) : M.mem A V ↔ M.mem B U := by
  have law : ∀ x, M.mem x B ↔ M.mem x κ ∧ Js_measure_test_d κ L n a A x := by
    intro x
    refine (pre x).trans (and_congr_right fun hx => ?_)
    exact exists_congr fun t => and_congr_right fun _ =>
      (graph x t).trans (and_iff_right hx)
  refine ⟨fun h => ?_, fun h => (test A).mpr ⟨hA, sub, B, h,
    fun x hx => ((law x).mp hx).1, fun x hx => (law x).trans (and_iff_right hx)⟩⟩
  obtain_dep ⟨_, _, C, hCU, p⟩ := (test A).mp h
  have e := Z.1.eq_of_same_members C B fun x =>
    ⟨fun hx => (law x).mpr ⟨p.1 x hx, (p.2 x (p.1 x hx)).mp hx⟩,
      fun hx => (p.2 x ((law x).mp hx).1).mpr ((law x).mp hx).2⟩
  exact e ▸ hCU

/-- 实际投影、精确的分量和原节点上的超滤性质一起取得。 -/
theoremₛ js_measure_short_component_l {ω Λ K X R κ L n a U P D Q : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (measure : Js_phalanx_normal_measure_d X κ U)
    (hL : M.mem L X) (succ : M.SuccessorOf L κ) (hn : M.mem n ω) (ha : M.mem a X)
    (support : Fn0_d n L a) (hD : M.mem D X) (space : Ep_space_d κ n D)
    (hP : M.mem P X) (hQ : M.mem Q X) (power : Source_d X κ P) (powers : Source_d X D Q) :
    ∃ V f, M.mem V X ∧ M.mem f X ∧ Js_measure_component_d X κ L n a U D V ∧
      Sf_ultra_d X D V ∧ Push_d D κ Q P V U f := by
  obtain_dep ⟨hκ, hU, normal⟩ := measure
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨f, hf, fn, graph⟩ := js_measure_short_coordinates_l Z source hκ hL succ hn ha support hD space
  let ρ : Env M 5 := ⟨Fin.cases a (Fin.cases n (Fin.cases L (Fin.cases κ (fun _ => U)))), fun _ => U⟩
  let φ : UnarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 5)
      (js_measure_preimage_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat A : φ.denote ρ A ↔ ∃ B, M.mem B U ∧ Js_measure_preimage_d κ L n a A B := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, js_measure_preimage_sat_l Z.1]
    rfl
  obtain_dep ⟨V, hV, read⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (js_measure_preimage_delta_l ..)) ρ
    (Fin.cases ha (Fin.cases (source.transitive ω source.omega_mem n hn)
      (Fin.cases hL (Fin.cases hκ (fun _ => hU))))) hQ
  have component : Js_measure_component_d X κ L n a U D V :=
    fun A => (read A).trans ((and_congr (powers A) (sat A)).trans and_assoc)
  have pull {A : M.Domain} (hA : M.mem A X) :
      ∃ B, M.mem B X ∧ Pull_d κ f A B := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory hκ hf hA
  have test {A B : M.Domain} (hA : M.mem A X) (sub : M.MemberSubset A D) (pb : Pull_d κ f A B) :
      M.mem A V ↔ M.mem B U := js_measure_component_pull_l Z component graph hA sub pb
  have push : Push_d D κ Q P V U f := by
    refine ⟨fn, fun A hA => ?_⟩
    obtain ⟨hAX, sub⟩ := (powers A).mp hA
    obtain_dep ⟨B, hB, pb⟩ := pull hAX
    exact ⟨B, (power B).mpr ⟨hB, fun x hx => ((pb x).mp hx).1⟩, pb, (test hAX sub pb).symm⟩
  let nx : Nonempty {x // M.mem x X} := ⟨⟨κ, hκ⟩⟩
  have ultra := sf_maximal_relative_l Z source.omega source.transitive model source.theory
    nx ⟨κ, hκ⟩ ⟨U, hU⟩ ⟨P, hP⟩ power normal.ultra
  obtain_dep ⟨Q', spec, field⟩ := sc_source_field_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory hD
  have same := Z.1.eq_of_same_members Q' Q fun A => (spec A).trans (powers A).symm
  have fld : Field_d D Q := same ▸ field
  have upward {A B : M.Domain} (hA : M.mem A V) (hB : M.mem B X)
      (bd : M.MemberSubset B D) (ab : M.MemberSubset A B) : M.mem B V := by
    obtain_dep ⟨C, _, pC⟩ := pull ((component A).mp hA).1
    obtain_dep ⟨E, hE, pE⟩ := pull hB
    apply (test hB bd pE).mpr
    exact ultra.upward C E ((test ((component A).mp hA).1 ((component A).mp hA).2.1 pC).mp hA)
      hE (fun x hx => ((pE x).mp hx).1) (fun x hx =>
        (pE x).mpr (((pC x).mp hx).imp_right fun ⟨y, hy, xy⟩ => ⟨y, ab y hy, xy⟩))
  refine ⟨V, f, hV, hf, component, ⟨⟨fun A hA => ((component A).mp hA).2.1, ?_, ?_⟩,
    ?_, fun A B => upward, ?_⟩, push⟩
  · apply (test hD (fun _ ht => ht) (B := κ) ?_).mpr ultra.base.top
    exact fun x => ⟨fun hx => ⟨hx, fn.2.1 x hx⟩, And.left⟩
  · intro A B hA hB
    obtain_dep ⟨C, hC, law⟩ := fld.inter A B
      ((powers A).mpr ⟨((component A).mp hA).1, ((component A).mp hA).2.1⟩) ((powers B).mpr ⟨((component B).mp hB).1, ((component B).mp hB).2.1⟩)
    obtain_dep ⟨J, _, pJ⟩ := pull ((component A).mp hA).1
    obtain_dep ⟨K₀, _, pK⟩ := pull ((component B).mp hB).1
    obtain_dep ⟨E, hE, pE⟩ := pull ((powers C).mp hC).1
    obtain_dep ⟨W, hW, wJ, wK⟩ := ultra.base.meet J K₀
      ((test ((component A).mp hA).1 ((component A).mp hA).2.1 pJ).mp hA)
      ((test ((component B).mp hB).1 ((component B).mp hB).2.1 pK).mp hB)
    have sub : M.MemberSubset W E := fun x hx => by
      obtain_dep ⟨xκ, y, hy, xy⟩ := (pJ x).mp (wJ x hx)
      obtain_dep ⟨_, z, hz, xz⟩ := (pK x).mp (wK x hx)
      have same := (fn0_function_l (ZF.modelsKP Z) fn).1.2 x z y xz xy
      exact (pE x).mpr ⟨xκ, y, (law y).mpr ⟨hy, same ▸ hz⟩, xy⟩
    exact ⟨C, (test ((powers C).mp hC).1 ((powers C).mp hC).2 pE).mpr
      (ultra.upward W E hW hE (fun x hx => ((pE x).mp hx).1) sub),
      fun y hy => ((law y).mp hy).1, fun y hy => ((law y).mp hy).2⟩
  · intro A hA
    obtain_dep ⟨B, _, pre⟩ := pull ((component A).mp hA).1
    obtain_dep ⟨x, hx⟩ := ultra.proper B ((test ((component A).mp hA).1 ((component A).mp hA).2.1 pre).mp hA)
    obtain_dep ⟨_, y, hy, _⟩ := (pre x).mp hx
    exact ⟨y, hy⟩
  · intro A B hA ad hB comp
    obtain_dep ⟨C, hC, pC⟩ := pull hA
    obtain_dep ⟨E, hE, pE⟩ := pull hB
    have complement x : M.mem x E ↔ M.mem x κ ∧ ¬ M.mem x C := by
      constructor
      · intro hx
        obtain_dep ⟨xκ, y, hy, xy⟩ := (pE x).mp hx
        refine ⟨xκ, fun hc => ?_⟩
        obtain_dep ⟨_, z, hz, xz⟩ := (pC x).mp hc
        exact ((comp y).mp hy).2 ((fn0_function_l (ZF.modelsKP Z) fn).1.2 x z y xz xy ▸ hz)
      · rintro ⟨xκ, hc⟩
        obtain_dep ⟨y, hy, xy⟩ := fn.2.1 x xκ
        exact (pE x).mpr ⟨xκ, y, (comp y).mpr ⟨hy, fun h => hc ((pC x).mpr ⟨xκ, y, h, xy⟩)⟩, xy⟩
    exact (ultra.decides C E hC (fun x hx => ((pC x).mp hx).1) hE complement).imp
      ((test hA ad pC).mpr) ((test hB (fun y hy => ((comp y).mp hy).1) pE).mpr)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
