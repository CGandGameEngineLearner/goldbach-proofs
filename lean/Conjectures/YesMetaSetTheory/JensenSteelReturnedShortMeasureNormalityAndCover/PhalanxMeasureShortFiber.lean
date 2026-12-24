import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureShortComponent

/-! # 同一正规测度推出内在的共同纤维

源内的 `Es_fiber_d` 图给出全部原测试及公共支撑。一次有界分离形成全部
测试的逆像列。取原测度中的交和一个共同坐标，再直接替换原公共支撑。
输出为原节点中的 `Ef_fiber_d` 见证。
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_measure_level_hit_d / js_measure_level_hit_m (κ L H f T S n x) in M :=
  ⟪∃ A ∈ T, ∃ a ∈ S, rd_entry0_sat_l(n, A, H) ∧ Fn0_d(n, L, a) ∧ a ⊆ f ∧
    Js_measure_test_d(κ, L, n, a, A, x)⟫

private theoremₛ js_measure_level_hit_delta_l {d} (κ L H f T S n x : Term d) :
    (js_measure_level_hit_m κ L H f T S n x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (fn0_delta_l ..)
    (.conj (.atom ..) (js_measure_test_delta_l ..)))))

include Z in
private theoremₛ js_measure_support_unique_l {ω L n a b f : M.Domain}
    (ha : Fn0_d n L a) (hb : Fn0_d n L b) (hf : Fn0_d ω L f)
    (suba : M.MemberSubset a f) (subb : M.MemberSubset b f) : a = b := by
  apply ha.ext_l Z.1 hb
  intro i hi
  obtain_dep ⟨x, _, ix⟩ := ha.2.1 i hi
  obtain_dep ⟨y, _, iy⟩ := hb.2.1 i hi
  have lift {w d : M.Domain} (h : Rd_entry_d i w d)
      (sub : M.MemberSubset d f) : Rd_entry_d i w f :=
    h.elim fun p hp => ⟨p, hp.1, sub p hp.2⟩
  have e := (fn0_function_l (ZF.modelsKP Z) hf).1.2 i y x (lift iy subb) (lift ix suba)
  exact ⟨x, ix, e ▸ iy⟩

/-- 同一短分量族的内部共同纤维。测度完备性来自原 `U`，而非分量图的额外假设。 -/
theoremₛ js_measure_short_fiber_l {ω Λ K X R κ L U F H f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (measure : Js_phalanx_normal_measure_d X κ U)
    (hL : M.mem L X) (succ : M.SuccessorOf L κ) (hωκ : M.mem ω κ)
    (hH : M.mem H X) (hf : M.mem f X) (levels : Ef_levels_d ω κ H)
    (fiber : Es_fiber_d (kp_pair_l (ZF.modelsKP Z)) ω L F H f)
    (components : ∀ n a V, M.mem n ω → Fn0_d n L a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a V F →
      ∃ D, Js_measure_component_d X κ L n a U D V) :
    ∃ g, M.mem g X ∧ Ef_fiber_d ω κ H g := by
  obtain_dep ⟨hκ, hU, normal⟩ := measure
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨S, hS, supports⟩ := (source.sequences_l (ZF.modelsKP Z)).1 L hL
  obtain_dep ⟨T, hT, tests⟩ := sc_range_source_l Z source.omega source.transitive model source.theory hH
  let ρ : Env M 6 := ⟨Fin.cases H (Fin.cases f (Fin.cases T (Fin.cases S (Fin.cases L (fun _ => κ))))),
    fun _ => κ⟩
  let φ : BinarySchema 6 := {
    code := closedₛ js_measure_level_hit_m (.bound 7) (.bound 6)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  have sat n x : φ.denote ρ n x ↔ Js_measure_level_hit_d κ L H f T S n x :=
    readₛ js_measure_level_hit_sat_l Z.1 ..
  obtain_dep ⟨J, _, hJ, _, fn, rows⟩ := sc_separation_function_l Z source.omega source.transitive model
    source.theory φ (by simp only [schema_read, φ]; exact js_measure_level_hit_delta_l ..)
    ρ (Fin.cases hH (Fin.cases hf (Fin.cases hT (Fin.cases hS (Fin.cases hL (fun _ => hκ))))))
    source.omega_mem hκ
  obtain_dep ⟨P, hFn⟩ := levels.1
  have actual {n A a x : M.Domain} (hn : M.mem n ω) (edge : Rd_entry_d n A H)
      (ha : Fn0_d n L a) (sub : M.MemberSubset a f) :
      Js_measure_level_hit_d κ L H f T S n x ↔ Js_measure_test_d κ L n a A x := by
    constructor
    · rintro ⟨B, _, b, _, hB, hb, incl, hit⟩
      have eqB := (fn0_function_l (ZF.modelsKP Z) hFn).1.2 n B A hB edge
      have eqb := js_measure_support_unique_l Z hb ha fiber.1 incl sub
      subst B b
      exact hit
    · intro hit
      exact ⟨A, (tests A).mpr ⟨n, edge⟩, a, (supports a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ha⟩,
        edge, ha, sub, hit⟩
  have chosen {n B : M.Domain} (edge : Rd_entry_d n B J) : M.mem B U := by
    have hn := (fn.bound_l edge).1
    obtain_dep ⟨A, a, V, nA, ha, sub, av, hv⟩ := fiber.2 n hn
    obtain_dep ⟨D, component⟩ := components n a V hn ha av
    obtain_dep ⟨_, _, C, hCU, pre⟩ := (component A).mp hv
    have eq := Z.1.eq_of_same_members C B fun x => by
      rw [rows n B edge x, sat n x, actual hn nA ha sub]
      exact ⟨fun hx => ⟨pre.1 x hx, (pre.2 x (pre.1 x hx)).mp hx⟩,
        fun ⟨hx, test⟩ => (pre.2 x hx).mpr test⟩
    exact eq ▸ hCU
  let nx : Nonempty {y // M.mem y X} := ⟨⟨κ, hκ⟩⟩
  let N := rt_model_l X nx
  let w : N.Domain := ⟨ω, source.omega_mem⟩
  let u : N.Domain := ⟨U, hU⟩
  let j : N.Domain := ⟨J, hJ⟩
  have fnU := fn.retarget_l (fun _ _ => chosen)
  obtain_dep ⟨C, hCU, inter⟩ := normal.complete w hωκ j
    ((rt_fn_l source.transitive nx Z.1 w u j).mpr fnU)
  obtain_dep ⟨x, xC⟩ := normal.ultra.2.1 C hCU
  obtain ⟨xκ, hit⟩ := (inter x).mp xC
  obtain_dep ⟨g, hg, fg, patch⟩ := js_measure_patch_source_l Z source hκ source.omega_mem hf succ fiber.1 xκ
  refine ⟨g, hg, fg, fun n hn => ?_⟩
  obtain_dep ⟨B, hBU, edge⟩ := fnU.2.1 n hn
  let n' : N.Domain := ⟨n, source.transitive ω source.omega_mem n hn⟩
  let B' : N.Domain := ⟨B, source.transitive U hU B hBU⟩
  have xB := hit n' hn B' hBU ((rt_entry_l source.transitive nx Z.1 n' B' j).mpr edge)
  obtain_dep ⟨A, a, V, nA, fa, sub, _, _⟩ := fiber.2 n hn
  obtain_dep ⟨t, ht, ft, test⟩ := (actual hn nA fa sub).mp
    ((sat n x.val).mp (((rows n B edge x.val).mp xB).2))
  exact ⟨A, t, nA, ht, ft,
    js_measure_patch_prefix_l Z fa ft sub (fun i hi => source.omega.transitive (ZF.modelsKP Z) n hn i hi) test patch⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
