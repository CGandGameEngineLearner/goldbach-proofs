import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureShortFiber
import YesMetaZFC.SetTheory.LargeCardinal.Extender.LevelTransfer
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # 同一回返测度的源内短分量族

在原节点给出的有限列和相对幂集界内，用有界分离一次构造全部分量图。
每条边读取同一个 `U` 对原逆像的判定。分量的唯一性提供整个函数图的单值性。
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_measure_short_row_d / js_measure_short_row_m (ω κ L U T B a V) in M :=
  ⟪∃ n ∈ ω, ∃ D ∈ B, Fn0_d(n, L, a) ∧ Eb_space_d(κ, T, n, D) ∧ V ⊆ B ∧
    ∀ A ∈ B, A ∈ V ↔ A ⊆ D ∧ ∃ C ∈ U, Js_measure_preimage_d(κ, L, n, a, A, C)⟫

private theoremₛ js_measure_short_row_delta_l {d} (ω κ L U T B a V : Term d) :
    (js_measure_short_row_m ω κ L U T B a V).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (fn0_delta_l ..) (.conj (eb_space_delta_l ..) (.conj (.atom ..)
    (.forallMem _ (.iff (.mem ..) (.conj (.atom ..) (.existsMem _ (js_measure_preimage_delta_l ..)))))))))

private theoremₛ js_measure_finite_space_l {ω Λ K X R κ n T : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (hκ : M.mem κ X) (hT : M.mem T X)
    (hn : M.mem n ω) : ∃ D, M.mem D X ∧ Eb_space_d κ T n D := by
  obtain_dep ⟨c, model⟩ := source.code
  let ψ : UnarySchema 2 := { code := closedₛ fn0_m (.bound 2) (.bound 1) .newest }
  let η : Env M 2 := ⟨Fin.cases κ (fun _ => n), fun _ => n⟩
  have sat s : ψ.denote η s ↔ Fn0_d n κ s := readₛ fn0_sat_l Z.1 ..
  obtain_dep ⟨D, hD, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory ψ
    (by simp only [schema_read, ψ]; exact fn0_delta_l ..) η
    (Fin.cases hκ (fun _ => source.transitive ω source.omega_mem n hn)) hT
  exact ⟨D, hD, fun s hs => ((spec s).mp hs).1,
    fun s hs => ((spec s).trans (and_iff_right hs)).trans (sat s)⟩

/-- 原测度的全部短分量组成源内实际函数图。重读规定长度的任意原分量，无需另给一个测度族。 -/
theoremₛ js_measure_short_family_l {ω Λ K X R κ L U P T B C : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (measure : Js_phalanx_normal_measure_d X κ U)
    (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hP : M.mem P X) (power : Source_d X κ P)
    (hT : M.mem T X) (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω κ T)
    (hB : M.mem B X) (powers : Source_d X T B) (hC : M.mem C X) (families : Source_d X B C) :
    ∃ F, M.mem F X ∧ Em_source_d ω κ L X F ∧
      ∀ n a V D, M.mem n ω → Fn0_d n L a → Rd_entry_d a V F → Ep_space_d κ n D →
        Js_measure_component_d X κ L n a U D V := by
  obtain_dep ⟨hκ, hU, normal⟩ := measure
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨S, hS, supports⟩ := (source.sequences_l (ZF.modelsKP Z)).1 L hL
  have space {n : M.Domain} (hn : M.mem n ω) : ∃ D, M.mem D B ∧ Eb_space_d κ T n D := by
    obtain_dep ⟨D, hD, sp⟩ := js_measure_finite_space_l Z source hκ hT hn
    exact ⟨D, (powers D).mpr ⟨hD, sp.1⟩, sp⟩
  have realize {n a D : M.Domain} (hn : M.mem n ω) (ha : M.mem a X) (fn : Fn0_d n L a)
      (hD : M.mem D B) (sp : Eb_space_d κ T n D) :
      ∃ V, M.mem V X ∧ Js_measure_component_d X κ L n a U D V ∧ Sf_ultra_d X D V := by
    have hDX := ((powers D).mp hD).1
    obtain_dep ⟨Q, hQ, rel⟩ := sc_power_subset_l Z source.omega source.transitive model source.theory
      hDX hB powers sp.1
    obtain_dep ⟨V, f, hV, _, read, ultra, _⟩ := js_measure_short_component_l Z source ⟨hκ, hU, normal⟩
      hL succ hn ha fn hDX ((eb_space_iff_l (ZF.modelsKP Z) finite hn).mp sp) hP hQ power rel
    exact ⟨V, hV, read, ultra⟩
  let ρ : Env M 6 := ⟨Fin.cases B (Fin.cases T (Fin.cases U (Fin.cases L (Fin.cases κ (fun _ => ω))))),
    fun _ => ω⟩
  let φ : BinarySchema 6 := {
    code := closedₛ js_measure_short_row_m (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat a V : φ.denote ρ a V ↔ Js_measure_short_row_d ω κ L U T B a V :=
    readₛ js_measure_short_row_sat_l Z.1 ..
  obtain_dep ⟨F, hF, _, graph⟩ := sc_relation_source_l Z source.omega source.transitive model source.theory φ
    (by simp only [schema_read, φ]; exact js_measure_short_row_delta_l ..) ρ
    (Fin.cases hB (Fin.cases hT (Fin.cases hU (Fin.cases hL (Fin.cases hκ (fun _ => source.omega_mem)))))) hS hC
  have edgeData {a V : M.Domain} (edge : Rd_entry_d a V F) :
      ∃ n D, M.mem n ω ∧ M.mem D B ∧ Fn0_d n L a ∧ Eb_space_d κ T n D ∧
        Js_measure_component_d X κ L n a U D V := by
    obtain_dep ⟨n, hn, D, hD, fn, sp, bound, read⟩ := (sat a V).mp ((graph a V).mp edge).2.2
    refine ⟨n, D, hn, hD, fn, sp, fun A => ⟨?_, ?_⟩⟩
    · intro hA
      have hAB := bound A hA
      exact ⟨((powers A).mp hAB).1, (read A hAB).mp hA⟩
    · rintro ⟨hAX, sub, inverse⟩
      have hAB := (powers A).mpr ⟨hAX, fun s hs => sp.1 s (sub s hs)⟩
      exact (read A hAB).mpr ⟨sub, inverse⟩
  have readAt n a V D (hn : M.mem n ω) (fn : Fn0_d n L a) (edge : Rd_entry_d a V F)
      (sp : Ep_space_d κ n D) : Js_measure_component_d X κ L n a U D V := by
    obtain_dep ⟨m, E, hm, _, fm, se, specs⟩ := edgeData edge
    have eq := fm.domain_eq_l Z.1 fn
    subst m
    have old := (eb_space_iff_l (ZF.modelsKP Z) finite hn).mp se
    exact Z.1.eq_of_same_members E D (fun s => (old s).trans (sp s).symm) ▸ specs
  refine ⟨F, hF, ⟨?_, ?_, ?_⟩, readAt⟩
  · intro n a hn fn
    have ha := (supports a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fn⟩
    obtain_dep ⟨D, hD, sp⟩ := space hn
    obtain_dep ⟨V, hV, read, _⟩ := realize hn (source.transitive S hS a ha) fn hD sp
    have bound : M.MemberSubset V B := fun A hA => by
      obtain ⟨hAX, sub, _⟩ := (read A).mp hA
      exact (powers A).mpr ⟨hAX, fun s hs => sp.1 s (sub s hs)⟩
    refine ⟨V, (graph a V).mpr ⟨ha, (families V).mpr ⟨hV, bound⟩,
      (sat a V).mpr ⟨n, hn, D, hD, fn, sp, bound, fun A hAB => ?_⟩⟩⟩
    exact (read A).trans (and_iff_right ((powers A).mp hAB).1)
  · intro a V W hv hw
    obtain_dep ⟨n, D, hn, _, fn, sp, readV⟩ := edgeData hv
    have readW := readAt n a W D hn fn hw ((eb_space_iff_l (ZF.modelsKP Z) finite hn).mp sp)
    exact Z.1.eq_of_same_members V W (fun A => (readV A).trans (readW A).symm)
  · intro a V hv
    obtain_dep ⟨n, D, hn, hD, fn, sp, readV⟩ := edgeData hv
    have ha := source.transitive S hS a ((graph a V).mp hv).1
    obtain_dep ⟨W, _, readW, ultra⟩ := realize hn ha fn hD sp
    have eq := Z.1.eq_of_same_members W V (fun A => (readW A).trans (readV A).symm)
    exact ⟨n, D, hn, fn, (eb_space_iff_l (ZF.modelsKP Z) finite hn).mp sp, eq ▸ ultra⟩

private theoremₛ js_measure_patch_reindex_l {κ L m n q a b x s r : M.Domain}
    (hq : Fn0_d m n q) (ha : Fn0_d n L a) (hb : Cp0_d m n L q a b)
    (hs : Fn0_d n κ s) (hr : Cp0_d m n κ q s r) (patch : Js_measure_patch_d κ L n a x s) :
    Js_measure_patch_d κ L m b x r := by
  intro i hi y hy iy
  obtain_dep ⟨j, hj, ij⟩ := hq.2.1 i hi
  exact (patch j hj y hy ((hb.value_l hq ha ij).mp iy)).imp
    (fun h => ⟨h.1, (hr.value_l hq hs ij).mpr h.2⟩)
    (fun h => ⟨h.1, (hr.value_l hq hs ij).mpr h.2⟩)

/-- 源内的坐标重排保留同一个测度坐标，原测试和其实际逆像由同一个 `U` 判定。 -/
theoremₛ js_measure_short_coherence_l {ω Λ K X R κ L U F : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (hκ : M.mem κ X) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (rows : ∀ n a V D, M.mem n ω → Fn0_d n L a → Rd_entry_d a V F → Ep_space_d κ n D →
      Js_measure_component_d X κ L n a U D V) : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F := by
  intro m n q a b W V A hm hn hAX hq ha hb haV hbW hA
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨T, hT, finite⟩ := (source.sequences_l (ZF.modelsKP Z)).1 κ hκ
  obtain_dep ⟨S, hS, supports⟩ := (source.sequences_l (ZF.modelsKP Z)).1 L hL
  obtain_dep ⟨D, _, dm⟩ := js_measure_finite_space_l Z source hκ hT hm
  obtain_dep ⟨E, hE, en⟩ := js_measure_finite_space_l Z source hκ hT hn
  have spaceD := (eb_space_iff_l (ZF.modelsKP Z) finite hm).mp dm
  have spaceE := (eb_space_iff_l (ZF.modelsKP Z) finite hn).mp en
  have hmX := source.transitive ω source.omega_mem m hm
  have hnX := source.transitive ω source.omega_mem n hn
  have haX := source.transitive S hS a ((supports a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ha⟩)
  have hqX := source.transitive K source.finite.mem_l q ((source.finite_l (ZF.modelsKP Z) q).mpr
    ⟨m, hm, fn0_function_l (ZF.modelsKP Z) (hq.mono_target_l fun j hj =>
      source.below j (source.omega.transitive (ZF.modelsKP Z) n hn j hj))⟩)
  obtain_dep ⟨t, ht, _, reindex⟩ := sc_reindex_l Z source.omega source.transitive model source.theory
    hmX hnX hκ hqX hE hq spaceD spaceE
  obtain_dep ⟨B, hBX, pull⟩ := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory hE ht hAX
  have bPull : Es_pull_d m n κ q A B := fun s => (pull s).trans ⟨
    fun ⟨hs, r, hr, edge⟩ => ⟨(spaceE s).mp hs, r, hr, ((reindex s r).mp edge).2⟩,
    fun ⟨hs, r, hr, comp⟩ => ⟨(spaceE s).mpr hs, r, hr, (reindex s r).mpr ⟨(spaceE s).mpr hs, comp⟩⟩⟩
  have hit x (hx : M.mem x κ) : Js_measure_test_d κ L n a B x ↔ Js_measure_test_d κ L m b A x := by
    constructor
    · rintro ⟨s, hs, fn, patch⟩
      obtain_dep ⟨_, r, hr, comp⟩ := (bPull s).mp hs
      exact ⟨r, hr, comp.1, js_measure_patch_reindex_l hq ha hb fn comp patch⟩
    · rintro ⟨r, hr, fr, rp⟩
      obtain_dep ⟨s, _, fs, patch⟩ := js_measure_patch_source_l Z source hκ hnX haX succ ha hx
      obtain_dep ⟨r', comp⟩ := cp0_exists_l (ZF.modelsKP Z) hq fs
      have same := js_measure_patch_unique_l Z hb.1 comp.1 fr (js_measure_patch_reindex_l hq ha hb fs comp patch) rp
      exact ⟨s, (bPull s).mpr ⟨fs, r, hr, same ▸ comp⟩, fs, patch⟩
  have readV := rows n a V E hn ha haV spaceE
  have readW := rows m b W D hm hb.1 hbW spaceD
  have subB : M.MemberSubset B E := fun s hs => ((pull s).mp hs).1
  have subA : M.MemberSubset A D := fun r hr => (spaceD r).mpr (hA r hr)
  refine ⟨B, bPull, (readV B).trans (Iff.trans ?_ (readW A).symm)⟩
  constructor
  · rintro ⟨_, _, J, hJ, bound, tests⟩
    exact ⟨hAX, subA, J, hJ, bound, fun x hx => (tests x hx).trans (hit x hx)⟩
  · rintro ⟨_, _, J, hJ, bound, tests⟩
    exact ⟨hBX, subB, J, hJ, bound, fun x hx => (tests x hx).trans (hit x hx).symm⟩

/-- 在原节点的隶属模型中验证同一分量图的可数完备公式。 -/
theoremₛ js_measure_short_family_fiber_l {ω Λ K X R κ L U P T B C : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (measure : Js_phalanx_normal_measure_d X κ U)
    (hL : M.mem L X) (succ : M.SuccessorOf L κ) (hωκ : M.mem ω κ)
    (hP : M.mem P X) (power : Source_d X κ P)
    (hT : M.mem T X) (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω κ T)
    (hB : M.mem B X) (powers : Source_d X T B) (hC : M.mem C X) (families : Source_d X B C) :
    ∃ F, ∃ hF : M.mem F X, ∃ hκ : M.mem κ X,
      Em_source_d ω κ L X F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F ∧
      Formula.satisfies
        (⟨Fin.cases ⟨F, hF⟩ (Fin.cases ⟨L, hL⟩ (Fin.cases ⟨κ, hκ⟩ (fun _ => ⟨ω, source.omega_mem⟩))),
          fun _ => ⟨ω, source.omega_mem⟩⟩ : Env (rt_model_l X ⟨⟨ω, source.omega_mem⟩⟩) 4)
        (ex_countable_m (.bound 3) (.bound 2) (.bound 1) .newest) := by
  obtain_dep ⟨F, hF, family, rows⟩ := js_measure_short_family_l Z source measure hL succ
    hP power hT finite hB powers hC families
  have hκ : M.mem κ X := measure.elim fun h _ => h
  refine ⟨F, hF, hκ, family, js_measure_short_coherence_l Z source hκ hL succ rows, ?_⟩
  let nx : Nonempty {x // M.mem x X} := ⟨⟨ω, source.omega_mem⟩⟩
  let N := rt_model_l X nx
  let ρ : Env N 4 := ⟨Fin.cases ⟨F, hF⟩
    (Fin.cases ⟨L, hL⟩ (Fin.cases ⟨κ, hκ⟩ (fun _ => ⟨ω, source.omega_mem⟩))), fun _ => ⟨ω, source.omega_mem⟩⟩
  change Formula.satisfies ρ (ex_countable_m (.bound 3) (.bound 2) (.bound 1) .newest)
  simp only [ex_countable_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_exists_iff]
  intro H f levels fiber
  have hLevels := (ef_levels_relative_l Z.1 source.transitive (source.algebra_l (ZF.modelsKP Z)) nx
    ((ρ.push H).push f) (.bound 5) (.bound 4) (.bound 1)).mp levels
  have hFiber := (es_fiber_relative_l (ZF.modelsKP Z) source.transitive nx
    ((ρ.push H).push f) (.bound 5) (.bound 3) (.bound 2) (.bound 1) .newest).mp fiber
  obtain_dep ⟨g, hg, read⟩ := js_measure_short_fiber_l Z source measure hL succ hωκ H.property f.property
    hLevels hFiber (fun n a V hn fn edge => by
      obtain_dep ⟨m, D, _, fm, space, _⟩ := family.measure a V edge
      have eq := fm.domain_eq_l Z.1 fn
      subst m
      exact ⟨D, rows n a V D hn fn edge space⟩)
  exact ⟨⟨g, hg⟩, (ef_fiber_relative_l Z.1 source.transitive nx
    (((ρ.push H).push f).push ⟨g, hg⟩) (.bound 6) (.bound 5) (.bound 2) .newest).mpr read⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
