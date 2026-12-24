import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxSharedLayer
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxMeasureRoutes.PhalanxPrefixMeasureRoutes
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace
import YesMetaZFC.Model.SetTheory.Source.Cantor

/-! # 同一个正规测度在交换端点的回返

共享的实际索引层高于交换点时，晚模型缩小交换点的单射图也会回到早模型。
于是可接受性把临界点的子集放进交换层，再把原测度放进共同索引层。
对早模型中用来检验正规性的有限幂，用交换层内严格较小的编号送回原测量源。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 由实际内部基数性排除通往较小序数的单射。 -/
theoremₛ js_phalanx_no_small_injection_l
    {ω κ K X R θ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (oθ : M.IsOrdinal θ) (θX : M.mem θ X)
    (cardinal : ∀ ζ g, M.mem ζ θ → M.mem g X → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g ζ θ) :
    ∀ ζ, M.mem ζ θ → ∀ f, M.mem f X → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f θ ζ := by
  intro ζ ζθ f fX inj
  have ζX := source.transitive θ θX ζ ζθ
  obtain_dep ⟨c, hc⟩ := source.code
  obtain_dep ⟨g, gX, ident, graph⟩ := sc_identity_l Z source.omega source.transitive hc source.theory ζX
  have incl : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g ζ θ :=
    ⟨fn0_function_l (ZF.modelsKP Z) (ident.mono_target_l (oθ.transitive ζ ζθ)),
      fun a b z az bz => ((graph a z).mp az).2.trans ((graph b z).mp bz).2.symm⟩
  obtain_dep ⟨h, hX, bij⟩ := sc_cantor_bernstein_l Z source.omega source.transitive hc source.theory
    ζX θX gX fX incl inj
  exact cardinal ζ h ζθ hX bij

/-- 从实际共同索引层回返原 `U`。下界 `θ` 可以恰为交换点及早节点的
    `κ⁺`，只要求它严格低于实际共同层的高度 `ρ`。同时得到早模型的原
    有限幂测试在晚模型里的同一批图。 -/
theoremₛ js_phalanx_shared_layer_measure_return_l
    {ω κ θ ρ τ C A α K X R P μ J Y S U : M.Domain}
    (earlySource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (lateSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J Y S)
    (oα : M.IsOrdinal α) (early : Ja_value_d A α X) (earlyAcc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (oμ : M.IsOrdinal μ) (late : Ja_value_d P μ Y) (lateAcc : Ra_acceptable_d (ZF.modelsKP Z) P μ)
    (τα : M.MemberSubset τ α) (τμ : M.mem τ μ)
    (earlyShared : Ja_value_d A τ C) (lateShared : Ja_value_d P τ C)
    (trace : ∀ x, M.mem x C → (M.mem x P ↔ M.mem x A))
    (height : Ra_height_d ρ C) (ρY : M.mem ρ Y)
    (lim : M.IsLimitOrdinal θ) (κθ : M.mem κ θ) (θρ : M.mem θ ρ)
    (earlyCard : ∀ ζ f, M.mem ζ θ → M.mem f X → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ θ)
    (lateLarge : ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ θ)
    (measure : Js_phalanx_normal_measure_d Y κ U) :
    Ea_subset_d ω κ X Y ∧ Js_phalanx_normal_measure_d X κ U := by
  let Ki := ZF.models_kpi_l Z
  have hw := earlySource.omega
  have oκ := lim.1.mem κθ
  have Csub := ja_value_mono_l Ki τα earlyShared early
  have θX := Csub θ ((height θ).mp θρ).1
  have earlyLarge := js_phalanx_no_small_injection_l Z earlySource lim.1 θX earlyCard
  obtain_dep ⟨b, B, bτ, bC, low, lowHeight, descend⟩ :=
    js_phalanx_shared_layer_subsets_l Z hw oμ late lateAcc τμ lateShared height ρY lim θρ lateLarge
  have ob := (oμ.mem τμ).mem bτ
  have θB : M.MemberSubset θ B := fun x hx => ((lowHeight x).mp hx).1
  have θY := lateSource.transitive ρ ρY θ θρ
  have bα := τα b bτ
  have bμ := oμ.transitive τ τμ b bτ
  have earlyLow := ja_value_congr_l Ki ob low
    (fun x hx => trace x ((ja_value_trans_l Ki lateShared) B bC x hx))
  have Bsub := ja_value_mono_l Ki (oα.transitive b bα) earlyLow early
  have lowClosed := (ja_value_closed_l Ki ob low).1
  have lateSize ζ (ζθ : M.mem ζ θ) f (fY : M.mem f Y)
      (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f θ ζ) : False := by
    have sub : M.MemberSubset f B := by
      intro p hp
      obtain_dep ⟨x, y, tag⟩ := inj.1.1.1 p hp
      have edge : Rd_entry_d x y f := ⟨p, tag, hp⟩
      have xB := ((lowHeight x).mp (inj.1.input_mem_of_pairMember edge)).1
      have yB := ((lowHeight y).mp (lim.1.transitive ζ ζθ y (inj.1.output_mem_of_pairMember edge))).1
      exact lowClosed .opair x y x xB yB xB p (rd_opair_value_l Z.1 tag)
    exact earlyLarge ζ ζθ f (Csub f (descend f fY sub)) inj
  have ωθ : M.mem ω θ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z)) oκ with eq | lt | gt
    · exact eq.symm ▸ κθ
    · exact lim.1.transitive κ κθ ω lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (earlySource.below κ gt)).elim
  have smallLimit := js_phalanx_cardinal_layer_limit_l Z hw oα early ob earlyLow lowHeight θX
    ωθ earlyLarge
  have back : Ea_subset_d ω κ X Y := by
    intro n D V hn space sub vX
    obtain_dep ⟨W, wB, fn⟩ := ja_finite_space_l Z hw ob earlyLow (θB κ κθ) hn
    have wSpace : Ep_space_d κ n W := fun f =>
      (fn f).trans ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩
    have eq := Z.1.eq_of_same_members W D (fun f => (wSpace f).trans (space f).symm)
    subst W
    obtain_dep ⟨ζ, f, ζθ, fB, inj⟩ := ja_limit_set_small_l Z hw smallLimit earlyLow lowHeight wB
    have vB := ja_bounded_subset_of_ordinal_descent_l Z oα early ob earlyLow Bsub
      (θB ζ ζθ) wB fB inj vX sub
      (fun W wX small => ra_acceptable_initial_subset_l Z oα early earlyAcc bα earlyLow
        (lim.1.mem ζθ) (θB ζ ζθ) θX θB (earlyLarge ζ ζθ) wX small)
    exact ja_value_mono_l Ki (oμ.transitive b bμ) low late V vB
  have lateSubset {V : M.Domain} (vY : M.mem V Y) (sub : M.MemberSubset V κ) : M.mem V B :=
    ra_acceptable_initial_subset_l Z oμ late lateAcc bμ low oκ (θB κ κθ) θY θB
      (lateSize κ κθ) vY sub
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.subset .newest (.bound 1)
    delta0 := by rw [Definitional.ClosedFormula.erase_of_open]; exact .atom .. }
  let env : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  have sat V : φ.toUnarySchema.denote env V ↔ M.MemberSubset V κ := by
    simp only [φ, schema_read, Formula.satisfies_subset_iff]
    rfl
  obtain_dep ⟨D, dY, cut⟩ := ja_separation_l Z oμ late (ja_value_mem_l Ki bμ low late) φ env
    (fun _ => lateSource.cardinal_mem)
  have power : Source_d Y κ D := by
    intro V
    refine (cut V).trans ((and_congr_right fun _ => sat V).trans ⟨?_, ?_⟩)
    · rintro ⟨vB, sub⟩
      exact ⟨ja_value_mono_l Ki (oμ.transitive b bμ) low late V vB, sub⟩
    · rintro ⟨vY, sub⟩
      exact ⟨lateSubset vY sub, sub⟩
  obtain_dep ⟨κY, uY, normal⟩ := measure
  have uBound : M.MemberSubset U B := by
    intro V hV
    let v : {x // M.mem x Y} := ⟨V, lateSource.transitive U uY V hV⟩
    have sub : M.MemberSubset V κ := by
      intro x xV
      exact normal.ultra.1.1 v hV ⟨x, lateSource.transitive V v.property x xV⟩ xV
    exact lateSubset v.property sub
  have uX := Csub U (descend U uY uBound)
  exact ⟨back, earlySource.cardinal_mem, uX,
    js_phalanx_measure_test_transfer_l Z lateSource earlySource back oκ (fun _ hx => hx)
      κY earlySource.cardinal_mem dY power uY uX normal⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
