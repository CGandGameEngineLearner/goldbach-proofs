import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.ComparisonSupport_CoverEarlyRootQuotient
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraCertificate

/-! # Claim 5.23 的同临界点活动后继

MSS 3.16 的施加腿移动 κ，拥有者腿固定 κ。两个实际后继的
商系统决定截断代表的复制图。常值代表使这张图和实际迭代箭头交换。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_downstairs_active_owner_measures_l
    {ω κ K N T b L F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K N T) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T)
    (below : M.MemberSubset ω κ) (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω N T κ L F) :
    ∃ K₀, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T ∧ Em_source_d ω κ L N F := by
  have code : ∃ c, Smem_d (kp_pair_l (ZF.modelsKP Z)) c N T := ⟨b, mn⟩
  obtain_dep ⟨_, hκ, _, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) code).mp loc
  have ordinal := (loc.ordinals_l (ZF.modelsKP Z) owner.transitive code).1
  obtain_dep ⟨K₀, rebased⟩ := owner.rebase_l hκ below
    (sc_ordinal_small_l Z owner.omega owner.transitive mn owner.theory hκ ordinal)
  have family := loc.measures_l Z rebased.omega (rebased.read_source_l Z) code rebased.theory
    (js_phalanx_owner_finite_powers_l Z owner loc)
  exact ⟨K₀, rebased, family⟩

/-- 读回两条活动箭头的实际超幂。代表在原坐标空间上取截断，支撑经拥有者
    腿搬运。同一复制图兼容所有有限支撑选取，并给出实际常值箭头的交换方块。 -/
theoremₛ js_cover_downstairs_shifted_active_successor_l
    {ω κ κ' KX KY KN KN' X R Y S N T N' T' c d b b' π σ
      L L' F F' p₀ p₁ e e' j j' : M.Domain}
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KX X R) (parent' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (length : Rd_entry_d L L' σ) (extender : Rd_entry_d F F' σ)
    (payload : It_payload_d p₀ κ L F) (payload' : It_payload_d p₁ κ L' F')
    (active : It_active_d Z ω b c e j p₀) (active' : It_active_d Z ω b' d e' j' p₁) :
    ∃ J O B A p V W q C U J' O' B' A' p' V' W' q' C' U' k,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O B A p V W ∧ Di_limit_d A p V W q C U ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L' Y S F' J' O' B' A' p' V' W' ∧ Di_limit_d A' p' V' W' q' C' U' ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C U ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' C' U' ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X C j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e' Y C' j' ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C C' ∧
      (∀ E H E' H', Rd_entry_d E E' k → Rd_entry_d H H' k →
        (Rd_entry_d E H U ↔ Rd_entry_d E' H' U')) ∧
      (∀ E E', Rd_entry_d E E' k ↔ M.mem E C ∧
        ∃ a f, Ep_repr_d q a f E ∧ Js_early_root_value_d ω κ L X Y π σ q' a f E') ∧
      (∀ n D a f E, M.mem n ω → Fn0_d n L a → Ep_space_d κ n D → Fn0_d D X f →
        Ep_repr_d q a f E → ∃ a' g E',
          Rd_entry_d a a' σ ∧ Js_early_root_rep_d π D Y f g ∧
          Ep_repr_d q' a' g E' ∧ Rd_entry_d E E' k) ∧
      (∀ x x' E E', Rd_entry_d x x' π → Rd_entry_d x E j → Rd_entry_d x' E' j' →
        Rd_entry_d E E' k) ∧
      (Wf_rel_d C' U' → Wf_rel_d C U) := by
  obtain_dep ⟨loc, agree, K₀, J, O, B, A, p, V, W, q, C, U, source, system, limit,
      model, arrow, constants⟩ := active.system_l Z owner parent mn mx payload
  obtain_dep ⟨loc', agree', K₁, J', O', B', A', p', V', W', q', C', U', target,
      system', limit', model', arrow', constants'⟩ := active'.system_l Z owner' parent' mn' my payload'
  obtain_dep ⟨_, sourceOwner, native⟩ :=
    js_cover_downstairs_active_owner_measures_l Z owner mn source.below loc
  obtain_dep ⟨_, targetOwner, native'⟩ :=
    js_cover_downstairs_active_owner_measures_l Z owner' mn' target.below loc'
  have family := native.transfer_l agree
  have family' := native'.transfer_l agree'
  have reverse : Ea_agree_d ω κ X N := fun n D B hn space sub =>
    (agree n D B hn space sub).symm
  have reverse' : Ea_agree_d ω κ Y N' := fun n D B hn space sub =>
    (agree' n D B hn space sub).symm
  obtain_dep ⟨k, injection, relation, read, wf⟩ := js_cover_early_root_shift_l Z
    source target mx my root critical sourceOwner targetOwner mn mn' map κfixed low
    reverse reverse' length extender family family' system limit system' limit'
  have lifted {n D a f E : M.Domain} (hn : M.mem n ω) (ha : Fn0_d n L a)
      (space : Ep_space_d κ n D) (fn : Fn0_d D X f) (rep : Ep_repr_d q a f E) :
      ∃ a' g E', Rd_entry_d a a' σ ∧ Js_early_root_rep_d π D Y f g ∧
        Ep_repr_d q' a' g E' ∧ Rd_entry_d E E' k := by
    obtain_dep ⟨U₀, aU⟩ := family.total n a hn ha
    have aN := (rd_entry_transitive_l owner.transitive
      (map.1.1.input_mem_of_pairMember extender) aU).1
    obtain_dep ⟨a', _, aImage⟩ := map.1.1.2.2 a aN
    have aTarget := (map.function_l Z owner.omega owner.transitive owner'.transitive mn mn'
      (map.natural_l Z owner.omega owner.transitive owner'.transitive mn mn' owner.omega_mem n hn)
      length aImage).mp ha
    have aIndex := (system'.indices a').mpr (ec_support_image_l Z owner.omega
      owner.transitive owner'.transitive mn mn' map owner.omega_mem length aImage
      ((system.indices a).mp (rep.index_l Z system limit)))
    have fX := (rep.source_l Z family system limit).1
    obtain_dep ⟨g, cut⟩ :=
      js_cover_early_root_representative_l Z source target mx my root critical hn space fX fn
    obtain_dep ⟨gY, gFn, _, _, _⟩ := cut.read_l Z target.transitive
    obtain_dep ⟨E', _, rep'⟩ :=
      ep_repr_exists_l Z family' system' limit' aIndex aTarget space gY gFn
    have hE : M.mem E C := by
      obtain_dep ⟨u, _, _, _, uE⟩ := rep
      exact (limit.projection.bound_l uE).2
    exact ⟨a', g, E', aImage, cut, rep', (read E E').mpr
      ⟨hE, a, f, rep, n, hn, D, a', g, ha, space, fn, aImage, cut, rep'⟩⟩
  have square (x x' E E' : M.Domain) (xx : Rd_entry_d x x' π)
      (xE : Rd_entry_d x E j) (xE' : Rd_entry_d x' E' j') : Rd_entry_d E E' k := by
    obtain_dep ⟨u, a, B₀, f, D, _, sf, constant, hfB, pair, uE⟩ := constants x E xE
    have rep : Ep_repr_d q a f E := ⟨u, B₀, pair, hfB, uE⟩
    obtain_dep ⟨_, n, hn, ha, D₀, space, fn⟩ := rep.source_l Z family system limit
    have same := fn.domain_eq_l Z.1 (sf.function_l source.transitive)
    subst D₀
    obtain_dep ⟨a', g, H', _, cut, rep', edge⟩ := lifted hn ha space fn rep
    have constant' : Rs_const_d D x' g := fun i hi =>
      (cut.value_l Z source target mx my root critical hn space i x x' hi xx).mp (constant i hi)
    obtain_dep ⟨v, s, B₁, h, D₁, _, sh, hc, hhB, vPair, vE⟩ := constants' x' E' xE'
    have targetRep : Ep_repr_d q' s h E' := ⟨v, B₁, vPair, hhB, vE⟩
    have sameValue := ep_repr_constant_l Z target family' system' limit'
      (cut.read_l Z target.transitive).2.1 (sh.function_l target.transitive)
      constant' hc rep' targetRep
    exact sameValue ▸ edge
  exact ⟨J, O, B, A, p, V, W, q, C, U, J', O', B', A', p', V', W', q', C', U', k,
    system, limit, system', limit', model, model', arrow, arrow', injection, relation, read,
    (fun _ _ _ _ _ hn ha space fn rep => lifted hn ha space fn rep), square, wf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
