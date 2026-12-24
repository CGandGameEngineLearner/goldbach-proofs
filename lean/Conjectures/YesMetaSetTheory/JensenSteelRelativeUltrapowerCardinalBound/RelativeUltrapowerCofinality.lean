import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerContinuity.DerivedFinitePowerBound
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeight.UltrapowerOrdinalBound
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-! # 相对超幂不连续的背景共尾度界

Jensen–Steel 5.12。若最大基数的实际像中有点位于所有低常值像之上，
原坍塌商给出同一个有限支撑下没有测度一上界的代表。源内有限列编号
约束代表值域的外部基数，使反射壳只需在原文指定的低共尾度情形封闭。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_finite_power_range_bound_l
    {ω μ K X R ν γ n D f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (oμ : M.IsOrdinal μ)
    (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ) (μν : M.mem μ ν)
    (hn : M.mem n ω) (space : Ep_space_d μ n D) (fn : Fn0_d D γ f) :
    ∃ b, M.mem b γ ∧ ∀ x y, Rd_entry_d x y f → M.mem y b := by
  obtain ⟨e, _, index⟩ := source.finite_index_l Z oμ
  have finite := source.finite_l (ZF.modelsKP Z)
  have sub : M.MemberSubset D K := fun s hs =>
    (finite s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((space s).mp hs)⟩
  obtainₛ i, inc := ⟪D ↪ K⟫ using (kp_pair_l (ZF.modelsKP Z)) via sub
  have smallD := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inc index
  have graph := fn0_function_l (ZF.modelsKP Z) fn
  obtainₛ P, range := ⟪ranₛ(f)⟫ using (kp_pair_l (ZF.modelsKP Z)) via graph
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f D P := by
    intro y hy
    obtain ⟨s, sy⟩ := (range y).mp hy
    exact ⟨s, graph.input_mem_of_pairMember sy, sy⟩
  have fnP : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f D P :=
    fn0_function_l (ZF.modelsKP Z) (fn.retarget_l fun s y sy => (range y).mpr ⟨s, sy⟩)
  have subP : M.MemberSubset P γ := by
    intro y hy
    obtain ⟨s, sy⟩ := (range y).mp hy
    exact graph.output_mem_of_pairMember sy
  have smallP := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z oμ smallD fnP onto
  obtain ⟨b, hb, upper⟩ := (ZF.small_subset_bounded_l (kp_pair_l (ZF.modelsKP Z)) Z cf subP μν smallP).exists_bound
  obtain ⟨_, seq⟩ := cf.hasCofinalSequence
  obtain ⟨c, hc, bc⟩ := seq.isLimitOrdinal.2.2 b hb
  refine ⟨c, hc, fun x y xy => ?_⟩
  exact (upper y ((range y).mpr ⟨x, xy⟩)).elim
    (fun eq => eq.symm ▸ bc) (fun yb => (seq.isLimitOrdinal.1.mem hc).transitive b bc y yb)

/-- 从同一超幂的指定间隙点读回一个真实的有限幂代表，并推出背景共尾度
    不超过该分量的字母表序数。测度取原族在该支撑上的值。 -/
theoremₛ js_ultrapower_gap_finite_support_l
    {ω μ K X R L F c d j ν γ Γ x : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (oμ : M.IsOrdinal μ) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ) (image : Rd_entry_d γ Γ j)
    (hx : M.mem x Γ)
    (gap : ∀ b y, M.mem b γ → Rd_entry_d b y j → ¬ M.mem x y) :
    ∃ n a D U f, M.mem n ω ∧ Fn0_d n L a ∧ Ep_space_d μ n D ∧
      Rd_entry_d a U F ∧ M.mem f X ∧ Fn0_d D γ f ∧
      (ν = μ ∨ M.mem ν μ) ∧
      ¬ (∃ b, M.mem b γ ∧ ∃ C, M.mem C U ∧
        ∀ s y, M.mem s C → Rd_entry_d s y f → M.mem y b) := by
  have certificate := actual
  obtain ⟨X', R', Y, S, J, O, models, P, p, maps, rel, q, b, C, W, i, e,
    codeX, codeY, system, limit, raw, collapse, bij, he, hi, constants, hj, comp⟩ := certificate
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) codeX.1 sourceCode.1
  have transY := actual.transitive_l Z codeY.1
  have γX := hj.1.1.input_mem_of_pairMember image
  have ΓY := hj.1.1.output_mem_of_pairMember image
  obtain ⟨H, γH, HΓ⟩ := (comp.2 γ Γ).mp image
  obtain ⟨u, s, G, h, D₀, _, sf, constant, fG, tag, uH⟩ := constants γ H γH
  have original : Ep_repr_d q s h H := ⟨u, G, tag, fG, uH⟩
  obtain ⟨_, k, hk, hs, D₁, space₀, fn₀⟩ := original.source_l Z family system limit
  have same := (sf.function_l source.transitive).domain_eq_l Z.1 fn₀
  subst D₁
  have collapseFn := fn0_of_function_l (ZF.modelsKP Z) bij.1.1
  obtain ⟨E, _, Ex⟩ := bij.2 x (transY Γ ΓY x hx)
  have edge := (collapse.member_l collapseFn bij.1.2 Ex HΓ).mpr hx
  obtain ⟨n, a, D, f, hn, aJ, ha, space, fX, fn, value⟩ :=
    ep_repr_bounded_l Z source family system limit hk hs space₀ fn₀ constant original γX edge
  obtain ⟨U, aU⟩ := family.total n a hn ha
  have ultra := family.at_l Z.1 aU ha space
  have unbounded : ¬ (∃ β, M.mem β γ ∧ ∃ Q, M.mem Q U ∧
      ∀ s y, M.mem s Q → Rd_entry_d s y f → M.mem y β) := by
    rintro ⟨β, βγ, Q, QU, bound⟩
    have βX := source.transitive γ γX β βγ
    obtain ⟨H', H'C, βH'⟩ := hi.1.1.2.2 β βX
    obtain ⟨y, _, H'y⟩ := he.1.1.2.2 H' H'C
    have βy := (comp.2 β y).mpr ⟨H', βH', H'y⟩
    obtain ⟨g, _, _, gconst, H'', grepr, H''y⟩ :=
      ep_value_constant_l Z source family system limit constants comp hn aJ ha space βX βy
    have lower : Rd_entry_d E H'' W := (ep_repr_atoms_l Z family system limit aU value grepr).2.mpr
      ⟨Q, QU, fun s hs => by
        have sD := ultra.base.bounds Q QU s hs
        obtain ⟨v, vγ, sv⟩ := fn.2.1 s sD
        have vX := source.transitive γ γX v vγ
        exact ⟨v, vX, β, βX, sv, gconst s sD,
          (sourceCode.2 v β).mpr ⟨vX, βX, bound s v hs sv⟩⟩⟩
    exact gap β y βγ βy ((collapse.member_l collapseFn bij.1.2 Ex H''y).mp lower)
  have cfLe : ν = μ ∨ M.mem ν μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) cf.isCardinal.1 oμ with eq | lt | gt
    · exact Or.inl eq
    · exact Or.inr lt
    · obtain ⟨β, βγ, bound⟩ := js_finite_power_range_bound_l Z source oμ cf gt hn space fn
      exact (unbounded ⟨β, βγ, D, ultra.base.top, fun s y _ sy => bound s y sy⟩).elim
  exact ⟨n, a, D, U, f, hn, ha, space, aU, fX, fn, cfLe, unbounded⟩

/-- 原反射壳只在 `ν < σ` 时需要对 ν 列封闭并固定其索引。
    指定的有限幂字母表 μ 小于背景阈值 σ。若有不连续点，则同一派生
    分量给出 `ν ≤ μ < σ`，正好触发该壳对原严格尾集列的共同命中。 -/
theoremₛ js_relative_ultrapower_continuous_l
    {ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d j σ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (algebra : Sc_algebra_d N) (rud : Rd_closed_d N)
    (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (closedBelow : M.mem ν σ → Ec_closed_d ν N ∧ M.mem ν κ)
    (agree : Ea_subset_d ω μ X N) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ)
    (family : Em_source_d ω μ L X F) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (image : Rd_entry_d γ Γ j) :
    ∃ T, M.IsCofinalSubset T Γ ∧
      ∀ y, M.mem y T ↔ ∃ b, M.mem b γ ∧ Rd_entry_d b y j := by
  have certificate := actual
  obtain ⟨X', R', Y, S, J, O, models, P, p, maps, rel, q, b, C, W, i, e,
    codeX, codeY, system, limit, raw, collapse, bij, he, hi, constants, hj, comp⟩ := certificate
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) codeX.1 sourceCode.1
  have transY := actual.transitive_l Z codeY.1
  have γX := hj.1.1.input_mem_of_pairMember image
  have above x (hx : M.mem x Γ) : ∃ b y, M.mem b γ ∧ Rd_entry_d b y j ∧ M.mem x y := by
    apply Classical.byContradiction
    intro missing
    have gap b y (hb : M.mem b γ) (by' : Rd_entry_d b y j) (xy : M.mem x y) : False :=
      missing ⟨b, y, hb, by', xy⟩
    obtain ⟨n, a, D, U, f, hn, ha, space, aU, fX, fn, cfLe, unbounded⟩ :=
      js_ultrapower_gap_finite_support_l Z source sourceCode family actual (oσ.mem μσ) cf image hx gap
    have νσ : M.mem ν σ := cfLe.elim (fun eq => eq.symm ▸ μσ) (oσ.transitive μ μσ ν)
    obtain ⟨closed, νκ⟩ := closedBelow νσ
    exact unbounded (js_derived_finite_power_bound_l Z source Ntrans Vtrans emb crit πμ supports slotV
      derived algebra rud closed νκ agree cf γX hn ha space aU fX fn)
  obtain ⟨_, seq⟩ := cf.hasCofinalSequence
  have limitΓ := (Smap_d.limit_l Z source.omega source.transitive transY sourceCode codeY hj image).mp
    seq.isLimitOrdinal
  obtainₛ T, read := ⟪y ∈ Γ | ∃ β ∈ γ, rd_entry0_sat_l(β, y, j)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have member y : M.mem y T ↔ ∃ b, M.mem b γ ∧ Rd_entry_d b y j :=
    (read y).trans ⟨And.right, fun ⟨b, hb, by'⟩ =>
      ⟨(Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega sourceCode codeY hj by' image).mp hb, b, hb, by'⟩⟩
  refine ⟨T, ⟨limitΓ, fun y hy => ((read y).mp hy).1, ?_⟩, member⟩
  intro x
  constructor
  · intro hx
    obtain ⟨b, y, hb, by', xy⟩ := above x hx
    exact ⟨y, (member y).mpr ⟨b, hb, by'⟩, xy⟩
  · rintro ⟨y, hy, xy⟩
    exact limitΓ.1.transitive y ((read y).mp hy).1 x xy

/-- 用条件闭包得到的共尾像约束同一个超幂的最大基数。较低序数的像由原
    有限支撑代表池控制，正则性约束实际限制图的值域。 -/
theoremₛ js_relative_ultrapower_cardinal_bound_l
    {ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d Y S j σ Ω : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (algebra : Sc_algebra_d N) (rud : Rd_closed_d N)
    (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (closedBelow : M.mem ν σ → Ec_closed_d ν N ∧ M.mem ν κ)
    (agree : Ea_subset_d ω μ X N) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ)
    (family : Em_source_d ω μ L X F)
    (image : Rd_entry_d γ Γ j) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (γΩ : M.mem γ Ω)
    (smallPools : ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧ M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G) :
    M.mem Γ Ω := by
  obtain ⟨T, cofinal, actualImage⟩ := js_relative_ultrapower_continuous_l Z source sourceCode
    Ntrans Vtrans emb crit πμ supports slotV derived algebra rud oσ μσ closedBelow agree cf
    family actual image
  have oΩ := reg.isCardinal.1
  have oγ := oΩ.mem γΩ
  have map := actual.elementary_l Z sourceCode.1 targetCode.1
  obtain ⟨g, cut⟩ := ZF.exists_restriction Z (kp_pair_l (ZF.modelsKP Z)) j γ
  have fn := cut.isSetFunctionFromTo map.1.1
    (source.transitive γ (map.1.1.input_mem_of_pairMember image))
  have intoΩ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g γ Ω := by
    refine ⟨fn.1, fn.2.1, fun b hb => ?_⟩
    obtain ⟨y, _, by'⟩ := fn.2.2 b hb
    obtain ⟨χ, G, χΩ, infinite, smallSupports, smallFunctions, cover⟩ := smallPools b hb
    have bound := js_ultrapower_ordinal_bound_l Z source sourceCode targetCode actual family (oγ.mem hb)
      ((cut.2 b y).mp by').2 reg.isCardinal χΩ infinite smallSupports smallFunctions cover
    exact ⟨y, bound, by'⟩
  have smallγ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) γ γ :=
    ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h)
  obtain ⟨b, bΩ, upper⟩ := ZF.ord_range_bound_l (kp_pair_l (ZF.modelsKP Z)) Z reg γΩ smallγ intoΩ
  apply ordinal_down_l (ZF.modelsKP Z) cofinal.1.1 oΩ (b := b) ?_ bΩ
  intro x hx
  obtain ⟨y, yT, xy⟩ := (cofinal.2.2 x).mp hx
  obtain ⟨a, aγ, ay⟩ := (actualImage y).mp yT
  have yb := upper.output_mem_of_pairMember ((cut.2 a y).mpr ⟨aγ, ay⟩)
  exact (oΩ.mem bΩ).transitive y yb x xy

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
