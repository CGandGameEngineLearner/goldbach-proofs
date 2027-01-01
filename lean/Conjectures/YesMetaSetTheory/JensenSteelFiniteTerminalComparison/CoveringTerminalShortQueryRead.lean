import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortQueryTable
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortMemberCode

/-! # 候选查询与原短超幂的成员关系

正向用实际共同支撑上的精确测试给出一个原码位。反向从原码位读出测度一性，
沿候选支撑重新拉回同一对代表，再用源测度的上闭性读回成员关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_short_query_atom_l
    {ω ν K X R L R₀ m n l r t f g f' g' s : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (boundF : ∀ v x, Rd_entry_d v x f → M.mem x L)
    (boundG : ∀ v y, Rd_entry_d v y g → M.mem y L)
    (memberGraph : ∀ x y, Rd_entry_d x y R₀ ↔ M.mem x L ∧ M.mem y L ∧ M.mem x y)
    (hm : M.mem m ω) (hn : M.mem n ω) (hr : Fn0_d m l r) (ht : Fn0_d n l t)
    (pullF : Ep_pull_d ν X m l r f f') (pullG : Ep_pull_d ν X n l t g g')
    (hs : Fn0_d l ν s) :
    Eb_point_d ν L K R₀ m n l r t f g s ↔ Rp_atom_d (kp_pair_l (ZF.modelsKP Z)) false X R f' g' s := by
  obtain_dep ⟨_, model⟩ := root.code
  constructor
  · rintro ⟨v, _, w, _, x, _, y, _, cv, cw, hvx, hwy, hxy⟩
    obtain_dep ⟨_, _, fnF⟩ := pullF.1
    obtain_dep ⟨_, _, fnG⟩ := pullG.1
    exact ⟨x, (fnF.bound_l hvx).2, y, (fnG.bound_l hwy).2,
      (pullF.2.2 s v hs cv x).mpr hvx, (pullG.2.2 s w hs cw y).mpr hwy,
      (model.2 x y).mpr ⟨(fnF.bound_l hvx).2, (fnG.bound_l hwy).2, ((memberGraph x y).mp hxy).2.2⟩⟩
  · rintro ⟨x, _, y, _, hsx, hsy, hxy⟩
    obtain_dep ⟨v, cv⟩ := cp0_exists_l (ZF.modelsKP Z) hr hs
    obtain_dep ⟨w, cw⟩ := cp0_exists_l (ZF.modelsKP Z) ht hs
    have hv := (root.finite_l (ZF.modelsKP Z) v).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP Z) cv.1⟩
    have hw := (root.finite_l (ZF.modelsKP Z) w).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) cw.1⟩
    have hvx := (pullF.2.2 s v hs cv x).mp hsx
    have hwy := (pullG.2.2 s w hs cw y).mp hsy
    have hx := boundF v x hvx
    have hy := boundG w y hwy
    exact ⟨v, hv, w, hw, x, hx, y, hy, cv, cw, hvx, hwy,
      (memberGraph x y).mpr ⟨hx, hy, ((model.2 x y).mp hxy).2.2⟩⟩

/-- 同一对实际代表的成员关系由查询中的原码位判定。 -/
theoremₛ js_cover_short_candidate_read_l
    {ω ν K X R B F G J O U₀ A p t V q P Q c d N S e μ
      H T Dcode number C L R₀ a b f g x y : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (family : Em_source_d ω ν B X G)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν B X R G J O U₀ A p t V)
    (limit : Di_limit_d A p t V q P Q)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c P Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N S)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d P N e)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H)
    (pool : Source_d X K T)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Dcode H T)
    (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) number Dcode μ)
    (decode : ∀ i, M.mem i C ↔ M.mem i μ ∧
      ∃ z row s U, M.mem z Dcode ∧ KPair_d M z row s ∧ M.mem row H ∧ M.mem s T ∧
        Rd_entry_d row U F ∧ M.mem s U ∧ Rd_entry_d z i number)
    (boundF : ∀ v z, Rd_entry_d v z f → M.mem z L)
    (boundG : ∀ v z, Rd_entry_d v z g → M.mem z L)
    (memberGraph : ∀ v w, Rd_entry_d v w R₀ ↔ M.mem v L ∧ M.mem w L ∧ M.mem v w)
    (valueX : Ep_value_d q e a f x) (valueY : Ep_value_d q e b g y) :
    M.mem x y ↔ ∃ i, M.mem i C ∧ Js_short_candidate_d ω ν B K L R₀ J T Dcode number a f b g i := by
  obtain_dep ⟨E, reprX, Ex⟩ := valueX
  obtain_dep ⟨E', reprY, Ey⟩ := valueY
  obtain_dep ⟨hf, m₀, hm₀, fa, fnF⟩ := reprX.source_l Z family system limit
  obtain_dep ⟨hg, n₀, hn₀, fb, fnG⟩ := reprY.source_l Z family system limit
  constructor
  · intro member
    obtain_dep ⟨m, n, l, r, s, u, D, f', g', test, hl, fu, space, hr, hs, ru, su, _, _,
      pullF, pullG, valueU, _, _, htestT, exactTest, read⟩ :=
      js_cover_short_mixed_member_from_code_l Z root family system limit model target collapse
        supports restriction pool product index decode ⟨E, reprX, Ex⟩ ⟨E', reprY, Ey⟩
    have em := ru.1.domain_eq_l Z.1 fa
    have en := su.1.domain_eq_l Z.1 fb
    subst m n
    obtain_dep ⟨_, reprU, _⟩ := valueU
    have huJ := reprU.index_l Z system limit
    obtain_dep ⟨z, i, pair, hzi, hiC⟩ := read.mp member
    have huH := (supports u).mpr ⟨l, hl, fn0_function_l (ZF.modelsKP Z) fu⟩
    have hzD := (product z).mpr ⟨u, huH, test, htestT, pair⟩
    have sub : M.MemberSubset l ν := fun j hj => root.below j (root.omega.transitive (ZF.modelsKP Z) l hl j hj)
    have hrK := (root.finite_l (ZF.modelsKP Z) r).mpr ⟨m₀, hm₀, fn0_function_l (ZF.modelsKP Z) (hr.mono_target_l sub)⟩
    have hsK := (root.finite_l (ZF.modelsKP Z) s).mpr ⟨n₀, hn₀, fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l sub)⟩
    refine ⟨i, hiC, u, huJ, test, htestT, z, hzD, pair, hzi,
      m₀, hm₀, n₀, hn₀, l, hl, r, hrK, s, hsK, hr, hs, fu, ru, su, ?_⟩
    intro v hv
    obtain_dep ⟨hvD, atom⟩ := (exactTest v).mp hv
    exact (js_cover_short_query_atom_l Z root boundF boundG memberGraph hm₀ hn₀ hr hs
      pullF pullG ((space v).mp hvD)).mpr atom
  · rintro ⟨i, hiC, u, huJ, test, htestT, z, _, pair, hzi,
      m, _, n, _, l, hl, r, _, s, _, hr, hs, fu, ru, su, checked⟩
    have em := ru.1.domain_eq_l Z.1 fa
    have en := su.1.domain_eq_l Z.1 fb
    subst m n
    have huH := (supports u).mpr ⟨l, hl, fn0_function_l (ZF.modelsKP Z) fu⟩
    obtain_dep ⟨U, huF, hit⟩ := (js_cover_short_original_row_from_code_l Z product index decode huH htestT).mpr
      ⟨z, i, pair, hzi, hiC⟩
    have huG := (restriction.2 u U).mpr ⟨huH, huF⟩
    obtain_dep ⟨D, _, space⟩ := root.space_l Z hl
    obtain_dep ⟨D₁, _, space₁⟩ := root.space_l Z hm₀
    obtain_dep ⟨D₂, _, space₂⟩ := root.space_l Z hn₀
    obtain_dep ⟨f', _, _, pullF, reprF⟩ := ep_repr_reindex_l Z root family system limit
      hm₀ hl hr huJ fu ru space₁ space hf (fnF.at_l Z.1 space₁) reprX
    obtain_dep ⟨g', _, _, pullG, reprG⟩ := ep_repr_reindex_l Z root family system limit
      hn₀ hl hs huJ fu su space₂ space hg (fnG.at_l Z.1 space₂) reprY
    obtain_dep ⟨test', htest'X, sub', exactTest, read⟩ :=
      js_cover_short_component_member_test_l Z root family system limit model target collapse
        hl fu space huG ⟨E, reprF, Ex⟩ ⟨E', reprG, Ey⟩
    have ultra := family.at_l Z.1 huG fu space
    have included : M.MemberSubset test test' := by
      intro v hv
      have hvD := ultra.base.bounds test hit v hv
      exact (exactTest v).mpr ⟨hvD, (js_cover_short_query_atom_l Z root boundF boundG memberGraph
        hm₀ hn₀ hr hs pullF pullG ((space v).mp hvD)).mp (checked v hv)⟩
    exact read.mpr (ultra.upward test test' hit htest'X sub' included)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
