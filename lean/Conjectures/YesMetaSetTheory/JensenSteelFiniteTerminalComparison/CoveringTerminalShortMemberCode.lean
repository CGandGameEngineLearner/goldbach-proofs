import YesMetaZFC.SetTheory.LargeCardinal.Extender.Value
import YesMetaZFC.Model.SetTheory.ReducedPower.Restriction

/-! # 原短超幂的成员测试集

共同支撑上的成员真值集是原临界点有限幂的子集。把它放进原根的相对幂集，
再用已经返回的扩张子码读取同一原分量对这个测试集的判断。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在给定支撑和实际测试集上读取同一个码的位。 -/
theoremₛ js_cover_short_original_row_from_code_l
    {μ H T D e C F a S : M.Domain}
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D H T)
    (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D μ)
    (decode : ∀ i, M.mem i C ↔ M.mem i μ ∧
      ∃ d p s U, M.mem d D ∧ KPair_d M d p s ∧ M.mem p H ∧ M.mem s T ∧
        Rd_entry_d p U F ∧ M.mem s U ∧ Rd_entry_d d i e)
    (ha : M.mem a H) (hS : M.mem S T) :
    (∃ U, Rd_entry_d a U F ∧ M.mem S U) ↔
      ∃ d i, KPair_d M d a S ∧ Rd_entry_d d i e ∧ M.mem i C := by
  constructor
  · rintro ⟨U, haU, hSU⟩
    obtain_dep ⟨d, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a S
    have hd := (product d).mpr ⟨a, ha, S, hS, pair⟩
    obtain_dep ⟨i, hi, hdi⟩ := number.1.2.2 d hd
    exact ⟨d, i, pair, hdi, (decode i).mpr ⟨hi, d, a, S, U, hd, pair, ha, hS, haU, hSU, hdi⟩⟩
  · rintro ⟨d, i, pair, hdi, hiC⟩
    obtain_dep ⟨_, d', p, s, U, _, pair', _, _, hpU, hsU, hd'i⟩ := (decode i).mp hiC
    have same := number.2 d d' i hdi hd'i
    subst d'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨U, hpU, hsU⟩

/-- 共同实际分量上的精确真值集属于原根。其原测度成员资格等价于原短超幂中的成员关系。 -/
theoremₛ js_cover_short_component_member_test_l
    {ω ν K X R B G J O U₀ A p t V q P Q c d N S e m D a f g x y U : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (family : Em_source_d ω ν B X G)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν B X R G J O U₀ A p t V)
    (limit : Di_limit_d A p t V q P Q)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c P Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N S)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d P N e)
    (hm : M.mem m ω) (ha : Fn0_d m B a) (space : Ep_space_d ν m D)
    (haU : Rd_entry_d a U G)
    (valueX : Ep_value_d q e a f x) (valueY : Ep_value_d q e a g y) :
    ∃ T, M.mem T X ∧ M.MemberSubset T D ∧
      (∀ s, M.mem s T ↔ M.mem s D ∧ Rp_atom_d (kp_pair_l (ZF.modelsKP Z)) false X R f g s) ∧
      (M.mem x y ↔ M.mem T U) := by
  obtain_dep ⟨E, repX, Ex⟩ := valueX
  obtain_dep ⟨H, repY, Hy⟩ := valueY
  obtain_dep ⟨hfX, n, _, af, fnf⟩ := repX.source_l Z family system limit
  obtain_dep ⟨hgX, n', _, ag, fng⟩ := repY.source_l Z family system limit
  have sameF := af.domain_eq_l Z.1 ha
  have sameG := ag.domain_eq_l Z.1 ha
  subst n n'
  obtain_dep ⟨_, source⟩ := root.code
  obtain_dep ⟨T, hTX, exactTest⟩ := sc_member_trace_l Z root.omega root.transitive source root.theory
    (root.space_mem_l Z hm space)
    (root.function_l Z hfX (fnf.at_l Z.1 space))
    (root.function_l Z hgX (fng.at_l Z.1 space))
  have sub : M.MemberSubset T D := fun s hs => ((exactTest s).mp hs).1
  have ultra := family.at_l Z.1 haU ha space
  have measured : Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g ↔ M.mem T U := by
    constructor
    · rintro ⟨T', hT'U, hit⟩
      exact ultra.upward T' T hT'U hTX sub fun s hs =>
        (exactTest s).mpr ⟨ultra.base.bounds T' hT'U s hs, hit s hs⟩
    · intro hTU
      exact ⟨T, hTU, fun s hs => ((exactTest s).mp hs).2⟩
  have raw : M.mem x y ↔ Rd_entry_d E H Q := by
    have hxN := collapse.1.1.output_mem_of_pairMember Ex
    have hyN := collapse.1.1.output_mem_of_pairMember Hy
    exact (show M.mem x y ↔ Rd_entry_d x y S from
      ⟨fun h => (target.2 x y).mpr ⟨hxN, hyN, h⟩,
        fun h => ((target.2 x y).mp h).2.2⟩).trans
      (collapse.relation_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega model target.1 Ex Hy).symm
  exact ⟨T, hTX, sub, exactTest, raw.trans
    ((ep_repr_atoms_l Z family system limit haU repX repY).2.trans measured)⟩

/-- 测试空间取原根全部有限临界点列的相对幂集。原扩张子和短因子的对应行相等，
    因而原根中分离出的测试可以直接查询已返回的码。 -/
theoremₛ js_cover_short_component_member_from_code_l
    {ω ν K X R B F G J O U₀ A p t V q P Q c d N S e μ
      H T Dcode number C m D a f g x y : M.Domain}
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
      ∃ z b s U, M.mem z Dcode ∧ KPair_d M z b s ∧ M.mem b H ∧ M.mem s T ∧
        Rd_entry_d b U F ∧ M.mem s U ∧ Rd_entry_d z i number)
    (hm : M.mem m ω) (ha : Fn0_d m B a) (space : Ep_space_d ν m D)
    (valueX : Ep_value_d q e a f x) (valueY : Ep_value_d q e a g y) :
    ∃ test, M.mem test X ∧ M.mem test T ∧
      (∀ s, M.mem s test ↔ M.mem s D ∧ Rp_atom_d (kp_pair_l (ZF.modelsKP Z)) false X R f g s) ∧
      (M.mem x y ↔ ∃ z i, KPair_d M z a test ∧ Rd_entry_d z i number ∧ M.mem i C) := by
  obtain_dep ⟨U, haU⟩ := family.total m a hm ha
  obtain_dep ⟨test, htest, sub, exactTest, measured⟩ :=
    js_cover_short_component_member_test_l Z root family system limit model target collapse
      hm ha space haU valueX valueY
  have htestT : M.mem test T := (pool test).mpr ⟨htest, fun s hs =>
    (root.finite_l (ZF.modelsKP Z) s).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP Z) ((space s).mp (sub s hs))⟩⟩
  have haH : M.mem a H := (supports a).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP Z) ha⟩
  have original : M.mem test U ↔ ∃ U', Rd_entry_d a U' F ∧ M.mem test U' := by
    refine ⟨fun h => ⟨U, ((restriction.2 a U).mp haU).2, h⟩, ?_⟩
    rintro ⟨U', haU', h⟩
    have same := family.function a U' U ((restriction.2 a U').mpr ⟨haH, haU'⟩) haU
    exact same ▸ h
  exact ⟨test, htest, htestT, exactTest, measured.trans
    (original.trans (js_cover_short_original_row_from_code_l Z product index decode haH htestT))⟩

/-- 两个原短超幂代表拉回同一实际支撑后，逐点成员关系由同一个返回码决定。 -/
theoremₛ js_cover_short_mixed_member_from_code_l
    {ω ν K X R B F G J O U₀ A p t V q P Q c d N S e μ
      H T Dcode number C a b f g x y : M.Domain}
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
    (valueX : Ep_value_d q e a f x) (valueY : Ep_value_d q e b g y) :
    ∃ m n l r s u D f' g' test,
      M.mem l ω ∧ Fn0_d l B u ∧ Ep_space_d ν l D ∧
      Fn0_d m l r ∧ Fn0_d n l s ∧ Cp0_d m l B r u a ∧ Cp0_d n l B s u b ∧
      M.mem f' X ∧ M.mem g' X ∧ Ep_pull_d ν X m l r f f' ∧ Ep_pull_d ν X n l s g g' ∧
      Ep_value_d q e u f' x ∧ Ep_value_d q e u g' y ∧
      M.mem test X ∧ M.mem test T ∧
      (∀ v, M.mem v test ↔ M.mem v D ∧ Rp_atom_d (kp_pair_l (ZF.modelsKP Z)) false X R f' g' v) ∧
      (M.mem x y ↔ ∃ z i, KPair_d M z u test ∧ Rd_entry_d z i number ∧ M.mem i C) := by
  obtain_dep ⟨E, repX, Ex⟩ := valueX
  obtain_dep ⟨F₀, repY, Fy⟩ := valueY
  obtain_dep ⟨u, _, au, bu⟩ := system.order.directed a b
    (repX.index_l Z system limit) (repY.index_l Z system limit)
  obtain_dep ⟨_, hu, r, m, l, hm, hl, hr, fu, ru⟩ := (system.order_spec a u).mp au
  obtain_dep ⟨_, _, s, n, l', hn, _, hs, fu', su⟩ := (system.order_spec b u).mp bu
  have sameU := fu'.domain_eq_l Z.1 fu
  subst l'
  obtain_dep ⟨D, _, space⟩ := root.space_l Z hl
  obtain_dep ⟨D₁, _, space₁⟩ := root.space_l Z hm
  obtain_dep ⟨D₂, _, space₂⟩ := root.space_l Z hn
  obtain_dep ⟨hf, m', _, fa, ff⟩ := repX.source_l Z family system limit
  obtain_dep ⟨hg, n', _, fb, fg⟩ := repY.source_l Z family system limit
  have sameA := fa.domain_eq_l Z.1 ru.1
  have sameB := fb.domain_eq_l Z.1 su.1
  subst m' n'
  obtain_dep ⟨f', hf', _, pullF, repF⟩ := ep_repr_reindex_l Z root family system limit
    hm hl hr hu fu ru space₁ space hf (ff.at_l Z.1 space₁) repX
  obtain_dep ⟨g', hg', _, pullG, repG⟩ := ep_repr_reindex_l Z root family system limit
    hn hl hs hu fu su space₂ space hg (fg.at_l Z.1 space₂) repY
  have vX : Ep_value_d q e u f' x := ⟨E, repF, Ex⟩
  have vY : Ep_value_d q e u g' y := ⟨F₀, repG, Fy⟩
  obtain_dep ⟨test, testX, testT, exactTest, member⟩ :=
    js_cover_short_component_member_from_code_l Z root family system limit model target collapse
      supports restriction pool product index decode hl fu space vX vY
  exact ⟨m, n, l, r, s, u, D, f', g', test, hl, fu, space, hr, hs, ru, su, hf', hg',
    pullF, pullG, vX, vY, testX, testT, exactTest, member⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
