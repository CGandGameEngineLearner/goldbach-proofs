import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.CumulativeRelativeClosure
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoveringTerminalShortExtenderOrdinalCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighOrder
import YesMetaZFC.SetTheory.LargeCardinal.Extender.LevelTransfer

/-! # 原短超幂的代表编号

在原 Jensen 根内坍塌实际有界代表图池的规范良序。环境强极限性限制坍塌的
序型，共同相对秩段把同一张图送到扩张子拥有者。原短支撑的有限列编号再给
原代表载体 `J × G` 编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (AM : M.Models ZFC)

/-- 坍塌使用 Jensen 层中的规范良序。严格的环境大小界把同一张图的值域限制到 `μ`。 -/
private theoremₛ js_cover_short_jensen_pool_index_l
    {μ E b X U : M.Domain}
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ) (high : Ra_high_d (ZF.modelsKP (ZFC.models_zf_l AM)) μ E b X)
    (hUX : M.mem U X) (small : ∃ β, M.mem β μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) U β) :
    ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) f U μ := by
  obtain_dep ⟨β, hβ, bound⟩ := small
  have boundμ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) U μ := by
    obtain_dep ⟨i, hi⟩ := bound
    obtain_dep ⟨j, hj⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (card.1.transitive β hβ)
    exact ZF.exists_compositionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) hi hj
  obtain_dep ⟨R, hRX, order⟩ := ja_bounded_order_l (ZFC.models_zf_l AM) high.limit.1 high.level hUX
  obtain_dep ⟨γ, f, _, hfX, oγ, bij, _⟩ := Ra_collect_d.order_l (ZFC.models_zf_l AM) high.limit.1 high.level
    (high.collect_domain_l AM card.1 boundμ) hUX hRX order
  have smallγ := ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) (card.1.mem hβ) bound bij.1.1 bij.2
  have hγ : M.mem γ μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l AM)) oγ card.1 with same | below | above
    · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) card hβ (same ▸ smallγ)).elim
    · exact below
    · obtain_dep ⟨i, hi⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (oγ.transitive μ above)
      obtain_dep ⟨j, hj⟩ := smallγ
      exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) card hβ (ZF.exists_compositionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) hi hj)).elim
  have fn := (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) bij.1.1).mono_target_l (card.1.transitive γ hγ)
  exact ⟨f, hfX, fn0_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) fn, bij.1.2⟩

private theoremₛ js_cover_short_numbering_relative_power_small_l
    {μ X D P θ : M.Domain}
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ) (hθ : M.mem θ μ)
    (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D θ) (relative : Source_d X D P) :
    ∃ β, M.mem β μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) P β := by
  obtainₛ P₀, full := ⟪𝒫(D)⟫ via (ZFC.models_zf_l AM)
  obtain_dep ⟨β, hβ, f, hf⟩ := ZF.strong_power_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) strong hθ bound full
  have sub : M.MemberSubset P P₀ := fun u hu => (full u).mpr ((relative u).mp hu).2
  obtain_dep ⟨i, hi⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) sub
  exact ⟨β, hβ, ZF.exists_compositionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) hi hf⟩

/-- 对已经指定的原代表图池重读环境大小界。 -/
private theoremₛ js_cover_short_graph_pool_small_l
    {ω ν K X R μ powerν Q G : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ)
    (hω : M.mem ω μ) (hν : M.mem ν μ) (power : Source_d X ν powerν)
    (productQ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Q K powerν) (graphPool : Source_d X Q G) :
    ∃ β, M.mem β μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) G β := by
  obtain_dep ⟨k, _, hk⟩ := root.finite_index_l (ZFC.models_zf_l AM) (strong.1.1.mem hν)
  have νν : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ν ν :=
    ZF.exists_inclusionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (show M.MemberSubset ν ν from fun _ h => h)
  obtain_dep ⟨γ, hγ, i, hi⟩ :=
    js_cover_short_numbering_relative_power_small_l AM strong hν νν power
  obtain_dep ⟨θ, hθ, inf, ⟨f, hf⟩, ⟨g, hg⟩⟩ :=
    ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) strong.1.1 hω hν hγ
  have smallQ := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) root.omega inf
    (ZF.exists_compositionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) hk hf) (ZF.exists_compositionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) hi hg) productQ
  exact js_cover_short_numbering_relative_power_small_l AM strong hθ smallQ graphPool

/-- 从原根中产生 `G` 的编号，随后用同一个严格相对秩段恢复其拥有者内归属。 -/
theoremₛ js_cover_short_graph_pool_owner_index_l
    {ω ν K X R κO KO O RO μ Ω E α U powerν Q G T : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (level : Ja_value_d E Ω X) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Ω) (hμΩ : M.mem μ Ω)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ) (hω : M.mem ω μ) (hν : M.mem ν μ)
    (hUX : M.mem U X) (hUO : M.mem U O) (rank : Vr_d X α U)
    (limitRank : M.IsLimitOrdinal α) (hμU : M.mem μ U)
    (hpower : M.mem powerν X) (power : Source_d X ν powerν)
    (hTX : M.mem T X) (tests : Source_d X K T)
    (hGX : M.mem G X) (productQ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Q K powerν) (graphPool : Source_d X Q G) :
    M.mem μ O ∧ M.mem ν O ∧ M.mem K O ∧ M.mem G O ∧ M.mem T O ∧
      ∃ g, M.mem g O ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) g G μ := by
  have high : Ra_high_d (ZF.modelsKP (ZFC.models_zf_l AM)) μ E Ω X := ⟨regular.isLimitOrdinal,
    Fc_high_d.of_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) regular.isLimitOrdinal
      (fun _ sub => ZF.small_subset_bounded_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) regular sub hμΩ), level⟩
  have small := js_cover_short_graph_pool_small_l AM root strong hω hν power productQ graphPool
  obtain_dep ⟨g, hgX, inject⟩ := js_cover_short_jensen_pool_index_l AM strong.1 high hGX small
  have tU := rank.transitive_l root.transitive hUX
  have hωU := tU μ hμU ω hω
  have hνU := tU μ hμU ν hν
  have hKU := rank.relations_mem_l root.transitive hUX limitRank hωU hνU root.finite.mem_l
    (fun s hs p hp => by
      obtain_dep ⟨n, hn, fn⟩ := (root.finite_l (ZF.modelsKP (ZFC.models_zf_l AM)) s).mp hs
      obtain_dep ⟨i, hi, x, hx, pair⟩ := (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) fn).1 p hp
      exact ⟨i, root.omega.transitive (ZF.modelsKP (ZFC.models_zf_l AM)) n hn i hi, x, hx, pair⟩)
  have hpowerU := rank.subsets_mem_l root.transitive hUX limitRank hνU hpower
    (fun a ha => ((power a).mp ha).2)
  have hTU := rank.subsets_mem_l root.transitive hUX limitRank hKU hTX
    (fun a ha => ((tests a).mp ha).2)
  have hGU := rank.relations_mem_l root.transitive hUX limitRank hKU hpowerU hGX
    (fun f hf p hp => (productQ p).mp (((graphPool f).mp hf).2 p hp))
  have hgU := rank.relation_mem_l root.transitive hUX limitRank hGU hμU hgX
    (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) inject.1).1
  have ownerMem := owner.transitive U hUO
  exact ⟨ownerMem μ hμU, ownerMem ν hνU, ownerMem K hKU, ownerMem G hGU,
    ownerMem T hTU, g, ownerMem g hgU, inject⟩

/-- 两个支撑分支都在同一扩张子拥有者内编号原有限列空间。 -/
private theoremₛ js_cover_short_support_index_both_l
    {ω ν KO O RO L F μ n a θ B H : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ω KO O RO) (locality : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω O RO ν L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x a))
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω B H) (hBO : M.mem B O) (hHO : M.mem H O)
    (hμO : M.mem μ O) (oμ : M.IsOrdinal μ) (hωμ : M.MemberSubset ω μ) :
    ∃ f, M.mem f O ∧ Sc_index_d μ H f := by
  by_cases hμL : M.mem μ L
  · exact js_cover_owner_short_support_index_l (ZFC.models_zf_l AM) owner locality hn support succ cut
      supports hBO hHO hμL oμ hωμ
  · have oL := (locality.ordinals_l (ZF.modelsKP (ZFC.models_zf_l AM)) owner.transitive owner.code).2
    have Lμ : M.MemberSubset L μ := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l AM)) oL oμ with same | below | above
      · exact fun x hx => same ▸ hx
      · exact oμ.transitive L below
      · exact (hμL above).elim
    have Bμ : M.MemberSubset B μ := fun x hx => Lμ x ((cut x).mp hx).1
    obtain_dep ⟨_, model⟩ := owner.code
    obtain_dep ⟨i, hiO, idFn, diagonal⟩ :=
      sc_identity_l (ZFC.models_zf_l AM) owner.omega owner.transitive model owner.theory hBO
    have idxB : Sc_index_d μ B i := Sc_index_d.of_injection_l (ZF.modelsKP (ZFC.models_zf_l AM)) oμ
      ⟨fn0_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) (idFn.mono_target_l Bμ), fun x y z hx hy =>
        ((diagonal x z).mp hx).2.trans ((diagonal y z).mp hy).2.symm⟩
    exact (owner.sequences_l (ZF.modelsKP (ZFC.models_zf_l AM))).2 B H μ i hBO hHO hμO hiO supports hωμ idxB

/-- 用原短系统的索引等式和原图池，产生 `QueryClose` 使用的实际 `A` 和 `repIndex`。
    查询码的行编号仍由其原来的 `H × T` 构造给出。 -/
theoremₛ js_cover_short_representative_numbering_l
    {ω ν K X R KO O RO μ Ω E α U L F n a θ B H F₀ J powerν Q G T : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ω KO O RO)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω O RO ν L F)
    (level : Ja_value_d E Ω X) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Ω) (hμΩ : M.mem μ Ω)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ) (hω : M.mem ω μ) (hν : M.mem ν μ)
    (hUX : M.mem U X) (hUO : M.mem U O) (rank : Vr_d X α U)
    (limitRank : M.IsLimitOrdinal α) (hμU : M.mem μ U)
    (hpower : M.mem powerν X) (power : Source_d X ν powerν)
    (hTX : M.mem T X) (tests : Source_d X K T)
    (hGX : M.mem G X) (productQ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Q K powerν) (graphPool : Source_d X Q G)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x a))
    (full : ¬ M.mem μ L → B = L ∧ F₀ = F)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) F₀ F H)
    (indices : ∀ s, M.mem s J ↔ Ei_d ω B s) :
    ∃ A repIndex,
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) A J G ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) repIndex A μ ∧
      M.mem A O ∧ M.mem repIndex O ∧ M.mem μ O ∧ M.mem ν O ∧ M.mem K O ∧
      M.mem B O ∧ M.mem J O ∧ M.mem G O ∧ M.mem T O ∧
      ∀ m D f, M.mem m ω → Ep_space_d ν m D → M.mem f X → Fn0_d D powerν f → M.mem f G := by
  obtain_dep ⟨hμO, hνO, hKO, hGO, hTO, g, hgO, gIndex⟩ :=
    js_cover_short_graph_pool_owner_index_l AM root owner level regular hμΩ strong hω hν
      hUX hUO rank limitRank hμU hpower power hTX tests hGX productQ graphPool
  obtain ⟨hBO, hHO, _⟩ := js_cover_owner_short_factor_mem_l (ZFC.models_zf_l AM) owner locality hn support succ cut
    full supports restriction
  have hJO := ep_indices_mem_l (ZFC.models_zf_l AM) owner hBO indices
  have oμ := strong.1.1
  have hωμ := oμ.transitive ω hω
  obtain_dep ⟨f, hfO, supportIndex⟩ :=
    js_cover_short_support_index_both_l AM owner locality hn support succ cut
      supports hBO hHO hμO oμ hωμ
  have jIndex : Sc_index_d μ J f := supportIndex.mono_l (fun s hs => by
    obtain_dep ⟨m, hm, fn, _⟩ := (indices s).mp hs
    exact (supports s).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) fn⟩)
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨_, wide⟩ := owner.rebase_l hμO hωμ
    (sc_ordinal_small_l (ZFC.models_zf_l AM) owner.omega owner.transitive model owner.theory hμO oμ)
  obtain_dep ⟨A, hAO, productA⟩ := (owner.algebra_l (ZF.modelsKP (ZFC.models_zf_l AM))).product J G hJO hGO
  obtain_dep ⟨repIndex, hrepO, repNumber⟩ := ep_product_index_l (ZFC.models_zf_l AM) wide hJO hGO hAO
    productA hfO hgO jIndex (Sc_index_d.of_injection_l (ZF.modelsKP (ZFC.models_zf_l AM)) oμ gIndex)
  refine ⟨A, repIndex, productA, repNumber, hAO, hrepO, hμO, hνO, hKO, hBO, hJO, hGO, hTO, ?_⟩
  intro m D f hm space hfX fn
  refine (graphPool f).mpr ⟨hfX, fun p hp => ?_⟩
  obtain_dep ⟨s, hs, x, hx, pair⟩ := fn.1 p hp
  have hsK := (root.finite_l (ZF.modelsKP (ZFC.models_zf_l AM)) s).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) ((space s).mp hs)⟩
  exact (productQ p).mpr ⟨s, hsK, x, hx, pair⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
