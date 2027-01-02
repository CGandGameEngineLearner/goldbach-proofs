import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalSharedNumbering
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortOrdinalRows
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortRepresentativeNumbering

/-! # 原小池的乘积、代表编号和查询码

用原根的小相对幂集闭包取得测试池和代表图池。将同一张图池的乘积规格和相对幂集规格
送入代表编号，并将测试池和原扩张子行组成查询码。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (AM : M.Models ZFC)

private theoremₛ js_cover_short_original_relative_power_small_l
    {μ X D P θ : M.Domain}
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ) (hθ : M.mem θ μ)
    (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D θ) (relative : Source_d X D P) :
    ∃ β, M.mem β μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) P β := by
  obtainₛ P₀, full := ⟪𝒫(D)⟫ via (ZFC.models_zf_l AM)
  obtain_dep ⟨β, hβ, f, hf⟩ := ZF.strong_power_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) strong hθ bound full
  have sub : M.MemberSubset P P₀ := fun u hu => (full u).mpr ((relative u).mp hu).2
  obtain_dep ⟨i, hi⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) sub
  exact ⟨β, hβ, ZF.exists_compositionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) hi hf⟩

/-- 原根的小池构造同时给出 `Q = K × powerν` 与 `G` 的相对幂集规格。 -/
theoremₛ js_cover_short_small_pools_retain_l
    {ω ν K X R μ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ)
    (hω : M.mem ω μ) (hν : M.mem ν μ)
    (localPower : ∀ D, M.mem D X → (∃ θ, M.mem θ μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D θ) →
      ∃ P, M.mem P X ∧ Source_d X D P) :
    ∃ powerν T Q G,
      M.mem powerν X ∧ Source_d X ν powerν ∧
      M.mem T X ∧ Source_d X K T ∧ (∃ β, M.mem β μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) T β) ∧
      M.mem G X ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Q K powerν ∧ Source_d X Q G := by
  have oμ := strong.1.1
  obtain_dep ⟨k, _, hk⟩ := root.finite_index_l (ZFC.models_zf_l AM) (oμ.mem hν)
  have smallK : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) K ν := ⟨k, hk⟩
  have smallν : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ν ν :=
    ZF.exists_inclusionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (show M.MemberSubset ν ν from fun _ h => h)
  obtain_dep ⟨powerν, hpower, power⟩ := localPower ν root.cardinal_mem ⟨ν, hν, smallν⟩
  obtain_dep ⟨T, hTX, tests⟩ := localPower K root.finite.mem_l ⟨ν, hν, smallK⟩
  have smallT := js_cover_short_original_relative_power_small_l AM strong hν smallK tests
  obtain_dep ⟨γ, hγ, i, hi⟩ := js_cover_short_original_relative_power_small_l AM strong hν smallν power
  obtain_dep ⟨θ, hθ, infinite, ⟨f, hf⟩, ⟨g, hg⟩⟩ := ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) oμ hω hν hγ
  obtain_dep ⟨Q, hQX, productQ⟩ := (root.algebra_l (ZF.modelsKP (ZFC.models_zf_l AM))).product K powerν root.finite.mem_l hpower
  have smallQ := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) root.omega infinite
    (ZF.exists_compositionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) hk hf) (ZF.exists_compositionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) hi hg) productQ
  obtain_dep ⟨G, hGX, graphPool⟩ := localPower Q hQX ⟨θ, hθ, smallQ⟩
  exact ⟨powerν, T, Q, G, hpower, power, hTX, tests, smallT, hGX, productQ, graphPool⟩

/-- 坍塌测试池的原 Jensen 良序，环境小性限制同一编号的值域。 -/
private theoremₛ js_cover_short_original_test_root_index_l
    {μ E Ω X T : M.Domain}
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ) (high : Ra_high_d (ZF.modelsKP (ZFC.models_zf_l AM)) μ E Ω X)
    (hTX : M.mem T X) (smallT : ∃ β, M.mem β μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) T β) :
    ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) f T μ := by
  obtain_dep ⟨β, hβ, bound⟩ := smallT
  have boundμ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) T μ := by
    obtain_dep ⟨i, hi⟩ := bound
    obtain_dep ⟨j, hj⟩ := ZF.exists_inclusionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (card.1.transitive β hβ)
    exact ZF.exists_compositionInjection (ZFC.models_zf_l AM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) hi hj
  obtain_dep ⟨R, hRX, order⟩ := ja_bounded_order_l (ZFC.models_zf_l AM) high.limit.1 high.level hTX
  obtain_dep ⟨γ, f, _, hfX, oγ, bij, _⟩ := Ra_collect_d.order_l (ZFC.models_zf_l AM) high.limit.1 high.level
    (high.collect_domain_l AM card.1 boundμ) hTX hRX order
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

/-- 同一个共有秩段把测试编号和实际点值池送入扩张子拥有者。 -/
private theoremₛ js_cover_short_original_test_owner_index_l
    {ω ν K X R KO O RO μ Ω E α U powerν T : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ω KO O RO)
    (level : Ja_value_d E Ω X) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Ω) (hμΩ : M.mem μ Ω)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ) (hω : M.mem ω μ) (hν : M.mem ν μ)
    (hUX : M.mem U X) (hUO : M.mem U O) (rank : Vr_d X α U)
    (limitRank : M.IsLimitOrdinal α) (hμU : M.mem μ U)
    (hpower : M.mem powerν X) (power : Source_d X ν powerν)
    (hTX : M.mem T X) (tests : Source_d X K T)
    (smallT : ∃ β, M.mem β μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) T β) :
    M.mem powerν O ∧ ∃ g, M.mem g O ∧ Sc_index_d μ T g := by
  have high : Ra_high_d (ZF.modelsKP (ZFC.models_zf_l AM)) μ E Ω X := ⟨regular.isLimitOrdinal,
    Fc_high_d.of_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) regular.isLimitOrdinal
      (fun _ sub => ZF.small_subset_bounded_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) regular sub hμΩ), level⟩
  obtain_dep ⟨g, hgX, inject⟩ := js_cover_short_original_test_root_index_l AM card high hTX smallT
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
  have hgU := rank.relation_mem_l root.transitive hUX limitRank hTU hμU hgX
    (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) inject.1).1
  have ownerMem := owner.transitive U hUO
  exact ⟨ownerMem powerν hpowerU, g, ownerMem g hgU, Sc_index_d.of_injection_l (ZF.modelsKP (ZFC.models_zf_l AM)) card.1 inject⟩

private theoremₛ js_cover_short_original_query_support_index_l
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

/-- 用原小池和原短限制构造代表编号及同一测试池上的原查询码。 -/
theoremₛ js_cover_short_numbered_query_from_small_pools_l
    {ω ν K X R KO O RO μ Ω E α U L F n a θ B H F₀ J : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ω KO O RO)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω O RO ν L F)
    (level : Ja_value_d E Ω X) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Ω) (hμΩ : M.mem μ Ω)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ) (hω : M.mem ω μ) (hν : M.mem ν μ)
    (hUX : M.mem U X) (hUO : M.mem U O) (rank : Vr_d X α U)
    (limitRank : M.IsLimitOrdinal α) (hμU : M.mem μ U)
    (localPower : ∀ D, M.mem D X → (∃ θ, M.mem θ μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D θ) →
      ∃ P, M.mem P X ∧ Source_d X D P)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x a))
    (full : ¬ M.mem μ L → B = L ∧ F₀ = F)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) F₀ F H)
    (indices : ∀ s, M.mem s J ↔ Ei_d ω B s) :
    ∃ powerν T G A repIndex D number C,
      M.mem powerν X ∧ Source_d X ν powerν ∧ M.mem powerν O ∧
      M.mem G X ∧ Source_d X K T ∧
      (∀ m D f, M.mem m ω → Ep_space_d ν m D → M.mem f X → Fn0_d D powerν f → M.mem f G) ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) A J G ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) repIndex A μ ∧
      M.mem A O ∧ M.mem repIndex O ∧ M.mem μ O ∧ M.mem ν O ∧ M.mem K O ∧
      M.mem B O ∧ M.mem J O ∧ M.mem G O ∧ M.mem T O ∧
      M.mem D O ∧ M.mem number O ∧ M.mem C O ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D H T ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) number D μ ∧
      ∀ i, M.mem i C ↔ M.mem i μ ∧
        ∃ z row s V, M.mem z D ∧ KPair_d M z row s ∧ M.mem row H ∧ M.mem s T ∧
          Rd_entry_d row V F ∧ M.mem s V ∧ Rd_entry_d z i number := by
  obtain_dep ⟨powerν, T, Q, G, hpower, power, hTX, tests, smallT, hGX, productQ, graphPool⟩ :=
    js_cover_short_small_pools_retain_l AM root strong hω hν localPower
  obtain_dep ⟨A, repIndex, productA, repNumber, hAO, hrepO, hμO, hνO, hKO, hBO, hJO, hGO, hTO,
    boundedPool⟩ := js_cover_short_representative_numbering_l AM root owner locality level regular hμΩ
      strong hω hν hUX hUO rank limitRank hμU hpower power hTX tests hGX productQ graphPool
      hn support succ cut full supports restriction indices
  obtain_dep ⟨hpowerO, g, hgO, testIndex⟩ := js_cover_short_original_test_owner_index_l AM root owner
    level regular hμΩ strong.1 hω hν hUX hUO rank limitRank hμU hpower power hTX tests smallT
  obtain ⟨_, hHO, _⟩ := js_cover_owner_short_factor_mem_l (ZFC.models_zf_l AM) owner locality hn support succ cut
    full supports restriction
  have oμ := strong.1.1
  have hωμ := oμ.transitive ω hω
  obtain_dep ⟨f, hfO, supportIndex⟩ := js_cover_short_original_query_support_index_l AM owner locality
    hn support succ cut supports hBO hHO hμO oμ hωμ
  obtain_dep ⟨_, model⟩ := owner.code
  obtain_dep ⟨_, wide⟩ := owner.rebase_l hμO hωμ
    (sc_ordinal_small_l (ZFC.models_zf_l AM) owner.omega owner.transitive model owner.theory hμO oμ)
  obtain_dep ⟨D, hDO, productD⟩ := (owner.algebra_l (ZF.modelsKP (ZFC.models_zf_l AM))).product H T hHO hTO
  obtain_dep ⟨number, hnumberO, rowNumber⟩ := ep_product_index_l (ZFC.models_zf_l AM) wide hHO hTO hDO
    productD hfO hgO supportIndex testIndex
  obtain_dep ⟨_, _, _, hFO, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) owner.code).mp locality
  obtain_dep ⟨C, hCO, _, decode⟩ := js_cover_owner_short_extender_code_of_numbering_l (ZFC.models_zf_l AM) owner
    hFO hHO hTO hμO hnumberO hDO
  exact ⟨powerν, T, G, A, repIndex, D, number, C, hpower, power, hpowerO, hGX, tests, boundedPool,
    productA, repNumber, hAO, hrepO, hμO, hνO, hKO, hBO, hJO, hGO, hTO, hDO, hnumberO, hCO,
    productD, rowNumber, decode⟩

/-- 构造实际小池、代表编号与行码后，在指定的短超幂上使用原查询闭合。 -/
theoremₛ js_cover_short_query_close_of_small_pools_l
    {ω ν K X R μ Kμ Rμ KO O RO Ω E α U L F n a θ B H F₀ c d N S j₀ ν' P qSquare : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (cover : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω μ Kμ X Rμ)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ω KO O RO) (locality : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω O RO ν L F)
    (level : Ja_value_d E Ω X) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Ω) (hμΩ : M.mem μ Ω)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) μ) (hω : M.mem ω μ) (hν : M.mem ν μ)
    (hUX : M.mem U X) (hUO : M.mem U O) (rank : Vr_d X α U)
    (limitRank : M.IsLimitOrdinal α) (hμU : M.mem μ U)
    (localPower : ∀ D, M.mem D X → (∃ θ, M.mem θ μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D θ) →
      ∃ P, M.mem P X ∧ Source_d X D P)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x a))
    (full : ¬ M.mem μ L → B = L ∧ F₀ = F)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) F₀ F H)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c X R) (shortModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (short : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B F₀ c d j₀)
    (family : Em_source_d ω ν B X F₀) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X F₀)
    (image : Rd_entry_d ν ν' j₀) (bound : M.MemberSubset μ ν')
    (hPO : M.mem P O) (hqO : M.mem qSquare O) (hPX : M.mem P X) (hqX : M.mem qSquare X)
    (productP : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) P μ μ) (squareNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) qSquare P μ)
    (returnPower : ∀ V, M.mem V O → M.MemberSubset V μ → M.mem V X)
    (capture : ∀ V, M.mem V X → M.MemberSubset V μ → M.mem V N) : False := by
  have actual := short
  obtain_dep ⟨_, _, _, _, J, _, _, _, _, _, _, _, _, _, _, _, _, _, _, system, _⟩ := actual
  have indices : ∀ s, M.mem s J ↔ Ei_d ω B s := system.indices
  obtain_dep ⟨powerν, T, G, A, repIndex, D, number, C, hpower, power, hpowerO, hGX, tests, boundedPool,
    productA, repNumber, hAO, hrepO, hμO, hνO, hKO, hBO, hJO, hGO, hTO, hDO, hnumberO, hCO,
    productD, rowNumber, decode⟩ := js_cover_short_numbered_query_from_small_pools_l AM root owner locality
      level regular hμΩ strong hω hν hUX hUO rank limitRank hμU localPower hn support succ cut full
      supports restriction indices
  have hCX := returnPower C hCO (fun i hi => ((decode i).mp hi).1)
  exact js_cover_short_query_close_of_ultra_l AM root cover owner rootModel shortModel short family coherent
    image bound strong.1.1 (strong.1.1.mem hν) hpower power hGX boundedPool supports restriction tests
    productD rowNumber decode indices productA repNumber hμO hνO hKO hBO hJO hAO hGO hTO
    hDO hnumberO hrepO hCO hpowerO hPO hqO hPX hqX hCX productP squareNumber returnPower capture

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
