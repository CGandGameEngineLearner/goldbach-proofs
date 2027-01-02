import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CoveringTerminalShortAllSupportNumbering
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortCutQueryClose
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortPrefixValue

/-! # 全支撑分支在实际临界点像上闭合

由原局部扩张子读出临界点和支撑界。原根小池和原码继续使用覆盖基数；
对角使用拥有者中同一坍塌的实际代表编号与序数行。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (AM : M.Models ZFC)

/-- The original locality gives the critical point and the support bound for
    the same full-support ultrapower that supplies the representative values. -/
private theoremₛ js_cover_short_full_support_critical_l
    {ω ν K X R κO KO O RO L F c d N S j₀ δ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c X R) (shortModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω O RO ν L F) (agree : Ea_agree_d ω ν X O)
    (short : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν L F c d j₀)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν L X F)
    (image : Rd_entry_d ν δ j₀) :
    Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) X j₀ ν δ ∧ M.IsOrdinal L ∧ M.mem ν L ∧ M.MemberSubset L δ ∧
      Ea_atoms_d ω ν L F ∧ En_source_d ω ν L X F := by
  have ord := locality.ordinals_l (ZF.modelsKP (ZFC.models_zf_l AM)) owner.transitive owner.code
  obtain_dep ⟨_, hνO, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) owner.code).mp locality
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have hνL : M.mem ν L := pre.1.2.2.2.2.1
  obtain_dep ⟨_, ownerModel⟩ := owner.code
  obtain_dep ⟨_, ownerν⟩ := owner.rebase_l hνO (ord.1.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l (ZFC.models_zf_l AM) owner.omega owner.transitive ownerModel owner.theory hνO ord.1)
  have atoms := locality.atoms_l (ZFC.models_zf_l AM) (ownerν.read_source_l (ZFC.models_zf_l AM)) ownerν.code
  have normal := (locality.normal_l (ZFC.models_zf_l AM) (ownerν.read_source_l (ZFC.models_zf_l AM)) ownerν.code).transfer_l
    (ZFC.models_zf_l AM) ownerν root agree.subset_l
  exact ⟨short.critical_l (ZFC.models_zf_l AM) root family ownerν agree locality hνL rootModel shortModel image,
    ord.2, hνL, short.support_l (ZFC.models_zf_l AM) root family coherent atoms normal ord.1 ord.2 rootModel shortModel image,
    atoms, normal⟩

private theoremₛ js_cover_short_full_support_rank_pools_l
    {ω ν K X R μ κO KO O RO α U powerν Q G : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (hUX : M.mem U X) (hUO : M.mem U O) (rank : Vr_d X α U) (limitRank : M.IsLimitOrdinal α)
    (hμU : M.mem μ U) (hνμ : M.mem ν μ)
    (hpowerX : M.mem powerν X) (power : Source_d X ν powerν)
    (hGX : M.mem G X) (productQ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Q K powerν) (pool : Source_d X Q G) :
    M.mem μ O ∧ M.mem ν O ∧ M.mem K O ∧ M.mem powerν U ∧ M.mem G U ∧
      ∀ n E f, M.mem n ω → Ep_space_d ν n E → M.mem f X → Fn0_d E powerν f → M.mem f G := by
  have tU := rank.transitive_l root.transitive hUX
  have hνU := tU μ hμU ν hνμ
  have hKU := rank.relations_mem_l root.transitive hUX limitRank hνU hνU root.finite.mem_l
    (fun s hs p hp => by
      obtain_dep ⟨n, hn, fn⟩ := (root.finite_l (ZF.modelsKP (ZFC.models_zf_l AM)) s).mp hs
      obtain_dep ⟨i, hi, x, hx, pair⟩ := (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) fn).1 p hp
      exact ⟨i, root.below i (root.omega.transitive (ZF.modelsKP (ZFC.models_zf_l AM)) n hn i hi), x, hx, pair⟩)
  have hpowerU := rank.subsets_mem_l root.transitive hUX limitRank hνU hpowerX
    (fun v hv => ((power v).mp hv).2)
  have hGU := rank.relations_mem_l root.transitive hUX limitRank hKU hpowerU hGX
    (fun f hf p hp => (productQ p).mp (((pool f).mp hf).2 p hp))
  have inOwner := owner.transitive U hUO
  refine ⟨inOwner μ hμU, inOwner ν hνU, inOwner K hKU, hpowerU, hGU, ?_⟩
  intro n E f hn space hfX fn
  refine (pool f).mpr ⟨hfX, fun p hp => ?_⟩
  obtain_dep ⟨s, hs, x, hx, pair⟩ := fn.1 p hp
  have hsK := (root.finite_l (ZF.modelsKP (ZFC.models_zf_l AM)) s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) ((space s).mp hs)⟩
  exact (productQ p).mpr ⟨s, hsK, x, hx, pair⟩

/-- Close the strict branch on the original full support. The input carries
    the original pool and query specifications. The two δ-sized graphs
    required by the diagonal are produced in the owner. -/
theoremₛ js_cover_short_query_close_full_support_l
    {ω ν K X R μ Kμ Rμ δ κO KO O RO L F c d N S j₀ H J A G T D number C P qSquare repIndex
      powerν Q α U : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (cover : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω μ Kμ X Rμ)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c X R) (shortModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω O RO ν L F) (agree : Ea_agree_d ω ν X O)
    (short : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν L F c d j₀)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν L X F)
    (image : Rd_entry_d ν δ j₀) (oμ : M.IsOrdinal μ) (hδμ : M.mem δ μ)
    (hUX : M.mem U X) (hUO : M.mem U O) (rank : Vr_d X α U)
    (limitRank : M.IsLimitOrdinal α) (hμU : M.mem μ U)
    (hpowerX : M.mem powerν X) (power : Source_d X ν powerν)
    (hGX : M.mem G X) (productQ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) Q K powerν) (pool : Source_d X Q G)
    (localSmall : Js_short_prefix_small_d (ZFC.models_zf_l AM) X ν)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω L H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) F F H)
    (tests : Source_d X K T)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D H T) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) number D μ)
    (decode : ∀ i, M.mem i C ↔ M.mem i μ ∧
      ∃ z row s V, M.mem z D ∧ KPair_d M z row s ∧ M.mem row H ∧ M.mem s T ∧
        Rd_entry_d row V F ∧ M.mem s V ∧ Rd_entry_d z i number)
    (indices : ∀ a, M.mem a J ↔ Ei_d ω L a)
    (productA : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) A J G) (repNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) repIndex A μ)
    (hAO : M.mem A O) (hTO : M.mem T O) (hDO : M.mem D O) (hnumberO : M.mem number O)
    (hrepO : M.mem repIndex O) (hCO : M.mem C O)
    (hPO : M.mem P O) (hqO : M.mem qSquare O) (hPX : M.mem P X) (hqX : M.mem qSquare X)
    (productP : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) P μ μ) (squareNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) qSquare P μ)
    (returnPower : ∀ V, M.mem V O → M.MemberSubset V μ → M.mem V X)
    (capture : ∀ V, M.mem V X → M.MemberSubset V μ → M.mem V N) : False := by
  obtain ⟨critical, oL, hνL, below, atoms, normal⟩ := js_cover_short_full_support_critical_l AM
    root owner rootModel shortModel locality agree short family coherent image
  have hνδ := below ν hνL
  have hωδ : M.MemberSubset ω δ := fun i hi => critical.ordinal_image.transitive ν hνδ i (root.below i hi)
  obtain ⟨hμO, hνO, hKO, hpowerU, hGU, boundedPool⟩ := js_cover_short_full_support_rank_pools_l AM
    root owner hUX hUO rank limitRank hμU (oμ.transitive δ hδμ ν hνδ) hpowerX power hGX productQ pool
  obtain_dep ⟨_, _, hLO, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) owner.code).mp locality
  have hJO := ep_indices_mem_l (ZFC.models_zf_l AM) owner hLO indices
  have hpowerO := owner.transitive U hUO powerν hpowerU
  have hGO := owner.transitive U hUO G hGU
  have hδO := owner.transitive μ hμO δ hδμ
  have hCX := returnPower C hCO (fun i hi => ((decode i).mp hi).1)
  have trans := short.transitive_l (ZFC.models_zf_l AM) shortModel.1
  obtain_dep ⟨X', R', N', S', J', O₀, U₀, A₀, p, t, V, q, c₀, P₀, Q₀, i₀, e,
    mx, nx, system, limit, model, wc, bij, collapse, _, constants, embed, comp⟩ := short
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) mx.1 rootModel.1
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) nx.1 shortModel.1
  have sameJ := (ZFC.models_zf_l AM).1.eq_of_same_members J' J (fun a => (system.indices a).trans (indices a).symm)
  subst J'
  have hδN := embed.1.1.output_mem_of_pairMember image
  obtain_dep ⟨powerIndex, _, _, hpowerIndexO, powerNumber, _⟩ := js_cover_short_power_index_at_image_l AM
    root owner family coherent atoms normal oL hνL system limit model shortModel collapse wc trans bij constants comp
    critical oμ hδμ hδN hUX hUO rank limitRank hpowerU hGU power productQ pool localSmall boundedPool
    supports restriction tests product index decode productA repNumber hμO hνO hKO hLO hJO hAO hTO
    hDO hnumberO hrepO hCO
  obtain_dep ⟨A₁, V₁, eval, hA₁O, _, _, hevalO, _, ordinals, _, onto, nodes, evaluated⟩ :=
    js_cover_short_owner_evaluation_l AM root owner family coherent system limit model shortModel collapse
      trans bij constants comp image oμ critical.ordinal_image hδN hpowerX power hGX boundedPool supports restriction
      tests product index decode productA repNumber hμO hνO hKO hLO hJO hAO hGO hTO hDO hnumberO hrepO hCO hpowerO
  obtain_dep ⟨δIndex, hδIndexO, δNumber⟩ := js_cover_short_representative_numbering_at_image_l (ZFC.models_zf_l AM)
    root owner critical.ordinal critical.ordinal_image hωδ below hUX hUO rank limitRank hGU hpowerU power
    hLO hJO hA₁O hδO indices hpowerIndexO powerNumber nodes
  obtain_dep ⟨rows, hrowsO, rowFunction, rowValue⟩ := js_cover_short_image_ordinal_rows_l (ZFC.models_zf_l AM)
    owner hδO hA₁O hevalO ordinals onto evaluated
  exact js_cover_short_query_close_at_image_l AM root cover owner family coherent system limit model shortModel
    collapse trans bij constants comp image oμ hδμ hωδ hpowerX power boundedPool supports restriction tests
    product index decode nodes δNumber rowFunction rowValue hμO hνO hKO hLO hJO hA₁O hGO hTO hDO hnumberO
    hδIndexO hrowsO hPO hqO hPX hqX hCX productP squareNumber returnPower capture

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
