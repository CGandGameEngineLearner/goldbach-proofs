import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxMeasureSuccessorCover
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_FineStructure_ProjectumTransitiveClosure

/-! # 回返测度的原内部后继初段

同一个前驱的内部后继基数给出序数高度恰为该基数的 Jensen 真初段。
在原短源已有实际坍塌闭包时，证明原层所解释的遗传小集正是该短源。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_successor_is_limit_l
    {ω κ K N R ν : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R)
    (oν : M.IsOrdinal ν) (κν : M.mem κ ν) (νN : M.mem ν N)
    (cardinal : ∀ ζ f, M.mem ζ ν → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ν) :
    M.IsLimitOrdinal ν := by
  rcases oν.classify Z.1 with empty | ⟨δ, oδ, succ⟩ | lim
  · exact (empty κ κν).elim
  · have δν := succ.predecessor_mem
    have δN := owner.transitive ν νN δ δν
    have κδ : M.MemberSubset κ δ := by
      rcases (succ κ).mp κν with lt | same
      · exact oδ.transitive κ lt
      · exact fun x hx => (same x).mp hx
    have ωδ : M.MemberSubset ω δ := fun x hx => κδ x (owner.below x hx)
    obtain_dep ⟨a, model⟩ := owner.code
    obtain_dep ⟨e, eN, identity, diag⟩ :=
      sc_identity_l Z owner.omega owner.transitive model owner.theory δN
    have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e δ δ :=
      ⟨⟨fn0_function_l (ZF.modelsKP Z) identity, fun x y z xz yz =>
        ((diag x z).mp xz).2.trans ((diag y z).mp yz).2.symm⟩,
        fun x hx => ⟨x, hx, (diag x x).mpr ⟨hx, rfl⟩⟩⟩
    obtain_dep ⟨S, f, _, fN, owned, numbered⟩ :=
      sc_insert_enumeration_l Z owner.omega owner.transitive model owner.theory
        owner.omega_mem δN ωδ δN eN δN bij
    have same : S = ν := by
      apply Z.1.eq_of_same_members
      intro x
      refine (owned x).trans ((succ x).trans ?_).symm
      apply or_congr Iff.rfl
      exact ⟨Z.1.eq_of_same_members x δ, fun eq => by subst x; exact fun _ => Iff.rfl⟩
    exact (cardinal δ f δν fN (same ▸ numbered)).elim
  · exact lim

/-- 从原前驱的内部 `κ⁺` 取得同一序列谓词的真初段。序数高度采用原单射
    证书的 `ν`，宏索引由实际 Jensen 递归给出。 -/
theoremₛ js_phalanx_successor_canonical_prefix_l
    {ω κ K N R ν A α : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R)
    (oα : M.IsOrdinal α) (full : Ja_value_d A α N)
    (next : Js_internal_cardinal_successor_d Z N κ ν) :
    ∃ β X, M.mem β α ∧ M.mem X N ∧ M.IsLimitOrdinal β ∧
      Ja_value_d A β X ∧ Ra_height_d ν X := by
  obtain_dep ⟨oν, κν, νN, cardinal, _⟩ := js_phalanx_internal_successor_numbering_l Z owner next
  have limν := js_phalanx_successor_is_limit_l Z owner oν κν νN cardinal
  have ωother := owner.omega.isOrdinal (ZF.modelsKP Z)
  have ων : M.mem ω ν := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ωother (oν.mem κν) with eq | lt | gt
    · exact eq.symm ▸ κν
    · exact oν.transitive κ κν ω lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (owner.below κ gt)).elim
  obtain_dep ⟨β, X, hβ, XN, short, height⟩ := ja_en_prefix_layer_l Z owner.omega oα full limν νN
  have large := js_phalanx_no_small_injection_l Z owner oν νN cardinal
  exact ⟨β, X, hβ, XN,
    js_phalanx_cardinal_layer_limit_l Z owner.omega oα full (oα.mem hβ) short height νN ων large,
    short, height⟩

/-- 原短源的实际层就是前驱中的遗传小集。正向取原层的传递闭包与小编号。
    反向把前驱的小传递容器及其编号拉回原短源的坍塌闭包。 -/
theoremₛ js_phalanx_successor_prefix_is_hereditary_l
    {ω κ ν A α β K N R J X S : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X S)
    (oα : M.IsOrdinal α) (full : Ja_value_d A α N) (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (hβ : M.mem β α) (short : Ja_value_d A β X) (height : Ra_height_d ν X)
    (next : Js_internal_cardinal_successor_d Z N κ ν) :
    let ne : Nonempty {x // M.mem x N} := ⟨⟨κ, owner.cardinal_mem⟩⟩
    ∃ (νN : M.mem ν N) (XN : M.mem X N),
      H_d (rt_pair_l owner.transitive ne Z.1 (owner.algebra_l (ZF.modelsKP Z)).pair) ⟨ν, νN⟩ ⟨X, XN⟩ := by
  let Ki := ZF.models_kpi_l Z
  obtain_dep ⟨oν, κν, νN, cardinal, numbering⟩ := js_phalanx_internal_successor_numbering_l Z owner next
  obtain_dep ⟨b, B, hb, _, lim, canonicalLayer, ht⟩ := js_phalanx_successor_canonical_prefix_l Z owner oα full next
  have bβ := ja_index_le_of_ordinals_l Z owner.omega lim.1 (oα.mem hβ) canonicalLayer short
    (fun a aB oa => ((height a).mp ((ht a).mpr ⟨aB, oa⟩)).1)
  have βb := ja_index_le_of_ordinals_l Z owner.omega (oα.mem hβ) lim.1 short canonicalLayer
    (fun a aX oa => ((ht a).mp ((height a).mpr ⟨aX, oa⟩)).1)
  have eq := Z.1.eq_of_same_members b β (fun a => ⟨bβ a, βb a⟩)
  have limβ : M.IsLimitOrdinal β := eq ▸ lim
  have included := ja_value_mono_l Ki (oα.transitive β hβ) short full
  have ord := oν.mem κν
  have noSmall := js_phalanx_no_small_injection_l Z owner oν νN cardinal κ κν
  have capture B (BN : M.mem B N) (sub : M.MemberSubset B κ) : M.mem B X :=
    ra_acceptable_initial_subset_l Z oα full acc hβ short ord source.cardinal_mem νN
      (fun a aν => ((height a).mp aν).1) noSmall BN sub
  have subsets := ea_subset_cover_l Z owner source ord capture
    (fun _ _ B _ _ _ BX => included B BX)
  let ne : Nonempty {x // M.mem x N} := ⟨⟨κ, owner.cardinal_mem⟩⟩
  let W := rt_model_l N ne
  let pairs := (owner.algebra_l (ZF.modelsKP Z)).pair
  let Iw := rt_pair_l owner.transitive ne Z.1 pairs
  have XN := ja_value_mem_l Ki hβ short full
  refine ⟨νN, XN, fun x => ?_⟩
  change M.mem x.val X ↔ Hmem_d Iw (⟨ν, νN⟩ : W.Domain) x
  constructor
  · intro xX
    obtain_dep ⟨T, TX, tc⟩ := ja_limit_tc_mem_l Z owner.omega limβ short xX
    obtain_dep ⟨μ, f, μν, fX, inj⟩ := ja_limit_set_small_l Z owner.omega limβ short height TX
    let t : W.Domain := ⟨T, included T TX⟩
    let m : W.Domain := ⟨μ, owner.transitive ν νN μ μν⟩
    let g : W.Domain := ⟨f, included f fX⟩
    have trans t' (tt : W.TransitiveSet t') : M.TransitiveSet t'.val := by
      intro y hy z hz
      let a : W.Domain := ⟨y, owner.transitive t'.val t'.property y hy⟩
      let b : W.Domain := ⟨z, owner.transitive y a.property z hz⟩
      exact tt a hy b hz
    have tcW : Tc_d x t :=
      ⟨fun a ha b hb => tc.1 a.val ha b.val hb, tc.2.1,
        fun U tr xU y yT => tc.2.2 U.val (trans U tr) xU y.val yT⟩
    exact ⟨t, m, tcW, μν, g,
      (rt_injection_l owner.transitive ne Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs g t m).mpr inj⟩
  · rintro ⟨t, m, tc, μν, g, inj⟩
    have tr : M.TransitiveSet t.val := by
      intro y hy z hz
      let a : W.Domain := ⟨y, owner.transitive t.val t.property y hy⟩
      let b : W.Domain := ⟨z, owner.transitive y a.property z hz⟩
      exact tc.1 a hy b hz
    have graph := (rt_injection_l owner.transitive ne Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs g t m).mp inj
    have cover : M.MemberSubset t.val X :=
      js_phalanx_hereditary_cover_l Z owner source subsets ord νN numbering
        (fun _ hx => ⟨t.val, m.val, g.val, tr, hx, t.property, μν, g.property, graph⟩)
    exact cover x.val tc.2.1

/-- 消去短超幂覆盖中独立提供 `Hν` 的前提。原短源就是前驱所解释的 `Hν`，
    并由同一回返测度的商投影和目标坍塌逐点覆盖。 -/
theoremₛ js_phalanx_returned_measure_prefix_cover_l
    {ω κ ν A α β K N R J X S L Y T U c G p C Q F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X S)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L Y T)
    (oα : M.IsOrdinal α) (full : Ja_value_d A α N) (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (hβ : M.mem β α) (short : Ja_value_d A β X) (height : Ra_height_d ν X)
    (next : Js_internal_cardinal_successor_d Z N κ ν) (lim : M.IsLimitOrdinal κ)
    (measure : Js_phalanx_normal_measure_d N κ U)
    (raw : Dj_raw_d κ X U S c G p C Q) (collapse : Wc_iso_d C Q Y F) :
    M.MemberSubset X Y ∧ ∀ B, M.mem B N → M.MemberSubset B κ →
      ∃ f q, M.mem f X ∧ Fn0_d κ X f ∧ Rd_entry_d f q p ∧ Rd_entry_d q B F := by
  obtain_dep ⟨νN, XN, hereditary⟩ :=
    js_phalanx_successor_prefix_is_hereditary_l Z owner source oα full acc hβ short height next
  exact js_phalanx_returned_measure_successor_cover_l Z owner source target oα full acc
    hβ short height next lim νN XN hereditary measure raw collapse

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
