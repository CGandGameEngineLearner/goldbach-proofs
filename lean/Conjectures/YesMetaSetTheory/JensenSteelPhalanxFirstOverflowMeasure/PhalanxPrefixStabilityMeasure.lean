import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability.PhalanxSuccessorStability

/-! # 原模型表上的稳定性条款 (2)

Jensen–Steel 4.8 把测度送回相应原模型。两个索引都在根段时，直接使用
原根的稳定性。跨越末根时读取原首个扩张子。末根以后读取触发节点自己的
扩张子和内部后继基数。索引长度与测量界相等时，顶层的实际高度或原序列
给出的坍塌图排除等号。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原序列比较交付共同 Jensen 层和原索引长度。相等时保留实际顶层高度
    或缩小该长度的原双射。 -/
noncomputable def Js_phalanx_measure_comparison_d (ω κ θ ρ X R Y S : M.Domain) : Prop :=
  ∃ K J A α P μ τ C,
    Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J Y S ∧
    M.IsOrdinal α ∧ Ja_value_d A α X ∧ Ra_acceptable_d (ZF.modelsKP Z) A α ∧
    M.IsOrdinal μ ∧ Ja_value_d P μ Y ∧ Ra_acceptable_d (ZF.modelsKP Z) P μ ∧
    M.MemberSubset τ α ∧ M.mem τ μ ∧ Ja_value_d A τ C ∧ Ja_value_d P τ C ∧
    (∀ x, M.mem x C → (M.mem x P ↔ M.mem x A)) ∧
    M.IsOrdinal ρ ∧ Ra_height_d ρ C ∧ M.mem ρ Y ∧ M.IsLimitOrdinal θ ∧ (θ = ρ ∨ M.mem θ ρ) ∧
    (θ = ρ → Ra_height_d ρ X ∨
      ∃ ζ f, M.mem ζ ρ ∧ M.mem f X ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ρ) ∧
    ∀ ζ f, M.mem ζ ρ → M.mem f Y → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ρ

private theoremₛ Js_phalanx_measure_comparison_d.return_l
    {ω κ θ ρ X R Y S U : M.Domain} (comp : Js_phalanx_measure_comparison_d Z ω κ θ ρ X R Y S)
    (κθ : M.mem κ θ) (θX : M.mem θ X)
    (cardinal : ∀ ζ f, M.mem ζ θ → M.mem f X → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ θ)
    (measure : Js_phalanx_normal_measure_d Y κ U) : Js_phalanx_normal_measure_d X κ U := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, earlySource, lateSource, oα, early, earlyAcc,
    oμ, late, lateAcc, τα, τμ, earlyShared, lateShared, trace, oρ, height, ρY, lim, bound, equalCase, lateCardinal⟩ := comp
  have θρ : M.mem θ ρ := by
    rcases bound with same | lt
    · rcases equalCase same with top | ⟨ζ, f, ζρ, fX, down⟩
      · have θρ := (top θ).mpr ⟨θX, lim.1⟩
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) θ (same.symm ▸ θρ)).elim
      · exact (cardinal ζ f (same.symm ▸ ζρ) fX (same.symm ▸ down)).elim
    · exact lt
  have large := js_phalanx_no_small_injection_l Z lateSource oρ ρY lateCardinal θ θρ
  exact (js_phalanx_shared_layer_measure_return_l Z earlySource lateSource oα early earlyAcc oμ late lateAcc
    τα τμ earlyShared lateShared trace height ρY lim κθ θρ cardinal large measure).2

private theoremₛ js_phalanx_successor_cardinal_read_l {X κ δ : M.Domain}
    (successor : Js_internal_cardinal_successor_d Z X κ δ) :
    M.mem κ δ ∧ M.mem δ X ∧
      ∀ ζ f, M.mem ζ δ → M.mem f X → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ δ := by
  obtain_dep ⟨tx, pairs, κX, δX, card⟩ := successor
  let nx : Nonempty {x // M.mem x X} := ⟨⟨κ, κX⟩⟩
  let xδ : (rt_model_l X nx).Domain := ⟨δ, δX⟩
  have κδ : M.mem κ δ := card.2.1
  refine ⟨κδ, δX, ?_⟩
  intro ζ f ζδ fX bij
  let xζ : (rt_model_l X nx).Domain := ⟨ζ, tx δ δX ζ ζδ⟩
  let xf : (rt_model_l X nx).Domain := ⟨f, fX⟩
  exact card.1.2 xζ ζδ ⟨xf, (rt_bijection_l tx nx Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs xf xζ xδ).mpr bij⟩

private theoremₛ js_phalanx_has_original_move_l
    {a α T Q G E Applied Degrees N L D i j b : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (iRoot : i = a ∨ M.mem a i) (ij : M.mem i j) (jRow : Rd_entry_d j b Q) :
    ∃ p, Rd_entry_d i p E := by
  have jα := (tree.model_domain j).mpr ⟨b, jRow⟩
  have oj := tree.order.ordinal.mem jα
  obtain_dep ⟨s, os, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (oj.mem ij)
  have sα : M.mem s α := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) os oj with eq | lt | gt
    · exact eq.symm ▸ jα
    · exact tree.order.ordinal.transitive j jα s lt
    · rcases (next j).mp gt with ji | same
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j (oj.transitive i ij j ji)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members j i same ▸ ij)).elim
  exact (tree.move_domain i).mpr ⟨iRoot, s, sα, next⟩

/-- 条款 (2) 的原模型表实例，包括同一行的对角情况。前提只为原根和
    对角提供已有禁止项。两种非根情况从各自原扩张子读取比较，搬回同一个
    测度并消去较晚行的可测性见证。 -/
theoremₛ js_phalanx_prefix_stability_measure_l
    {ω Ω a α T Q G E Applied Degrees N L D H i j b d X R Y S γ κ δ cut U : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (iRow : Rd_entry_d i b Q) (jRow : Rd_entry_d j d Q)
    (iCode : KPair_d M b X R) (jCode : KPair_d M d Y S)
    (exchange : Rd_entry_d i cut L) (later : i = j ∨ M.mem i j)
    (collapse : Ra_height_d Ω X) (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (cf : Js_internal_cofinality_d X κ γ)
    (successor : Js_internal_cardinal_successor_d Z X κ δ)
    (bound : δ = cut ∨ M.mem δ cut) (oCut : M.IsOrdinal cut)
    (diagonal : Ra_height_d Ω X → Js_phalanx_largest_cardinal_d Z X γ →
      Js_internal_cofinality_d X κ γ → ¬ Js_phalanx_normal_measure_d X κ U)
    (rootStable : ∀ r c W V, M.mem i r → (r = a ∨ M.mem r a) →
      Rd_entry_d r c Q → KPair_d M c W V → Ra_height_d Ω X →
      Js_phalanx_largest_cardinal_d Z X γ → Js_internal_cofinality_d X κ γ →
      Js_internal_cardinal_successor_d Z X κ δ → (δ = cut ∨ M.mem δ cut) →
      ¬ Js_phalanx_normal_measure_d W κ U)
    (roots : ∀ c, Rd_entry_d a c Q → ∃ W V, KPair_d M c W V)
    (localSection : ∀ p, (i = a ∨ M.mem a i) → Rd_entry_d i p E → Rd_entry_d i cut L →
      ∃ κ₀ ℓ F ρ, It_payload_d p κ₀ ℓ F ∧ Rd_entry_d i ρ H ∧
        Js_phalanx_measure_comparison_d Z ω κ δ ρ X R Y S)
    (firstSection : ∀ c W V p, M.mem i a → Rd_entry_d a c Q → KPair_d M c W V →
      Rd_entry_d a p E → Rd_entry_d i cut L → M.mem cut W ∧
      (∀ ζ f, M.mem ζ cut → M.mem f W → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ cut) ∧
      ∃ κ₀ ℓ F ρ, It_payload_d p κ₀ ℓ F ∧ Rd_entry_d a ρ H ∧
        Js_phalanx_measure_comparison_d Z ω κ cut ρ W V Y S) :
    ¬ Js_phalanx_normal_measure_d Y κ U := by
  intro measure
  have noSelf := diagonal collapse largest cf
  rcases later with eq | ij
  · subst j
    have same := tree.models.2 i b d iRow jRow
    obtain ⟨carriers, _⟩ := kpair_injective_l M (same ▸ iCode) jCode
    exact noSelf (carriers.symm ▸ measure)
  have oj := tree.order.ordinal.mem ((tree.model_domain j).mpr ⟨d, jRow⟩)
  have oi := oj.mem ij
  have oa := tree.order.ordinal.mem tree.last_root
  obtain ⟨κδ, δX, cardδ⟩ := js_phalanx_successor_cardinal_read_l Z successor
  have localCase (root : i = a ∨ M.mem a i) : False := by
    obtain_dep ⟨p, move⟩ := js_phalanx_has_original_move_l Z tree root ij jRow
    obtain_dep ⟨_, _, _, _, _, _, comp⟩ := localSection p root move exchange
    exact noSelf (comp.return_l Z κδ δX cardδ measure)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oi oa with eq | ia | ai
  · exact localCase (.inl eq)
  · rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oj oa with eq | ja | aj
    · exact rootStable j d Y S ij (.inl eq) jRow jCode collapse largest cf successor bound measure
    · exact rootStable j d Y S ij (.inr ja) jRow jCode collapse largest cf successor bound measure
    · obtain_dep ⟨c, row⟩ := (tree.model_domain a).mp tree.last_root
      obtain_dep ⟨W, V, code⟩ := roots c row
      obtain_dep ⟨p, move⟩ := js_phalanx_has_original_move_l Z tree (Or.inl rfl) aj jRow
      obtain_dep ⟨cutW, cardCut, _, _, _, _, _, _, comp⟩ := firstSection c W V p ia row code move exchange
      have κcut := bound.elim (fun eq => eq ▸ κδ) (fun dc => oCut.transitive δ dc κ κδ)
      exact rootStable a c W V ia (.inl rfl) row code collapse largest cf successor bound
        (comp.return_l Z κcut cutW cardCut measure)
  · exact localCase (.inr ai)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
