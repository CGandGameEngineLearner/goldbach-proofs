import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitCoverageFromOriginalPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_Neeman_EnumeratedRankAgreement

/-! # Claim 5.4 的上侧原腿覆盖与秩层谓词回读 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原前缀的一层带有源模型中的满射编号。所选上侧原腿固定一个包含层号和
    编号域的序数初段，因此也固定每一个编号。 -/
def Js_cover_upper_rank_anchor_d (a b δ ℓ : M.Domain) (old w : Fin 11 → M.Domain) : Prop :=
  ∃ i f c X R U μ e σ,
    Js_phalanx_limit_index_d a b (old 1) (old 9) i ∧
    It_map_d (w 3) i δ f ∧ Rd_entry_d i c (old 2) ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧
    M.mem U X ∧ Vr_d X ℓ U ∧ M.mem e X ∧ Fn0_d μ U e ∧
    M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e μ U ∧ M.IsOrdinal σ ∧ M.mem ℓ σ ∧ M.mem μ σ ∧
    (∀ x, M.mem x σ → Rd_entry_d x x f)

/-- 编号属于原阶段模型。沿同一上侧原腿传送满射，固定编号的取值穷尽像秩层。
    上侧该层的唯一性给出每个低段元素在这条原腿上的实际固定代表。 -/
theoremₛ js_cover_upper_rank_coverage_of_original_prefixes_l
    {ω a t δ b d Y S ℓ V : M.Domain} {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w) (oldUpper : Js_cover_tree_restriction_d old w)
    (upperRow : Rd_entry_d δ d (w 2)) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (upperTrans : M.TransitiveSet Y) (layer : M.mem V Y) (rank : Vr_d Y ℓ V)
    (anchor : Js_cover_upper_rank_anchor_d Z a b δ ℓ old w) :
    ∃ i f, Js_phalanx_limit_index_d a b (old 1) (old 9) i ∧
      It_map_d (w 3) i δ f ∧ ∀ y, M.mem y V → Rd_entry_d y y f := by
  obtain_dep ⟨i, f, c, X, R, U, μ, e, σ, clean, incoming, prefixRow, source,
    sourceLayer, sourceRank, enumMem, enumFunction, enumOnto, ord, level, size, fixed⟩ := anchor
  have stageRow := ((oldUpper.tables.model i c).mp prefixRow).2
  obtain_dep ⟨X', R', originalModel, transitive⟩ := upper.literal i c stageRow
  have sameSource := (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) originalModel.1 source.1).1
  have sourceTrans : M.TransitiveSet X := sameSource ▸ transitive
  have leg := upper.maps.typed i δ f c X R d Y S incoming stageRow upperRow source.1 upperModel.1
  obtain ⟨imageLayer, imageRank, _, fixedLayer⟩ :=
    leg.enumerated_rank_fixed_l Z upper.maps.omega sourceTrans upperTrans source upperModel
      (fixed ℓ level) (fixed μ size)
      (fun j hj => fixed j (ord.transitive μ size j hj))
      sourceLayer sourceRank enumMem enumFunction enumOnto
  have sameLayer := Vr_d.unique_l Z upperTrans imageLayer layer imageRank rank
  exact ⟨i, f, clean, incoming, sameLayer ▸ fixedLayer⟩

/-- 同一条原腿覆盖整个指定秩层。谓词行经原前缀的实际条目读回，得到同一个
    谓词截断集合。 -/
theoremₛ js_cover_upper_rank_predicate_readback_of_original_prefixes_l
    {ω a t δ b d Y S ℓ V A' : M.Domain} {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w) (oldUpper : Js_cover_tree_restriction_d old w)
    (height : old 0 = δ) (strategy : It_branch_d δ (old 1) b)
    (upperRow : Rd_entry_d δ d (w 2)) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (upperTrans : M.TransitiveSet Y) (layer : M.mem V Y) (rank : Vr_d Y ℓ V)
    (anchor : Js_cover_upper_rank_anchor_d Z a b δ ℓ old w)
    (upperMark : ∀ i f x y,
      Js_phalanx_limit_index_d a b (old 1) (old 9) i →
      It_map_d (w 3) i δ f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (w 10) i x ↔ M.mem y A')) :
    ∃ i f E C, Js_phalanx_limit_index_d a b (old 1) (old 9) i ∧
      It_map_d (w 3) i δ f ∧ Rd_entry_d i E (old 10) ∧
      (∀ y, M.mem y V → Rd_entry_d y y f) ∧ Ra_cut_d A' V C ∧ Ra_cut_d E V C := by
  obtain_dep ⟨i, f, clean, incoming, fixed⟩ :=
    js_cover_upper_rank_coverage_of_original_prefixes_l Z upper oldUpper
      upperRow upperModel upperTrans layer rank anchor
  have edge := upper.tree.map_order i δ f incoming
  obtain_dep ⟨E, predicate⟩ := (upper.predicates.2.2 i).mp (upper.tree.order.bound i δ edge).1
  have oldPredicate : Rd_entry_d i E (old 10) :=
    (oldUpper.predicates i E).mpr ⟨height.symm ▸ strategy.subset i clean.1, predicate⟩
  have readStage (y : M.Domain) : Js_cover_stage_mark_d (w 10) i y ↔ M.mem y E := by
    constructor
    · rintro ⟨E', row, marked⟩
      exact upper.predicates.2.1.2 i E' E row predicate ▸ marked
    · intro marked
      exact ⟨E, predicate, marked⟩
  have read (y : M.Domain) (hy : M.mem y V) : M.mem y A' ↔ M.mem y E :=
    (upperMark i f y y clean incoming (fixed y hy)).symm.trans (readStage y)
  obtain_dep ⟨C, trace⟩ := ra_cut_exists_l (ZF.modelsKP Z) A' V
  exact ⟨i, f, E, C, clean, incoming, oldPredicate, fixed, trace,
    ra_cut_iff_l.mpr fun y => ((ra_cut_iff_l.mp trace) y).trans
      (and_congr_right fun hy => read y hy)⟩

/-- 若上侧载体由这些内部编号秩层穷尽，逐层覆盖可以供原树极限条件使用。 -/
theoremₛ js_cover_upper_limit_coverage_of_original_prefix_ranks_l
    {ω a t δ b d Y S L : M.Domain} {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w) (oldUpper : Js_cover_tree_restriction_d old w)
    (strategy : It_branch_d δ (old 1) b)
    (upperRow : Rd_entry_d δ d (w 2)) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (upperTrans : M.TransitiveSet Y)
    (anchors : ∀ ℓ, M.mem ℓ L → Js_cover_upper_rank_anchor_d Z a b δ ℓ old w)
    (exhausts : ∀ y, M.mem y Y → ∃ ℓ V, M.mem ℓ L ∧ M.mem V Y ∧ Vr_d Y ℓ V ∧ M.mem y V) :
    It_limit_d (w 1) (w 2) (w 3) δ := by
  intro c X R row tag y hy
  have sameCode := upper.tree.models.2 δ c d row upperRow
  have originalTag : KPair_d M d X R := sameCode ▸ tag
  have sameCarrier := (kpair_injective_l M originalTag upperModel.1.1).1
  obtain_dep ⟨ℓ, V, hℓ, hV, rank, hyV⟩ := exhausts y (sameCarrier ▸ hy)
  obtain_dep ⟨i, f, clean, incoming, fixed⟩ :=
    js_cover_upper_rank_coverage_of_original_prefixes_l Z upper oldUpper
      upperRow upperModel upperTrans hV rank (anchors ℓ hℓ)
  exact ⟨i, strategy.subset i clean.1, upper.tree.map_order i δ f incoming,
    f, incoming, y, fixed y hyV⟩

/-- 将由实际编号秩层产生的上侧覆盖送入第 120 轮的共同谓词及有序截点。 -/
theoremₛ js_least_witness_nested_cut_of_original_prefix_rank_coverage_l
    {ω a δ t F b Δ W₀ W κ d Y S A' L : M.Domain}
    {original old w u : Fin 11 → M.Domain}
    (source : Js_least_witness_cut_family_d Z ω a δ F W₀ original)
    (un : Js_cover_prefix_union_d F δ old)
    (upper : Js_cover_tree_row_d Z ω a t w)
    (oldUpper : Js_cover_tree_restriction_d old w)
    (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (strategy : It_branch_d δ (old 1) b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (old 9))
    (wellFounded : ∀ B J U p H R q C V,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (old 1) (old 9) i) →
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (old 1)) →
      It_system_d B J (old 2) (old 3) U p H R → Di_limit_d U p H R q C V →
      Di_classes_d U H q → Wf_rel_d C V)
    (upperCofinal : ∀ i, M.mem i δ → ∃ j f,
      M.mem j b ∧ M.mem i j ∧ It_map_d (w 3) j δ f)
    (upperRow : Rd_entry_d δ d (w 2)) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (upperTrans : M.TransitiveSet Y)
    (anchors : ∀ ℓ, M.mem ℓ L → Js_cover_upper_rank_anchor_d Z a b δ ℓ old w)
    (exhausts : ∀ y, M.mem y Y → ∃ ℓ V, M.mem ℓ L ∧ M.mem V Y ∧ Vr_d Y ℓ V ∧ M.mem y V)
    (upperPredicate : Rd_entry_d δ A' (w 10))
    (upperBound : M.MemberSubset A' Y)
    (upperMark : ∀ i f x y,
      Js_phalanx_limit_index_d a b (old 1) (old 9) i →
      It_map_d (w 3) i δ f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (w 10) i x ↔ M.mem y A'))
    (upperAppliedOrigin : ∀ c, Rd_entry_d δ c (w 5) →
      ∃ i p critical length extender, M.SuccessorOf δ i ∧
        Rd_entry_d i p (w 4) ∧ It_payload_d p critical length extender)
    (cut : Js_least_witness_cut_d Z ω a t W κ w u) :
    ∃ (v : Fin 11 → M.Domain) (B A : M.Domain),
      Js_cover_tree_row_d Z ω a (v 0) v ∧ Js_cover_tree_restriction_d old v ∧
      M.SuccessorOf (v 0) δ ∧
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (old 1) (old 9) i) ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j) ∧
      (∀ y, M.mem y Y → ∃ i f x, M.mem i B ∧
        It_map_d (v 3) i δ f ∧ It_map_d (w 3) i δ f ∧ Rd_entry_d x y f) ∧
      Rd_entry_d δ A (v 10) ∧ A = A' ∧
      (M.MemberSubset (v 0) (u 0) →
        Js_cover_tree_restriction_d v w ∧ Js_cover_tree_restriction_d v u) := by
  have upperCoverage := js_cover_upper_limit_coverage_of_original_prefix_ranks_l Z
    upper oldUpper strategy upperRow upperModel upperTrans anchors exhausts
  exact js_least_witness_nested_cut_of_original_prefix_coverage_l Z
    source un upper oldUpper δw limit strategy finite readDrop wellFounded upperCofinal
    upperCoverage upperRow upperModel upperTrans upperPredicate upperBound upperMark
    upperAppliedOrigin cut

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
