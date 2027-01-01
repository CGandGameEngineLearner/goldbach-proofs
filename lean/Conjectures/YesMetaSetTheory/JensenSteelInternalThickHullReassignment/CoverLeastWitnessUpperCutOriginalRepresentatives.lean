import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.CoverLeastWitnessUpperCoverageFromOriginalPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_FineStructure_FixedInitialLayer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # Claim 5.4 的上侧原商、编号与 Jensen 截口 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一旧指标上的两个代表保留原转移后的商类。取标签系统的共同后继，
    两个值便使用这一结点的同一原入腿。 -/
private theoremₛ js_cover_upper_quotient_pair_representatives_l
    {B J Q G U p H R q C V Y e r G' δ y z : M.Domain}
    (system : It_system_d B J Q G U p H R)
    (quotient : Di_limit_d U p H R q C V) (collapse : Wc_iso_d C V Y e)
    (values : ∀ v c y, Rd_entry_d v c q → Rd_entry_d c y e → Rd_entry_d v y r)
    (legs : ∀ i, M.mem i B → ∃ f, It_map_d G' i δ f ∧ It_project_d r i f)
    (hy : M.mem y Y) (hz : M.mem z Y) :
    ∃ i f x t, M.mem i B ∧ It_map_d G' i δ f ∧ It_project_d r i f ∧
      Rd_entry_d x y f ∧ Rd_entry_d t z f := by
  obtain_dep ⟨c, hc, cy⟩ := collapse.onto y hy
  obtain_dep ⟨d, hd, dz⟩ := collapse.onto z hz
  obtain_dep ⟨v, vc⟩ := (quotient.range c).mp hc
  obtain_dep ⟨w, wd⟩ := (quotient.range d).mp hd
  obtain_dep ⟨i, s, t, si, ti, vs, wt⟩ := system.system.common_l
    (quotient.projection.bound_l vc).1 (quotient.projection.bound_l wd).1
  obtain ⟨hs, hi⟩ := system.system.index.bound_l si
  have ht := (system.system.index.bound_l ti).1
  obtain_dep ⟨c', _, sc'⟩ := quotient.projection.2.1 s hs
  obtain_dep ⟨d', _, td'⟩ := quotient.projection.2.1 t ht
  have sc : Rd_entry_d s c q := (Di_limit_d.commute_l system.system quotient vs vc sc').symm ▸ sc'
  have td : Rd_entry_d t d q := (Di_limit_d.commute_l system.system quotient wt wd td').symm ▸ td'
  obtain_dep ⟨x, tagX, _⟩ := system.tags.label_l si
  obtain_dep ⟨x', tagX', _⟩ := system.tags.label_l ti
  obtain_dep ⟨f, incoming, project⟩ := legs i hi
  exact ⟨i, f, x, x', hi, incoming, project,
    (project.2 x y).mpr ⟨s, tagX, values s c y sc cy⟩,
    (project.2 x' z).mpr ⟨t, tagX', values t d z td dz⟩⟩

/-- 从上侧实际商中同时取出秩层与编号的代表。固定序数给出同一个层号、
    编号域和编号。初等性反射编号函数，满射性逐值拉回原层。 -/
theoremₛ js_cover_upper_rank_numbering_of_original_quotient_l
    {ω a t δ b d Y S ℓ V μ e σ B J U p H R q C L h r : M.Domain}
    {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w) (oldUpper : Js_cover_tree_restriction_d old w)
    (height : old 0 = δ) (strategy : It_branch_d δ (old 1) b)
    (upperRow : Rd_entry_d δ d (w 2)) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (upperTrans : M.TransitiveSet Y)
    (system : It_system_d B J (old 2) (old 3) U p H R)
    (quotient : Di_limit_d U p H R q C L) (collapse : Wc_iso_d C L Y h)
    (clean : ∀ i, M.mem i B → Js_phalanx_limit_index_d a b (old 1) (old 9) i)
    (values : ∀ u c y, Rd_entry_d u c q → Rd_entry_d c y h → Rd_entry_d u y r)
    (legs : ∀ i, M.mem i B → ∃ f, It_map_d (w 3) i δ f ∧ It_project_d r i f)
    (ordinal : M.IsOrdinal σ) (levelBelow : M.mem ℓ σ) (sizeBelow : M.mem μ σ)
    (fixed : ∀ i f, M.mem i B → It_map_d (w 3) i δ f → ∀ x, M.mem x σ → Rd_entry_d x x f)
    (layer : M.mem V Y) (rank : Vr_d Y ℓ V)
    (enumMem : M.mem e Y) (enum : Fn0_d μ V e) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e μ V) :
    Js_cover_upper_rank_anchor_d Z a b δ ℓ old w ∧
    ∃ i f c X P V₀ e₀,
      M.mem i B ∧ It_map_d (w 3) i δ f ∧ It_project_d r i f ∧
      Rd_entry_d i c (old 2) ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X P ∧ M.mem V₀ X ∧ Vr_d X ℓ V₀ ∧
      M.mem e₀ X ∧ Fn0_d μ V₀ e₀ ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e₀ μ V₀ ∧
      Rd_entry_d V₀ V f ∧ Rd_entry_d e₀ e f := by
  obtain_dep ⟨i, f, V₀, e₀, hi, incoming, project, VV, ee⟩ :=
    js_cover_upper_quotient_pair_representatives_l system quotient collapse values legs layer enumMem
  have iδ := strategy.subset i (clean i hi).1
  have inside := (upper.tree.order.bound i δ (upper.tree.map_order i δ f incoming)).1
  obtain_dep ⟨c, stageRow⟩ := (upper.tree.model_domain i).mp inside
  obtain_dep ⟨X, P, sourceModel, sourceTrans⟩ := upper.literal i c stageRow
  have prefixRow := (oldUpper.tables.model i c).mpr ⟨height.symm ▸ iδ, stageRow⟩
  have leg := upper.maps.typed i δ f c X P d Y S incoming stageRow upperRow
    sourceModel.1 upperModel.1
  have V₀X := leg.1.1.input_mem_of_pairMember VV
  have e₀X := leg.1.1.input_mem_of_pairMember ee
  have fix := fixed i f hi incoming
  have hω := upper.maps.omega
  have rank₀ := (leg.hierarchy_l Z hω sourceTrans upperTrans sourceModel upperModel
    (fix ℓ levelBelow) VV).mpr rank
  have enum₀ := (leg.function_l Z hω sourceTrans upperTrans sourceModel upperModel
    (fix μ sizeBelow) VV ee).mpr enum
  have onto₀ : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e₀ μ V₀ := by
    intro x hx
    obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x (sourceTrans V₀ V₀X x hx)
    have hy := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω sourceModel upperModel leg xy VV).mp hx
    obtain_dep ⟨j, hj, jy⟩ := onto y hy
    obtain_dep ⟨x', hx', jx'⟩ := enum₀.2.1 j hj
    obtain_dep ⟨y', _, x'y'⟩ := leg.1.1.2.2 x' (sourceTrans V₀ V₀X x' hx')
    have jj := fix j (ordinal.transitive μ sizeBelow j hj)
    have jy' := (leg.entry_l Z hω sourceTrans upperTrans sourceModel upperModel jj x'y' ee).mp jx'
    have eqY := (fn0_function_l (ZF.modelsKP Z) enum).1.2 j y' y jy' jy
    have eqX := leg.1.2 x' x y (eqY ▸ x'y') xy
    exact ⟨j, hj, eqX ▸ jx'⟩
  exact ⟨⟨i, f, c, X, P, V₀, μ, e₀, σ, clean i hi, incoming, prefixRow, sourceModel,
      V₀X, rank₀, e₀X, enum₀, onto₀, ordinal, levelBelow, sizeBelow, fix⟩,
    i, f, c, X, P, V₀, e₀, hi, incoming, project, prefixRow, sourceModel,
    V₀X, rank₀, e₀X, enum₀, onto₀, VV, ee⟩

/-- 传递载体已经给出相对秩历史时，背景秩层中属于该载体的对象可在此历史
    中读取。成员归纳逐层拉回每个对象的子集见证。 -/
private theoremₛ js_cover_upper_rank_contains_ambient_members_l
    {Y κ V ambient : M.Domain}
    (trans : M.TransitiveSet Y) (hV : M.mem V Y)
    (relative : Vr_d Y κ V) (absolute : V_d (kp_pair_l (ZF.modelsKP Z)) κ ambient) :
    ∀ x, M.mem x Y → M.mem x ambient → M.mem x V := by
  obtain_dep ⟨B, F, _, _, cert⟩ := relative
  have fn := (cert V hV).2.1
  have oκ := v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) absolute
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases F (fun _ => Y)), fun _ => κ⟩
  let φ : UnarySchema 3 := {
    code := closedₛ .imp (.mem .newest (.bound 1)) (.forallE (.forallE
      (.imp (rd_entry0_m (.bound 2) (.bound 1) (.bound 4))
        (.imp (v_m kpair_convention_l (.bound 2) .newest)
          (.forallE (.imp (.mem .newest (.bound 6))
            (.imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2))))))))) }
  have sat β : φ.denote ρ β ↔ M.mem β κ → ∀ A W, Rd_entry_d β A F → V_d (kp_pair_l (ZF.modelsKP Z)) β W →
      ∀ x, M.mem x Y → M.mem x W → M.mem x A := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff, rd_entry0_sat_l Z.1, v_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1]
    rfl
  have step {β A W : M.Domain} (rank : V_d (kp_pair_l (ZF.modelsKP Z)) β W) (sub : M.MemberSubset β κ)
      (equation : ∀ x, M.mem x Y → Vc_step_d β B F A x)
      (earlier : ∀ γ, M.mem γ β → ∀ D T, Rd_entry_d γ D F → V_d (kp_pair_l (ZF.modelsKP Z)) γ T →
        ∀ x, M.mem x Y → M.mem x T → M.mem x D) :
      ∀ x, M.mem x Y → M.mem x W → M.mem x A := by
    intro x hxY hxW
    obtain_dep ⟨γ, T, hγ, rankT, low⟩ := (ZF.v_unfold_l (kp_pair_l (ZF.modelsKP Z)) Z rank x).mp hxW
    obtain_dep ⟨D, hD, γD⟩ := fn.2.1 γ (sub γ hγ)
    exact (equation x hxY).mpr ⟨γ, hγ, D, hD, γD,
      fun y hy => earlier γ hγ D T γD rankT y (trans x hxY y hy) (low y hy)⟩
  have all β : φ.denote ρ β := ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ (by
    intro β ih
    apply (sat β).mpr
    intro βκ A W βA rank
    have hA := (fn.bound_l βA).2
    exact step rank (oκ.transitive β βκ)
      (fun x hx => (cert x hx).2.2.1 β βκ A hA βA)
      (fun γ hγ => (sat γ).mp (ih γ hγ) (oκ.transitive β βκ γ hγ))) β
  exact step absolute (fun _ hx => hx) (fun x hx => (cert x hx).2.2.2)
    (fun γ hγ => (sat γ).mp (all γ) hγ)

/-- 高度确为 κ 的 Jensen 层在任何包含 κ 的同谓词 Jensen 模型中是真初段。 -/
private theoremₛ js_cover_upper_jensen_cut_at_height_l
    {ω A κ γ Y : M.Domain} (hw : M.IsOmega ω) (oγ : M.IsOrdinal γ)
    (level : Ja_value_d A γ Y) (lim : M.IsLimitOrdinal κ) (κY : M.mem κ Y) :
    ∃ τ W, M.IsOrdinal τ ∧ M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) κ ω τ ∧ M.mem τ γ ∧
      M.mem W Y ∧ Ja_value_d A τ W ∧ Ra_height_d κ W := by
  obtain_dep ⟨τ, W, oτ, mul, cut, cutHeight⟩ := ja_height_exists_l Z (A := A) hw lim
  have impossible (sub : M.MemberSubset γ τ) : False :=
    KP.mem_irrefl_d (ZF.modelsKP Z) κ ((cutHeight κ).mpr ⟨ja_value_mono_l (ZF.models_kpi_l Z) sub level cut κ κY, lim.1⟩)
  have τγ : M.mem τ γ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oτ oγ with rfl | before | after
    · exact (impossible (fun _ h => h)).elim
    · exact before
    · exact (impossible (oτ.transitive γ after)).elim
  exact ⟨τ, W, oτ, mul, τγ, ja_value_mem_l (ZF.models_kpi_l Z) τγ cut level, cut, cutHeight⟩

/-- 以序数高度 κ 定位实际的上侧 Jensen 截口，再将它放进原商编号的相对
    秩层。第 121 轮的原前缀谓词回读给出此 Jensen 初段上共同的谓词截面。 -/
theoremₛ js_cover_upper_jensen_cut_of_original_quotient_numbering_l
    {ω a t δ b d Y S A' κ γ V μ e σ B J U p H R q C L h r : M.Domain}
    {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w) (oldUpper : Js_cover_tree_restriction_d old w)
    (height : old 0 = δ) (strategy : It_branch_d δ (old 1) b)
    (upperRow : Rd_entry_d δ d (w 2)) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (oγ : M.IsOrdinal γ) (upperLevel : Ja_value_d A' γ Y)
    (κlim : M.IsLimitOrdinal κ) (κY : M.mem κ Y)
    (system : It_system_d B J (old 2) (old 3) U p H R)
    (quotient : Di_limit_d U p H R q C L) (collapse : Wc_iso_d C L Y h)
    (clean : ∀ i, M.mem i B → Js_phalanx_limit_index_d a b (old 1) (old 9) i)
    (values : ∀ u c y, Rd_entry_d u c q → Rd_entry_d c y h → Rd_entry_d u y r)
    (legs : ∀ i, M.mem i B → ∃ f, It_map_d (w 3) i δ f ∧ It_project_d r i f)
    (ordinal : M.IsOrdinal σ) (levelBelow : M.mem κ σ) (sizeBelow : M.mem μ σ)
    (fixed : ∀ i f, M.mem i B → It_map_d (w 3) i δ f → ∀ x, M.mem x σ → Rd_entry_d x x f)
    (layer : M.mem V Y) (rank : Vr_d Y κ V)
    (enumMem : M.mem e Y) (enum : Fn0_d μ V e) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e μ V)
    (upperMark : ∀ i f x y,
      Js_phalanx_limit_index_d a b (old 1) (old 9) i →
      It_map_d (w 3) i δ f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (w 10) i x ↔ M.mem y A')) :
    ∃ τ W i f E T, M.mem τ γ ∧ M.mem W Y ∧ Ra_height_d κ W ∧
      Ja_value_d A' τ W ∧ Ja_value_d E τ W ∧
      Js_phalanx_limit_index_d a b (old 1) (old 9) i ∧
      It_map_d (w 3) i δ f ∧ Rd_entry_d i E (old 10) ∧
      (∀ x, M.mem x W → Rd_entry_d x x f) ∧
      Ra_cut_d A' W T ∧ Ra_cut_d E W T := by
  have upperTrans := ja_value_trans_l (ZF.models_kpi_l Z) upperLevel
  have hω := upper.maps.omega
  obtain_dep ⟨τ, W, oτ, mul, τγ, WY, cut, cutHeight⟩ :=
    js_cover_upper_jensen_cut_at_height_l Z hω oγ upperLevel κlim κY
  obtain_dep ⟨Vκ, absolute⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z κlim.1
  have bounded := (ja_rank_bound_l Z hω oτ mul cut absolute).1
  have inRank (x : M.Domain) (hx : M.mem x W) :=
    js_cover_upper_rank_contains_ambient_members_l Z upperTrans layer rank absolute
      x (upperTrans W WY x hx) (bounded x hx)
  obtain ⟨anchor, _⟩ := js_cover_upper_rank_numbering_of_original_quotient_l Z upper oldUpper
    height strategy upperRow upperModel upperTrans system quotient collapse clean values legs
    ordinal levelBelow sizeBelow fixed layer rank enumMem enum onto
  obtain_dep ⟨i, f, E, F, hi, incoming, predRow, fix, topCut, oldCut⟩ :=
    js_cover_upper_rank_predicate_readback_of_original_prefixes_l Z upper oldUpper
      height strategy upperRow upperModel upperTrans layer rank anchor upperMark
  have agree (x : M.Domain) (hx : M.mem x W) : M.mem x A' ↔ M.mem x E := by
    have h := inRank x hx
    have equivalence := ((ra_cut_iff_l.mp topCut) x).symm.trans ((ra_cut_iff_l.mp oldCut) x)
    exact ⟨fun marked => (equivalence.mp ⟨h, marked⟩).2,
      fun marked => (equivalence.mpr ⟨h, marked⟩).2⟩
  obtain_dep ⟨T, trace⟩ := ra_cut_exists_l (ZF.modelsKP Z) A' W
  exact ⟨τ, W, i, f, E, T, τγ, WY, cutHeight, cut, ja_value_congr_l (ZF.models_kpi_l Z) oτ cut agree,
    hi, incoming, predRow, fun x hx => fix x (inRank x hx), trace,
    ra_cut_iff_l.mpr fun x => ((ra_cut_iff_l.mp trace) x).trans
      (and_congr_right fun hx => agree x hx)⟩

/-- 若比较因子的像含有 κ 以下的序数，则整个高度 κ 的真初段逐点固定。
    宏索引等于 κ 时，对每个真初层应用同一因子，再取 Jensen 极限并。 -/
private theoremₛ js_cover_upper_common_jensen_cut_l
    {ω X A β c P Y A' γ d S j κ τ W : M.Domain}
    (hw : M.IsOmega ω) (oβ : M.IsOrdinal β) (oγ : M.IsOrdinal γ)
    (lowerLevel : Ja_value_d A β X) (upperLevel : Ja_value_d A' γ Y)
    (source : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A P) (target : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y A' S)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c P d S j source.1 target.1)
    (lim : M.IsLimitOrdinal κ) (τγ : M.mem τ γ)
    (cut : Ja_value_d A' τ W) (height : Ra_height_d κ W)
    (cover : ∀ x, M.mem x κ → ∃ y, Rd_entry_d y x j) :
    Ja_value_d A τ W ∧ ∀ x, M.mem x W → Rd_entry_d x x j := by
  have oτ := oγ.mem τγ
  have τSub : M.MemberSubset τ κ := fun x hx =>
    (height x).mpr ⟨ja_value_ordinals_l (ZF.models_kpi_l Z) oτ cut x hx, oτ.mem hx⟩
  have positive {D i L x : M.Domain} (level : Ja_value_d D i L) (hx : M.mem x L) :
      ∃ z, M.mem z i :=
    Classical.byContradiction fun empty => ja_zero_l (ZF.models_kpi_l Z) (fun z hz => empty ⟨z, hz⟩) level x hx
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oτ lim.1 with equal | before | after
  · have τlim : M.IsLimitOrdinal τ := equal.symm ▸ lim
    have earlier {i L : M.Domain} (hi : M.mem i τ) (pos : ∃ t, M.mem t i)
        (level : Ja_value_d A' i L) :
        Ja_value_d A i L ∧ ∀ x, M.mem x L → Rd_entry_d x x j := by
      have iγ : M.mem i γ := oγ.transitive τ τγ i hi
      obtain_dep ⟨shared, _, fixed, _⟩ := map.fixed_initial_layer_l Z hw oβ oγ lowerLevel upperLevel
        source target iγ pos level (fun x ox hx => cover x (hx.elim
          (fun hxL => (height x).mpr
            ⟨ja_value_mono_l (ZF.models_kpi_l Z) (oτ.transitive i hi) level cut x hxL, ox⟩)
          (fun eq => eq.symm ▸ τSub i hi)))
      exact ⟨shared, fixed⟩
    obtain_dep ⟨L, lowerCut⟩ := ja_value_exists_l (ZF.models_kpi_l Z) A τ
    have read (x : M.Domain) (hx : M.mem x W) : M.mem x L ∧ Rd_entry_d x x j := by
      obtain_dep ⟨i, hi, V, level, hxV⟩ := (ja_limit_l (ZF.models_kpi_l Z) τlim cut x).mp hx
      have shared := earlier hi (positive level hxV) level
      exact ⟨(ja_limit_l (ZF.models_kpi_l Z) τlim lowerCut x).mpr ⟨i, hi, V, shared.1, hxV⟩,
        shared.2 x hxV⟩
    have same : W = L := Z.1.eq_of_same_members W L fun x => by
      refine ⟨fun hx => (read x hx).1, ?_⟩
      intro hx
      obtain_dep ⟨i, hi, V, level, hxV⟩ := (ja_limit_l (ZF.models_kpi_l Z) τlim lowerCut x).mp hx
      obtain_dep ⟨V', level'⟩ := ja_value_exists_l (ZF.models_kpi_l Z) A' i
      have shared := earlier hi (positive level hxV) level'
      have eq := ja_value_unique_l (ZF.models_kpi_l Z) level shared.1
      exact (ja_limit_l (ZF.models_kpi_l Z) τlim cut x).mpr ⟨i, hi, V', level', eq ▸ hxV⟩
    exact ⟨same.symm ▸ lowerCut, fun x hx => (read x hx).2⟩
  · obtain_dep ⟨x, hx⟩ := lim.2.1
    have nonempty := (height x).mp hx
    obtain_dep ⟨shared, _, fixed, _⟩ := map.fixed_initial_layer_l Z hw oβ oγ lowerLevel upperLevel
      source target τγ (positive cut nonempty.1) cut (fun y oy hy =>
        cover y (hy.elim (fun h => (height y).mpr ⟨h, oy⟩) (fun eq => eq.symm ▸ before)))
    exact ⟨shared, fixed⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (τSub κ after)).elim

/-- 由原上侧入腿取得 κ 以下序数的代表，再通过下侧原标签商和坍塌读入比较因子。
    同一因子固定公共 Jensen 截口，并逐值读回该截口的原阶段与商条目。 -/
theoremₛ js_cover_upper_jensen_cut_of_original_factor_l
    {ω a t δ b X A β c P Y A' γ d S j κ B J U p H R q C V h r : M.Domain}
    {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w)
    (oβ : M.IsOrdinal β) (oγ : M.IsOrdinal γ)
    (lowerLevel : Ja_value_d A β X) (upperLevel : Ja_value_d A' γ Y)
    (source : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A P) (target : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y A' S)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c P d S j source.1 target.1)
    (lim : M.IsLimitOrdinal κ) (κY : M.mem κ Y)
    (system : It_system_d B J (old 2) (old 3) U p H R)
    (quotient : Di_limit_d U p H R q C V) (collapse : Wc_iso_d C V X h)
    (clean : ∀ i, M.mem i B → Js_phalanx_limit_index_d a b (old 1) (old 9) i)
    (upperValues : Fn0_d U Y r)
    (upperLegs : ∀ i, M.mem i B → ∃ f, It_map_d (w 3) i δ f)
    (projects : ∀ i f, M.mem i B → It_map_d (w 3) i δ f → It_project_d r i f)
    (factorValues : ∀ u k x y, Rd_entry_d u k q → Rd_entry_d k x h →
      Rd_entry_d u y r → Rd_entry_d x y j)
    (originalOrdinals : ∀ x, M.mem x κ → ∃ i f z, M.mem i B ∧
      It_map_d (w 3) i δ f ∧ Rd_entry_d z x f) :
    ∃ τ W T, M.mem τ γ ∧ M.mem W Y ∧ M.MemberSubset W X ∧ Ra_height_d κ W ∧
      Ja_value_d A' τ W ∧ Ja_value_d A τ W ∧ Ra_cut_d A' W T ∧ Ra_cut_d A W T ∧
      ∀ x, M.mem x W → Rd_entry_d x x j ∧ ∃ i f z u k,
        M.mem i B ∧ Js_phalanx_limit_index_d a b (old 1) (old 9) i ∧
        Ep_at_d (old 2) i z ∧ It_map_d (w 3) i δ f ∧ Rd_entry_d z x f ∧ KPair_d M u i z ∧
        Rd_entry_d u k q ∧ Rd_entry_d k x h := by
  obtain_dep ⟨τ, W, _, _, τγ, WY, cut, height⟩ :=
    js_cover_upper_jensen_cut_at_height_l Z upper.maps.omega oγ upperLevel lim κY
  have cover (y : M.Domain) (hy : M.mem y κ) : ∃ x, Rd_entry_d x y j := by
    obtain_dep ⟨i, f, z, hi, hf, zy⟩ := originalOrdinals y hy
    obtain_dep ⟨u, _, uy⟩ := ((projects i f hi hf).2 z y).mp zy
    obtain_dep ⟨k, hk, uk⟩ := quotient.projection.2.1 u (upperValues.bound_l uy).1
    obtain_dep ⟨x, _, kx⟩ := collapse.function.2.1 k hk
    exact ⟨x, factorValues u k x y uk kx uy⟩
  obtain ⟨common, fixed⟩ := js_cover_upper_common_jensen_cut_l Z upper.maps.omega oβ oγ lowerLevel
    upperLevel source target map lim τγ cut height cover
  have inLower (x : M.Domain) (hx : M.mem x W) : M.mem x X :=
    map.inject.1.input_mem_of_pairMember (fixed x hx)
  obtain_dep ⟨T, trace⟩ := ra_cut_exists_l (ZF.modelsKP Z) A' W
  have sameTrace : Ra_cut_d A W T := ra_cut_iff_l.mpr fun x =>
    ((ra_cut_iff_l.mp trace) x).trans (and_congr_right fun hx =>
      ((map.s0_l (kp_pair_l (ZF.modelsKP Z))).pred_l (ZF.modelsKP Z) source target (fixed x hx)).symm)
  refine ⟨τ, W, T, τγ, WY, inLower, height, cut, common, trace, sameTrace, ?_⟩
  intro x hx
  have xx := fixed x hx
  obtain_dep ⟨k, hk, kx⟩ := collapse.onto x (inLower x hx)
  obtain_dep ⟨u, uk⟩ := (quotient.range k).mp hk
  have hu := (quotient.projection.bound_l uk).1
  obtain_dep ⟨i, z, hi, tag, stage⟩ := (system.tags.nodes u).mp hu
  obtain_dep ⟨f, hf⟩ := upperLegs i hi
  obtain_dep ⟨y, _, uy⟩ := upperValues.2.1 u hu
  have eq := map.inject.1.1.2 x y x (factorValues u k x y uk kx uy) xx
  exact ⟨xx, i, f, z, u, k, hi, clean i hi, stage, hf,
    ((projects i f hi hf).2 z x).mpr ⟨u, tag, eq ▸ uy⟩, tag, uk, kx⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
