import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.CoverLeastWitnessUpperCutOriginalRepresentatives
import Conjectures.YesMetaSetTheory.JensenSteelGeneratedFinitaryHullImage.PhalanxExchangeTailFixed

/-! # 断言 5.4 的上侧原极限代表与固定序数 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ js_cover_upper_time_bound_l
    {δ l r : M.Domain} (ordinal : M.IsOrdinal δ) (hl : M.mem l δ) (hr : M.mem r δ) :
    ∃ k, M.mem k δ ∧ (l = k ∨ M.mem l k) ∧ (r = k ∨ M.mem r k) := by
  rcases ordinal.compare_eq_l Z.1 hl hr with eq | lr | rl
  · exact ⟨r, hr, Or.inl eq, Or.inl rfl⟩
  · exact ⟨r, hr, Or.inr lr, Or.inl rfl⟩
  · exact ⟨l, hl, Or.inl rfl, Or.inr rl⟩

/-- 原极限代表可以在任意指定原节点之后的清洁腿上读取。利用第一条
    原入腿避开根与下降，从原映射表取得中间箭头并保留实际像。 -/
private theoremₛ js_cover_upper_tail_representative_after_l
    {ω a t δ B d Y S h y : M.Domain} {w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w)
    (limit : M.IsLimitOrdinal δ) (hδ : M.mem h δ)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j)
    (legs : ∀ i, M.mem i B → ∃ f, It_map_d (w 3) i δ f)
    (row : Rd_entry_d δ d (w 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (coverage : It_limit_d (w 1) (w 2) (w 3) δ) (hy : M.mem y Y) :
    ∃ j f z e X P, M.mem j B ∧ M.mem h j ∧ It_map_d (w 3) j δ f ∧
      Rd_entry_d j e (w 2) ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) e X P ∧ M.TransitiveSet X ∧ Rd_entry_d z y f := by
  obtain_dep ⟨i, hi, iTop, g, hg, x, xy⟩ := coverage d Y S row target.1.1 y hy
  obtain_dep ⟨k, hk, ik, hk'⟩ := js_cover_upper_time_bound_l Z limit.1 hi hδ
  obtain_dep ⟨j, hj, kj⟩ := cofinal k hk
  obtain_dep ⟨f, hf⟩ := legs j hj
  have jTop := upper.tree.map_order j δ f hf
  have jIn := (upper.tree.order.bound j δ jTop).1
  have oj := upper.tree.order.ordinal.mem jIn
  have ij : M.mem i j := ik.elim (fun eq => eq.symm ▸ kj) (oj.transitive k kj i)
  have hj' : M.mem h j := hk'.elim (fun eq => eq.symm ▸ kj) (oj.transitive k kj h)
  have edge : Rd_entry_d i j (w 1) := by
    rcases upper.tree.order.chain i j δ iTop jTop with forward | reverse
    · exact forward
    · rcases upper.tree.order.forward j i reverse with eq | ji
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ ij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem hi).transitive j ji i ij)).elim
  obtain_dep ⟨m, hm⟩ := upper.maps.available i j edge (by
    intro s is sj different blocked
    have sTop := upper.tree.order.trans s j δ sj jTop
    rcases blocked with root | root | drop
    · exact different (upper.tree.map_root i δ g s hg (Or.inl root) is sTop).symm
    · exact different (upper.tree.map_root i δ g s hg (Or.inr root) is sTop).symm
    · exact different (upper.tree.map_drop i δ g s hg drop is sTop))
  obtain_dep ⟨c, ic⟩ := (upper.tree.model_domain i).mp (upper.tree.order.bound i δ iTop).1
  obtain_dep ⟨e, je⟩ := (upper.tree.model_domain j).mp jIn
  obtain_dep ⟨U, R, source, _⟩ := upper.literal i c ic
  obtain_dep ⟨X, P, middle, trans⟩ := upper.literal j e je
  have incoming := (upper.maps.typed i δ g c U R d Y S hg ic row source.1 target.1).1.1
  have step := (upper.maps.typed i j m c U R e X P hm ic je source.1 middle.1).1.1
  have last := (upper.maps.typed j δ f e X P d Y S hf je row middle.1 target.1).1.1
  obtain_dep ⟨z, hz, xz⟩ := step.2.2 x (incoming.input_mem_of_pairMember xy)
  obtain_dep ⟨v, _, zv⟩ := last.2.2 z hz
  have eq := incoming.1.2 x v y (upper.maps.commute i j δ m f g hm hf hg x z v xz zv) xy
  exact ⟨j, f, z, e, X, P, hj, hj', hf, je, middle, trans, eq ▸ zv⟩

/-- 指定旧交换行的交换序数覆盖 `x` 时，可在其之后取得对 `x` 的实际
    固定代表。先反射原像的序数性并取得原像不超过 `x`。只对原像的后继
    初段应用尾段固定性，随后由原图的单值性识别原像和 `x`。 -/
theoremₛ js_cover_upper_fixed_ordinal_of_original_exchange_l
    {ω a t c₀ δ d Y S B h ν x : M.Domain} {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w)
    (normal : It_tree_d Z ω c₀ (w 0) (w 1) (w 2) (w 3) (w 4))
    (restriction : Js_cover_tree_restriction_d old w) (length : old 0 = δ)
    (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ) (aδ : M.mem a δ)
    (first : Js_first_exchange_d (w 1) (w 4) (w 7))
    (exchange : Rd_entry_d h ν (old 7)) (oν : M.IsOrdinal ν) (xν : M.mem x ν)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j)
    (legs : ∀ i, M.mem i B → ∃ f, It_map_d (w 3) i δ f)
    (row : Rd_entry_d δ d (w 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (trans : M.TransitiveSet Y) (xY : M.mem x Y) :
    ∃ i f, M.mem i B ∧ M.mem h i ∧ It_map_d (w 3) i δ f ∧
      Rd_entry_d x x f ∧ ∀ y, M.mem y x → Rd_entry_d y y f := by
  have original := (restriction.tables.nu h ν).mp exchange
  obtain_dep ⟨nextIndex, nextInOld, step⟩ := original.1
  have hδ : M.mem h δ := limit.1.transitive nextIndex (length ▸ nextInOld) h step.predecessor_mem
  obtain_dep ⟨k, hk, hk', ak⟩ := js_cover_upper_time_bound_l Z limit.1 hδ aδ
  obtain_dep ⟨i, f, z, e, X, P, hi, ki, hf, ie, stage, trX, zx⟩ :=
    js_cover_upper_tail_representative_after_l Z upper limit hk cofinal legs row target
      (normal.limits δ δw limit) xY
  have oi := upper.tree.order.ordinal.mem (upper.tree.order.bound i δ
    (upper.tree.map_order i δ f hf)).1
  have before : M.mem h i := hk'.elim (fun eq => eq.symm ▸ ki) (oi.transitive k ki h)
  have ai : M.mem a i := ak.elim (fun eq => eq.symm ▸ ki) (oi.transitive k ki a)
  have leg := upper.maps.typed i δ f e X P d Y S hf ie row stage.1 target.1
  let ρ : Env M 1 := ⟨fun _ => z, fun _ => z⟩
  let η : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z upper.maps.omega trX trans stage target leg
    (KP.ord0_m (.newest : Term 1)) (by simp -implicitDefEqProofs)
    (KP.ord0_delta_l _) ρ η (fun _ => zx)
  have oz : M.IsOrdinal z := (KP.ord0_sat_l (ZF.modelsKP Z) ρ .newest).mp
    (transfer.mpr ((KP.ord0_sat_l (ZF.modelsKP Z) η .newest).mpr (oν.mem xν)))
  have sub := leg.ordinal_le_l Z upper.maps.omega trX trans stage target zx oz
  have zν : M.mem z ν := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oz (oν.mem xν) with eq | below | above
    · exact eq.symm ▸ xν
    · exact oν.transitive x xν z below
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) x (sub x above)).elim
  obtain_dep ⟨σ, oσ, successor⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oz
  have below : M.MemberSubset σ ν := fun t ht => ((successor t).mp ht).elim
    (oν.transitive z zν t) (fun eq => (Z.1.eq_of_same_members t z eq).symm ▸ zν)
  have zX := leg.1.1.input_mem_of_pairMember zx
  have low : M.MemberSubset σ X := fun t ht => ((successor t).mp ht).elim
    (trX z zX t) (fun eq => (Z.1.eq_of_same_members t z eq).symm ▸ zX)
  have fixed := js_phalanx_exchange_tail_fixed_l Z upper.tree upper.maps
    (fun j s hs _ step => normal.steps j s hs step)
    (fun s hs _ lim => normal.limits s hs lim) normal.sources upper.literal
    first original.2 before (Or.inr ai) oν oσ below ie stage low δ f hf
  have zz := fixed z successor.predecessor_mem
  have eq := (leg.1.1.1.2 z x z zx zz).symm
  refine ⟨i, f, hi, before, hf, eq ▸ zz, ?_⟩
  intro y hy
  exact fixed y ((successor y).mpr (Or.inl (eq.symm ▸ hy)))

/-- 同一条上侧原腿固定指定序数初段时，实际前缀谓词在此初段上的截面
    从原图读回。 -/
theoremₛ js_cover_upper_ordinal_trace_of_original_exchange_l
    {ω a t c₀ δ d Y S B b h ν x A : M.Domain} {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w)
    (normal : It_tree_d Z ω c₀ (w 0) (w 1) (w 2) (w 3) (w 4))
    (restriction : Js_cover_tree_restriction_d old w) (length : old 0 = δ)
    (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ) (aδ : M.mem a δ)
    (first : Js_first_exchange_d (w 1) (w 4) (w 7))
    (exchange : Rd_entry_d h ν (old 7)) (oν : M.IsOrdinal ν) (xν : M.mem x ν)
    (strategy : It_branch_d δ (old 1) b)
    (clean : ∀ i, M.mem i B → Js_phalanx_limit_index_d a b (old 1) (old 9) i)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ M.mem i j)
    (legs : ∀ i, M.mem i B → ∃ f, It_map_d (w 3) i δ f)
    (row : Rd_entry_d δ d (w 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (trans : M.TransitiveSet Y) (xY : M.mem x Y)
    (mark : ∀ i f y z, M.mem i B → It_map_d (w 3) i δ f → Rd_entry_d y z f →
      (Js_cover_stage_mark_d (w 10) i y ↔ M.mem z A)) :
    ∃ i f E σ C, M.mem i B ∧ M.mem h i ∧ It_map_d (w 3) i δ f ∧
      Rd_entry_d i E (old 10) ∧ M.SuccessorOf σ x ∧
      (∀ y, M.mem y σ → Rd_entry_d y y f) ∧ Ra_cut_d A σ C ∧ Ra_cut_d E σ C := by
  obtain_dep ⟨i, f, hi, before, hf, xx, stays⟩ := js_cover_upper_fixed_ordinal_of_original_exchange_l Z
    upper normal restriction length δw limit aδ first exchange oν xν cofinal legs row target trans xY
  have order := upper.tree.map_order i δ f hf
  obtain_dep ⟨E, pred⟩ := (upper.predicates.2.2 i).mp (upper.tree.order.bound i δ order).1
  have originalPred := (restriction.predicates i E).mpr
    ⟨length.symm ▸ strategy.subset i (clean i hi).1, pred⟩
  obtain_dep ⟨σ, _, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (oν.mem xν)
  have fixed (y : M.Domain) (hy : M.mem y σ) : Rd_entry_d y y f :=
    ((next y).mp hy).elim (stays y) (fun eq => (Z.1.eq_of_same_members y x eq).symm ▸ xx)
  have read (y : M.Domain) : Js_cover_stage_mark_d (w 10) i y ↔ M.mem y E := by
    constructor
    · rintro ⟨F, Frow, member⟩
      exact upper.predicates.2.1.2 i F E Frow pred ▸ member
    · intro member
      exact ⟨E, pred, member⟩
  have agree (y : M.Domain) (hy : M.mem y σ) : M.mem y A ↔ M.mem y E :=
    (mark i f y y hi hf (fixed y hy)).symm.trans (read y)
  obtain_dep ⟨C, trace⟩ := ra_cut_exists_l (ZF.modelsKP Z) A σ
  exact ⟨i, f, E, σ, C, hi, before, hf, originalPred, next, fixed, trace,
    ra_cut_iff_l.mpr fun y => ((ra_cut_iff_l.mp trace) y).trans (and_congr_right fun hy => agree y hy)⟩

/-- 实际上侧树的极限条目产生比较因子所需的原序数代表。正好把 `κ`
    以下的序数送给共同 Jensen 截口和原商回读。 -/
theoremₛ js_cover_upper_jensen_cut_of_actual_ordinal_legs_l
    {ω a t c₀ δ b X A β c P Y A' γ d S j κ B J U p H R q C V h r : M.Domain}
    {old w : Fin 11 → M.Domain}
    (upper : Js_cover_tree_row_d Z ω a t w)
    (normal : It_tree_core_d Z ω c₀ (w 0) (w 1) (w 2) (w 3) (w 4))
    (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (row : Rd_entry_d δ d (w 2)) (upperModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (cofinal : ∀ i, M.mem i δ → ∃ k, M.mem k B ∧ M.mem i k)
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
      Rd_entry_d u y r → Rd_entry_d x y j) :
    ∃ τ W T, M.mem τ γ ∧ M.mem W Y ∧ M.MemberSubset W X ∧ Ra_height_d κ W ∧
      Ja_value_d A' τ W ∧ Ja_value_d A τ W ∧ Ra_cut_d A' W T ∧ Ra_cut_d A W T ∧
      ∀ x, M.mem x W → Rd_entry_d x x j ∧ ∃ i f z u k,
        M.mem i B ∧ Js_phalanx_limit_index_d a b (old 1) (old 9) i ∧
        Ep_at_d (old 2) i z ∧ It_map_d (w 3) i δ f ∧ Rd_entry_d z x f ∧ KPair_d M u i z ∧
        Rd_entry_d u k q ∧ Rd_entry_d k x h := by
  have trans := ja_value_trans_l (ZF.models_kpi_l Z) upperLevel
  obtain_dep ⟨start, hStart⟩ := limit.2.1
  have originals (x : M.Domain) (hx : M.mem x κ) : ∃ i f z, M.mem i B ∧
      It_map_d (w 3) i δ f ∧ Rd_entry_d z x f := by
    obtain_dep ⟨i, f, z, e, X₀, P₀, hi, _, hf, _, _, _, zx⟩ :=
      js_cover_upper_tail_representative_after_l Z upper limit hStart cofinal upperLegs row
        upperModel (normal.limits δ δw limit) (trans κ κY x hx)
    exact ⟨i, f, z, hi, hf, zx⟩
  exact js_cover_upper_jensen_cut_of_original_factor_l Z upper oβ oγ lowerLevel upperLevel
    source target map lim κY system quotient collapse clean upperValues upperLegs projects
    factorValues originals

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
