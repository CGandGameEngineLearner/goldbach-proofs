import Conjectures.YesMetaSetTheory.SharpMomegaIscSigmaOne.ActiveIscSigmaOne
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 原主动短因子的有限见证闭性

较大短商的见证块先进入原常值图的同一个窗。把整块存在式编成
只有该窗一个无界见证的主动查询，再用原短因子反射。原来的较小商
见证经同一因子得到位于其值域内的较大商见证，包括每个坐标的原边。
-/

namespace YesMetaZFC.SetTheory.InnerModel

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

private def momega_isc_block_rename :
    {n d : Nat} → (Fin n → Fin d) → MomegaIscBounded n → MomegaIscBounded d
  | _, _, f, .pure p bp cp =>
    .pure (p.rename f) (bp.rename_l f) ((Definitional.Formula.freeClosed_rename f p).mpr cp)
  | _, _, f, .active a g ζ => .active (f a) (f g) (f ζ)
  | _, _, f, .neg p => .neg (momega_isc_block_rename f p)
  | _, _, f, .conj p q => .conj (momega_isc_block_rename f p) (momega_isc_block_rename f q)
  | _, _, f, .disj p q => .disj (momega_isc_block_rename f p) (momega_isc_block_rename f q)
  | _, _, f, .all s p => .all (f s) (momega_isc_block_rename (BoundEmbedding.lift f) p)
  | _, _, f, .some s p => .some (f s) (momega_isc_block_rename (BoundEmbedding.lift f) p)

private theoremₛ momega_isc_block_rename_sat_l (atom : M.Domain → M.Domain → M.Domain → Prop)
    {n} (p : MomegaIscBounded n) :
    ∀ {d} (f : Fin n → Fin d) (ρ : Env M d),
      (momega_isc_block_rename f p).sat atom ρ ↔ p.sat atom (ρ.reindex f) := by
  induction p with
  | pure p _ _ =>
    intro d f ρ
    exact Formula.satisfies_rename ρ f p
  | active _ _ _ =>
    intro d f ρ
    exact Iff.rfl
  | neg p ih =>
    intro d f ρ
    exact not_congr (ih f ρ)
  | conj p q ih jh =>
    intro d f ρ
    exact and_congr (ih f ρ) (jh f ρ)
  | disj p q ih jh =>
    intro d f ρ
    exact or_congr (ih f ρ) (jh f ρ)
  | all s p ih =>
    intro d f ρ
    exact forall_congr' fun x => imp_congr Iff.rfl (by
      rw [← Env.reindex_push_lift ρ x f]
      exact ih (BoundEmbedding.lift f) (ρ.push x))
  | some s p ih =>
    intro d f ρ
    exact exists_congr fun x => and_congr Iff.rfl (by
      rw [← Env.reindex_push_lift ρ x f]
      exact ih (BoundEmbedding.lift f) (ρ.push x))

private def momega_isc_window_slot (n : Nat) :
    (m : Nat) → Fin (n + m) → Fin ((n + 1) + m)
  | 0 => Fin.succ
  | m + 1 => BoundEmbedding.lift (momega_isc_window_slot n m)

private theoremₛ momega_isc_window_slot_read_l {n} (ρ : Env M n) (U : M.Domain) :
    ∀ m (v : Fin m → M.Domain),
      (rt_push_d (ρ.push U) m v).reindex (momega_isc_window_slot n m) = rt_push_d ρ m v := by
  intro m
  induction m with
  | zero =>
    intro v
    rfl
  | succ m ih =>
    intro v
    change ((rt_push_d (ρ.push U) m (fun j => v j.succ)).push (v 0)).reindex
      (BoundEmbedding.lift (momega_isc_window_slot n m)) =
        (rt_push_d ρ m (fun j => v j.succ)).push (v 0)
    rw [Env.reindex_push_lift, ih]

private def momega_isc_some_in {n} (r : Fin n) :
    (m : Nat) → MomegaIscBounded (n + m) → MomegaIscBounded n
  | 0, p => p
  | m + 1, p => momega_isc_some_in r m (.some ⟨m + r.val, by omega⟩ p)

private theoremₛ momega_isc_some_in_sat_l
    (atom : M.Domain → M.Domain → M.Domain → Prop) {n} (ρ : Env M n) (r : Fin n) :
    ∀ m (p : MomegaIscBounded (n + m)),
      (momega_isc_some_in r m p).sat atom ρ ↔
      ∃ v : Fin m → M.Domain, (∀ j, M.mem (v j) (ρ.bound r)) ∧ p.sat atom (rt_push_d ρ m v) := by
  intro m
  induction m with
  | zero =>
    intro p
    exact ⟨fun h => ⟨Fin.elim0, fun j => Fin.elim0 j, h⟩, fun ⟨_, _, h⟩ => h⟩
  | succ m ih =>
    intro p
    rw [momega_isc_some_in, ih]
    constructor
    · rintro ⟨v, inside, x, hx, sat⟩
      have hx' : M.mem x (ρ.bound r) :=
        (rt_push_old_l ρ v r) ▸ hx
      refine ⟨Fin.cases x v, Fin.cases hx' inside, ?_⟩
      simpa only [rt_push_d, Fin.cases_zero, Fin.cases_succ] using sat
    · rintro ⟨v, inside, sat⟩
      exact ⟨fun j => v j.succ, fun j => inside j.succ, v 0,
        (rt_push_old_l ρ (fun j => v j.succ) r).symm ▸ inside 0, sat⟩

private def momega_isc_window_query {n m} (p : MomegaIscBounded (n + m)) : MomegaIscBounded (n + 1) :=
  momega_isc_some_in 0 m (momega_isc_block_rename (momega_isc_window_slot n m) p)

private theoremₛ momega_isc_window_query_sat_l
    (atom : M.Domain → M.Domain → M.Domain → Prop) {n m}
    (p : MomegaIscBounded (n + m)) (ρ : Env M n) (U : M.Domain) :
    (momega_isc_window_query p).sat atom (ρ.push U) ↔
    ∃ v : Fin m → M.Domain, (∀ j, M.mem (v j) U) ∧ p.sat atom (rt_push_d ρ m v) := by
  refine (momega_isc_some_in_sat_l atom (ρ.push U) 0 m
    (momega_isc_block_rename (momega_isc_window_slot n m) p)).trans (exists_congr fun v => ?_)
  refine and_congr Iff.rfl ((momega_isc_block_rename_sat_l atom p
    (momega_isc_window_slot n m) (rt_push_d (ρ.push U) m v)).trans ?_)
  rw [momega_isc_window_slot_read_l]

private theoremₛ momega_isc_witness_block_edges_l {n} {e : M.Domain} {ρ₀ ρ₁ : Env M n}
    (images : ∀ j, Rd_entry_d (ρ₀.bound j) (ρ₁.bound j) e) :
    ∀ {m} (v₀ v₁ : Fin m → M.Domain), (∀ j, Rd_entry_d (v₀ j) (v₁ j) e) →
      ∀ j, Rd_entry_d ((rt_push_d ρ₀ m v₀).bound j) ((rt_push_d ρ₁ m v₁).bound j) e := by
  intro m
  induction m with
  | zero =>
    intro _ _ _
    exact images
  | succ m ih =>
    intro v₀ v₁ edges
    exact Fin.cases (edges 0) (ih (fun j => v₀ j.succ) (fun j => v₁ j.succ) (fun j => edges j.succ))

variable (ZC : M.Models ZFC)

private theoremₛ momega_isc_factor_bounded_value_l
    {E α ω κ K X R L F ξ η G H κ₀ κ₁ ξ₀ ξ₁ G₀ H₁ : M.Domain}
    {J₀ O₀ P₀ D₀ v₀ T₀ V₀ q₀ b₀ c₀ C₀ W₀ d₀ N₀ S₀ i₀ h₀ : M.Domain}
    {J₁ O₁ P₁ D₁ v₁ T₁ V₁ q₁ b₁ c₁ C₁ W₁ d₁ N₁ S₁ i₁ h₁ e : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K X R) (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ L X F)
    (oξ : M.IsOrdinal ξ) (sub : M.MemberSubset ξ η) (endBound : M.MemberSubset η L)
    (cut₀ : Momega_support_cut_d ω ξ F G) (cut₁ : Momega_support_cut_d ω η F H)
    (system₀ : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ξ X R G J₀ O₀ P₀ D₀ v₀ T₀ V₀)
    (system₁ : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ η X R H J₁ O₁ P₁ D₁ v₁ T₁ V₁)
    (limit₀ : Di_limit_d D₀ v₀ T₀ V₀ q₀ C₀ W₀) (limit₁ : Di_limit_d D₁ v₁ T₁ V₁ q₁ C₁ W₁)
    (model₀ : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₀ C₀ W₀) (model₁ : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₁ C₁ W₁)
    (well₀ : Wf_rel_d C₀ W₀) (well₁ : Wf_rel_d C₁ W₁)
    (tn₀ : M.TransitiveSet N₀) (tn₁ : M.TransitiveSet N₁)
    (mx₀ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b₀ X R) (mx₁ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b₁ X R)
    (mn₀ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d₀ N₀ S₀) (mn₁ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d₁ N₁ S₁)
    (map₀ : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b₀ d₀ X N₀ i₀) (map₁ : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b₁ d₁ X N₁ i₁)
    (real₀ : Ep_realizer_d (ZFC.models_zf_l ZC) ω X q₀ b₀ c₀ C₀ W₀ d₀ N₀ i₀)
    (real₁ : Ep_realizer_d (ZFC.models_zf_l ZC) ω X q₁ b₁ c₁ C₁ W₁ d₁ N₁ i₁)
    (wc₀ : Wc_graph_d C₀ W₀ h₀) (bij₀ : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) h₀ C₀ N₀)
    (wc₁ : Wc_graph_d C₁ W₁ h₁) (bij₁ : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) h₁ C₁ N₁)
    (factor : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e N₀ N₁)
    (represent : ∀ x y, Rd_entry_d x y e ↔ ∃ a f A B,
      Ep_repr_d q₀ a f A ∧ Ep_repr_d q₁ a f B ∧ Rd_entry_d A x h₀ ∧ Rd_entry_d B y h₁)
    (k₀ : Rd_entry_d κ κ₀ i₀) (k₁ : Rd_entry_d κ κ₁ i₁)
    (x₀ : Rd_entry_d ξ ξ₀ i₀) (x₁ : Rd_entry_d ξ ξ₁ i₁)
    (g₀ : Rd_entry_d G G₀ i₀) (g₁ : Rd_entry_d H H₁ i₁)
    {n} (p : MomegaIscBounded n) (ρ₀ ρ₁ : Env M n)
    (images : ∀ j, Rd_entry_d (ρ₀.bound j) (ρ₁.bound j) e) :
    p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₀ ξ₀ N₀ G₀ B g ζ) ρ₀ ↔
    p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₁ ξ₁ N₁ H₁ B g ζ) ρ₁ := by
  have family₀ := cut₀.source_family_l (ZFC.models_zf_l ZC) family (fun j hj => endBound j (sub j hj))
  have hX := map₁.1.1.input_mem_of_pairMember g₁
  obtain_dep ⟨H₀, hN₀, h₀Image⟩ := map₀.1.1.2.2 H hX
  let values : Fin (n + 2) → M.Domain := Fin.cases G₀ (Fin.cases H₀ ρ₀.bound)
  have inside : ∀ j, M.mem (values j) N₀ :=
    Fin.cases (map₀.1.1.output_mem_of_pairMember g₀)
      (Fin.cases hN₀ (fun j => factor.1.input_mem_of_pairMember (images j)))
  obtain_dep ⟨U, uX, tr, cover⟩ :=
    momega_isc_finite_value_enclosure_l (ZFC.models_zf_l ZC) oa level source family₀ system₀ limit₀ real₀ values inside
  obtain_dep ⟨U₀, _, u₀⟩ := map₀.1.1.2.2 U uX
  obtain_dep ⟨U₁, _, u₁⟩ := map₁.1.1.2.2 U uX
  have gU := (map₀.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega mx₀ mn₀ g₀ u₀).mpr (cover U₀ u₀ 0)
  have hU := (map₀.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega mx₀ mn₀ h₀Image u₀).mpr (cover U₀ u₀ 1)
  have left : ∀ j, M.mem (ρ₀.bound j) U₀ := fun j => cover U₀ u₀ j.succ.succ
  let compare (q : MomegaIscBounded n) :=
    momega_isc_factor_bounded_los_l ZC source family coherent oξ sub endBound cut₀ cut₁
      system₀ system₁ limit₀ limit₁ model₀ model₁ well₀ well₁ tn₀ tn₁ mx₀ mx₁ mn₀ mn₁ map₀ map₁
      real₀ real₁ wc₀ bij₀ wc₁ bij₁ factor represent tr gU hU u₀ u₁ k₀ k₁ x₀ x₁ g₀ g₁ q ρ₀ ρ₁ images
  have right : ∀ j, M.mem (ρ₁.bound j) U₁ :=
    ((compare (.disj p (.neg p))).mp
      ⟨left, Classical.em (p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₀ ξ₀ N₀ G₀ B g ζ) ρ₀)⟩).1
  exact ⟨fun h => ((compare p).mp ⟨left, h⟩).2, fun h => ((compare p).mpr ⟨right, h⟩).2⟩

/-- 对原短因子的任意有限像参数，较大短商中的整个主动 Σ₁ 见证块可重选到
    该因子的实际值域。每一坐标由原图的一条边连接，原矩阵在两侧均为真。 -/
theoremₛ momega_isc_factor_witness_block_l
    {E α ω κ K X R L F ξ η G H κ₀ κ₁ ξ₀ ξ₁ G₀ H₁ : M.Domain}
    {J₀ O₀ P₀ D₀ v₀ T₀ V₀ q₀ b₀ c₀ C₀ W₀ d₀ N₀ S₀ i₀ h₀ : M.Domain}
    {J₁ O₁ P₁ D₁ v₁ T₁ V₁ q₁ b₁ c₁ C₁ W₁ d₁ N₁ S₁ i₁ h₁ e : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K X R) (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ L X F)
    (oξ : M.IsOrdinal ξ) (sub : M.MemberSubset ξ η) (endBound : M.MemberSubset η L)
    (cut₀ : Momega_support_cut_d ω ξ F G) (cut₁ : Momega_support_cut_d ω η F H)
    (system₀ : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ξ X R G J₀ O₀ P₀ D₀ v₀ T₀ V₀)
    (system₁ : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ η X R H J₁ O₁ P₁ D₁ v₁ T₁ V₁)
    (limit₀ : Di_limit_d D₀ v₀ T₀ V₀ q₀ C₀ W₀) (limit₁ : Di_limit_d D₁ v₁ T₁ V₁ q₁ C₁ W₁)
    (model₀ : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₀ C₀ W₀) (model₁ : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c₁ C₁ W₁)
    (well₀ : Wf_rel_d C₀ W₀) (well₁ : Wf_rel_d C₁ W₁)
    (tn₀ : M.TransitiveSet N₀) (tn₁ : M.TransitiveSet N₁)
    (mx₀ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b₀ X R) (mx₁ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b₁ X R)
    (mn₀ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d₀ N₀ S₀) (mn₁ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d₁ N₁ S₁)
    (map₀ : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b₀ d₀ X N₀ i₀) (map₁ : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b₁ d₁ X N₁ i₁)
    (real₀ : Ep_realizer_d (ZFC.models_zf_l ZC) ω X q₀ b₀ c₀ C₀ W₀ d₀ N₀ i₀)
    (real₁ : Ep_realizer_d (ZFC.models_zf_l ZC) ω X q₁ b₁ c₁ C₁ W₁ d₁ N₁ i₁)
    (wc₀ : Wc_graph_d C₀ W₀ h₀) (bij₀ : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) h₀ C₀ N₀)
    (wc₁ : Wc_graph_d C₁ W₁ h₁) (bij₁ : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) h₁ C₁ N₁)
    (factor : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e N₀ N₁)
    (represent : ∀ x y, Rd_entry_d x y e ↔ ∃ a f A B,
      Ep_repr_d q₀ a f A ∧ Ep_repr_d q₁ a f B ∧ Rd_entry_d A x h₀ ∧ Rd_entry_d B y h₁)
    (commute : ∀ x y z, Rd_entry_d x y i₀ → Rd_entry_d x z i₁ → Rd_entry_d y z e)
    (k₀ : Rd_entry_d κ κ₀ i₀) (k₁ : Rd_entry_d κ κ₁ i₁)
    (x₀ : Rd_entry_d ξ ξ₀ i₀) (x₁ : Rd_entry_d ξ ξ₁ i₁)
    (g₀ : Rd_entry_d G G₀ i₀) (g₁ : Rd_entry_d H H₁ i₁)
    {n m} (p : MomegaIscBounded (n + m)) (ρ₀ ρ₁ : Env M n)
    (images : ∀ j, Rd_entry_d (ρ₀.bound j) (ρ₁.bound j) e) :
    (∃ v₁ : Fin m → M.Domain, (∀ j, M.mem (v₁ j) N₁) ∧
      p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₁ ξ₁ N₁ H₁ B g ζ) (rt_push_d ρ₁ m v₁)) ↔
    (∃ v₀ v₁ : Fin m → M.Domain, (∀ j, Rd_entry_d (v₀ j) (v₁ j) e) ∧
      p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₀ ξ₀ N₀ G₀ B g ζ) (rt_push_d ρ₀ m v₀) ∧
      p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₁ ξ₁ N₁ H₁ B g ζ) (rt_push_d ρ₁ m v₁)) := by
  let atom₀ := fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₀ ξ₀ N₀ G₀ B g ζ
  let atom₁ := fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₁ ξ₁ N₁ H₁ B g ζ
  constructor
  · rintro ⟨v₁, h₁N, truth₁⟩
    have family₁ := cut₁.source_family_l (ZFC.models_zf_l ZC) family endBound
    obtain_dep ⟨U, uX, _, cover⟩ :=
      momega_isc_finite_value_enclosure_l (ZFC.models_zf_l ZC) oa level source family₁ system₁ limit₁ real₁ v₁ h₁N
    obtain_dep ⟨U₁, u₁N, edge₁⟩ := map₁.1.1.2.2 U uX
    let q := momega_isc_window_query p
    have reflect := momega_isc_factor_sigma_one_l ZC oa level source family coherent oξ sub endBound
      cut₀ cut₁ system₀ system₁ limit₀ limit₁ model₀ model₁ well₀ well₁ tn₀ tn₁ mx₀ mx₁ mn₀ mn₁ map₀ map₁
      real₀ real₁ wc₀ bij₀ wc₁ bij₁ factor represent commute k₀ k₁ x₀ x₁ g₀ g₁ q ρ₀ ρ₁ images
    have query₁ : q.sat atom₁ (ρ₁.push U₁) :=
      (momega_isc_window_query_sat_l atom₁ p ρ₁ U₁).mpr ⟨v₁, cover U₁ edge₁, truth₁⟩
    obtain ⟨U₀, u₀N, query₀⟩ := reflect.mpr ⟨U₁, u₁N, query₁⟩
    obtain ⟨v₀, h₀U, truth₀⟩ := (momega_isc_window_query_sat_l atom₀ p ρ₀ U₀).mp query₀
    have h₀N := fun j => tn₀ U₀ u₀N (v₀ j) (h₀U j)
    let w : Fin m → M.Domain := fun j => Classical.choose (factor.1.2.2 (v₀ j) (h₀N j))
    have edges : ∀ j, Rd_entry_d (v₀ j) (w j) e := fun j =>
      (Classical.choose_spec (factor.1.2.2 (v₀ j) (h₀N j))).2
    have transfer := momega_isc_factor_bounded_value_l ZC oa level source family coherent oξ sub endBound
      cut₀ cut₁ system₀ system₁ limit₀ limit₁ model₀ model₁ well₀ well₁ tn₀ tn₁ mx₀ mx₁ mn₀ mn₁ map₀ map₁
      real₀ real₁ wc₀ bij₀ wc₁ bij₁ factor represent k₀ k₁ x₀ x₁ g₀ g₁ p
      (rt_push_d ρ₀ m v₀) (rt_push_d ρ₁ m w) (momega_isc_witness_block_edges_l images v₀ w edges)
    exact ⟨v₀, w, edges, truth₀, transfer.mp truth₀⟩
  · rintro ⟨_, v₁, edges, _, truth₁⟩
    exact ⟨v₁, fun j => factor.1.output_mem_of_pairMember (edges j), truth₁⟩

end YesMetaZFC.SetTheory.InnerModel

