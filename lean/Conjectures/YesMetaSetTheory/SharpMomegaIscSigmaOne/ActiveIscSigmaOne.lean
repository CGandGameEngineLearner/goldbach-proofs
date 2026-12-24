import Conjectures.YesMetaSetTheory.SharpMomegaIscSigmaOne.ActiveIscValueEnclosure
import Conjectures.YesMetaSetTheory.SharpMomegaIscSigmaOne.ActiveIscFactorLos

/-! # 原 ISC 因子对主动单槽存在式的搬运

见证可以是原短商的任意元素。先从实际原代表把见证和实参放进同一源内窗的
常值像，再在较大的传递窗中对相同有界矩阵实现这一个存在量词。返回的见证
属于另一侧的实际载体。反射不要求给定目标见证已经在短因子值域内。
-/

namespace YesMetaZFC.SetTheory.InnerModel

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

private def momega_isc_rename :
    {n d : Nat} → (Fin n → Fin d) → MomegaIscBounded n → MomegaIscBounded d
  | _, _, f, .pure p bp cp =>
    .pure (p.rename f) (bp.rename_l f) ((Definitional.Formula.freeClosed_rename f p).mpr cp)
  | _, _, f, .active a g ζ => .active (f a) (f g) (f ζ)
  | _, _, f, .neg p => .neg (momega_isc_rename f p)
  | _, _, f, .conj p q => .conj (momega_isc_rename f p) (momega_isc_rename f q)
  | _, _, f, .disj p q => .disj (momega_isc_rename f p) (momega_isc_rename f q)
  | _, _, f, .all s p => .all (f s) (momega_isc_rename (BoundEmbedding.lift f) p)
  | _, _, f, .some s p => .some (f s) (momega_isc_rename (BoundEmbedding.lift f) p)

private theoremₛ momega_isc_rename_sat_l (atom : M.Domain → M.Domain → M.Domain → Prop)
    {n} (p : MomegaIscBounded n) :
    ∀ {d} (f : Fin n → Fin d) (ρ : Env M d),
      (momega_isc_rename f p).sat atom ρ ↔ p.sat atom (ρ.reindex f) := by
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

private def momega_isc_local_exists_m {n} (p : MomegaIscBounded (n + 1)) : MomegaIscBounded (n + 1) :=
  .some 0 (momega_isc_rename BoundEmbedding.unaryUnderOne p)

private theoremₛ momega_isc_local_exists_sat_l (atom : M.Domain → M.Domain → M.Domain → Prop)
    {n} (p : MomegaIscBounded (n + 1)) (ρ : Env M n) (B : M.Domain) :
    (momega_isc_local_exists_m p).sat atom (ρ.push B) ↔
      ∃ x, M.mem x B ∧ p.sat atom (ρ.push x) := by
  exact exists_congr fun x => and_congr Iff.rfl (by
    rw [← Env.reindex_push_unaryUnderOne ρ B x]
    exact momega_isc_rename_sat_l atom p BoundEmbedding.unaryUnderOne ((ρ.push B).push x))

variable (ZC : M.Models ZFC)

private theoremₛ momega_isc_transfer_window_l
    {ω X N b d R S i U U' : M.Domain} (hw : M.IsOmega ω)
    (tx : M.TransitiveSet X) (tn : M.TransitiveSet N)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d N S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b d X N i)
    (tr : M.TransitiveSet U) (image : Rd_entry_d U U' i) : M.TransitiveSet U' := by
  have read := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw tx tn mx mn map (n := 1) (Formula.isTransitive .newest)
    (Formula.isTransitive_freeClosed _ rfl) (Formula.isTransitive_delta0 _)
    ⟨fun _ => U, fun _ => U⟩ ⟨fun _ => U', fun _ => U'⟩ (fun _ => image)
  simp only [Formula.satisfies_isTransitive_iff] at read
  exact read.mp tr

/-- 原两短商对于任意因子像参数，双向搬运以主动有界公式为矩阵的单槽存在式。 -/
theoremₛ momega_isc_factor_sigma_one_l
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
    {n} (p : MomegaIscBounded (n + 1)) (ρ₀ ρ₁ : Env M n)
    (images : ∀ j, Rd_entry_d (ρ₀.bound j) (ρ₁.bound j) e) :
    (∃ y, M.mem y N₀ ∧
      p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₀ ξ₀ N₀ G₀ B g ζ) (ρ₀.push y)) ↔
    (∃ y, M.mem y N₁ ∧
      p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₁ ξ₁ N₁ H₁ B g ζ) (ρ₁.push y)) := by
  let atom₀ := fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₀ ξ₀ N₀ G₀ B g ζ
  let atom₁ := fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₁ ξ₁ N₁ H₁ B g ζ
  have firstBound : M.MemberSubset ξ L := fun j hj => endBound j (sub j hj)
  have family₀ := cut₀.source_family_l (ZFC.models_zf_l ZC) family firstBound
  have family₁ := cut₁.source_family_l (ZFC.models_zf_l ZC) family endBound
  have gX := map₀.1.1.input_mem_of_pairMember g₀
  have hX := map₁.1.1.input_mem_of_pairMember g₁
  have cl := (ja_value_closed_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) oa level).1
  have replay (U : M.Domain) (uX : M.mem U X) :
      ∃ U₀ U₁, Rd_entry_d U U₀ i₀ ∧ Rd_entry_d U U₁ i₁ ∧
        (((∀ j, M.mem (ρ₀.bound j) U₀) ∧ ∃ y, M.mem y U₀ ∧ p.sat atom₀ (ρ₀.push y)) →
          ∃ y, M.mem y N₁ ∧ p.sat atom₁ (ρ₁.push y)) ∧
        (((∀ j, M.mem (ρ₁.bound j) U₁) ∧ ∃ y, M.mem y U₁ ∧ p.sat atom₁ (ρ₁.push y)) →
          ∃ y, M.mem y N₀ ∧ p.sat atom₀ (ρ₀.push y)) := by
    obtain_dep ⟨V, vX, tv, gV⟩ := ja_transitive_enclosure_l (ZFC.models_zf_l ZC) level gX
    obtain_dep ⟨B, bX, tb, subV, contains⟩ := rd_finite_enclosed_l (ZF.modelsKP (ZFC.models_zf_l ZC)) cl vX tv [H, U] (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ja_transitive_enclosure_l (ZFC.models_zf_l ZC) level hX
      · exact ja_transitive_enclosure_l (ZFC.models_zf_l ZC) level uX)
    have gB := subV G gV
    have hB := contains H (by simp)
    have uB := contains U (by simp)
    obtain_dep ⟨B₀, _, bEdge₀⟩ := map₀.1.1.2.2 B bX
    obtain_dep ⟨B₁, _, bEdge₁⟩ := map₁.1.1.2.2 B bX
    obtain_dep ⟨U₀, uN₀, uEdge₀⟩ := map₀.1.1.2.2 U uX
    obtain_dep ⟨U₁, uN₁, uEdge₁⟩ := map₁.1.1.2.2 U uX
    have uB₀ := (map₀.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega mx₀ mn₀ uEdge₀ bEdge₀).mp uB
    have uB₁ := (map₁.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega mx₁ mn₁ uEdge₁ bEdge₁).mp uB
    have tb₀ := momega_isc_transfer_window_l ZC source.omega source.transitive tn₀ mx₀ mn₀ map₀ tb bEdge₀
    have tb₁ := momega_isc_transfer_window_l ZC source.omega source.transitive tn₁ mx₁ mn₁ map₁ tb bEdge₁
    have edges : ∀ j, Rd_entry_d ((ρ₀.push U₀).bound j) ((ρ₁.push U₁).bound j) e :=
      Fin.cases (commute U U₀ U₁ uEdge₀ uEdge₁) images
    have compare := momega_isc_factor_bounded_los_l ZC source family coherent oξ sub endBound cut₀ cut₁
      system₀ system₁ limit₀ limit₁ model₀ model₁ well₀ well₁ tn₀ tn₁ mx₀ mx₁ mn₀ mn₁ map₀ map₁
      real₀ real₁ wc₀ bij₀ wc₁ bij₁ factor represent tb gB hB bEdge₀ bEdge₁ k₀ k₁ x₀ x₁ g₀ g₁
      (momega_isc_local_exists_m p) (ρ₀.push U₀) (ρ₁.push U₁) edges
    have read₀ := momega_isc_local_exists_sat_l atom₀ p ρ₀ U₀
    have read₁ := momega_isc_local_exists_sat_l atom₁ p ρ₁ U₁
    refine ⟨U₀, U₁, uEdge₀, uEdge₁, ?_, ?_⟩
    · rintro ⟨args₀, witness₀⟩
      have inB₀ : ∀ l, M.mem ((ρ₀.push U₀).bound l) B₀ :=
        Fin.cases uB₀ (fun l => tb₀ U₀ uB₀ (ρ₀.bound l) (args₀ l))
      have exists₁ := (compare.mp ⟨inB₀, read₀.mpr witness₀⟩).2
      obtain ⟨y, yU₁, truth⟩ := read₁.mp exists₁
      exact ⟨y, tn₁ U₁ uN₁ y yU₁, truth⟩
    · rintro ⟨args₁, witness₁⟩
      have inB₁ : ∀ l, M.mem ((ρ₁.push U₁).bound l) B₁ :=
        Fin.cases uB₁ (fun l => tb₁ U₁ uB₁ (ρ₁.bound l) (args₁ l))
      have exists₀ := (compare.mpr ⟨inB₁, read₁.mpr witness₁⟩).2
      obtain ⟨y, yU₀, truth⟩ := read₀.mp exists₀
      exact ⟨y, tn₀ U₀ uN₀ y yU₀, truth⟩
  constructor
  · rintro ⟨y, yN₀, sat⟩
    obtain_dep ⟨U, uX, _, cover⟩ := momega_isc_finite_value_enclosure_l (ZFC.models_zf_l ZC) oa level source family₀ system₀ limit₀
      real₀ (ρ₀.push y).bound (Fin.cases yN₀ (fun l => factor.1.input_mem_of_pairMember (images l)))
    obtain_dep ⟨U₀, _, uEdge, _, forward, _⟩ := replay U uX
    have inside := cover U₀ uEdge
    exact forward ⟨fun l => inside l.succ, y, inside 0, sat⟩
  · rintro ⟨y, yN₁, sat⟩
    obtain_dep ⟨U, uX, _, cover⟩ := momega_isc_finite_value_enclosure_l (ZFC.models_zf_l ZC) oa level source family₁ system₁ limit₁
      real₁ (ρ₁.push y).bound (Fin.cases yN₁ (fun l => factor.1.output_mem_of_pairMember (images l)))
    obtain_dep ⟨_, U₁, _, uEdge, _, backward⟩ := replay U uX
    have inside := cover U₁ uEdge
    exact backward ⟨fun l => inside l.succ, y, inside 0, sat⟩

end YesMetaZFC.SetTheory.InnerModel

