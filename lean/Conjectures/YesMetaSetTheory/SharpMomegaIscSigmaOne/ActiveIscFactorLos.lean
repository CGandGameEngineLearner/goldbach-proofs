import Conjectures.YesMetaSetTheory.SharpMomegaIscSigmaOne.ActiveIscBoundedLos
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortRepresentativeFactor.TopExtenderIscRepresentation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FunctionValue

/-! # 原 ISC 短因子对任意有限因子像赋值的主动有界真值

用原短坍塌的逆边取有限实参的商原像，然后合并实际支撑。在较长短商中保留同一
有限支撑和同一源内函数，由原因子的代表元方程识别其指定像。两张短图的相同测度
行使主动 Łoś 所读的源内测试集完全相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ momega_isc_factor_cut_coherence_l {ω κ L X F ξ G : M.Domain}
    (top : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ L X F) (sub : M.MemberSubset ξ L)
    (cut : Momega_support_cut_d ω ξ F G) : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ξ X G := by
  intro m n q a b U V T hm hn tX hq ha hb aV bU small
  exact top m n q a b U V T hm hn tX hq (ha.mono_target_l sub) (cp0_mono_l sub hb)
    (cut.entry_l.mp aV).2 (cut.entry_l.mp bU).2 small

private theoremₛ momega_isc_realizer_on_collapse_l {ω X N q b c C W d i e : M.Domain}
    (well : Wf_rel_d C W) (real : Ep_realizer_d (ZFC.models_zf_l ZC) ω X q b c C W d N i)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b d X N i) (wc : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e C N) :
    ∃ t, Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d C N e ∧ Ep_constants_d X q t ∧ It_comp_d t e i := by
  obtain_dep ⟨t, e', raw, constants, wc', bij', collapse, edge⟩ := real
  have eq : e = e' := by
    refine bij.1.1.1.1.eq_of_pairMember_iff (ZFC.models_zf_l ZC).1 bij'.1.1.1.1 (fun x y => ⟨?_, ?_⟩)
    · intro xy
      obtain_dep ⟨y', _, xy'⟩ := bij'.1.1.2.2 x (bij.1.1.input_mem_of_pairMember xy)
      have same := wc_value_unique_l (ZFC.models_zf_l ZC).1 (ZF.separates_l (ZFC.models_zf_l ZC)) well ⟨e', wc', xy'⟩ ⟨e, wc, xy⟩
      exact same ▸ xy'
    · intro xy
      obtain_dep ⟨y', _, xy'⟩ := bij.1.1.2.2 x (bij'.1.1.input_mem_of_pairMember xy)
      have same := wc_value_unique_l (ZFC.models_zf_l ZC).1 (ZF.separates_l (ZFC.models_zf_l ZC)) well ⟨e, wc, xy'⟩ ⟨e', wc', xy⟩
      exact same ▸ xy'
  subst e'
  refine ⟨t, collapse, constants, map.1.1.1.1, fun x y => (edge x y).trans ⟨And.right, ?_⟩⟩
  rintro ⟨z, xz, zy⟩
  exact ⟨raw.1.1.input_mem_of_pairMember xz, z, xz, zy⟩

private theoremₛ momega_isc_finite_preimages_l {C N e : M.Domain}
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e C N) : ∀ {m} (v : Fin m → M.Domain), (∀ j, M.mem (v j) N) →
      ∃ w : Fin m → M.Domain, ∀ j, M.mem (w j) C ∧ Rd_entry_d (w j) (v j) e := by
  intro m
  induction m with
  | zero => exact fun _ _ => ⟨Fin.elim0, fun j => Fin.elim0 j⟩
  | succ m ih =>
    intro v hv
    obtain_dep ⟨a, aC, av⟩ := bij.2 (v 0) (hv 0)
    obtain_dep ⟨w, hw⟩ := ih (fun j => v j.succ) (fun j => hv j.succ)
    exact ⟨Fin.cases a w, Fin.cases ⟨aC, av⟩ hw⟩

/-- 在原两短商的同一坍塌及同一因子上，比较任意有限因子像赋值的窗口属籍与主动带界真值。 -/
theoremₛ momega_isc_factor_bounded_los_l
    {ω κ K X R L F ξ η G H U U₀ U₁ κ₀ κ₁ ξ₀ ξ₁ G₀ H₁ : M.Domain}
    {J₀ O₀ P₀ D₀ v₀ T₀ V₀ q₀ b₀ c₀ C₀ W₀ d₀ N₀ S₀ i₀ h₀ : M.Domain}
    {J₁ O₁ P₁ D₁ v₁ T₁ V₁ q₁ b₁ c₁ C₁ W₁ d₁ N₁ S₁ i₁ h₁ e : M.Domain}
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
    (tr : M.TransitiveSet U) (gU : M.mem G U) (hU : M.mem H U)
    (u₀ : Rd_entry_d U U₀ i₀) (u₁ : Rd_entry_d U U₁ i₁)
    (k₀ : Rd_entry_d κ κ₀ i₀) (k₁ : Rd_entry_d κ κ₁ i₁)
    (x₀ : Rd_entry_d ξ ξ₀ i₀) (x₁ : Rd_entry_d ξ ξ₁ i₁)
    (g₀ : Rd_entry_d G G₀ i₀) (g₁ : Rd_entry_d H H₁ i₁)
    {m} (p : MomegaIscBounded m) (ρ₀ ρ₁ : Env M m)
    (images : ∀ j, Rd_entry_d (ρ₀.bound j) (ρ₁.bound j) e) :
    ((∀ j, M.mem (ρ₀.bound j) U₀) ∧
      p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₀ ξ₀ N₀ G₀ B g ζ) ρ₀) ↔
    ((∀ j, M.mem (ρ₁.bound j) U₁) ∧
      p.sat (fun B g ζ => Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ₁ ξ₁ N₁ H₁ B g ζ) ρ₁) := by
  have firstBound : M.MemberSubset ξ L := fun j hj => endBound j (sub j hj)
  have family₀ := cut₀.source_family_l (ZFC.models_zf_l ZC) family firstBound
  have family₁ := cut₁.source_family_l (ZFC.models_zf_l ZC) family endBound
  have coherent₀ := momega_isc_factor_cut_coherence_l ZC coherent firstBound cut₀
  have coherent₁ := momega_isc_factor_cut_coherence_l ZC coherent endBound cut₁
  obtain_dep ⟨_, collapse₀, const₀, comp₀⟩ := momega_isc_realizer_on_collapse_l ZC well₀ real₀ map₀ wc₀ bij₀
  obtain_dep ⟨_, collapse₁, const₁, comp₁⟩ := momega_isc_realizer_on_collapse_l ZC well₁ real₁ map₁ wc₁ bij₁
  obtain_dep ⟨w, preimages⟩ := momega_isc_finite_preimages_l ZC bij₀ ρ₀.bound
    (fun j => factor.1.input_mem_of_pairMember (images j))
  obtain_dep ⟨n, a, D, hn, index₀, ha₀, space, f, reps⟩ :=
    ep_finite_representatives_l (ZFC.models_zf_l ZC) source family₀ system₀ limit₀ w (fun j => (preimages j).1)
  obtain_dep ⟨r, hr, finite, ordered⟩ := (system₀.indices a).mp index₀
  have index₁ := (system₁.indices a).mpr ⟨r, hr, finite.mono_target_l sub, ordered⟩
  have ha₁ := ha₀.mono_target_l sub
  obtain_dep ⟨Q, row₀⟩ := family₀.total n a hn ha₀
  have row₁ := cut₁.entry_l.mpr ⟨⟨n, hn, ha₁⟩, (cut₀.entry_l.mp row₀).2⟩
  have values₀ j : Ep_value_d q₀ h₀ a (f j) (ρ₀.bound j) :=
    ⟨w j, (reps j).2.2, (preimages j).2⟩
  have values₁ j : Ep_value_d q₁ h₁ a (f j) (ρ₁.bound j) := by
    obtain_dep ⟨A, hA, rep⟩ := ep_repr_exists_l (ZFC.models_zf_l ZC) family₁ system₁ limit₁
      index₁ ha₁ space (reps j).1 (reps j).2.1
    obtain_dep ⟨z, _, Az⟩ := bij₁.1.1.2.2 A hA
    have edge := (represent (ρ₀.bound j) z).mpr ⟨a, f j, w j, A, (reps j).2.2, rep, (preimages j).2, Az⟩
    have same := factor.1.1.2 (ρ₀.bound j) z (ρ₁.bound j) edge (images j)
    exact ⟨A, rep, same ▸ Az⟩
  have w₀ := map₀.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega source.transitive tn₀ mx₀ mn₀ source.omega_mem
  have w₁ := map₁.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega source.transitive tn₁ mx₁ mn₁ source.omega_mem
  have at₀ := momega_isc_bounded_los_l ZC source family₀ coherent₀ system₀ limit₀ model₀ tn₀ mn₀ mx₀ map₀
    collapse₀ const₀ comp₀ hn index₀ ha₀ space row₀ tr gU u₀ w₀ k₀ x₀ g₀ p ρ₀ f values₀
  have at₁ := momega_isc_bounded_los_l ZC source family₁ coherent₁ system₁ limit₁ model₁ tn₁ mn₁ mx₁ map₁
    collapse₁ const₁ comp₁ hn index₁ ha₁ space row₁ tr hU u₁ w₁ k₁ x₁ g₁ p ρ₁ f values₁
  have same B g ζ :
      Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ ξ X G B g ζ ↔ Momega_extender_atom_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ ξ X H B g ζ :=
    (Momega_extender_atom_d.support_cut_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) cut₀ oξ (fun _ h => h)).symm.trans
      (Momega_extender_atom_d.support_cut_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) cut₁ oξ sub)
  refine at₀.trans (Iff.trans ?_ at₁.symm)
  refine exists_congr fun B => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' (fun s => imp_congr Iff.rfl (forall_congr' (fun τ => imp_congr Iff.rfl
    (and_congr Iff.rfl (p.sat_congr_l same τ)))))

end YesMetaZFC.SetTheory.InnerModel

