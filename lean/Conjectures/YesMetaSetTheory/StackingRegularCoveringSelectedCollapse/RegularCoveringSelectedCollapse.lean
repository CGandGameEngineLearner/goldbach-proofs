import Conjectures.YesMetaSetTheory.StackingLimitLocalEvaluations.RegularCoveringLocalEvaluation
import Conjectures.YesMetaSetTheory.StackingRegularCoveringSelectedCollapse.RegularCoveringLocalSurjection
import Conjectures.YesMetaSetTheory.StackingRegularCoveringSelectedCollapse.RegularCoveringCollapseQueries

/-! # Stacking 3.4 所选行的同一规范坍塌

在原共尾序列的同一所选行上保留返回 β 与 ξ 的规范求值。由该行中的
满射形成包含 ξ 及其所有元素的壳，再在实际坍塌中回读原查询与标准参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Stacking 3.4 断言 (1) 中从原局部求值到同一凝聚壳的回读。
    `b₀` 指返回 β 的查询，`x₀` 指返回待回拉序数 ξ 的查询。
    所选行、标记的满射、参数原像、固定序数与回拉赋值共用实际坍塌。 -/
theoremₛ stacking_covering_selected_collapse_l
    {ω A ρ C γ L η heights allowed T p f : M.Domain} {n : Nat}
    (hw : M.IsOmega ω) (lev : Ja_value_d A ρ C)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ C L)
    (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) heights η ρ) (sel : M.IsCofinalSubset allowed η)
    (b₀ x₀ : Fin n) (form slot args value length codeLength program root : Fin n → M.Domain)
    (oβ : M.IsOrdinal (value b₀)) (oξ : M.IsOrdinal (value x₀))
    (seed : ∀ y, M.mem y T ↔ M.mem y (value b₀) ∨ y = p)
    (input : ∀ k, M.mem (value k) C ∧ M.mem p C ∧ M.mem (form k) C ∧
      M.mem (slot k) C ∧ M.mem (args k) C)
    (code : ∀ k, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (form k) (codeLength k) (program k) (root k))
    (slotω : ∀ k, M.mem (slot k) ω) (lenω : ∀ k, M.mem (length k) ω)
    (arguments : ∀ k, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) (args k) (length k) T)
    (evaluations : ∀ k, Ra_sw_val_d (ZF.modelsKP Z) A C L p (form k) (slot k) (args k) (value k))
    (fC : M.mem f C) (surjFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f (value b₀) (value x₀))
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f (value b₀) (value x₀)) :
    ∃ i d D g Ld E H G N B F j b h L' p' t,
      M.mem i allowed ∧ Rd_entry_d i d heights ∧ M.mem d ρ ∧ Ja_value_d A d D ∧
      M.IsOrdinal g ∧ Ra_order_value_d A g D Ld ∧ Ra_cut_d A D E ∧ M.mem f D ∧
      Ra_sw_hull_d (ZF.modelsKP Z) ω A D Ld T H ∧ M.mem G H ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G (value b₀) (value x₀) ∧
      M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) G (value b₀) (value x₀) ∧
      M.IsOrdinal b ∧ Ja_value_d B b N ∧ Mc_iso_d H N F ∧
      Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) N B D E j ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j N H ∧
      (∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F) ∧
      (∀ y, M.mem y B ↔ ∃ x, M.mem x E ∧ Rd_entry_d x y F) ∧
      Rd_entry_d (value b₀) (value b₀) j ∧ Rd_entry_d (value x₀) (value x₀) j ∧
      (∀ z, M.mem z (value x₀) → Rd_entry_d z z j) ∧
      Rd_entry_d p' p j ∧ M.IsOrdinal h ∧ Ra_order_value_d B h N L' ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t (length x₀) N ∧
      Rd_entry_d (form x₀) (form x₀) j ∧ Rd_entry_d (slot x₀) (slot x₀) j ∧
      Rd_entry_d t (args x₀) j ∧ Ra_sw_val_d (ZF.modelsKP Z) B N L' p' (form x₀) (slot x₀) t (value x₀) := by
  have markedC (y : M.Domain) (hy : y ∈ [f]) : M.mem y C :=
    (List.mem_singleton.mp hy).symm ▸ fC
  obtain_dep ⟨i, d, D, g, Ld, isel, id', dρ, levD, ogh, ordD, marked, localRead⟩ :=
    stacking_covering_cofinal_local_evaluations_l Z lev og ord seq sel [f] markedC
      (fun _ => p) form slot args value input evaluations
  have fD := marked f (by simp)
  have od := seq.isLimitOrdinal.1.mem dρ
  have trD := ja_value_trans_l (ZF.models_kpi_l Z) levD
  have pD := (localRead b₀).2.1
  have βD := (localRead b₀).1
  have seedD : M.MemberSubset T D := fun y hy =>
    ((seed y).mp hy).elim (trD (value b₀) βD y) (fun eq => eq.symm ▸ pD)
  obtain_dep ⟨H, hull⟩ := ra_sw_hull_order_l Z hw ogh ordD seedD
  have pT := (seed p).mpr (.inr rfl)
  have pH := hull.1 p pT
  have seedH : M.MemberSubset (value b₀) H := fun y hy => hull.1 y ((seed y).mpr (.inl hy))
  have argH k := (arguments k).mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull.1
  have readD k := (localRead k).2.2.2.2.2
  have valueH k : M.mem (value k) H :=
    hull.2.1.2 p pH (form k) (codeLength k) (program k) (root k) (code k)
      (slot k) (slotω k) (length k) (lenω k) (args k) (argH k) (value k) (localRead k).1 (readD k)
  obtain ⟨E, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) A D
  have trace x (hx : M.mem x D) : M.mem x A ↔ M.mem x E :=
    ⟨cut.2 x hx, fun h => (cut.1 x h).2⟩
  obtain_dep ⟨c, R, model⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨p, pD⟩ (fun x hx => (cut.1 x hx).1)
  obtain_dep ⟨G, GH, gFn, gOnto, ξsub⟩ := stacking_covering_local_surjection_l Z hw od levD ogh ordD model
    trace hull.2.1 pH (valueH b₀) (valueH x₀) seedH fD surjFn onto
  obtain_dep ⟨c₀, S, sub⟩ := smdl_substructure_l (kp_pair_l (ZF.modelsKP Z)) Z model.1 hull.2.1.1 ⟨p, pH⟩
  have elem := hull.2.1.elementary_l Z hw od levD ogh ordD model trace pH sub
  obtain_dep ⟨N, B, F, j, b, ob, levN, _, iso, emb, bij, inv, mark⟩ :=
    ra_sigma1_hull_collapse_l Z hw od (ja_value_trace_l (ZF.models_kpi_l Z) od levD cut) model sub elem
  have trN := ja_value_trans_l (ZF.models_kpi_l Z) levN
  have fixed (v : M.Domain) (ov : M.IsOrdinal v) (vH : M.mem v H) (vsub : M.MemberSubset v H) :
      Rd_entry_d v v j := by
    obtain ⟨w, _, wv⟩ := bij.2 v vH
    have canon := iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) trN ((inv v w).mp wv)
    have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) ov.transitive vsub (fun _ h => h) canon
    exact eq.symm ▸ wv
  have fixβ := fixed (value b₀) oβ (valueH b₀) seedH
  have fixξ := fixed (value x₀) oξ (valueH x₀) ξsub
  have fixLow z (hz : M.mem z (value x₀)) : Rd_entry_d z z j :=
    fixed z (oξ.mem hz) (ξsub z hz) (fun w hw => ξsub w (oξ.transitive z hz w hw))
  obtain ⟨p', _, pp⟩ := bij.2 p pH
  obtain_dep ⟨h, L', t, oh, ordN, tFn, aa, qq, ts, readN⟩ := stacking_covering_collapse_query_l Z hw ob
    levN od levD ogh ordD trace emb bij pp fixξ (code x₀) (slotω x₀) (lenω x₀) (argH x₀) (readD x₀)
  exact ⟨i, d, D, g, Ld, E, H, G, N, B, F, j, b, h, L', p', t, isel, id', dρ, levD, ogh,
    ordD, cut, fD, hull, GH, gFn, gOnto, ob, levN, iso, emb, bij, inv, mark, fixβ, fixξ,
    fixLow, pp, oh, ordN, tFn, aa, qq, ts, readN⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
