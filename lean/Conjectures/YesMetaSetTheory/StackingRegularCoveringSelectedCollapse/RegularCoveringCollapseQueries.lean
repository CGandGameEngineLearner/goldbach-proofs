import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Rank

/-! # 在实际壳坍塌上回读规范查询

用同一坍塌图回拉有限赋值，内部公式与取值坐标保持不动。目标的谓词
可以在原层载体上取迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_covering_finite_query_pull_l
    {ω N B b D A c R c' S j H p m s : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (levN : Ja_value_d B b N)
    (trD : M.TransitiveSet D) (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c N B R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) c' D A S)
    (map : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R c' S j src.1 dst.1)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j N H) (pN : M.mem p N)
    (mω : M.mem m ω) (fixes : ∀ k, M.mem k ω → Rd_entry_d k k j)
    (args : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m H) :
    ∃ t, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t m N ∧ Rd_entry_d t s j := by
  let trN := ja_value_trans_l (ZF.models_kpi_l Z) levN
  let clN := (ja_value_closed_l (ZF.models_kpi_l Z) ob levN).1
  obtainₛ E, inv, er := ⟪invₛ(j)⟫ via bij
  obtainₛ t, tFn, read := ⟪E ∘ s⟫ via args, inv.1.1
  have tN := rd_finite_seq_mem_l Z hw clN pN mω tFn
  obtain ⟨v, _, tv⟩ := map.inject.1.2.2 t tN
  have vFn := map.function_image_l (ZF.modelsKP Z) src dst trN trD clN (fixes m mω) tv tFn
  have sf := args.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (fun y hy =>
    (bij.2 y hy).elim fun x hy' => map.inject.1.output_mem_of_pairMember hy'.2)
  have eq := (fn0_of_function_l (ZF.modelsKP Z) vFn).ext_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) sf) fun k km => by
    obtain ⟨y, yH, ky⟩ := args.2.2 k km
    obtain ⟨x, _, yx⟩ := inv.1.1.2.2 y yH
    have xy := (er y x).mp yx
    have kx := (read k x).mpr ⟨km, y, ky, yx⟩
    have kω := hw.transitive (ZF.modelsKP Z) m mω k km
    exact ⟨y, (map.entry_l (ZF.modelsKP Z) src dst trN trD (fixes k kω) xy tv).mp kx, ky⟩
  exact ⟨t, tFn, eq ▸ tv⟩

/-- 在同一张实际逆坍塌上回拉选值。语法码与槽号逐点固定，有限赋值由
    原坍塌图逐行读回。 -/
theoremₛ stacking_covering_collapse_query_l
    {ω N B b D A E d γ L j H p p' a n P r q m s y : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (levN : Ja_value_d B b N)
    (od : M.IsOrdinal d) (levD : Ja_value_d A d D)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ D L)
    (same : ∀ x, M.mem x D → (M.mem x A ↔ M.mem x E))
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) N B D E j) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j N H)
    (pp : Rd_entry_d p' p j) (yy : Rd_entry_d y y j)
    (code : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r) (qω : M.mem q ω) (mω : M.mem m ω)
    (args : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m H) (value : Ra_sw_val_d (ZF.modelsKP Z) A D L p a q s y) :
    ∃ h L' t, M.IsOrdinal h ∧ Ra_order_value_d B h N L' ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t m N ∧
      Rd_entry_d a a j ∧ Rd_entry_d q q j ∧ Rd_entry_d t s j ∧ Ra_sw_val_d (ZF.modelsKP Z) B N L' p' a q t y := by
  obtain_dep ⟨c, R, c', S, src, dst, map⟩ := emb
  let f := map.s0_l (kp_pair_l (ZF.modelsKP Z))
  let trN := ja_value_trans_l (ZF.models_kpi_l Z) levN
  let trD := ja_value_trans_l (ZF.models_kpi_l Z) levD
  let clN := (ja_value_closed_l (ZF.models_kpi_l Z) ob levN).1
  have pN := map.inject.1.input_mem_of_pairMember pp
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have nt : M.MemberSubset ω N := fun u uω =>
    ja_natural_mem_l Z levN pN ((nat u).mp ((hw'.eq_l Z.1 hw).symm ▸ uω))
  have fixes := f.nat_fixed_l Z hw src dst trN trD nt
  obtain_dep ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hw.isOrdinal (ZF.modelsKP Z))
  have aa := f.hf_fixed_l Z hw rank src dst trN trD clN nt a
    (rd_sformula_mem_l Z hw (rd_v_limit_closed_l Z (hw.isLimitOrdinal (ZF.modelsKP Z)) rank)
      (fun u hu => ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank hu) code.1)
  have qq := fixes q qω
  obtain_dep ⟨t, tFn, ts⟩ := stacking_covering_finite_query_pull_l Z hw ob levN trD src dst f
    bij pN mω fixes args
  obtain_dep ⟨h, L', oh, ordN⟩ := ja_order_rep_l Z ob levN
  let l {x z} (xz : Rd_entry_d x z j) : {v // M.mem v N} := ⟨x, map.inject.1.input_mem_of_pairMember xz⟩
  let u {x z} (xz : Rd_entry_d x z j) : {v // M.mem v D} := ⟨z, map.inject.1.output_mem_of_pairMember xz⟩
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) 4 :=
    ⟨fun i => [l pp, l aa, l qq, l ts].get i, fun _ => l pp⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) dst.1.2.1) 4 :=
    ⟨fun i => [u pp, u aa, u qq, u ts].get i, fun _ => u pp⟩
  have image : ∀ i, Rd_entry_d ((ρ.push (l yy)).bound i).val ((η.push (u yy)).bound i).val j :=
    Fin.cases yy (Fin.cases pp (Fin.cases aa (Fin.cases qq (Fin.cases ts (fun i => i.elim0)))))
  have sat := (pr_skw_read_l Z od levD og ord dst same (η.push (u yy))).mpr value
  have pull := (map.source pr_skw_m pr_skw_closed_l pr_skw_sigma1_l
    (ρ.push (l yy)) (η.push (u yy)) image).mpr sat
  exact ⟨h, L', t, oh, ordN, tFn, aa, qq, ts,
    (pr_skw_read_l Z ob levN oh ordN src (fun _ _ => Iff.rfl) (ρ.push (l yy))).mp pull⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
