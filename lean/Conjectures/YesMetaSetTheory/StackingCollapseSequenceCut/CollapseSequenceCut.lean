import Conjectures.YesMetaSetTheory.StackingRegularCoveringChainCollapseCertification.RegularCollapseCertification
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Bounded

/-! # 坍塌认证中的原扩张子序列限制

三元组的后两个坐标可以从实际行码读出。这样，序列在临界点以下的限制
可由有界公式刻画，并沿原坍塌和认证图分别读回。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private set_predicate Stacking_sequence_index_bounds_d / stacking_sequence_index0_m (p η) in M
    satisfies stacking_sequence_index0_read_l :=
  ⟪∃ i ∈ η, ∃ s ∈ p, ∃ q ∈ s, kpair0_sat_l(p, i, q) ∧ ri_valid_sat_l(q)⟫

private theorem stacking_sequence_index0_delta_l {n} (p η : Term n) :
    (stacking_sequence_index0_m p η).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ri_valid_delta_l _))))

private theorem stacking_sequence_index0_sat_l (hE : Extensional M) {n}
    (ρ : Env M n) (p η : Term n) :
    Formula.satisfies ρ (stacking_sequence_index0_m p η) ↔ Je_seq_index_below_d (p.eval ρ) (η.eval ρ) := by
  simp only [stacking_sequence_index0_read_l hE, Stacking_sequence_index_bounds_d,
    Je_seq_index_below_d, Ri_valid_d]
  constructor
  · rintro ⟨i, hi, _, _, q, _, hp, x, y, hq⟩
    exact ⟨i, hi, x, y, q, hq, hp⟩
  · rintro ⟨i, hi, x, y, q, hq, hp⟩
    obtain_dep ⟨s, hs, hqs⟩ := (kpair_union_l M hp q).mpr (Or.inr rfl)
    exact ⟨i, hi, s, hs, q, hqs, hp, x, y, hq⟩

private set_predicate Stacking_sequence_cut_bounds_d / stacking_sequence_cut0_m (E η D) in M
    satisfies stacking_sequence_cut0_read_l :=
  ⟪(∀ p ∈ D, p ∈ E ∧ stacking_sequence_index0_sat_l(p, η)) ∧
    (∀ p ∈ E, stacking_sequence_index0_sat_l(p, η) → p ∈ D)⟫

private theorem stacking_sequence_cut0_delta_l {n} (E η D : Term n) :
    (stacking_sequence_cut0_m E η D).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem _ _) (stacking_sequence_index0_delta_l ..)))
    (.forallMem _ (.imp (stacking_sequence_index0_delta_l ..) (.mem _ _)))

private theorem stacking_sequence_cut0_sat_l (hE : Extensional M) {n}
    (ρ : Env M n) (E η D : Term n) :
    Formula.satisfies ρ (stacking_sequence_cut0_m E η D) ↔
      Je_seq_passive_cut_d (E.eval ρ) (η.eval ρ) (D.eval ρ) := by
  simp only [stacking_sequence_cut0_read_l hE, Stacking_sequence_cut_bounds_d, Je_seq_passive_cut_d]
  exact ⟨fun h p => ⟨h.1 p, fun hp => h.2 p hp.1 hp.2⟩,
    fun h => ⟨fun p => (h p).mp, fun p hp index => (h p).mpr ⟨hp, index⟩⟩⟩

variable (Z : M.Models ZF)

/-- 在实际目标遗传层里分离原序列的临界点限制。源中读回的限制有唯一的目标像。 -/
theoremₛ stacking_collapse_sequence_cut_l
    {ω P H χ k p t R S κ γ E E' : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P)
    (lim : M.IsLimitOrdinal χ) (hereditary : H_d (kp_pair_l (ZF.modelsKP Z)) χ H)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) t H S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p t P H k)
    (critical : Rd_entry_d κ γ k) (sequence : Rd_entry_d E E' k) :
    ∃ Eκ Eγ, Je_seq_passive_cut_d E κ Eκ ∧ Je_seq_passive_cut_d E' γ Eγ ∧ Rd_entry_d Eκ Eγ k := by
  let trH := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP Z)) Z hereditary
  let φ := stacking_sequence_cut0_m (.bound 1 : Term 3) (.bound 2) .newest
  let ρ (B η : M.Domain) : Env M 2 := ⟨Fin.cases B (fun _ => η), fun _ => B⟩
  have read (B η D : M.Domain) : Formula.satisfies ((ρ B η).push D) φ ↔ Je_seq_passive_cut_d B η D :=
    stacking_sequence_cut0_sat_l Z.1 _ _ _ _
  have closed : φ.FreeClosed := stacking_sequence_cut0_m_freeClosed _ _ _ rfl rfl rfl
  have bounded : φ.IsDelta0 := stacking_sequence_cut0_delta_l ..
  obtainₛ Eγ, targetCut := ⟪x ∈ E' | Je_seq_index_below_d(x, γ)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have eH := map.1.1.output_mem_of_pairMember sequence
  have cutH := ZF.h_subsets_l (kp_pair_l (ZF.modelsKP Z)) Z lim hereditary eH Eγ (fun x hx => ((targetCut x).mp hx).1)
  obtain_dep ⟨Eκ, kP, cut⟩ := (map.exists_delta_l Z hw trP trH src dst φ closed bounded
    (ρ E κ) (ρ E' γ) (Fin.cases sequence (fun _ => critical))).mpr
      ⟨Eγ, cutH, (read E' γ Eγ).mpr targetCut⟩
  obtain_dep ⟨D, _, edge⟩ := map.1.1.2.2 Eκ kP
  have transport := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trP trH src dst map φ closed bounded
    ((ρ E κ).push Eκ) ((ρ E' γ).push D) (Fin.cases edge (Fin.cases sequence (fun _ => critical)))
  have imageCut := (read E' γ D).mp (transport.mp cut)
  have eq := Z.1.eq_of_same_members D Eγ (fun x => (imageCut x).trans (targetCut x).symm)
  exact ⟨Eκ, Eγ, (read E κ Eκ).mp cut, targetCut, eq ▸ edge⟩

variable (C : M.Models ZFC)

/-- 定义 2.2 只要求序列的临界点限制进入原认证源。保持原认证嵌入和原测量算子。 -/
theoremₛ stacking_collapse_cert_sequence_cut_l {ω κ γ cutoff A E F Eκ : M.Domain}
    (hw : M.IsOmega ω) (wγ : M.mem ω γ)
    (cert : Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ cutoff A E F)
    (sourceCut : Je_seq_passive_cut_d E κ Eκ) :
    Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ cutoff A Eκ F := by
  obtain_dep ⟨bound, regular, countable, power, κγ, kF, χ, P, H, p, t, R, S, j, next, hH, trP,
    eP, critical, fixed, src, dst, map, closed, measured, rows⟩ := cert
  have inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ :=
    ⟨regular.isCardinal,
      ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (regular.isCardinal.1.transitive ω wγ)⟩
  have lim := (ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw inf next).isLimitOrdinal
  obtain_dep ⟨E', _, sequence⟩ := map.1.1.2.2 E eP
  obtain_dep ⟨D, _, cut, _, edge⟩ := stacking_collapse_sequence_cut_l (ZFC.models_zf_l C) hw trP lim hH
    src dst map critical sequence
  have eq := (ZFC.models_zf_l C).1.eq_of_same_members D Eκ (fun x => (cut x).trans (sourceCut x).symm)
  exact ⟨bound, regular, countable, power, κγ, kF, χ, P, H, p, t, R, S, j, next, hH, trP,
    eq ▸ map.1.1.input_mem_of_pairMember edge, critical, fixed, src, dst, map, closed, measured, rows⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
