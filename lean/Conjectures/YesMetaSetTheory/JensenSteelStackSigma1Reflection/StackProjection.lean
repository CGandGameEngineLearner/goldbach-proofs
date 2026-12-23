import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceSigma

/-! # Jensen–Steel 4.9 的有界定义反射

原参数沿实际坍塌图取原像。坍塌固定所取序数及其所有成员，故可以在
共同的 Jensen 层中用较低层及其谓词截迹逐点读取原定义。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对给定的闭合 Σ₁ 公式，坍塌层为共同谓词的真初段时，原来的有界定义子集属于共同层。 -/
theoremₛ js_stack_bounded_sigma1_mem_l
    {E w W D b B H U A F j c R d T δ S : M.Domain}
    (ow : M.IsOrdinal w) (hW : Ja_value_d E w W)
    (bw : M.mem b w) (hB : Ja_value_d D b B)
    (agree : ∀ x, M.mem x B → (M.mem x D ↔ M.mem x E))
    (iso : Mc_iso_d H B F) (inverse : ∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d U A T)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d T j src.1 dst.1)
    (hull : M.MemberSubset H U) (oδ : M.IsOrdinal δ)
    (δH : M.mem δ H) (covered : M.MemberSubset δ H)
    {n : Nat} {p : Formula 1 (n + 1)} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := T) dst.1.2.1) n)
    (inside : ∀ i, M.mem (η.bound i).val H)
    (read : ∀ x, M.mem x S ↔ ∃ hx : M.mem x δ,
      Formula.satisfies (η.push ⟨x, hull x (covered x hx)⟩) p) :
    M.mem S W := by
  have tB := ja_value_trans_l (ZF.models_kpi_l Z) hB
  have tW := ja_value_trans_l (ZF.models_kpi_l Z) hW
  have bW := ja_value_mem_l (ZF.models_kpi_l Z) bw (ja_value_congr_l (ZF.models_kpi_l Z) (ow.mem bw) hB agree) hW
  have fixed {x} (xh : M.mem x H) (xδ : M.MemberSubset x δ) :
      Rd_entry_d x x F ∧ M.mem x B := by
    obtain_dep ⟨y, yb, xy⟩ := iso.function.2.1 x xh
    have eq : x = y := mc_fixed_subset_l (ZF.models_kpi_l Z) oδ.transitive covered xδ
      (iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) tB xy)
    subst y
    exact ⟨xy, yb⟩
  have δB := (fixed δH (fun _ hx => hx)).2
  have lowEdge x (hx : M.mem x δ) : Rd_entry_d x x j :=
    (inverse x x).mpr (fixed (covered x hx) (oδ.transitive x hx)).1
  have params (i : Fin n) := iso.function.2.1 (η.bound i).val (inside i)
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice params
  obtain ⟨u, hu⟩ := src.1.2.1
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) n :=
    ⟨fun i => ⟨a i, (ha i).1⟩, fun _ => ⟨u, hu⟩⟩
  have edges i : Rd_entry_d (ρ.bound i).val (η.bound i).val j :=
    (inverse _ _).mpr (ha i).2
  obtain ⟨P, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) E B
  have pW := (ja_value_closed_l (ZF.models_kpi_l Z) ow hW).2 B bW P cut
  have marks x (xb : M.mem x B) : M.mem x D ↔ M.mem x P :=
    (agree x xb).trans (((ra_cut_iff_l.mp cut) x).trans (and_iff_right xb)).symm
  let slot : Fin (n + 1) → Fin (n + 3) := Fin.cases 0 (fun i => i.succ.succ.succ)
  let carrierTerm : Term (n + 3) := .bound 1
  let traceTerm : Term (n + 3) := .bound 2
  obtain ⟨q, dq, cq, trace⟩ := pr_trace_sigma_l (kp_pair_l (ZF.modelsKP Z)) hp cp slot carrierTerm traceTerm rfl rfl
  let φ : Delta0UnarySchema (n + 2) := { code := closedₛ[cq] q, delta0 := dq.of_open_l cq }
  let σ : Env M (n + 2) :=
    ⟨Fin.cases B (Fin.cases P (fun i => (ρ.bound i).val)), fun _ => B⟩
  have σW : ∀ i, M.mem (σ.bound i) W :=
    Fin.cases bW (Fin.cases pW (fun i => tW B bW (ρ.bound i).val (ρ.bound i).property))
  have sat x (hx : M.mem x δ) : φ.toUnarySchema.denote σ x ↔
      Formula.satisfies (η.push ⟨x, hull x (covered x hx)⟩) p := by
    let y : {v // M.mem v B} := ⟨x, tB δ δB x hx⟩
    let θ := ρ.push y
    have same : Pr_trace_env_d (kp_pair_l (ZF.modelsKP Z)) (hs := src) slot carrierTerm traceTerm θ (σ.push x) :=
      ⟨tB, fun _ h => h, Fin.cases ⟨rfl, y.property⟩ (fun i => ⟨rfl, (ρ.bound i).property⟩), marks⟩
    have readback := trace (ZF.modelsKP Z) src tB θ
    have query : Formula.satisfies (σ.push x) q ↔ Formula.satisfies θ p := by
      refine ⟨readback.1 _ same, ?_⟩
      intro h
      obtain ⟨L, withWitnesses⟩ := readback.2 h
      exact withWitnesses _ same (fun v _ => v.property)
    rw [UnarySchema.denote_iff]
    change Formula.satisfies (σ.push x) (Definitional.ClosedFormula.of_open q cq).erase ↔ _
    rw [Definitional.ClosedFormula.erase_of_open]
    exact query.trans (map.source p cp hp θ (η.push ⟨x, hull x (covered x hx)⟩)
      (Fin.cases (lowEdge x hx) edges))
  obtain_dep ⟨S', sW, separated⟩ := ja_separation_l Z ow hW (tW B bW δ δB) φ σ σW
  have eq : S = S' := Z.1.eq_of_same_members S S' fun x => by
    rw [read x, separated x]
    exact ⟨fun ⟨hx, hs⟩ => ⟨hx, (sat x hx).mpr hs⟩, fun ⟨hx, hs⟩ => ⟨hx, (sat x hx).mp hs⟩⟩
  exact eq.symm ▸ sW

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
