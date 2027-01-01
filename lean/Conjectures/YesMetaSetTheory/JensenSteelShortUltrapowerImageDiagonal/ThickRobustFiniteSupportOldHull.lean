import YesMetaZFC.Model.SetTheory.Source.Elementary
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapSkolemWitness


/-! # Lemma 4.31, members of a finite support in the old hull -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- If an old elementary hull contains a finite support and an ordinal
bound for it, it contains each member of the support. A greatest omitted
member would be definable as the greatest support member below the next
member, or below the original bound when there is no next member. -/
theoremₛ js_robust_finite_support_old_hull_subset_l
    {ω source X R target J R' a b : M.Domain}
    (hω : M.IsOmega ω) (trans : M.TransitiveSet X)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source target X R J R')
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source target)
    (hb : M.IsOrdinal b) (hbJ : M.mem b J) (haJ : M.mem a J)
    (ha : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω a) (below : M.MemberSubset a b) : M.MemberSubset a J := by
  intro w hw
  apply Classical.byContradiction
  intro hwJ
  obtainₛ missing, readMissing := ⟪x ∈ a | x ∉ J⟫ via (ZFC.models_zf_l V)
  have missingA : M.MemberSubset missing a := fun x hx => ((readMissing x).mp hx).1
  obtain_dep ⟨m, hm, isMax⟩ := ZF.finite_max_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hb
    (ZF.finite_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) ha missingA) (fun x hx => below x (missingA x hx))
    ⟨w, (readMissing w).mpr ⟨hw, hwJ⟩⟩
  obtain_dep ⟨hmA, hmJ⟩ := (readMissing m).mp hm
  have hmB := below m hmA
  obtainₛ above, readAbove := ⟪x ∈ a | m ∈ x⟫ via (ZFC.models_zf_l V)
  have bound : ∃ t, M.mem t J ∧ M.mem m t ∧
      ∀ y, M.mem y a → M.mem y t → ¬ M.mem m y := by
    classical
    by_cases hasAbove : ∃ x, M.mem x above
    · obtain_dep ⟨t, ht, isLeast⟩ := hb.least_eq_l (ZFC.models_zf_l V).1
        (fun x hx => below x ((readAbove x).mp hx).1) hasAbove
      obtain_dep ⟨htA, hmT⟩ := (readAbove t).mp ht
      have htOrd := hb.mem (below t htA)
      have htJ : M.mem t J := Classical.byContradiction fun absent => by
        rcases isMax t ((readMissing t).mpr ⟨htA, absent⟩) with htm | same
        · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) t (htOrd.transitive m hmT t htm)
        · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) m (same ▸ hmT)
      refine ⟨t, htJ, hmT, fun y hyA hyT hmY => ?_⟩
      rcases isLeast y ((readAbove y).mpr ⟨hyA, hmY⟩) with same | hty
      · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) y (same ▸ hyT)
      · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) t (htOrd.transitive y hyT t hty)
    · exact ⟨b, hbJ, hmB, fun y hyA _ hmY => hasAbove ⟨y, (readAbove y).mpr ⟨hyA, hmY⟩⟩⟩
  obtain_dep ⟨t, htJ, hmT, hMaxBelow⟩ := bound
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) sub.source.2.1
  let LJ := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R') sub.target.2.1
  let ρ : Env L 2 := ⟨Fin.cases ⟨t, sub.subset t htJ⟩ (fun _ => ⟨a, sub.subset a haJ⟩),
    fun _ => ⟨t, sub.subset t htJ⟩⟩
  let ρJ : Env LJ 2 := ⟨Fin.cases ⟨t, htJ⟩ (fun _ => ⟨a, haJ⟩), fun _ => ⟨t, htJ⟩⟩
  let body : Formula 1 3 :=
    .conj (.mem .newest (.bound 2)) (.conj (.mem .newest (.bound 1))
      (Formula.forallMem (.bound 2) (.imp (.mem .newest (.bound 2)) (.neg (.mem (.bound 1) .newest)))))
  have closed : body.FreeClosed := by simp -implicitDefEqProofs [body, Definitional.Formula.FreeClosed]
  have delta : body.IsDelta0 := .conj (.mem ..) (.conj (.mem ..) (.forallMem _ (.imp (.mem ..) (.neg (.mem ..)))))
  let φ : UnarySchema 2 := {code := closedₛ[closed] body}
  have read (y : L.Domain) : φ.denote ρ y ↔ M.mem y.val a ∧ M.mem y.val t ∧
      ∀ z, M.mem z a → M.mem z t → ¬ M.mem y.val z := by
    rw [UnarySchema.denote_iff, show φ.code.erase = body from Definitional.ClosedFormula.erase_of_open body closed]
    have hRead := smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model trans delta (ρ.push y)
    refine hRead.trans ?_
    simp only [body, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_neg_iff] <;> rfl
  let x : L.Domain := ⟨m, trans a (sub.subset a haJ) m hmA⟩
  obtain_dep ⟨y, hy⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sub elementary φ ρ ρJ
    (Fin.cases rfl (fun _ => rfl)) ⟨x, (read x).mpr ⟨hmA, hmT, hMaxBelow⟩⟩
  obtain_dep ⟨hyA, hyT, hyMax⟩ := (read ⟨y.val, sub.subset y.val y.property⟩).mp hy
  rcases hb.compare_eq_l (ZFC.models_zf_l V).1 (below y.val hyA) hmB with same | hym | hmy
  · exact hmJ (same ▸ y.property)
  · exact hyMax m hmA hmT hym
  · exact hMaxBelow y.val hyA hyT hmy

/-- A reflected finite support belongs to the finite subsets of the old
Def trace. The original first-gap row is used for each member. -/
theoremₛ js_robust_finite_support_old_hull_def_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B
      stage J b a source R u C S T₀ D₀ K₀ : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (trans : M.TransitiveSet X)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B)
    (hJ : Rd_entry_d stage J H) (hb : Rd_entry_d stage b B)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K₀)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J) (hJX : M.MemberSubset J X)
    (haJ : M.mem a J) (ha : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω a) (below : M.MemberSubset a b) :
    ∀ x, M.mem x a → M.mem x Ω ∧ M.mem x Q := by
  have first := history.firstGaps stage J b hJ hb
  obtain_dep ⟨_, _, sub⟩ := smdl_substructure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) model.1 hJX ⟨b, first.2.1⟩
  have elementary := selem_of_tv_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) sub skolem.codes tv
  have all := js_robust_finite_support_old_hull_subset_l V hω trans model sub elementary
    (hΩ.mem first.1) first.2.1 haJ ha below
  exact fun x hx => ⟨hΩ.transitive b first.1 x (below x hx),
    js_gap_old_hull_below_mem_def_l V hΩ history hJ hb (all x hx) (below x hx)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
