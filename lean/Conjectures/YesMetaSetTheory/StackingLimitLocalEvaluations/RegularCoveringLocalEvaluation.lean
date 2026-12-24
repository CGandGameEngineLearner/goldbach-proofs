import Conjectures.YesMetaSetTheory.StackingRegularCoveringCofinalRows.RegularCoveringCofinalRows
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem

/-! # Stacking 3.4 同一所选凝聚行的规范求值

将原全局规范选值的有限证书放到原共尾序列上的同一个所选阶段。局部良序
和谓词改变所读的层，返回值、公式码和有限赋值都保留。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_covering_finite_prefix_l (Z : M.Models ZF)
    {A ρ C : M.Domain}
    (limit : M.IsLimitOrdinal ρ) (lev : Ja_value_d A ρ C)
    (items : List M.Domain) (inC : ∀ x, x ∈ items → M.mem x C) :
    ∃ d D, M.mem d ρ ∧ Ja_value_d A d D ∧ ∀ x, x ∈ items → M.mem x D := by
  induction items with
  | nil =>
    obtain ⟨d, hd⟩ := limit.2.1
    obtain ⟨D, hD⟩ := ja_value_exists_l (ZF.models_kpi_l Z) A d
    exact ⟨d, D, hd, hD, fun x h => (List.not_mem_nil h).elim⟩
  | cons y items ih =>
    obtain ⟨d, D, hd, hD, rest⟩ := ih (fun x h => inC x (List.mem_cons_of_mem y h))
    obtain ⟨e, he, E, hE, hy⟩ := (ja_limit_l (ZF.models_kpi_l Z) limit lev y).mp (inC y (List.mem_cons_self ..))
    rcases limit.1.compare_eq_l Z.1 hd he with sameHeight | de | ed
    · subst e
      have sameLayer := ja_value_unique_l (ZF.models_kpi_l Z) hE hD
      subst E
      exact ⟨d, D, hd, hD, fun x hx => (List.mem_cons.mp hx).elim
        (fun eq => eq.symm ▸ hy) (rest x)⟩
    · have sub := ja_value_mono_l (ZF.models_kpi_l Z) ((limit.1.mem he).transitive d de) hD hE
      exact ⟨e, E, he, hE, fun x hx => ((List.mem_cons.mp hx).elim
        (fun eq => eq.symm ▸ hy) (fun h => sub x (rest x h)))⟩
    · have sub := ja_value_mono_l (ZF.models_kpi_l Z) ((limit.1.mem hd).transitive e ed) hE hD
      exact ⟨d, D, hd, hD, fun x hx => ((List.mem_cons.mp hx).elim
        (fun eq => eq.symm ▸ sub y hy) (rest x))⟩

private theoremₛ stacking_covering_selected_prefix_l {A ρ C η δs V : M.Domain}
    (lev : Ja_value_d A ρ C) (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) δs η ρ)
    (sel : M.IsCofinalSubset V η) (items : List M.Domain) (inC : ∀ x, x ∈ items → M.mem x C) :
    ∃ i d D, M.mem i V ∧ Rd_entry_d i d δs ∧ M.mem d ρ ∧ Ja_value_d A d D ∧
      ∀ x, x ∈ items → M.mem x D := by
  obtain ⟨d, D, hd, hD, memD⟩ := stacking_covering_finite_prefix_l Z seq.isLimitOrdinal lev items inC
  obtain ⟨R, range, _⟩ := seq.isLimit.2.2
  obtain ⟨e, eR, de⟩ := ((seq.range_isCofinalSubset Z.1 range).2.2 d).mp hd
  obtain ⟨j, je⟩ := (range e).mp eR
  have fn := seq.isSetFunctionFromTo
  have jη := fn.input_mem_of_pairMember je
  obtain ⟨i, iV, ji⟩ := (sel.2.2 j).mp jη
  have iη := sel.2.1 i iV
  obtain ⟨f, fρ, if'⟩ := fn.2.2 i iη
  have ef := seq.isIncreasing.2 j jη i iη ji e f je if'
  have of' := seq.isLimitOrdinal.1.mem fρ
  have df := of'.transitive e ef d de
  obtain ⟨F, hF⟩ := ja_value_exists_l (ZF.models_kpi_l Z) A f
  have sub := ja_value_mono_l (ZF.models_kpi_l Z) (of'.transitive d df) hD hF
  exact ⟨i, f, F, iV, if', fρ, hF, fun x hx => sub x (memD x hx)⟩

private theoremₛ stacking_covering_skolem_cert_iff_l {A α C γ L y p a i s : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d A α C)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ C L)
    (yC : M.mem y C) (pC : M.mem p C) (aC : M.mem a C)
    (iC : M.mem i C) (sC : M.mem s C) :
    (∃ v : Fin 8 → M.Domain, (∀ k, M.mem (v k) C) ∧
      Ra_sw_cert_d (ZF.modelsKP Z) A (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) y p a i s) ↔
    Ra_sw_val_d (ZF.modelsKP Z) A C L p a i s y := by
  obtain ⟨B, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) A C
  have cutRead := ra_cut_iff_l.mp cut
  have sub : M.MemberSubset B C := fun x hx => ((cutRead x).mp hx).1
  obtain ⟨c, R, src⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨p, pC⟩ sub
  have same x (hx : M.mem x C) : M.mem x A ↔ M.mem x B :=
    ((cutRead x).trans (and_iff_right hx)).symm
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have cert {v : Fin 8 → M.Domain} (inside : ∀ k, M.mem (v k) C) :
      Ra_sw_cert_d (ZF.modelsKP Z) A (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) y p a i s ↔
      Ra_sw_cert_d (ZF.modelsKP Z) B (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) y p a i s :=
    ra_sw_cert_trace_l (v := v)
      (fun x hx => same x (tr (v 1) (inside 1) x hx))
      (fun x hx => same x (tr (v 6) (inside 6) x hx))
  have read := ra_sw_cert_value_l Z oa lev og ord src same yC pC aC iC sC
  exact ⟨fun ⟨v, inside, h⟩ => read.mp ⟨v, inside, (cert inside).mp h⟩,
    fun h => by
      obtain ⟨v, inside, hv⟩ := read.mpr h
      exact ⟨v, inside, (cert inside).mpr hv⟩⟩

/-- 取自原共尾高度序列的同一个已选行同时保留给定有限批规范选值。
    例如可同时保留返回 ξ 的求值、返回 β 的求值，以及一张原满射的载体。 -/
theoremₛ stacking_covering_cofinal_local_evaluations_l {A ρ C γ L η δs V : M.Domain} {n : Nat}
    (lev : Ja_value_d A ρ C) (oγ : M.IsOrdinal γ) (ord : Ra_order_value_d A γ C L)
    (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) δs η ρ) (sel : M.IsCofinalSubset V η)
    (marked : List M.Domain) (markedC : ∀ y, y ∈ marked → M.mem y C)
    (param form slot args value : Fin n → M.Domain)
    (input : ∀ j, M.mem (value j) C ∧ M.mem (param j) C ∧ M.mem (form j) C ∧
      M.mem (slot j) C ∧ M.mem (args j) C)
    (read : ∀ j, Ra_sw_val_d (ZF.modelsKP Z) A C L (param j) (form j) (slot j) (args j) (value j)) :
    ∃ i d D g P, M.mem i V ∧ Rd_entry_d i d δs ∧ M.mem d ρ ∧ Ja_value_d A d D ∧
      M.IsOrdinal g ∧ Ra_order_value_d A g D P ∧ (∀ y, y ∈ marked → M.mem y D) ∧
      ∀ j, M.mem (value j) D ∧ M.mem (param j) D ∧ M.mem (form j) D ∧
        M.mem (slot j) D ∧ M.mem (args j) D ∧
        Ra_sw_val_d (ZF.modelsKP Z) A D P (param j) (form j) (slot j) (args j) (value j) := by
  have witnesses j : ∃ v : Fin 8 → M.Domain, (∀ k, M.mem (v k) C) ∧
      Ra_sw_cert_d (ZF.modelsKP Z) A (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
        (value j) (param j) (form j) (slot j) (args j) := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := input j
    exact (stacking_covering_skolem_cert_iff_l Z seq.isLimitOrdinal.1 lev oγ ord
      h₀ h₁ h₂ h₃ h₄).mpr (read j)
  let witness (j : Fin n) := Classical.choose (witnesses j)
  have witnessSpec j := Classical.choose_spec (witnesses j)
  let points (j : Fin n) := [value j, param j, form j, slot j, args j] ++ List.ofFn (witness j)
  let keep := marked ++ (List.ofFn points).flatten
  have pointC j y (hy : y ∈ points j) : M.mem y C := by
    simp only [points, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at hy
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := input j
    rcases hy with (rfl | rfl | rfl | rfl | rfl) | ⟨k, rfl⟩
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact (witnessSpec j).1 k
  have keepC y (hy : y ∈ keep) : M.mem y C := by
    rcases List.mem_append.mp hy with hm | hc
    · exact markedC y hm
    · obtain ⟨xs, hxs, hy⟩ := List.mem_flatten.mp hc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hxs
      exact pointC j y hy
  obtain ⟨i, d, D, iV, id', dρ, level, cover⟩ :=
    stacking_covering_selected_prefix_l Z lev seq sel keep keepC
  have od := seq.isLimitOrdinal.1.mem dρ
  obtain ⟨g, P, og, order⟩ := ja_order_rep_l Z od level
  refine ⟨i, d, D, g, P, iV, id', dρ, level, og, order, ?_, ?_⟩
  · exact fun y hy => cover y (List.mem_append_left _ hy)
  · intro j
    have members y (hy : y ∈ points j) : M.mem y D := cover y (List.mem_append_right _
      (List.mem_flatten.mpr ⟨points j, List.mem_ofFn.mpr ⟨j, rfl⟩, hy⟩))
    have vD := members (value j) (by simp [points])
    have pD := members (param j) (by simp [points])
    have aD := members (form j) (by simp [points])
    have iD := members (slot j) (by simp [points])
    have sD := members (args j) (by simp [points])
    have localCert k : M.mem (witness j k) D :=
      members _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩))
    exact ⟨vD, pD, aD, iD, sD, (stacking_covering_skolem_cert_iff_l Z od level og order
      vD pD aD iD sD).mp ⟨witness j, localCert, (witnessSpec j).2⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
