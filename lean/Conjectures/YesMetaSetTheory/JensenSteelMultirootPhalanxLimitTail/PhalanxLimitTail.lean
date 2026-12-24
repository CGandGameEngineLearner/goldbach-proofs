import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit

/-! # 非根极限的原分支尾段

CMIP 6.6(4) 的有限下降条件给出原严格前驱的共尾尾段。尾段取在末根和
所有原下降点以上，并用原树序和原映射构造定向指标。
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 截取末根与有限下降集以上的实际分支。到同一极限的尾段映射保留原图。 -/
theoremₛ js_phalanx_limit_tail_l {ω a α T Q G E A K N L D s Δ : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (hs : M.mem s α) (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i s ∧ Rd_entry_d i s T ∧ M.mem i D)
    (noDrop : ¬ M.mem s D) :
    ∃ H B, (∀ i, M.mem i H ↔ M.mem i s ∧ Rd_entry_d i s T ∧ M.mem a i ∧ M.MemberSubset Δ i) ∧
      Di_order_d H B ∧
      (∀ i j, Rd_entry_d i j B ↔ M.mem i H ∧ M.mem j H ∧ Rd_entry_d i j T) ∧
      (∀ i, M.mem i s → ∃ j, M.mem j H ∧ M.mem i j) ∧
      ∀ i j, M.mem i H → Rd_entry_d i j T → Rd_entry_d j s T → ∃ f, It_map_d G i j f := by
  obtainₛ H, readH := ⟪i ∈ s | Rd_entry_d(i, s, T) ∧ a ∈ i ∧ ∀ r ∈ Δ, r ∈ i⟫
  have later {i b j} (hj : M.mem j s) (ib : i = b ∨ M.mem i b) (bj : M.mem b j) : M.mem i j :=
    ib.elim (fun eq => eq.symm ▸ bj) ((limit.1.mem hj).transitive b bj i)
  have boundTwo i j (hi : M.mem i s) (hj : M.mem j s) :
      ∃ b, M.mem b s ∧ (i = b ∨ M.mem i b) ∧ (j = b ∨ M.mem j b) := by
    rcases limit.1.compare_eq_l Z.1 hi hj with eq | ij | ji
    · exact ⟨j, hj, Or.inl eq, Or.inl rfl⟩
    · exact ⟨j, hj, Or.inr ij, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inl rfl, Or.inr ji⟩
  have above i (hi : M.mem i s) : ∃ j, M.mem j s ∧ Rd_entry_d j s T ∧ M.mem i j := by
    obtain_dep ⟨t, ht, it⟩ := limit.2.2 i hi
    obtain_dep ⟨j, hj, js, le⟩ := tree.order.cofinal s hs limit t ht
    exact ⟨j, hj, js, le.elim (fun eq => eq ▸ it)
      (fun tj => (limit.1.mem hj).transitive t tj i it)⟩
  have cofinal i (hi : M.mem i s) : ∃ j, M.mem j H ∧ M.mem i j := by
    obtain_dep ⟨b, hb, ib, ab⟩ := boundTwo i a hi ha
    by_cases nonempty : ∃ r, M.mem r Δ
    · have sub : M.MemberSubset Δ s := fun r hr => ((readDrop r).mp hr).1
      obtain_dep ⟨m, hm, greatest⟩ := ZF.finite_max_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega limit.1 finite sub nonempty
      obtain_dep ⟨c, hc, bc, mc⟩ := boundTwo b m hb (sub m hm)
      obtain_dep ⟨j, hj, js, cj⟩ := above c hc
      have bj := later hj bc cj
      have mj := later hj mc cj
      exact ⟨j, (readH j).mpr ⟨hj, js, later hj ab bj, fun r hr =>
        later hj ((greatest r hr).elim Or.inr Or.inl) mj⟩, later hj ib bj⟩
    · obtain_dep ⟨j, hj, js, bj⟩ := above b hb
      exact ⟨j, (readH j).mpr ⟨hj, js, later hj ab bj, fun r hr => (nonempty ⟨r, hr⟩).elim⟩,
        later hj ib bj⟩
  obtainₛ B, _relation, readB := ⟪i, j ∈ H | Rd_entry_d(i, j, T)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have refl i (hi : M.mem i H) : Rd_entry_d i i B :=
    (readB i i).mpr ⟨hi, hi, tree.order.refl i
      (tree.order.ordinal.transitive s hs i ((readH i).mp hi).1)⟩
  have directed : Di_order_d H B := by
    refine ⟨refl, ?_, ?_, ?_⟩
    · intro i j k ij jk
      obtain ⟨hi, _, oldIJ⟩ := (readB i j).mp ij
      obtain ⟨_, hk, oldJK⟩ := (readB j k).mp jk
      exact (readB i k).mpr ⟨hi, hk, tree.order.trans i j k oldIJ oldJK⟩
    · intro i j ij
      have edge := (readB i j).mp ij
      exact ⟨edge.1, edge.2.1⟩
    · intro i j hi hj
      rcases tree.order.chain i j s ((readH i).mp hi).2.1 ((readH j).mp hj).2.1 with ij | ji
      · exact ⟨j, hj, (readB i j).mpr ⟨hi, hj, ij⟩, refl j hj⟩
      · exact ⟨i, hi, refl i hi, (readB j i).mpr ⟨hj, hi, ji⟩⟩
  refine ⟨H, B, readH, directed, readB, cofinal, ?_⟩
  intro i j hi ij js
  obtain ⟨his, _, ai, dropBelow⟩ := (readH i).mp hi
  apply maps.available i j ij
  intro r ir rj different blocked
  have irOrd := (tree.order.forward i r ir).resolve_left (fun eq => different eq.symm)
  rcases blocked with ra | eq | rd
  · have ia := (limit.1.mem ha).transitive r ra i irOrd
    exact KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem his).transitive a ai i ia)
  · have ia : M.mem i a := eq ▸ irOrd
    exact KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem his).transitive a ai i ia)
  · have rs := tree.order.trans r j s rj js
    have hrs := (tree.order.forward r s rs).resolve_left (fun eq => noDrop (eq ▸ rd))
    have ri := dropBelow r ((readDrop r).mpr ⟨hrs, rs, rd⟩)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) r ((limit.1.mem hrs).transitive i irOrd r ri)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
