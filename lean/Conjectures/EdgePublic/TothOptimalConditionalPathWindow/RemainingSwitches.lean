import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingNetworkBase

namespace TothOCW.GoodTraj
open Finset
open scoped Classical
noncomputable section

lemma switch_product_base {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω₀ ω : SwCfg d L N hd) (l : List (SwIdx d L N hd)) (hnd : l.Nodup)
    (hzero : ∀ i ∈ l, ω₀ i = false) (hfixout : ∀ i ∉ l, ω₀ i = ω i) :
    swPerm hL hd ω₀ * (l.map (swAtom ω)).prod = swPerm hL hd ω := by
  have hinj := ports_injective (L := L) (N := N) hL hd
  have hfix : ∀ (j₁ j₂ : SwIdx d L N hd), j₁ ≠ j₂ →
      ∀ v, (v = portA j₂ ∨ v = portB j₂) → swAtom ω j₁ v = v := by
    intro j₁ j₂ hne v hv
    apply swAtom_apply_other
    · intro h
      rcases hv with rfl | rfl
      · exact hne (congrArg Prod.fst (hinj (a₁ := (j₂, false)) (a₂ := (j₁, false)) h)).symm
      · exact hne (congrArg Prod.fst (hinj (a₁ := (j₂, true)) (a₂ := (j₁, false)) h)).symm
    · intro h
      rcases hv with rfl | rfl
      · exact hne (congrArg Prod.fst (hinj (a₁ := (j₂, false)) (a₂ := (j₁, true)) h)).symm
      · exact hne (congrArg Prod.fst (hinj (a₁ := (j₂, true)) (a₂ := (j₁, true)) h)).symm
  have haux : ∀ (ls : List (SwIdx d L N hd)), ls.Nodup → ∀ v,
      (ls.map (swAtom ω)).prod v =
        if swOfVertex hL hd v ∈ ls then swPerm hL hd ω v else v := by
    intro ls hls
    induction ls with
    | nil => intro v; simp
    | cons j tl ih =>
      obtain ⟨hj, htl⟩ := List.nodup_cons.mp hls
      intro v
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih htl v]
      set jv := swOfVertex hL hd v
      have hv := vertex_is_port hL hd v
      have hvp : swPerm hL hd ω v = portA jv ∨ swPerm hL hd ω v = portB jv := by
        rw [← swAtom_self_eq_swPerm]
        change swAtom ω jv v = portA jv ∨ swAtom ω jv v = portB jv
        rcases hv with hA | hB
        · rw [hA, swAtom_apply_portA]; split_ifs <;> simp
        · rw [hB, swAtom_apply_portB]; split_ifs <;> simp
      by_cases he : j = jv
      · have hnot : jv ∉ tl := he ▸ hj
        have hmem_cons : jv ∈ j :: tl := List.mem_cons.mpr (Or.inl he.symm)
        simp only [hnot, hmem_cons, ite_true, ite_false]
        rw [he]
        exact swAtom_self_eq_swPerm hL hd ω v
      · simp only [List.mem_cons, Ne.symm he, false_or]
        by_cases hmem : jv ∈ tl
        · simp only [hmem, ite_true]
          exact hfix j jv he _ hvp
        · simp only [hmem, ite_false]
          exact hfix j jv he _ hv
  ext v
  rw [Equiv.Perm.mul_apply, haux l hnd v]
  set jv := swOfVertex hL hd v
  have hv := vertex_is_port hL hd v
  by_cases hj : jv ∈ l
  · rw [if_pos hj]
    have hz := hzero jv hj
    have hport : swPerm hL hd ω v = portA jv ∨ swPerm hL hd ω v = portB jv := by
      rw [← swAtom_self_eq_swPerm]
      change swAtom ω jv v = portA jv ∨ swAtom ω jv v = portB jv
      rcases hv with hA | hB
      · rw [hA, swAtom_apply_portA]; split_ifs <;> simp
      · rw [hB, swAtom_apply_portB]; split_ifs <;> simp
    have hs : swOfVertex hL hd (swPerm hL hd ω v) = jv := by
      have ht := vertex_is_port hL hd (swPerm hL hd ω v)
      set k := swOfVertex hL hd (swPerm hL hd ω v)
      rcases ht with ht | ht <;> rcases hport with hp | hp
      · exact congrArg Prod.fst (hinj (a₁ := (k,false)) (a₂ := (jv,false)) (ht.symm.trans hp))
      · exact congrArg Prod.fst (hinj (a₁ := (k,false)) (a₂ := (jv,true)) (ht.symm.trans hp))
      · exact congrArg Prod.fst (hinj (a₁ := (k,true)) (a₂ := (jv,false)) (ht.symm.trans hp))
      · exact congrArg Prod.fst (hinj (a₁ := (k,true)) (a₂ := (jv,true)) (ht.symm.trans hp))
    rw [← swAtom_self_eq_swPerm hL hd ω₀, hs]
    simp [swAtom,hz]
  · rw [if_neg hj, ← swAtom_self_eq_swPerm hL hd ω₀, ← swAtom_self_eq_swPerm hL hd ω]
    unfold swAtom
    rw [hfixout _ hj]

end
end TothOCW.GoodTraj
