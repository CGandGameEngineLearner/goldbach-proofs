import Conjectures.TriangleLogSaving.Gr01.Core

namespace GR

private lemma positive (C H : Finset ℤ) (F : Node → Finset ℤ) (n : ℕ) :
    ∀ a ∈ reach C H F n, 0 ∈ a.1 := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    intro a ha
    rw [reach] at ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp ha
    rcases Finset.mem_union.mp hab with h|h
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_insert_of_mem (ih b hb)
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
      exact ih b hb

private lemma branches (U : Finset Node) (N : Node → Finset Node) (B : ℕ)
    (h : ∀ a, (N a).card ≤ B) : (U.biUnion N).card ≤ U.card * B := by
  calc
    _ ≤ ∑ a ∈ U, (N a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ U, B := Finset.sum_le_sum fun a _ => h a
    _ = _ := by simp

theorem bound (C H : Finset ℤ) (F : Node → Finset ℤ) (d : ℕ) (hd : 0 < d)
    (hF : ∀ a, (F a).card ≤ d) (n m k : ℕ) :
    ((reach C H F n).filter fun a => a.1.card = m ∧ a.2.card = k).card ≤
      (2*d)^(m+k) * C.card^(m-1) * H.card^k := by
  induction n generalizing m k with
  | zero =>
    by_cases h : 1 = m ∧ 0 = k
    · obtain ⟨rfl,rfl⟩ := h
      simp [reach, Finset.filter_singleton]
      omega
    · simp [reach, Finset.filter_singleton, h]
  | succ n ih =>
    let U := reach C H F n
    let X := U.filter fun a => a.1.card + 1 = m ∧ a.2.card = k
    let Y := U.filter fun a => a.1.card = m ∧ a.2.card + 1 = k
    let B := (2*d)^(m+k) * C.card^(m-1) * H.card^k
    have hx : 2 * (X.biUnion (nextX C F)).card ≤ B := by
      by_cases h : X.Nonempty
      · obtain ⟨a, ha⟩ := h
        obtain ⟨haU, hm, hk⟩ := Finset.mem_filter.mp ha
        have hpos := Finset.card_pos.mpr (show a.1.Nonempty from ⟨0,positive C H F n a haU⟩)
        have hsub : X ⊆ U.filter (fun b => b.1.card = a.1.card ∧ b.2.card = k) := by
          intro b hb
          obtain ⟨hbU,hbm,hbk⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hbU, by omega, hbk⟩
        have hle := (Finset.card_le_card hsub).trans (ih a.1.card k)
        have hnext (b : Node) : (nextX C F b).card ≤ d * C.card := by
          unfold nextX
          refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
          rw [Finset.card_product]
          exact Nat.mul_le_mul_right _ (hF b)
        refine (Nat.mul_le_mul_left 2 ((branches X _ _ hnext).trans
          (Nat.mul_le_mul_right _ hle))).trans ?_
        have he : C.card^(a.1.card-1) * C.card = C.card^a.1.card := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
        unfold B
        rw [← hm, Nat.add_sub_cancel, show a.1.card + 1 + k = a.1.card + k + 1 by omega,
          pow_succ (2*d), ← he]
        exact le_of_eq (by ring)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp
    have hy : 2 * (Y.biUnion (nextY H F)).card ≤ B := by
      by_cases h : Y.Nonempty
      · obtain ⟨a, ha⟩ := h
        obtain ⟨haU, hm, hk⟩ := Finset.mem_filter.mp ha
        have hsub : Y ⊆ U.filter (fun b => b.1.card = m ∧ b.2.card = a.2.card) := by
          intro b hb
          obtain ⟨hbU,hbm,hbk⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hbU, hbm, by omega⟩
        have hle := (Finset.card_le_card hsub).trans (ih m a.2.card)
        have hnext (b : Node) : (nextY H F b).card ≤ d * H.card := by
          unfold nextY
          refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
          rw [Finset.card_product]
          exact Nat.mul_le_mul_right _ (hF b)
        refine (Nat.mul_le_mul_left 2 ((branches Y _ _ hnext).trans
          (Nat.mul_le_mul_right _ hle))).trans ?_
        unfold B
        rw [← hk, ← Nat.add_assoc, pow_succ (2*d), pow_succ H.card]
        exact le_of_eq (by ring)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp
    have hsub : ((reach C H F (n+1)).filter fun a => a.1.card = m ∧ a.2.card = k) ⊆
        X.biUnion (nextX C F) ∪ Y.biUnion (nextY H F) := by
      intro a ha
      obtain ⟨hU, hm, hk⟩ := Finset.mem_filter.mp ha
      rw [reach] at hU
      obtain ⟨b,hb,hab⟩ := Finset.mem_biUnion.mp hU
      rcases Finset.mem_union.mp hab with h|h
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
        have he := Finset.card_insert_of_notMem (Finset.mem_filter.mp ht).2
        apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, he.symm.trans hm, hk⟩, h⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
        have he := Finset.card_insert_of_notMem (Finset.mem_filter.mp ht).2
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hm, he.symm.trans hk⟩, h⟩
    refine ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans ?_
    change _ ≤ B
    omega

end GR
