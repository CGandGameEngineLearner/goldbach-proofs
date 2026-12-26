import Conjectures.TriangleLogSaving.Oe03.HiLinks

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}


lemma plenty (h : Model U Y S) (hz : (Z Y).card = 2) : (Z Y).card < (few Y 3).card := by
  have hc : (∑ _i ∈ L,(4:ℕ)) ≤ (∑ i ∈ L,count (Y i)) + 4*(Z Y).card + 3*(few Y 3).card := by
    simp only [Z,few,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hp := count_pos h (mem_range.mp hi)
    split_ifs <;> omega
  have hl : (∑ _i ∈ L,(4:ℕ)) = 64 := by simp [L]
  have ht := total_le h
  omega

lemma collide (h : Model U Y S) (hz : (Z Y).card = 2) (hs : ¬(few Y 2).Nonempty)
    {i j : ℕ} (hi : i ∈ few Y 3) (hj : j ∈ few Y 3) :
    ¬Disjoint (support (Y i)) (support (Y j)) := by
  have large (k : ℕ) (hk : k ∈ L) (hn : Y k ≠ 0) : 3 ≤ count (Y k) :=
    Nat.lt_of_not_le (fun hg => hs ⟨k,mem_filter.mpr ⟨hk,hn,hg⟩⟩)
  intro he
  have hxi : 3 ≤ count (Y i) := large i (mem_filter.mp hi).1 (mem_filter.mp hi).2.1
  have hxj : 3 ≤ count (Y j) := large j (mem_filter.mp hj).1 (mem_filter.mp hj).2.1
  have h1 := (few_elem h hi).1
  have h2 := (few_elem h hj).1
  have hbig : 6 ≤ count (Y (i ^^^ j)) := by
    rw [h.yxor _ h1 _ h2]
    have hxy := count_xor (Y i) (Y j)
    rw [disjoint_iff_inter_eq_empty.mp he,card_empty] at hxy
    omega
  have hc : (∑ _i ∈ L,(4:ℕ)) < (∑ i ∈ L,count (Y i)) + 4*(Z Y).card +
      (L.filter (fun i => count (Y i) % 2 = 1)).card := by
    simp only [Z,card_filter,mul_sum,← sum_add_distrib]
    apply sum_lt_sum
    · intro k hk
      have hh := large k hk
      split_ifs <;> omega
    · exact ⟨i ^^^ j,mem_range.mpr (lim h1 h2),by omega⟩
  have hl : (∑ _i ∈ L,(4:ℕ)) = 64 := by simp [L]
  have ht := total_le h
  have ho := odd_le h
  omega

lemma no_rank_three (h : Model U Y S) (m : Moves U M) (hz : (Z Y).card = 2) : False := by
  have hx : ∃ i ∈ few Y 3, ∀ j ∈ few Y 3, Y i ≠ Y j → linked (Y i) (Y j) = true := by
    by_cases hs : (few Y 2).Nonempty
    · obtain ⟨i,hi⟩ := hs
      have hi3 := few_mono Y (by decide : 2 ≤ 3) hi
      exact ⟨i,hi3, fun j hj hn => force_link h m hz hi3 hj hn (.inl hi)⟩
    · obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt (plenty h hz))
      exact ⟨i,hi,fun j hj hn => force_link h m hz hi hj hn (.inr (collide h hz hs hi hj))⟩
  obtain ⟨i,hi,hprop⟩ := hx
  obtain ⟨j,hj,hne⟩ := out_of h (few Y 3) (filter_subset _ _) (plenty h hz) (Y i)
  obtain ⟨hfive,huniq⟩ := linked_properties (hprop j hj hne.symm)
  have hc : (∑ _i ∈ L,(4:ℕ)) ≤ (∑ i ∈ L,count (Y i)) + 4*(Z Y).card +
      (4-count (Y i))*(L.filter (fun x => Y x = Y i)).card +
      (4-count (Y j))*(L.filter (fun x => Y x = Y j)).card := by
    simp only [Z,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    have uniq (hni : Y k ≠ Y i) (hn : Y k ≠ 0) (hl : count (Y k) ≤ 3) : Y k = Y j :=
      huniq _ (hprop k (mem_filter.mpr ⟨hk,hn,hl⟩) hni.symm)
    by_cases hik : Y k = Y i
    · rw [hik]
      simp only [ite_true]
      omega
    by_cases hjk : Y k = Y j
    · rw [hjk]
      simp only [ite_true]
      omega
    have hh := uniq hik
    split_ifs <;> omega
  have hi' := Nat.mul_le_mul_left (4-count (Y i)) (fiber_count h (Y i))
  have hj' := Nat.mul_le_mul_left (4-count (Y j)) (fiber_count h (Y j))
  rw [hz] at hi' hj'
  have hl : (∑ _i ∈ L,(4:ℕ)) = 64 := by simp [L]
  have ht := total_le h
  have hi3 := (few_elem h hi).2.2.2
  have hj3 := (few_elem h hj).2.2.2
  omega

end O3.Hi
