import Conjectures.TriangleLogSaving.Oe02.HiPlaneDefs
import Conjectures.TriangleLogSaving.Oe03.Base

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}

lemma yi0 (h : Model U Y S) : Y 0 = 0 := by
  have hh := h.yxor 0 (by decide) 0 (by decide)
  simpa using hh

lemma count_pos (h : Model U Y S) {i : ℕ} (hi : i < 16) (hn : Y i ≠ 0) :
    0 < count (Y i) := by
  by_contra! hz
  have : support (Y i) = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  exact hn (support_eq (h.ybound i hi) (by decide) (by rw [this]; simp [support]))

lemma total_le (h : Model U Y S) :
    ∑ i ∈ L, count (Y i) ≤ 48 := by
  have hr (i : ℕ) (hi : i ∈ L) :
      support (Y i) = S.filter (fun j => (Y i).testBit j) := by
    ext j
    exact ⟨fun hj => mem_filter.mpr ⟨h.sub _ (mem_range.mp hi) hj, (mem_filter.mp hj).2⟩,
      fun hj => mem_filter.mpr ⟨h.ssub (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩⟩
  have hc (j : ℕ) : (L.filter fun i => (Y i).testBit j).card ≤ 8 := by
    apply half_of_shifts
    intro a ha b hb h1 h2
    rw [h.yxor _ ha _ hb, Nat.testBit_xor, h1, h2]
    decide
  calc
    _ = ∑ i ∈ L, ∑ j ∈ S, if (Y i).testBit j then (1:ℕ) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [count, hr i hi, card_filter]
    _ = ∑ j ∈ S, (L.filter fun i => (Y i).testBit j).card := by
      rw [sum_comm]
      simp only [card_filter]
    _ ≤ ∑ _j ∈ S, 8 := sum_le_sum (fun j _ => hc j)
    _ ≤ 48 := by simp only [sum_const, smul_eq_mul]; have := h.small; omega

lemma odd_le (h : Model U Y S) : (L.filter fun i => count (Y i) % 2 = 1).card ≤ 8 := by
  apply half_of_shifts
  intro i hi j hj hi' hj'
  rw [h.yxor _ hi _ hj]
  have := count_xor (Y i) (Y j)
  omega

lemma short_lb (h : Model U Y S) :
    4 ≤ 2 * (Z Y).card + (few Y 2).card := by
  have hd : (∑ _i ∈ L, (4:ℕ)) ≤
      (∑ i ∈ L, count (Y i)) + 4 * (Z Y).card + 2 * (few Y 2).card +
        (L.filter (fun i => count (Y i) % 2 = 1)).card := by
    simp only [Z, few, card_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hc := @count_pos U Y S h i (mem_range.mp hi)
    split_ifs <;> omega
  simp only [L, sum_const, smul_eq_mul, card_range] at hd
  have ht := total_le h
  have ho := odd_le h
  unfold L at ht ho
  omega

lemma fiber_count (h : Model U Y S) (y : ℕ) :
    (L.filter fun i => Y i = y).card ≤ (Z Y).card := by
  by_cases hy : (L.filter fun i => Y i = y).Nonempty
  · obtain ⟨j,hj⟩ := hy
    obtain ⟨hj,eqj⟩ := mem_filter.mp hj
    apply card_le_card_of_injOn (fun i => i ^^^ j)
    · intro i hi
      obtain ⟨hi,eqi⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr (lim (mem_range.mp hi) (mem_range.mp hj)), ?_⟩
      rw [h.yxor _ (mem_range.mp hi) _ (mem_range.mp hj), eqi, eqj, Nat.xor_self]
    · intro i _ k _ he
      simpa using congrArg (fun t => t ^^^ j) he
  · simp [not_nonempty_iff_eq_empty.mp hy]

lemma small_kernel (h : Model U Y S) {i j : ℕ} (hi : i < 16) (hj : j < 16)
    (hni : Y i ≠ 0) (hnj : Y j ≠ 0) (hd : Y i ≠ Y j) :
    (Z Y).card ≤ 4 := by
  let A := L.filter fun t => Y t = Y i
  have hA : (Z Y).card ≤ A.card := by
    apply card_le_card_of_injOn (fun t => t ^^^ i)
    · intro t ht
      obtain ⟨ht,eqt⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨mem_range.mpr (lim (mem_range.mp ht) hi), ?_⟩
      rw [h.yxor _ (mem_range.mp ht) _ hi, eqt, Nat.zero_xor]
    · intro t _ k _ he
      simpa using congrArg (fun t => t ^^^ i) he
  have hdis : Disjoint (Z Y) A := by
    apply disjoint_left.mpr
    intro t ht ht'
    exact hni ((mem_filter.mp ht').2.symm.trans (mem_filter.mp ht).2)
  have hu : (Z Y ∪ A).card ≤ 8 := by
    refine half_bound _ (union_subset (filter_subset _ _) (filter_subset _ _)) j hj ?_
    intro t ht hp
    have ht' : t < 16 := by
      rcases mem_union.mp ht with hz | hz <;> exact mem_range.mp (mem_filter.mp hz).1
    have hh := h.yxor t ht' j hj
    simp only [Z, A, mem_union, mem_filter] at ht hp
    rcases ht with ⟨_,he⟩|⟨_,he⟩ <;> rw [he] at hh
    · rw [Nat.zero_xor] at hh
      exact hp.elim (fun ha => hnj (hh.symm.trans ha.2))
        (fun ha => hd (ha.2.symm.trans hh))
    · rcases hp with ha|ha
      · exact hd (Nat.xor_eq_zero_iff.mp (hh.symm.trans ha.2))
      · have hm := congrArg (fun s => Y i ^^^ s) (hh.symm.trans ha.2)
        exact hnj (by simpa using hm)
  rw [card_union_of_disjoint hdis] at hu
  omega

lemma singleton (h : Model U Y S) (i : ℕ) (hi : i < 16) (hc : count (Y i) = 1) :
    Y i = 2^164 := by
  obtain ⟨p, hp⟩ := card_eq_one.mp hc
  obtain ⟨_,he⟩ := h.lift i hi [p] (by simp) (by simp [hp])
  simp only [fold, List.foldr_cons, List.foldr_nil, Nat.xor_zero] at he
  have hp' : p ∈ I := h.ssub (h.sub i hi (by simp [hp]))
  have huniq : ∀ t ∈ I, ep t = 0 → t = 164 := by decide +kernel
  have ht := huniq p hp' he
  subst p
  apply support_eq (h.ybound i hi) (by decide)
  rw [hp]
  ext x
  simp only [support, I, mem_singleton, mem_filter, mem_range, Nat.testBit_two_pow,
    decide_eq_true_eq]
  omega

lemma out_of (h : Model U Y S) (f : Finset ℕ) (hs : f ⊆ L)
    (hl : (Z Y).card < f.card) (y : ℕ) : ∃ x ∈ f, Y x ≠ y := by
  by_contra! hh
  have le : f ⊆ L.filter (fun i => Y i = y) :=
    fun x hx => mem_filter.mpr ⟨hs hx, hh x hx⟩
  exact hl.not_ge ((card_le_card le).trans (fiber_count h y))

end O3.Hi
