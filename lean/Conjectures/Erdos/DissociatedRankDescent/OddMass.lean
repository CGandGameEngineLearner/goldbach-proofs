import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Independent

open Finset RankDescentLift

namespace RankDescent

/-- Ternary words grouped by parity of the number of nonzero coordinates. -/
def pair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | r + 1 =>
    let (e, o) := pair r
    (e + 2 * o, o + 2 * e)

def evenCount (r : ℕ) : ℕ := (pair r).1
def oddCount (r : ℕ) : ℕ := (pair r).2

theorem evenCount_succ (r : ℕ) : evenCount (r + 1) = evenCount r + 2 * oddCount r := by
  simp [evenCount, oddCount, pair]

theorem oddCount_succ (r : ℕ) : oddCount (r + 1) = oddCount r + 2 * evenCount r := by
  simp [evenCount, oddCount, pair]

theorem oddCount_mono : Monotone oddCount := by
  apply monotone_nat_of_le_succ
  intro r
  rw [oddCount_succ]
  exact Nat.le_add_right _ _

private theorem odd_subset_insert_cases {x : ℤ} {U B : Finset ℤ}
    (h : U ⊆ insert x B) : U ⊆ B ∨ ∃ V ⊆ B, insert x V = U := by
  simpa only [powerset_insert, mem_union, mem_image, mem_powerset] using mem_powerset.mpr h

/-- A maximum independent subset represents every original point as
a difference of two subset sums. -/
private theorem odd_represent {A B : Finset ℤ} (hB : B ⊆ A) (hb : Independent B)
    (hc : B.card = dim A) (x : ℤ) (hx : x ∈ A) :
    ∃ U ⊆ B, ∃ V ⊆ B, U.sum id - V.sum id = x := by
  classical
  by_cases hxb : x ∈ B
  · exact ⟨{x}, singleton_subset_iff.mpr hxb, ∅, empty_subset _, by simp⟩
  by_contra! hno
  have hn (U : Finset ℤ) (hU : U ⊆ B) : x ∉ U := fun h => hxb (hU h)
  have hmore : Independent (insert x B) := by
    intro U hU' V hV' heq
    rcases odd_subset_insert_cases hU' with hU | ⟨U, hU, rfl⟩ <;>
      rcases odd_subset_insert_cases hV' with hV | ⟨V, hV, rfl⟩
    · exact hb U hU V hV heq
    · rw [sum_insert (hn V hV)] at heq
      exact (hno U hU V hV (sub_eq_iff_eq_add.mpr heq)).elim
    · rw [sum_insert (hn U hU)] at heq
      exact (hno V hV U hU (sub_eq_iff_eq_add.mpr heq.symm)).elim
    · rw [sum_insert (hn U hU), sum_insert (hn V hV)] at heq
      rw [hb U hU V hV (add_left_cancel heq)]
  have hle := le_dim (insert_subset hx hB) hmore
  rw [card_insert_of_notMem hxb, hc] at hle
  omega

/-- A new odd generator flips the parity for each of its two nonzero signs. -/
private def extendParity (x : ℤ) (A B : Finset ℤ) : Finset ℤ :=
  A ∪ B.image (fun y => x + y) ∪ B.image (fun y => y - x)

private theorem extendParity_card (x : ℤ) (A B : Finset ℤ) :
    (extendParity x A B).card ≤ A.card + 2 * B.card := by
  have hp : (B.image (fun y => x + y)).card ≤ B.card := card_image_le
  have hn : (B.image (fun y => y - x)).card ≤ B.card := card_image_le
  unfold extendParity
  exact (card_union_le _ _).trans
    ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega))

private def parityMem (E O : Finset ℤ) (d : ℤ) : Prop :=
  (d ∈ E ∧ Even d) ∨ (d ∈ O ∧ Odd d)

/-- Track both parities since each new generator exchanges their contributions. -/
private theorem parity_cover (B : Finset ℤ) (hb : ∀ x ∈ B, Odd x) :
    ∃ E O : Finset ℤ, E.card ≤ evenCount B.card ∧ O.card ≤ oddCount B.card ∧
      ∀ U ⊆ B, ∀ V ⊆ B, parityMem E O (U.sum id - V.sum id) := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨{0}, ∅, by decide, by decide, ?_⟩
    intro U hU V hV
    left
    simp_all
  | insert x B hx ih =>
    have hxo := hb x (mem_insert_self _ _)
    obtain ⟨E, O, hE, hO, hd⟩ := ih (fun i hi => hb i (mem_insert_of_mem hi))
    refine ⟨extendParity x E O, extendParity x O E, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hx, evenCount_succ]
      exact (extendParity_card x E O).trans (by omega)
    · rw [card_insert_of_notMem hx, oddCount_succ]
      exact (extendParity_card x O E).trans (by omega)
    have keep (d : ℤ) (h : parityMem E O d) :
        parityMem (extendParity x E O) (extendParity x O E) d := by
      rcases h with ⟨hm, he⟩ | ⟨hm, ho⟩
      · exact Or.inl ⟨mem_union_left _ (mem_union_left _ hm), he⟩
      · exact Or.inr ⟨mem_union_left _ (mem_union_left _ hm), ho⟩
    have hn (U : Finset ℤ) (hU : U ⊆ B) : x ∉ U := fun h => hx (hU h)
    intro U hU' V hV'
    rcases odd_subset_insert_cases hU' with hU | ⟨U, hU, rfl⟩ <;>
      rcases odd_subset_insert_cases hV' with hV | ⟨V, hV, rfl⟩
    · exact keep _ (hd U hU V hV)
    · rw [sum_insert (hn V hV), id_eq, add_comm x, ← sub_sub]
      rcases hd U hU V hV with ⟨hm, he⟩ | ⟨hm, ho⟩
      · exact Or.inr ⟨mem_union_right _ (mem_image.mpr ⟨_, hm, rfl⟩), he.sub_odd hxo⟩
      · exact Or.inl ⟨mem_union_right _ (mem_image.mpr ⟨_, hm, rfl⟩), ho.sub_odd hxo⟩
    · rw [sum_insert (hn U hU), id_eq, add_sub_assoc]
      rcases hd U hU V hV with ⟨hm, he⟩ | ⟨hm, ho⟩
      · exact Or.inr ⟨mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨_, hm, rfl⟩)), hxo.add_even he⟩
      · exact Or.inl ⟨mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨_, hm, rfl⟩)), hxo.add_odd ho⟩
    · rw [sum_insert (hn U hU), sum_insert (hn V hV), add_sub_add_left_eq_sub]
      exact keep _ (hd U hU V hV)

/-- Both signs of a positive odd member use words of odd support, and all
these signed values are distinct. -/
theorem odd_dim_count (O : Finset ℤ) (ho : ∀ i ∈ O, 0 < i ∧ Odd i) :
    2 * O.card ≤ oddCount (dim O) := by
  obtain ⟨B, hB, hb, hc⟩ := dim_witness O
  obtain ⟨E, D, _, hD, hd⟩ := parity_cover B (fun x hx => (ho x (hB hx)).2)
  have memD (x : ℤ) (hx : Odd x) (hm : parityMem E D x) : x ∈ D := by
    rcases hm with ⟨_, he⟩ | ⟨h, _⟩
    · exact (Int.not_even_iff_odd.mpr hx he).elim
    · exact h
  have hboth (x : ℤ) (hx : x ∈ O) : x ∈ D ∧ -x ∈ D := by
    obtain ⟨U, hU, V, hV, he⟩ := odd_represent hB hb hc x hx
    refine ⟨memD x (ho x hx).2 ?_, memD (-x) (ho x hx).2.neg ?_⟩
    · rw [← he]
      exact hd U hU V hV
    · rw [← he, neg_sub]
      exact hd V hV U hU
  let N := O.image (fun x => -x)
  have hdis : Disjoint O N := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨y, hy, he⟩ := mem_image.mp hx'
    have := (ho x hx).1
    have := (ho y hy).1
    omega
  have hsub : O ∪ N ⊆ D := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (hboth x h).1
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact (hboth y hy).2
  have hcard : N.card = O.card := card_image_of_injective _ neg_injective
  have hle := (card_le_card hsub).trans hD
  rwa [card_union_of_disjoint hdis, hcard, ← two_mul, hc] at hle

end RankDescent
