import Conjectures.TriangleLogSaving.Gv01.VEdges
import Conjectures.TriangleLogSaving.Gv01.Local

namespace GV01.Norm
open Finset

def bit (S : Finset ℕ) (i : ℕ) : ℕ := if i ∈ S then 1 else 0
def left (S : Finset ℕ) (l i : ℕ) := bit S (l+2*i)
def right (S : Finset ℕ) (l i : ℕ) := bit S (l+7999942-2*i)

lemma bit_le (S : Finset ℕ) (i : ℕ) : bit S i ≤ 1 := by
  unfold bit
  split <;> omega

lemma bit_one {S : Finset ℕ} {i : ℕ} : bit S i = 1 ↔ i ∈ S := by
  simp [bit]

lemma b_odd {x : ℕ} (h : x ∈ B) : x % 2 = 1 := by
  obtain ⟨⟨_,hu⟩,hp⟩ := mem_B.mp h
  have := hp.eq_two_or_odd
  omega

structure Span (S : Finset ℕ) (l : ℕ) : Prop where
  lo : l ∈ S
  hi : l+7999942 ∈ S
  inside : ∀ x ∈ S, l ≤ x ∧ x ≤ l+7999942
  even : ∀ x ∈ S, x ≤ l+3999970 → (x-l) % 2 = 0

lemma spanB : Span B 8000001 := by
  refine ⟨endpoints.1, endpoints.2.1, endpoints.2.2, ?_⟩
  intro x hx _
  have := b_odd hx
  have := endpoints.2.2 x hx
  omega

lemma pair_iff {S : Finset ℕ} {j : ℕ} : 0 < R S j ↔ ∃ x ∈ S, x+j ∈ S := by
  simp [R, card_pos, Finset.Nonempty]

lemma spanC {C : Finset ℕ} (hs : C ⊆ I)
    (hr : ∀ j ∈ Icc 3999972 n, R C j = R B j) : ∃ l, Span C l := by
  have far (x y : ℕ) (hx : x ∈ C) (hy : y ∈ C) (h : x+3999972 ≤ y) :
      y-x ≤ 7999942 ∧ (y-x) % 2 = 0 := by
    have hpos : 0 < R C (y-x) := pair_iff.mpr
      ⟨x,hx, by rwa [Nat.add_sub_of_le (show x ≤ y by omega)]⟩
    have := mem_I.mp (hs hy)
    rw [hr (y-x) (by rw [mem_Icc,n]; omega)] at hpos
    obtain ⟨a,ha,hb⟩ := pair_iff.mp hpos
    have := endpoints.2.2 a ha
    have := endpoints.2.2 _ hb
    have := b_odd ha
    have := b_odd hb
    omega
  have hpos : 0 < R C 7999942 := by
    rw [hr _ (by rw [mem_Icc,n]; omega)]
    exact pair_iff.mpr ⟨8000001, endpoints.1, endpoints.2.1⟩
  obtain ⟨l,hl,hu⟩ := pair_iff.mp hpos
  refine ⟨l,hl,hu,?_,?_⟩
  · intro x hx
    constructor
    · by_contra h
      have := far _ _ hx hu (by omega)
      omega
    · by_contra h
      have := far _ _ hl hx (by omega)
      omega
  · intro x hx h
    have := far _ _ hx hu (by omega)
    omega

lemma convR {S : Finset ℕ} {l : ℕ} (h : Span S l) (k : ℕ) (hk : k < 1999986) :
    (∑ j ∈ range (k+1), right S l j * left S l (k-j)) = R S (7999942-2*k) := by
  let f := fun j : ℕ => l+2*(k-j)
  let p := fun j : ℕ => l+7999942-2*j ∈ S ∧ f j ∈ S
  have hc : (∑ j ∈ range (k+1), right S l j * left S l (k-j)) =
      ((range (k+1)).filter p).card := by
    rw [card_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases ha : l+7999942-2*j ∈ S <;> by_cases hb : l+2*(k-j) ∈ S <;>
      simp [left, right, bit, f, ha, hb]
  rw [hc, R]
  have he (j : ℕ) (hj : j ≤ k) : f j + (7999942-2*k) = l+7999942-2*j := by
    unfold f
    omega
  apply card_bij (fun j _ => f j)
  · intro j hj
    obtain ⟨hh,h1,h2⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨h2, by rw [he j (Nat.le_of_lt_succ (mem_range.mp hh))]; exact h1⟩
  · intro j hj i hi heq
    have := mem_range.mp (mem_filter.mp hj).1
    have := mem_range.mp (mem_filter.mp hi).1
    dsimp [f] at heq
    omega
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    have := h.inside x h1
    have := h.inside _ h2
    have := h.even x h1 (by omega)
    let j := k - (x-l)/2
    have hj : j ≤ k := Nat.sub_le _ _
    have hjx : f j = x := by unfold f j; omega
    refine ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩, hjx⟩
    · rwa [← he j hj, hjx]
    · rwa [hjx]

end GV01.Norm

