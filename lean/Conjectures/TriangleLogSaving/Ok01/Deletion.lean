import Mathlib
import Conjectures.TriangleLogSaving.Ok01.Tables

namespace K
open Finset
open scoped Classical

def dbLimit (u : Bool) (i : ℕ) : ℕ :=
  if u then (if i = 121 then 191 else 140) else (if i = 173 then 241 else 191)

def dbTest (u : Bool) (i : ℕ) (q : List ℕ) : Bool :=
  q.contains i && ((!u) || !(q.contains 173))

def dbPart (t u : Bool) (i : ℕ) : Finset (Finset ℕ) :=
  (deck t).filter fun q => i ∈ q ∧ (u = true → 173 ∉ q)

variable (dbCheck : ∀ t u : Bool, (List.range 176).all (fun i =>
  decide (((pack t).filter (dbTest u i)).length ≤ dbLimit u i)) = true)
include dbCheck in
theorem dbBound (t u : Bool) {i : ℕ} (hi : i ∈ N) :
    (dbPart t u i).card ≤ dbLimit u i := by
  have hi' : i ∈ List.range 176 := List.mem_range.mpr (mem_range.mp hi)
  have hlim := of_decide_eq_true (List.all_eq_true.mp (dbCheck t u) i hi')
  let l := (pack t).filter (dbTest u i)
  have hs : dbPart t u i ⊆ (l.map List.toFinset).toFinset := by
    intro q hq
    obtain ⟨hm, hx, hn⟩ := mem_filter.mp hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, ?_⟩, rfl⟩
    have hz' := List.mem_toFinset.mp hx
    cases u
    · simp [dbTest, hz']
    · have hn' : 173 ∉ z := fun hh => hn rfl (List.mem_toFinset.mpr hh)
      simp [dbTest, hz', hn']
  refine (card_le_card hs).trans ?_
  exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hlim)

include dbCheck in
theorem dbPair (t u : Bool) {x y : ℕ} (hx : x ∈ N) (hy : y ∈ N)
    (hu : u = true → x = 173) :
    (deck t).card ≤
      ((deck t).filter fun q => Disjoint q ({x,y} : Finset ℕ)).card +
        (dbLimit false x + dbLimit u y) := by
  let s := (deck t).filter fun q => Disjoint q ({x,y} : Finset ℕ)
  have hs : deck t ⊆ s ∪ (dbPart t false x ∪ dbPart t u y) := by
    intro q hq
    rw [mem_union, mem_union]
    by_cases h : x ∈ q
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hq, h, by simp⟩))
    by_cases h' : y ∈ q
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hq, h', fun he => (hu he) ▸ h⟩))
    apply Or.inl
    refine mem_filter.mpr ⟨hq, disjoint_left.mpr ?_⟩
    intro z hz hxy
    simp only [mem_insert, mem_singleton] at hxy
    rcases hxy with rfl | rfl
    · exact h hz
    · exact h' hz
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (dbBound dbCheck t false hx) (dbBound dbCheck t u hy))) _))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem dbLength (t : Bool) : 869 ≤ (pack t).length := by
  cases t <;> decide +kernel

include dbCheck in
theorem delete_bound (uni : ∀ t : Bool, ((pack t).map List.toFinset).Nodup) (t : Bool) :
    ∀ E ∈ N.powersetCard 2,
      ((deck t).filter fun q => Disjoint q E).card ≤ (if t then 468 else 457) → E = {121,173} := by
  intro E hE hlow
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hE
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hcard
  have hx : x ∈ N := hsub (by simp)
  have hy : y ∈ N := hsub (by simp)
  have hlen : 869 ≤ (deck t).card := by
    unfold deck
    rw [List.toFinset_card_of_nodup (uni t), List.length_map]
    exact dbLength t
  have hsmall : (if t then 468 else 457) ≤ (468 : ℕ) := by cases t <;> decide
  by_cases h1 : x = 173
  · subst x
    by_cases h2 : y = 121
    · rw [h2, pair_comm]
    have hh := dbPair dbCheck t true hx hy (fun _ => rfl)
    simp [dbLimit, h2] at hh hlow
    omega
  by_cases h2 : y = 173
  · subst y
    by_cases h3 : x = 121
    · rw [h3]
    have hh := dbPair dbCheck t true hy hx (fun _ => rfl)
    rw [pair_comm 173 x] at hh
    simp [dbLimit, h3] at hh hlow
    omega
  have hh := dbPair dbCheck t false hx hy (by simp)
  simp [dbLimit, h1, h2] at hh hlow
  omega

end K
