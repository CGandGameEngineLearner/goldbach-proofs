import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.Cartan
import Mathlib.Data.List.Permutation

namespace LanglandsGroups.ChevalleyAllTypes.Dynkin
open Coords

/-- Cartan matrices are scanned along simultaneous row and column extensions.
The k-th image is appended after checking both entries against all older
vertices. This enumeration does not interchange bond orientations. -/
abbrev MatrixRows := List (List ℤ)

def entry (A : MatrixRows) (i j : ℕ) : ℤ := (A[i]?.getD [])[j]?.getD 0

def compatible (A : MatrixRows) (l : List ℕ) (v : ℕ) : Bool :=
  !l.contains v && entry A l.length l.length == entry A v v &&
    (List.range l.length).all fun i =>
      entry A i l.length == entry A (l[i]?.getD 0) v &&
      entry A l.length i == entry A v (l[i]?.getD 0)

def extend (A : MatrixRows) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (extend A n).flatMap fun l =>
    ((List.range A.length).filter (compatible A l)).map fun v => l ++ [v]

def automorphisms (A : MatrixRows) := extend A A.length

/-- A prefx is a prtl embedding if all its successive one-point
extensions preserve entries and use distinct vertices in range. -/
inductive Embeds (A : MatrixRows) : List ℕ → Prop where
  | nil : Embeds A []
  | snoc {l : List ℕ} {v : ℕ} : Embeds A l → v < A.length →
      compatible A l v = true → Embeds A (l ++ [v])

theorem exact_search (A : MatrixRows) (n : ℕ) (l : List ℕ) :
    l ∈ extend A n ↔ Embeds A l ∧ l.length = n := by
  constructor
  · induction n generalizing l with
    | zero =>
      simp only [extend,List.mem_singleton]
      rintro rfl
      exact ⟨.nil,rfl⟩
    | succ n ih =>
      simp only [extend,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range]
      rintro ⟨s,hs,v,⟨hv,h⟩,rfl⟩
      exact ⟨.snoc (ih s hs).1 hv h,by simp [(ih s hs).2]⟩
  · rintro ⟨h,rfl⟩
    induction h with
    | nil => simp [extend]
    | @snoc l v _ hv he ih =>
      simp only [List.length_append,List.length_singleton,extend,List.mem_flatMap,
        List.mem_map,List.mem_filter,List.mem_range]
      exact ⟨l,ih,v,⟨hv,he⟩,rfl⟩

def classicalMatrix (family : Char) (n : ℕ) : MatrixRows :=
  (List.range n).map fun i => (List.range n).map fun j =>
    if i = j then 2
    else if family = 'D' && max i j + 1 == n then
      if min i j + 3 == n then -1 else 0
    else if min i j + 1 = max i j then
      if (family == 'B' && j+1 == n) || (family == 'C' && i+1 == n) then -2 else -1
    else 0


set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem exceptional_orders :
    (automorphisms (cartan gBase)).length = 1 ∧
    (automorphisms (cartan fBase)).length = 1 ∧
    (automorphisms (cartan (eBase.take 6))).length = 2 ∧
    (automorphisms (cartan (eBase.take 7))).length = 1 ∧
    (automorphisms (cartan eBase)).length = 1 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem d4_permutations : automorphisms (classicalMatrix 'D' 4) =
    [[0,1,2,3],[0,1,3,2],[2,1,0,3],[2,1,3,0],[3,1,0,2],[3,1,2,0]] := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
/-- Permutations of the three outgoing paths of a trivalent tree. Once
the center and their images are given, the remaining vertices are indexed
by distance along their path. -/
def arms (a b c : ℕ) : ℕ :=
  [[a,b,c],[b,c,a],[c,a,b],[a,c,b],[c,b,a],[b,a,c]].countP (· == [a,b,c])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem d_arms (n : ℕ) (hn : 5 ≤ n) : arms (n-3) 1 1 = 2 := by
  have h : n-3 ≠ 1 := by omega
  simp [arms,h,Ne.symm h]

end LanglandsGroups.ChevalleyAllTypes.Dynkin
