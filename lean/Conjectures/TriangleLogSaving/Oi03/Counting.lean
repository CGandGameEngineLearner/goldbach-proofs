import Mathlib
import Conjectures.TriangleLogSaving.Oi03.Data

/- Coding -/

namespace Orchard.Book
open Finset

theorem cells_and (u v : ℕ) : cells (u &&& v) = cells u ∩ cells v := by
  ext x
  simp only [mem_cells,Nat.testBit_and,Bool.and_eq_true,mem_inter]
  tauto

theorem cells_or (u v : ℕ) : cells (u ||| v) = cells u ∪ cells v := by
  ext x
  simp only [mem_cells,Nat.testBit_or,Bool.or_eq_true,mem_union]
  tauto

theorem zero_c : cells 0 = ∅ := by
  ext x
  simp [mem_cells]

theorem same (u v : ℕ) : cells u = cells v ↔ u % 2^171 = v % 2^171 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hx : x < 171
    · have e : x ∈ D := mem_range.mpr hx
      have eq : x ∈ cells u ↔ x ∈ cells v := by rw [h]
      rw [mem_cells,mem_cells,and_iff_right e,and_iff_right e] at eq
      rw [decide_eq_true hx,Bool.true_and,Bool.true_and,Bool.eq_iff_iff]
      exact eq
    · simp [hx]
  · intro h
    ext x
    rw [mem_cells,mem_cells]
    refine and_congr_right fun hx => ?_
    have lt : x < 171 := mem_range.mp hx
    have eq := congrArg (fun j => j.testBit x) h
    simp only [Nat.testBit_mod_two_pow,lt,decide_true,Bool.true_and] at eq
    rw [eq]

def below (u v : ℕ) := (u &&& v) % 2^171 == u % 2^171
def apart (u v : ℕ) := (u &&& v) % 2^171 == 0

theorem below_iff (u v : ℕ) : below u v = true ↔ cells u ⊆ cells v := by
  rw [below, beq_iff_eq,← same,cells_and, inter_eq_left]

theorem apart_iff (u v : ℕ) : apart u v = true ↔ Disjoint (cells u) (cells v) := by
  rw [apart, beq_iff_eq, disjoint_iff_inter_eq_empty, ← cells_and,← zero_c,same]
  simp

def cover : List ℕ → ℕ
  | [] => 0
  | i :: l => rowCode i ||| cover l

theorem cover_ok (rows : ∀ i ∈ I, r i = cells (rowCode i)) (l : List ℕ)
    (h : ∀ i ∈ l, i ∈ I) : cells (cover l) = l.toFinset.biUnion r := by
  induction l with
  | nil => simp [cover,zero_c]
  | cons i l ih =>
    have hi := h i (List.mem_cons_self ..)
    have hl : ∀ j ∈ l, j ∈ I := fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [cover,cells_or,ih hl,← rows i hi,List.toFinset_cons,biUnion_insert]

theorem par_sub {i : ℕ} (h : i ∈ P) : i ∈ I :=
  mem_range.mpr ((mem_range.mp h : i < 26).trans (by decide : 26 < 175))

def included (u : ℕ) := (List.range 26).filter fun i => below (rowCode i) u

theorem included_ok (rows : ∀ i ∈ I, r i = cells (rowCode i)) (u i : ℕ) :
    i ∈ included u ↔ i ∈ P ∧ r i ⊆ cells u := by
  rw [included,List.mem_filter,List.mem_range, below_iff]
  rw [← Finset.mem_range]
  exact and_congr_right fun h => by rw [rows i (par_sub h)]

end Orchard.Book

/- Select3 -/

namespace Orchard.Repair
open Finset Book

def wordW : ℕ := 82741965410464740272330497193699511112190595172895
def size (x : ℕ) := (List.range 171).countP x.testBit
def good (u : ℕ) : Bool :=
  (size (u &&& wordW) % 2 == 0) &&
  (u.testBit 164 != u.testBit 99) && (u.testBit 164 != u.testBit 121)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 50000000 in
theorem table : W = cells wordW := by decide +kernel

theorem length (u : ℕ) : size u = (cells u).card := by
  rw [size,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter u.testBit),
    List.toFinset_filter, List.toFinset_range]
  rfl

theorem criterion (u : ℕ) : good u = true ↔ pass3 (cells u) := by
  rw [pass3,table, ← cells_and, Nat.even_iff, ← length]
  simp only [sep,mem_cells,show 164 ∈ D by decide,show 99 ∈ D by decide,
    show 121 ∈ D by decide,true_and,good,Bool.and_eq_true,beq_iff_eq]
  cases u.testBit 164 <;> cases u.testBit 99 <;> cases u.testBit 121 <;> simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 180000000 in
theorem check : candidates.filter good = broad ∧ thin.all good = true ∧
    (thin ++ broad).toFinset.card = 27 ∧
    (thin ++ broad).all (fun u => decide (u < 2^171)) = true ∧
    candidates.all (fun u => decide (size u ≤ 85)) = true := by decide +kernel

theorem bound (u : ℕ) (hu : u ∈ candidates) : 85 < (D \ cells u).card := by
  have hs := of_decide_eq_true (List.all_eq_true.mp check.2.2.2.2 u hu)
  rw [length] at hs
  rw [card_sdiff_of_subset (small u)]
  have : D.card = 171 := card_range _
  omega

theorem sol_eq : solutions = (thin ++ broad).toFinset.image cells := by
  ext U
  simp only [solutions,core,wing,mem_union,List.mem_toFinset, List.mem_map,
    mem_image,List.mem_append,or_and_right,exists_or]

theorem number : solutions.card = 27 := by
  rw [sol_eq,card_image_of_injOn]
  · exact check.2.2.1
  · intro u hu v hv e
    have low : ∀ x ∈ (thin ++ broad).toFinset, x < 2^171 :=
      fun x hx => of_decide_eq_true (List.all_eq_true.mp check.2.2.2.1 x (List.mem_toFinset.mp hx))
    have s := (same u v).mp e
    rw [Nat.mod_eq_of_lt (low u hu),Nat.mod_eq_of_lt (low v hv)] at s
    exact s

theorem all_pass {U : Finset ℕ} (h : U ∈ solutions) : pass3 U := by
  rw [sol_eq] at h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  apply (criterion _).mp
  rcases List.mem_append.mp (List.mem_toFinset.mp hu) with g|g
  · exact List.all_eq_true.mp check.2.1 u g
  · rw [← check.1] at g
    exact (List.mem_filter.mp g).2

theorem choose {U : Finset ℕ} (h : U ∈ family) (ok : pass3 U) : U ∈ wing := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  apply List.mem_toFinset.mpr
  rw [← check.1]
  exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,(criterion _).mpr ok⟩,rfl⟩
end Orchard.Repair
