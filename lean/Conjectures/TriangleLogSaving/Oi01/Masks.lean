import Mathlib
import Conjectures.TriangleLogSaving.Oi01.Data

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

/- Simple -/

namespace Orchard.Book
open Finset

variable (rows : ∀ i ∈ I, r i = cells (rowCode i))
def certified (u : ℕ) : Bool :=
  cover (included u) == u &&
  (included u).all fun i =>
    !(below (rowCode i) (cover ((included u).filter (fun j => j != i))))

def clean (u : ℕ) : Bool :=
  (included u).all fun i => (included u).all fun j =>
    i == j || apart (rowCode i) (rowCode j)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private theorem checked : candidates.all certified = true := by decide +kernel

include rows in
theorem ready {u : ℕ} (hu : u ∈ candidates) :
    (included u).toFinset.biUnion r = cells u ∧
    ∀ L ∈ P.powerset, cells u = L.biUnion r → L = (included u).toFinset := by
  have cert := List.all_eq_true.mp checked u hu
  rw [certified,Bool.and_eq_true,beq_iff_eq] at cert
  have hi (i : ℕ) (mem : i ∈ included u) : i ∈ I :=
    par_sub ((included_ok rows u i).mp mem).1
  refine ⟨by rw [← cover_ok rows _ hi,cert.1],?_⟩
  intro L hL eq
  have sub : L ⊆ (included u).toFinset := by
    intro i h
    refine List.mem_toFinset.mpr ((included_ok rows u i).mpr ⟨mem_powerset.mp hL h,?_⟩)
    rw [eq]
    exact fun x hx => mem_biUnion.mpr ⟨i,h,hx⟩
  apply Subset.antisymm sub
  intro i hit
  have mem := List.mem_toFinset.mp hit
  have e := List.all_eq_true.mp cert.2 i mem
  by_contra no
  let other := (included u).filter (fun j => j != i)
  have hoth : ∀ j ∈ other, j ∈ I :=
    fun j hj => hi j (List.mem_filter.mp hj).1
  have inc : cells (rowCode i) ⊆ cells (cover other) := by
    rw [← rows _ (hi i mem),cover_ok rows _ hoth]
    intro x hx
    have ha := ((included_ok rows u i).mp mem).2 hx
    rw [eq] at ha
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp ha
    have ne : j ≠ i := fun he => no (he ▸ hj)
    exact mem_biUnion.mpr ⟨j,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub hj),by simp [ne]⟩),hxj⟩
  have ev := (below_iff _ _).mpr inc
  change (!below (rowCode i) (cover other)) = true at e
  simp [ev] at e

include rows in
theorem simple_ok {u : ℕ} (hu : u ∈ candidates) : simple (cells u) ↔ clean u = true := by
  have key := ready rows hu
  have hi (i : ℕ) (mem : i ∈ included u) : i ∈ P :=
    ((included_ok rows u i).mp mem).1
  unfold clean
  constructor
  · rintro ⟨L,hL,hc,hd⟩
    rw [key.2 L hL hc] at hd
    refine List.all_eq_true.mpr fun i h => List.all_eq_true.mpr fun j g => ?_
    rw [Bool.or_eq_true,beq_iff_eq,apart_iff,← rows i (par_sub (hi i h)),← rows j (par_sub (hi j g))]
    exact or_iff_not_imp_left.mpr (hd i (List.mem_toFinset.mpr h) j (List.mem_toFinset.mpr g))
  · intro clean
    refine ⟨(included u).toFinset,mem_powerset.mpr (fun i h => hi i (List.mem_toFinset.mp h)),key.1.symm,?_⟩
    intro i fi j fj ne
    have h := List.mem_toFinset.mp fi
    have g := List.mem_toFinset.mp fj
    have ca := List.all_eq_true.mp (List.all_eq_true.mp clean i h) j g
    rw [Bool.or_eq_true,beq_iff_eq,apart_iff,← rows i (par_sub (hi i h)),← rows j (par_sub (hi j g))] at ca
    exact ca.resolve_left ne

end Orchard.Book

/- Count -/

namespace Orchard.Book
open Finset
noncomputable section
open scoped Classical

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private theorem counts : candidates.toFinset.card = 165 ∧
    (candidates.toFinset.filter (fun u => clean u = false)).card = 59 ∧
    ∀ u ∈ candidates.toFinset, u < 2^171 := by decide +kernel

theorem inject {u v : ℕ} (hu : u ∈ candidates.toFinset)
    (hv : v ∈ candidates.toFinset) (eq : cells u = cells v) : u = v := by
  have same := (same u v).mp eq
  rw [Nat.mod_eq_of_lt (counts.2.2 u hu),Nat.mod_eq_of_lt (counts.2.2 v hv)] at same
  exact same

theorem image_family : family = candidates.toFinset.image cells := by
  ext V
  simp only [family,List.mem_toFinset,List.mem_map,mem_image]

theorem total : family.card = 165 := by
  rw [image_family,card_image_of_injOn]
  · exact counts.1
  · exact fun _ hu _ hv e => inject hu hv e

theorem complex (rows : ∀ i ∈ I, r i = cells (rowCode i)) :
    (family.filter fun U => ¬ simple U).card = 59 := by
  rw [image_family, filter_image, card_image_of_injOn]
  · have eq : (candidates.toFinset.filter fun u => ¬ simple (cells u)) =
        candidates.toFinset.filter (fun u => clean u = false) := by
      apply filter_congr
      intro u hu
      rw [simple_ok rows (List.mem_toFinset.mp hu),Bool.not_eq_true]
    rw [eq]
    exact counts.2.1
  · intro u hu v hv e
    exact inject (mem_filter.mp hu).1 (mem_filter.mp hv).1 e
end
end Orchard.Book
