import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Ledger
import Conjectures.TriangleLogSaving.Oi02.Sets

/- TripleData -/

namespace Orchard.Trip
open Finset

def stripe (i : ℕ) := if i ∈ lost then 0 else rowCode i
def tests (x : ℕ) := (List.range 175).reverse.filter fun i => (col2 x).testBit i
def dropRow (a p : ℕ) := a ^^^ (a &&& p)
def others (x : ℕ) := dropRow (2^171-1) (2^x)
def indices (a : ℕ) := (List.range 171).filter fun x => a.testBit x
def value (x y z : ℕ) : ℕ := if y < z ∧ mismatch x y x z = true then 1 else 0
def total (x a b : ℕ) : ℕ :=
  ((indices a).map fun y => ((indices b).map (value x y)).sum).sum
def stop (a b k : ℕ) := if a = 0 ∨ b = 0 then 0 else k

def visit (x : ℕ) : List ℕ → ℕ → ℕ → Bool → ℕ
  | [], a, b, _ => stop a b (total x a b)
  | i :: l, a, b, d =>
    let p := stripe i
    stop a b (visit x l (a &&& p) b d +
      (visit x l (dropRow a p) (b &&& p) d +
      if d then visit x l (dropRow a p) (dropRow b p) false else 0))

def counted (x : ℕ) := visit x (tests x) (others x) (others x) true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem transpose_rows : ((List.range 175).all fun i => (List.range 171).all fun x =>
    (stripe i).testBit x == (col2 x).testBit i) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem sum_counted : ((List.range 171).map counted).sum = 270 := by decide +kernel
end Orchard.Trip

/- TripFacts -/

namespace Orchard.Trip
open Finset Book

def Rect (x a b : ℕ) := ∑ y ∈ cells a, ∑ z ∈ cells b, value x y z

theorem cut_eq (a p : ℕ) : cells (dropRow a p) = cells a \ cells p := by
  ext x
  simp only [mem_sdiff,mem_cells,dropRow,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit x <;> cases p.testBit x <;> simp

theorem other_eq (x : ℕ) : cells (others x) = D.erase x := by
  rw [others,cut_eq]
  ext y
  simp only [mem_sdiff,mem_cells,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,
    D,mem_erase,mem_range,decide_eq_true_eq]
  grind

theorem member (i y : ℕ) (hi : i < 175) (hy : y ∈ D) :
    y ∈ cells (stripe i) ↔ (col2 y).testBit i = true := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp transpose_rows i (List.mem_range.mpr hi))
    y (List.mem_range.mpr (mem_range.mp hy))
  rw [mem_cells,and_iff_right hy,beq_iff_eq.mp e]

theorem forced {x y z i : ℕ} (hi : i ∈ tests x) (hy : y ∈ D) (hz : z ∈ D)
    (by' : y ∉ cells (stripe i)) (bz : z ∉ cells (stripe i)) :
    ((col2 x ^^^ col2 y) &&& (col2 x ^^^ col2 z)).testBit i = true := by
  obtain ⟨hi',hx⟩ := List.mem_filter.mp hi
  have h := List.mem_range.mp (List.mem_reverse.mp hi')
  rw [member _ _ h hy] at by'
  rw [member _ _ h hz] at bz
  simp [Nat.testBit_and,Nat.testBit_xor,hx,by',bz]

theorem one_gap {x y z i j : ℕ} (hi : i ∈ tests x) (hj : j ∈ tests x)
    (hy : y ∈ D) (hz : z ∈ D) (mi : mismatch x y x z = true)
    (ay : y ∉ cells (stripe i)) (az : z ∉ cells (stripe i))
    (by' : y ∉ cells (stripe j)) (bz : z ∉ cells (stripe j)) : i = j := by
  simp [mismatch] at mi
  exact sparse_unique mi i j (forced hi hy hz ay az) (forced hj hy hz by' bz)

def Budget (x a b : ℕ) (l : List ℕ) (d : Bool) :=
  ∀ y ∈ cells a, ∀ z ∈ cells b, mismatch x y x z = true →
    ∀ i ∈ l, y ∉ cells (stripe i) → z ∉ cells (stripe i) → d = true

theorem Budget.narrow {x a b c e i : ℕ} {l : List ℕ} {d : Bool}
    (h : Budget x a b (i :: l) d) (u : cells c ⊆ cells a) (v : cells e ⊆ cells b) :
    Budget x c e l d :=
  fun y hy z hz m j hj => h y (u hy) z (v hz) m j (List.mem_cons_of_mem i hj)

theorem spent {x i : ℕ} {l : List ℕ} (a b : ℕ)
    (h : ∀ j ∈ i :: l, j ∈ tests x) (hd : i ∉ l) :
    Budget x (dropRow a (stripe i)) (dropRow b (stripe i)) l false := by
  intro y hy z hz mi j hj by' bz
  rw [cut_eq] at hy hz
  obtain ⟨ya,ay⟩ := mem_sdiff.mp hy
  obtain ⟨zb,az⟩ := mem_sdiff.mp hz
  have e := one_gap (h i (List.mem_cons_self ..)) (h j (List.mem_cons_of_mem _ hj))
    (small a ya) (small b zb) mi ay az by' bz
  exact (hd (e ▸ hj)).elim

theorem empty_rect {x a b i : ℕ} {l : List ℕ} (h : Budget x a b (i :: l) false) :
    Rect x (dropRow a (stripe i)) (dropRow b (stripe i)) = 0 := by
  rw [Rect,cut_eq,cut_eq]
  refine sum_eq_zero fun y hy => sum_eq_zero fun z hz => ?_
  obtain ⟨ya,ay⟩ := mem_sdiff.mp hy
  obtain ⟨zb,az⟩ := mem_sdiff.mp hz
  have no : ¬ mismatch x y x z = true := fun e =>
    Bool.false_ne_true (h y ya z zb e i (List.mem_cons_self ..) ay az)
  simp [value,no]

theorem indexed (a : ℕ) (f : ℕ → ℕ) :
    ((indices a).map f).sum = ∑ y ∈ cells a, f y := by
  have h : (indices a).Nodup := List.nodup_range.filter _
  have he : (indices a).toFinset = cells a := by
    ext i
    simp only [indices,List.mem_toFinset,List.mem_filter,List.mem_range,mem_cells,D,mem_range]
  rw [← List.sum_toFinset f h,he]

theorem total_eq (x a b : ℕ) : total x a b = Rect x a b := by
  rw [total,indexed,Rect]
  exact sum_congr rfl fun y _ => indexed b (value x y)

theorem stop_eq {a b x k : ℕ} (h : k = Rect x a b) : stop a b k = Rect x a b := by
  unfold stop
  split
  · rename_i e
    rcases e with rfl | rfl <;> simp [Rect,zero_c]
  · exact h

theorem rect_split (x a b p : ℕ) :
    Rect x (a &&& p) b +
      (Rect x (dropRow a p) (b &&& p) + Rect x (dropRow a p) (dropRow b p)) =
    Rect x a b := by
  simp only [Rect,cells_and,cut_eq]
  rw [← sum_add_distrib]
  simp_rw [sum_inter_add_sum_sdiff]

theorem visit_ok (x : ℕ) (l : List ℕ) (a b : ℕ) (d : Bool)
    (h : ∀ j ∈ l, j ∈ tests x) (hn : l.Nodup) (hc : Budget x a b l d) :
    visit x l a b d = Rect x a b := by
  induction l generalizing a b d with
  | nil => rw [visit]; exact stop_eq (total_eq x a b)
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    have tail : ∀ j ∈ l, j ∈ tests x := fun j hj => h j (List.mem_cons_of_mem i hj)
    have s (u : ℕ) : cells (u &&& stripe i) ⊆ cells u :=
      by rw [cells_and]; exact inter_subset_left
    have t (u : ℕ) : cells (dropRow u (stripe i)) ⊆ cells u :=
      by rw [cut_eq]; exact sdiff_subset
    rw [visit]
    apply stop_eq
    rw [ih _ _ _ tail hl (hc.narrow (s a) (Subset.refl _)),
        ih _ _ _ tail hl (hc.narrow (t a) (s b))]
    cases d with
    | true =>
      rw [ite_eq_left rfl,ih _ _ _ tail hl (spent a b h hi)]
      exact rect_split x a b _
    | false =>
      have e := rect_split x a b (stripe i)
      rw [empty_rect hc] at e
      exact e

theorem counted_eq (x : ℕ) :
    counted x = ∑ y ∈ D.erase x, ∑ z ∈ D.erase x, value x y z := by
  have hd : (tests x).Nodup := (List.nodup_reverse.mpr List.nodup_range).filter _
  have hc : Budget x (others x) (others x) (tests x) true := fun _ _ _ _ _ _ _ _ _ => rfl
  rw [counted,visit_ok x _ _ _ _ (fun _ h => h) hd hc,Rect,other_eq]
end Orchard.Trip

/- Triples2 -/

namespace Orchard
open Finset Trip
theorem triple_count (hc : ∀ {x y z t : ℕ}, x ∈ D → y ∈ D → z ∈ D → t ∈ D →
    (fails x y z t ↔ mismatch x y z t = true)) : T.card = 270 := by
  classical
  have e : T.card = ∑ x ∈ D, counted x := by
    rw [T,card_filter,sum_product,sum_product]
    refine sum_congr rfl fun x hx => ?_
    have er : D.erase x = D.filter fun y => x ≠ y := by
      ext y
      rw [mem_erase,mem_filter]
      exact ⟨fun h => ⟨h.2,Ne.symm h.1⟩,fun h => ⟨Ne.symm h.2,h.1⟩⟩
    rw [counted_eq,er,sum_filter]
    refine sum_congr rfl fun y hy => ?_
    by_cases hxy : x = y
    · simp [hxy]
    rw [ite_eq_left hxy,sum_filter]
    refine sum_congr rfl fun z hz => ?_
    by_cases hxz : x = z
    · simp [hxz]
    · simp [value,hxy,hxz,hc hx hy hx hz]
  rw [e,D,←List.toFinset_range,List.sum_toFinset counted List.nodup_range]
  exact sum_counted
end Orchard
