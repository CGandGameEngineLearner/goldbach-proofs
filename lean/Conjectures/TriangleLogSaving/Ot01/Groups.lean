import Conjectures.TriangleLogSaving.Ot01.Semantics
import Conjectures.TriangleLogSaving.Ot01.Necessity
import Conjectures.TriangleLogSaving.Ot01.Rank

namespace OT01
open Finset
open scoped Classical

def P (X : Family) := X.filter fun C => block (mark C) < 6
def G (X : Family) (j : ℕ) := X.filter fun C => block (mark C) = j
noncomputable def idle (X : Family) (j : ℕ) := G X j \ act X
abbrev Rules (X : Family) := ∀ C ∈ X, regular C
abbrev Tests (Y : Family) (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h →
  ∃ C ∈ Y, flag (mark C) i = true

variable {X : Family} {C : Finset ℕ} {j : ℕ}

lemma oldP (h : C ∈ P X) : C ∈ X := (mem_filter.mp h).1
lemma oldG (h : C ∈ G X j) : C ∈ X := (mem_filter.mp h).1
lemma keyG (h : C ∈ G X j) : block (mark C) = j := (mem_filter.mp h).2
lemma zeroP (a : Rules X) (h : C ∈ P X) : total C = 0 ∧ Silent (mark C) 14 35 :=
  initial (a _ (oldP h)) (mem_filter.mp h).2

lemma passiveP (e : eleven X) (a : Rules X) : P X ⊆ X \ act X := by
  intro C hc
  have o := oldP hc
  refine mem_sdiff.mpr ⟨o,fun h => ?_⟩
  exact (live_iff (e.2.1 C o).1.1).mp (mem_filter.mp h).2 (zeroP a hc).1

lemma six (e : eleven X) (a : Rules X) : 6 ≤ (P X).card := by
  have h : range 6 ⊆ (P X).image (fun C => block (mark C)) := by
    intro i hi
    have h6 := mem_range.mp hi
    obtain ⟨C,hc,flagged⟩ := need e.2.2.1.2 i (by omega)
    have b := assign (a _ hc) (i := i) (by omega) flagged
    rw [part,ite_eq_left h6] at b
    exact mem_image.mpr ⟨C,mem_filter.mpr ⟨hc,b ▸ h6⟩,b⟩
  exact (card_range 6).symm.le.trans ((card_le_card h).trans card_image_le)

lemma pre (e : eleven X) (a : Rules X) :
    Tests (G X 6) 6 8 ∧ Tests (G X 7) 8 10 ∧ Tests (G X 8) 10 14 := by
  have key : ∀ i, i < 14 → ∃ C ∈ G X (part i), flag (mark C) i = true := by
    intro i hi
    obtain ⟨C,hc,flagged⟩ := need e.2.2.1.2 i (by omega)
    exact ⟨C,mem_filter.mpr ⟨hc,assign (a _ hc) hi flagged⟩,flagged⟩
  refine ⟨?_,?_,?_⟩ <;> intro i l h <;> have r := key i (by omega) <;>
    unfold part at r <;> split_ifs at r <;> first | exact r | omega

lemma counts (e : eleven X) (a : Rules X) :
    1 ≤ (G X 6).card ∧ 1 ≤ (G X 7).card ∧ 1 ≤ (G X 8).card := by
  obtain ⟨h,t,w⟩ := pre e a
  obtain ⟨c,cc,_⟩ := h 6 le_rfl (by decide)
  obtain ⟨f,ff,_⟩ := t 8 le_rfl (by decide)
  obtain ⟨k,kk,_⟩ := w 10 le_rfl (by decide)
  exact ⟨card_pos.mpr ⟨_,cc⟩,card_pos.mpr ⟨_,ff⟩,card_pos.mpr ⟨_,kk⟩⟩

lemma unshared {i k : ℕ} (h : i ≠ k) : Disjoint (G X i) (G X k) :=
  disjoint_left.mpr fun _ hi hk => h ((keyG hi).symm.trans (keyG hk))

lemma tight {R S T : Family} (h : R ⊆ G X 6) (s : S ⊆ G X 7) (t : T ⊆ G X 8) :
    (P X ∪ (R ∪ (S ∪ T))).card = (P X).card + (R.card + (S.card + T.card)) := by
  have pq {Y : Family} {i : ℕ} (p : 6 ≤ i) (u : Y ⊆ G X i) : Disjoint (P X) Y := by
    apply disjoint_left.mpr
    intro C hc hy
    have b := (mem_filter.mp hc).2
    rw [keyG (u hy)] at b
    exact (not_lt_of_ge p) b
  have d : Disjoint (P X) (R ∪ (S ∪ T)) :=
    disjoint_union_right.mpr ⟨pq le_rfl h,disjoint_union_right.mpr
      ⟨pq (by decide) s,pq (by decide) t⟩⟩
  have f : Disjoint R (S ∪ T) := disjoint_union_right.mpr
    ⟨Disjoint.mono h s (unshared (by decide)),Disjoint.mono h t (unshared (by decide))⟩
  rw [card_union_of_disjoint d,card_union_of_disjoint f,
    card_union_of_disjoint (Disjoint.mono s t (unshared (by decide)))]

lemma inside : P X ∪ (G X 6 ∪ (G X 7 ∪ G X 8)) ⊆ X :=
  union_subset (filter_subset _ _) (union_subset (filter_subset _ _)
    (union_subset (filter_subset _ _) (filter_subset _ _)))

lemma limited (e : eleven X) (a : Rules X) :
    (G X 6).card + (G X 7).card + (G X 8).card ≤ 5 ∧
    (idle X 6).card + (idle X 7).card + (idle X 8).card + (act X).card ≤ 5 := by
  have sz := six e a
  have one := card_le_card (inside (X := X))
  rw [tight (Subset.refl _) (Subset.refl _) (Subset.refl _),e.1] at one
  have bound (j : ℕ) : idle X j ⊆ X \ act X :=
    fun _ h => mem_sdiff.mpr ⟨oldG (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have two := card_le_card (union_subset (passiveP e a)
    (union_subset (bound 6) (union_subset (bound 7) (bound 8))))
  have sub : act X ⊆ X := filter_subset _ _
  have l := card_le_card sub
  have inc (j) : idle X j ⊆ G X j := sdiff_subset
  rw [tight (inc 6) (inc 7) (inc 8),card_sdiff_of_subset sub,e.1] at two
  rw [e.1] at l
  omega

lemma saturate (e : eleven X) (a : Rules X)
    (n : (G X 6).card + (G X 7).card + (G X 8).card = 5) :
    X = P X ∪ (G X 6 ∪ (G X 7 ∪ G X 8)) := by
  apply Eq.symm
  apply eq_of_subset_of_card_le inside
  rw [tight (Subset.refl _) (Subset.refl _) (Subset.refl _),e.1]
  have := six e a
  omega

lemma allActive (d : (idle X j).card = 0) : G X j ⊆ act X :=
  sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp d)

lemma selected (e : eleven X) (a : Rules X) (k : j ∈ ({6,7,8} : Finset ℕ))
    (sub : G X j ⊆ act X) (h : C ∈ G X j) :
    ∃ i, (mark C,i) ∈ catalogue j ∧ i < 32 ∧ color C i := by
  have sm := (e.2.1 _ (oldG h)).1
  exact description sm (a _ (oldG h)) k (keyG h)
    ((live_iff sm.1).mp (mem_filter.mp (sub h)).2)

end OT01
