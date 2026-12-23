import Conjectures.TriangleLogSaving.Jd03.Coverage

open Finset
open JRSeven (D I)
namespace JD03

lemma apart_iff (a b : Bool) : a ≠ b ↔ (a = true ↔ ¬ b = true) := by
  cases a <;> cases b <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma outside : ∀ x ∈ D, x ∉ touched → ∀ i ∈ B, (bits i).testBit x = false := by
  decide +kernel

def hits (x : ℕ) := B.filter fun i => (bits i).testBit x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma sparse : ∀ x ∈ D, x ≠ 81 → (hits x).card ≤ 1 := by decide +kernel

-- All nine new rows contain 81. Three other points and a deletion
-- together can spoil at most four of them.
lemma dense {y z w : ℕ} (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (ny : y ≠ 81) (nz : z ≠ 81) (nw : w ≠ 81) : Survives 81 y z w := by
  intro e
  have h : ¬ B ⊆ insert e (hits y ∪ hits z ∪ hits w) := by
    intro inc
    have := (card_le_card inc).trans (card_insert_le _ _)
    have := card_union_le (hits y ∪ hits z) (hits w)
    have := card_union_le (hits y) (hits z)
    have := sparse y hy ny
    have := sparse z hz nz
    have := sparse w hw nw
    have := size_B
    omega
  obtain ⟨i, hi, ho⟩ := not_subset.mp h
  have hI := (mem_filter.mp hi).1
  simp only [mem_insert, mem_union, not_or] at ho
  have off {a : ℕ} (ha : a ∈ D) (hn : i ∉ hits a) : side i a = false := by
    rw [side_bit hI ha]
    exact Bool.eq_false_iff.mpr (fun he => hn (mem_filter.mpr ⟨hi,he⟩))
  exact ⟨i,hI,ho.1,by rw [at_center hi, off hy ho.2.1.1]; decide,
    (off hz ho.2.1.2).trans (off hw ho.2.2).symm⟩

-- In the original table, if every surviving separator of x,y also
-- separates u,v, the JR06 two-point certificate forces u into {x,y}.
lemma pin {x y u v e : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hu : u ∈ D)
    (lt : x < y)
    (cross : ∀ i, C28.Single x y e i → (u ∈ C28.R i ↔ v ∉ C28.R i)) :
    u ∈ ({x,y} : Finset ℕ) := by
  apply C28.pair_core (e := e) hx hy hu lt.ne lt.le
  intro i hi j hj
  have a := cross i hi
  have b := cross j hj
  constructor
  · intro hd
    rw [mem_union, a, b]
    by_contra! h
    exact disjoint_left.mp hd h.1 h.2
  · intro sub
    rw [a, b]
    exact or_iff_not_imp_left.mpr (fun hvj hvi => hvj (not_not.mpr (sub hvi)))

lemma original {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (lt : x < y) (zw : z ≠ w) (nx : x ≠ 81) (ny : y ≠ 81)
    (diff : (x = z → y ≠ w) ∧ (y = z → x ≠ w))
    (safe : z = 81 ∨ w = 81 → x ∉ touched ∧ y ∉ touched) :
    Survives x y z w := by
  intro e
  by_contra hn
  have cross (i : ℕ) (hi : C28.Single x y e i) : z ∈ C28.R i ↔ w ∉ C28.R i := by
    have sep : side i x ≠ side i y := by
      rw [apart_iff, old_entry hi.1 hx (.inl nx), old_entry hi.1 hy (.inl ny)]
      have h := hi.2.2
      rw [inter_comm, ← filter_mem_eq_inter, filter_insert, filter_singleton] at h
      by_cases ax : x ∈ C28.R i <;> by_cases ay : y ∈ C28.R i <;>
        simp [ax, ay, lt.ne] at h ⊢
    have miss : z = 81 ∨ w = 81 → i ∉ B := by
      intro h hb
      obtain ⟨a,b⟩ := safe h
      apply sep
      rw [side_bit hi.1 hx, side_bit hi.1 hy, outside x hx a i hb, outside y hy b i hb]
    have h : side i z ≠ side i w := fun eq => hn ⟨i,hi.1,hi.2.1,sep,eq⟩
    rw [apart_iff, old_entry hi.1 hz (or_iff_not_imp_left.mpr
      fun a => miss (.inl (not_not.mp a))), old_entry hi.1 hw (or_iff_not_imp_left.mpr
      fun a => miss (.inr (not_not.mp a)))] at h
    exact h
  have az := pin hx hy hz lt cross
  have aw := pin (e := e) (v := z) hx hy hw lt (fun i hi => by
    rw [cross i hi, not_not])
  simp only [mem_insert, mem_singleton] at az aw
  rcases az with a|a <;> rcases aw with b|b
  · exact zw (a.trans b.symm)
  · exact diff.1 a.symm b.symm
  · exact diff.2 a.symm b.symm
  · exact zw (a.trans b.symm)

lemma ordered {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (lt : x < y) (zw : z ≠ w) (diff : (x = z → y ≠ w) ∧ (y = z → x ≠ w)) :
    Survives x y z w := by
  by_cases hq : z = 81 ∨ w = 81
  · by_cases ht : x ∈ touched ∨ y ∈ touched
    · rcases hq with rfl|rfl
      · rcases ht with a|a
        · exact special hx hy hw lt.ne a diff.1 diff.2
        · exact swap_left (special hy hx hw lt.ne' a diff.2 diff.1)
      · apply swap_right
        have a : x = 81 → y ≠ z := fun h g => diff.2 g h
        have b : y = 81 → x ≠ z := fun h g => diff.1 g h
        rcases ht with t|t
        · exact special hx hy hz lt.ne t a b
        · exact swap_left (special hy hx hz lt.ne' t b a)
    · obtain ⟨a,b⟩ := not_or.mp ht
      have h : 81 ∈ touched := by decide
      exact original hx hy hz hw lt zw (fun e => a (e.symm ▸ h))
        (fun e => b (e.symm ▸ h)) diff (fun _ => ⟨a,b⟩)
  obtain ⟨nz,nw⟩ := not_or.mp hq
  by_cases nx : x = 81
  · subst x
    exact dense hy hz hw lt.ne' nz nw
  by_cases ny : y = 81
  · subst y
    exact swap_left (dense hx hz hw nx nz nw)
  exact original hx hy hz hw lt zw nx ny diff (fun h => (hq h).elim)

lemma separates {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (xy : x ≠ y) (zw : z ≠ w) (diff : (x = z → y ≠ w) ∧ (y = z → x ≠ w)) :
    Survives x y z w := by
  rcases xy.lt_or_gt with lt|gt
  · exact ordered hx hy hz hw lt zw diff
  · exact swap_left (ordered hy hx hz hw gt zw diff.symm)

end JD03
