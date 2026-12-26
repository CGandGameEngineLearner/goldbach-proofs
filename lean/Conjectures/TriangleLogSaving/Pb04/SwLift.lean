import Conjectures.TriangleLogSaving.Pb04.SwHead
import Conjectures.TriangleLogSaving.Pb04.SwTree

namespace F.Switch
open Finset Cup Cup.PB06

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem oldEq {i : ℕ} (hi : i ∈ masterIx) :
    older i = (M0 ∪ fixedThree).erase (normRow i) := by
  have hm := alphabet_test.2.2.1 hi
  rw [older,M0,union_assoc,← master_rows]
  ext X
  rw [mem_erase]
  constructor
  · intro h
    rcases mem_union.mp h with hb | hg
    · exact ⟨fun e => (validLetter hm).1.2.1 (e ▸ hb),mem_union_left _ hb⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    exact ⟨fun e => hn (distinct (alphabet_test.2.2.1 hj) hm e),
      mem_union_right _ (mem_image_of_mem normRow hj)⟩
  · rintro ⟨ne,h⟩
    rcases mem_union.mp h with hb|hg
    · exact mem_union_left _ hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    exact mem_union_right _ (mem_image_of_mem normRow (mem_erase.mpr
      ⟨fun e => ne (congrArg normRow e),hj⟩))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem fresh {q : Move} (hq : q ∈ winners) : paint (side q.2) ∉ M0 ∪ fixedThree := by
  obtain ⟨_,hn,hv⟩ := alphabet_test.2.2.2.2.1 q hq
  rw [normalized_side,M0,union_assoc,← master_rows]
  intro h
  rcases mem_union.mp h with hb|hg
  · exact (validLetter hv).1.2.1 hb
  obtain ⟨j,hj,he⟩ := mem_image.mp hg
  exact hn ((distinct (alphabet_test.2.2.1 hj) hv he) ▸ hj)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem recover {z : ℕ → ℝ} {drop : ℕ} (hd : drop ∈ range 184)
    (hz : ∀ i ∈ range 184, i ≠ drop → lin (Run.row i) z = 0) : ∀ x ∈ D, z x = 0 := by
  have rest : lin (Run.row drop) z = 0 := by
    apply Run.extinguish (s := []) (by decide +kernel) z hd (by simp)
    exact fun i hi _ hn => hz i hi hn
  apply Twin.baseRank
  intro i hi
  have hh : i < 181 := mem_range.mp hi
  have eq : Run.row i = Twin.row main i := by rw [Run.row,Run.sig,ite_eq_left hh]; rfl
  rw [← eq]
  by_cases h : i = drop
  · rw [h,rest]
  exact hz i (mem_range.mpr (by omega)) h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem restore {q : Move} (hq : q ∈ winners) {p : Dual.Plan}
    (hp : Dual.Sound p q.2) (hd : p.drop ∈ range 184) (hr : Run.row p.drop = normRow q.1) :
    safe pos (B ∪ F.Switch.realize q) := by
  rw [layout]
  have hi := (alphabet_test.2.2.2.2.1 q hq).1
  rw [oldEq hi,← hr,← Run.table]
  let new := paint (side q.2)
  let old := (range 184).image Run.row
  have nold : new ∉ old := by unfold old; rw [Run.table]; exact fresh hq
  intro C hc f g pf pg he
  rcases mem_insert.mp hc with h | h
  · subst C
    have ok : safe pos old := by unfold old; rw [Run.table]; exact fullSafe
    apply ok _ (mem_image_of_mem _ hd) f g pf pg
    intro U hu
    exact he U (mem_erase.mpr ⟨fun e => nold (show paint (side q.2) ∈ old by rw [← e]; exact (mem_erase.mp hu).2),mem_insert_of_mem hu⟩)
  obtain ⟨_,ho⟩ := mem_erase.mp h
  obtain ⟨e,hee,rfl⟩ := mem_image.mp ho
  let z := fun x => f x - g x
  let m := fun x => f x + g x
  have pm : pos m := fun x hx => add_pos (pf x hx) (pg x hx)
  have bal (U : Finset ℕ) (hu : U ∈ insert new (old.erase (Run.row p.drop)))
      (hn : U ≠ Run.row e) (nz : lin U z ≠ 0) : lin U m = 0 := by
    have hx := he U (mem_erase.mpr ⟨hn,hu⟩)
    have hne : lin U f - lin U g ≠ 0 := by rw [← Run.sub_lin]; exact nz
    rw [show m = (fun x => f x + g x) from rfl,Run.sum_lin]
    exact (mul_eq_zero.mp (show (lin U f - lin U g) * (lin U f + lin U g) = 0 by
      nlinarith [hx])).resolve_left hne
  have b (i : ℕ) (hi : i ∈ range 184) (hne : i ≠ p.drop) (no : Run.noisy z e i) :
      lin (Run.row i) m = 0 :=
    bal _ (mem_insert_of_mem (mem_erase.mpr ⟨Run.row_ne i hi _ hd hne,mem_image_of_mem Run.row hi⟩))
      (Run.row_ne i hi _ hee no.1) no.2
  have cross : Dual.Adjacent p z e := fun i hi ni j hj nj ne u v =>
    TQuad.adj_ok pm (b i hi ni u) (b j hj nj v) (Run.row_ne i hi j hj ne)
  have ext : Dual.Extends p q.2 z e := by
    intro hn i hi ni nz
    have freshRow (j : ℕ) (hj : j ∈ range 184) : new ≠ Run.row j :=
      fun e => nold (e.symm ▸ mem_image_of_mem Run.row hj)
    exact TQuad.adj_ok pm (bal _ (mem_insert_self _ _) (freshRow _ hee) hn)
      (b i hi ni nz) (freshRow i hi)
  exact fun x hx => sub_eq_zero.mp (recover hd (Dual.remove hp cross ext) x hx)

end F.Switch
