import Conjectures.TriangleLogSaving.Oz03.ZMasks
import Conjectures.TriangleLogSaving.Oz03.Zp1Base

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

/- The first 181 readings retain the compact indices of Ou01.
   Each of the two extra readings is a verified Ou02 repair.
   The sum and difference reduction uses Ou01.General (Apache-2.0). -/
namespace OZ03Rows1
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem same_bits : ∀ i ∈ range 181, code i = PairErasure.code i := by
  decide +kernel

theorem old_row (i : ℕ) (hi : i < 181) : row i = PairErasure.row i := by
  rw [row,PairErasure.row,same_bits i (mem_range.mpr hi)]
  rfl

set_option maxRecDepth 8192 in
private theorem new_rows :
    row 181 = OW02.w (OZ03Ext.first 1) ∧ row 182 = OW02.w (OZ03Ext.second 1) ∧
    OZ03Ext.first 1 < 42 ∧ OZ03Ext.second 1 < 42 ∧ OZ03Ext.pool 1 ⊆ range 42 := by
  decide +kernel

private theorem extra_survives {e k j : ℕ} (he : e < 181) (hj : j < 42)
    (h : OW02.w j ∈ OZ03Ext.pack 1 k) :
    OW02.w j ∈ (PairErasure.M ∪ OZ03Ext.pack 1 k).erase (PairErasure.row e) := by
  have hm : PairErasure.row e ∈ PairErasure.M :=
    mem_image_of_mem _ (mem_range.mpr he)
  refine mem_erase.mpr ⟨?_, mem_union_right _ h⟩
  intro eq
  rw [← eq] at hm
  exact OV03.fix_out (OV03.fix_mem (mem_range.mpr hj)) hm

private theorem survives {e k i : ℕ} (he : e < 181) (hi : i ∈ I.erase e) :
    row i ∈ (PairErasure.M ∪ OZ03Ext.pack 1 k).erase (PairErasure.row e) := by
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  by_cases old : i < 181
  · have ho : i ∈ PairErasure.I := mem_range.mpr old
    rw [old_row _ old]
    exact mem_erase.mpr ⟨fun h => ne (PairErasure.inj ho (mem_range.mpr he) h),
      mem_union_left _ (mem_image_of_mem _ ho)⟩
  have bound : i < 183 := mem_range.mp mem
  obtain ⟨a,b,ha,hb,_⟩ := new_rows
  rcases (show i = 181 ∨ i = 182 by omega) with rfl | rfl
  · rw [a]
    exact extra_survives he ha (mem_insert_of_mem (mem_insert_self _ _))
  · rw [b]
    exact extra_survives he hb (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem last (force : ∀ k ∈ OZ03Ext.pool 1, ∀ e < 181, (OZ03Ext.failMask 1 k).testBit e = false →
    ∀ m d : ℕ → ℝ, PairErasure.Pos m → Scene e m d →
    (PairErasure.obs (OW02.w k) d ≠ 0 → PairErasure.obs (OW02.w k) m = 0) →
    ∀ i ∈ I, lin d i = 0) :
    ∀ k ∈ OZ03Ext.pool 1, ∀ e < 181, (OZ03Ext.failMask 1 k).testBit e = false →
      OZ03Ext.uniqueOn ((PairErasure.M ∪ OZ03Ext.pack 1 k).erase (PairErasure.row e)) := by
  intro k hk e he clear w v hw hv sq
  let m := fun x => w x + v x
  let d := fun x => w x - v x
  have pos : PairErasure.Pos m := fun x hx => add_pos (hw x hx) (hv x hx)
  have hide (U : Finset ℕ) (hU : U ∈ (PairErasure.M ∪ OZ03Ext.pack 1 k).erase
      (PairErasure.row e)) : PairErasure.obs U d ≠ 0 → PairErasure.obs U m = 0 := by
    unfold d m
    rw [PairErasure.obs_minus,PairErasure.obs_plus,sub_ne_zero]
    intro ne
    rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (sq U hU)).resolve_left ne]
    exact neg_add_cancel _
  have gm : good m := by
    refine ⟨fun x hx => (pos x hx).le,?_⟩
    have hp : ∀ x ∈ D, 0 < m x := pos
    rw [filter_true_of_mem hp]
    exact (by decide : 3 ≤ 171).trans (card_range 171).ge
  have scene : Scene e m d :=
    ⟨gm,fun x hx _ => pos x hx,fun i hi => hide (row i) (survives he hi)⟩
  have hnew := extra_survives (k := k) he
    (mem_range.mp (new_rows.2.2.2.2 hk)) (mem_insert_self _ _)
  have hz := force k hk e he clear m d pos scene (hide (OW02.w k) hnew)
  have hall : ∀ i ∈ PairErasure.I, PairErasure.lin d i = 0 := by
    intro i hi
    have bound : i < 181 := mem_range.mp hi
    have eq := hz i (mem_range.mpr (by omega : i < 183))
    rw [lin,old_row i bound] at eq
    exact eq
  intro x hx
  exact sub_eq_zero.mp (PairErasure.full_rank hall x hx)

end OZ03Rows1
