import Conjectures.TriangleLogSaving.Ot02.Distinct
import Conjectures.TriangleLogSaving.Ou01.Assembly
import Conjectures.TriangleLogSaving.Ou01.Bridge

/- For the positive direction use the verified OU01 two-erasure criterion.
   The first eleven additions avoid its exceptional family, so the twelfth
   may be omitted together with any one of those eleven. -/
namespace OT02
open Finset
open scoped Classical

lemma size {n : ℕ} (hn : n ∈ budgets) : (H n).card = n :=
  (card_image_of_injOn (hinj hn)).trans (card_range n)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma table : B ∪ H 12 = PairErasure.M := by
  have h : H 12 = PairErasure.H := by decide +kernel
  rw [h]
  exact PairErasure.table_eq

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private lemma position : ∀ i ∈ ix 11, cand i = PairErasure.row (169+i) ∧
    169+i ∈ PairErasure.I ∧ 169+i ∉ PairErasure.fam := by decide +kernel

lemma twelve_rank (C) (hc : C ∈ B ∪ H 12) : full ((B ∪ H 12).erase C) := by
  rw [table] at hc ⊢
  exact PairErasure.single C hc

lemma eleven_rank (C) (hc : C ∈ H 11) : full ((B ∪ H 11).erase C) := by
  have h12 : 12 ∈ budgets := by decide
  have last : cand 11 ∈ H 12 := mem_image_of_mem _ (by decide : 11 ∈ ix 12)
  have missing : cand 11 ∉ B ∪ H 11 := by
    intro he
    rcases mem_union.mp he with h|h
    · exact (basicH h12 _ last).2.1 h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    have lt : i < 11 := mem_range.mp hi
    have eq := hinj h12 (show i ∈ ix 12 from mem_range.mpr (by omega))
      (show 11 ∈ ix 12 by decide) e
    omega
  have restore : insert (cand 11) (B ∪ H 11) = PairErasure.M := by
    rw [← table]
    have h : H 12 = insert (cand 11) (H 11) := by
      unfold H ix
      rw [range_add_one, image_insert]
    rw [h, union_insert]
  have mem : C ∈ B ∪ H 11 := mem_union_right _ hc
  have ne : C ≠ cand 11 := by rintro rfl; exact missing mem
  have a : C ∈ PairErasure.M := restore ▸ mem_insert_of_mem mem
  have b : cand 11 ∈ PairErasure.M := restore ▸ mem_insert_self _ _
  have eq : (B ∪ H 11).erase C = PairErasure.M \ {C, cand 11} := by
    rw [← restore]
    ext x
    simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]
    grind
  rw [eq]
  by_contra hh
  have fam := ((PairErasure.criterion a b ne).mp hh).1
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨e,u,w⟩ := position i hi
  rw [e] at fam
  exact w ((PairErasure.mem_family u).mp fam)

end OT02
