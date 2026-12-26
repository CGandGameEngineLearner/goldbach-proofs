import Conjectures.TriangleLogSaving.Ov03.Tables
import Conjectures.TriangleLogSaving.Ov01.Census
import Conjectures.TriangleLogSaving.Ov01.Sorted

namespace OV03
open PairErasure Finset OV01

private def ok₂ (p : ℕ × ℕ) : Prop :=
  p.1 ∈ fam ∧ p.2 ∈ fam ∧ p.1 < p.2 ∧ edge p.1 p.2 = true

private def ok₃ (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
  edge t.1 t.2.1 = true ∧ edge t.1 t.2.2 = true ∧ edge t.2.1 t.2.2 = true ∧
  pass t.1 t.2.1 t.2.2 = true

private instance dec₂ (p : ℕ × ℕ) : Decidable (ok₂ p) := by unfold ok₂; infer_instance
private instance dec₃ (p : ℕ × ℕ × ℕ) : Decidable (ok₃ p) := by unfold ok₃; infer_instance

private def key₂ (p : ℕ × ℕ) := p.1 * 181 + p.2
private def key₃ (p : ℕ × ℕ × ℕ) := p.1 * 32761 + key₂ p.2

private theorem uniq {α : Type} (l : List α) (key : α → ℕ)
    (h : (l.map key).IsChain (· < ·)) : l.Nodup := by
  exact (List.isChain_iff_pairwise.mp h).nodup.of_map key

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem check₂ : (OV03.pairs.map key₂).IsChain (· < ·) ∧
    OV03.pairs.length = 187 ∧ ∀ p ∈ OV03.pairs, ok₂ p := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 36000000 in
private theorem check₃ : (triples.map key₃).IsChain (· < ·) ∧
    triples.length = 495 ∧ shared.length = 30 ∧ ∀ t ∈ triples, ok₃ t := by decide +kernel

theorem nd₂ : OV03.pairs.Nodup := uniq _ _ check₂.1
theorem nd₃ : triples.Nodup := uniq _ _ check₃.1

theorem p_eq : OV03.pairs.toFinset = doublets.toFinset := by
  apply eq_of_subset_of_card_le
  · intro p hp
    exact List.mem_toFinset.mpr (mem2.mpr (check₂.2.2 _ (List.mem_toFinset.mp hp)))
  · rw [List.toFinset_card_of_nodup nd₂,List.toFinset_card_of_nodup distinct2,
      check₂.2.1,count2]

theorem t_eq : triples.toFinset = triplets.toFinset := by
  apply eq_of_subset_of_card_le
  · intro p hp
    exact List.mem_toFinset.mpr (mem3.mpr (check₃.2.2.2 _ (List.mem_toFinset.mp hp)))
  · rw [List.toFinset_card_of_nodup nd₃,List.toFinset_card_of_nodup distinct3,
      check₃.2.1,count3.1]

theorem mem_p {p : ℕ × ℕ} : p ∈ OV03.pairs ↔ p ∈ doublets := by
  rw [← List.mem_toFinset,p_eq,List.mem_toFinset]
theorem mem_t {p : ℕ × ℕ × ℕ} : p ∈ triples ↔ p ∈ triplets := by
  rw [← List.mem_toFinset,t_eq,List.mem_toFinset]
theorem shared_size : shared.length = 30 := check₃.2.2.1

end OV03
