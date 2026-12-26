import Conjectures.Cuts.Refute49d428871f026481babf6370.Data
import Conjectures.Cuts.Refute49d428871f026481babf6370.Necessary

namespace RH
open Finset OE OI

def iso (t : ℕ × ℕ × ℕ) (i : ℕ) :=
  ((B i).testBit t.1 != (B i).testBit t.2.1) && ((B i).testBit t.1 != (B i).testBit t.2.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem counts : ∀ t ∈ queries, t.1 ∈ D ∧ t.2.1 ∈ D ∧ t.2.2 ∈ D ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    (keep.filter fun i => iso t i).card ≤ 1 := by decide +kernel

private lemma sep_if {i x y : ℕ} (hi : i ∈ keep) (hx : x ∈ D) (hy : y ∈ D)
    (h : sep (row i) x y) : (B i).testBit x ≠ (B i).testBit y := by
  have e : i < 175 := mem_range.mp (mem_sdiff.mp hi).1
  rw [sep,mem_row e (mem_range.mp hx),mem_row e (mem_range.mp hy)] at h
  intro he
  rw [he] at h
  exact iff_not_self h

open scoped Classical in
theorem few {t : ℕ × ℕ × ℕ} (h : t ∈ queries) :
    (old.filter fun U => sep U t.1 t.2.1 ∧ sep U t.1 t.2.2).card ≤ 1 := by
  obtain ⟨hx,hy,hz,_,_,_,hc⟩ := counts t h
  refine le_trans (card_le_card ?_) ((card_image_le (f := row)).trans hc)
  intro U hu
  obtain ⟨hu,h1,h2⟩ := mem_filter.mp hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  apply mem_image_of_mem
  refine mem_filter.mpr ⟨hi,?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (sep_if hi hx hy h1),bne_iff_ne.mpr (sep_if hi hx hz h2)⟩
end RH
