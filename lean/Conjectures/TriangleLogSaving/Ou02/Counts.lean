import Conjectures.TriangleLogSaving.Ou02.Tops
import Conjectures.TriangleLogSaving.Ou02.Winners

namespace OU02
open Finset

private theorem in_table : ∀ m ∈ tops, ∃ i ∈ range 42, mark (winner i) = m := by
  decide +kernel

theorem into_winners {C : Finset ℕ} (ht : mark C ∈ tops) : C ∈ winners := by
  obtain ⟨i,hi,eq⟩ := in_table _ ht
  refine mem_image.mpr ⟨i,hi,?_⟩
  ext x
  rw [← mem_mark,eq,mem_mark]

set_option maxRecDepth 8192 in
theorem census : winners.card = 42 ∧ (winners.filter fun C => C.card = 2).card = 20 ∧
    (winners.filter fun C => C.card = 3).card = 17 ∧
    (winners.filter fun C => C.card = 4).card = 5 := by
  decide +kernel

end OU02
