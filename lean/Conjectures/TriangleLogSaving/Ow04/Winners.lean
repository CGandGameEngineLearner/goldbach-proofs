import Conjectures.TriangleLogSaving.Ou02.Classification

namespace OWBridge
open Finset

def three : Finset (Finset ℕ) := {{20,29,31},{29,50},{37,53}}

theorem winners : three ⊆ OU02.fixes := by
  apply Finset.Subset.trans _ OU02.admitted
  intro C hc
  simp only [three, mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact mem_image.mpr ⟨0, mem_range.mpr (by decide), rfl⟩
  · exact mem_image.mpr ⟨1, mem_range.mpr (by decide), rfl⟩
  · exact mem_image.mpr ⟨2, mem_range.mpr (by decide), rfl⟩

end OWBridge
