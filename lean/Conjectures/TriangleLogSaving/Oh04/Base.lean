import Conjectures.TriangleLogSaving.Oe02.Row
namespace OI
open Finset OE
open scoped Classical

def lost : Finset ℕ := {30,37,47,103,121,173}
def keep := I \ lost
def old := keep.image row
def lin (U : Finset ℕ) (w : ℕ → ℝ) := ∑ i ∈ D, if i ∈ U then -w i else w i
def valid (H : Finset (Finset ℕ)) : Prop :=
  ¬ ∃ F ∈ H.powersetCard 4, ∃ m : ℕ → ℝ,
    (∀ i ∈ D, 0 < m i) ∧ ∀ V ∈ F, lin V m = 0
noncomputable def pool := D.powerset.filter fun U =>
  U.Nonempty ∧ U.card ≤ 85 ∧ U ∉ old ∧ valid (insert U old)
def spanTest (L : Finset ℕ) (U : Finset ℕ) :=
  ∀ w : ℕ → ℝ, (∀ i ∈ L, lin (row i) w = 0) → lin U w = 0
def P := range 26
noncomputable def wide := pool.filter fun U => ∀ i ∈ P, ¬ U ⊆ row i
def sep (U : Finset ℕ) (x y : ℕ) := (x ∈ U ↔ y ∉ U)
def bits (u : ℕ) := D.filter fun x => u.testBit x
lemma mem_bits {u x : ℕ} : x ∈ bits u ↔ x < 171 ∧ u.testBit x = true := by
  simp [bits,D]
lemma row_eq (i : ℕ) (h : i < 175) : row i = bits (B i) := by
  ext x
  rw [mem_bits]
  exact ⟨fun h' => ⟨mem_range.mp (mem_filter.mp h').1,
    (mem_row h (mem_range.mp (mem_filter.mp h').1)).mp h'⟩, fun ⟨a,b⟩ => (mem_row h a).mpr b⟩
end OI
