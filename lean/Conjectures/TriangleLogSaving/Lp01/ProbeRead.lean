import Conjectures.TriangleLogSaving.Lp01.Columns
import Conjectures.TriangleLogSaving.Lp01.Reads

namespace LP01
open Finset

private lemma pin_col {j g q : ℕ} (hc : Layer [j] 1 g q) : j ∈ A := by
  have h : Sheet {j} 1 g q := hc (by simp)
  exact singleton_subset_iff.mp h.1

theorem pins_sub : pins ⊆ A := by
  simp only [pins,insert_subset_iff,singleton_subset_iff]
  exact ⟨pin_col c71664,
    pin_col c82929,
    pin_col c164679,
    pin_col c375044,
    pin_col c575834,
    pin_col c633399,
    pin_col c1113749,
    pin_col c1170099,
    pin_col c3399521388,
    pin_col c3399824493,
    pin_col c3399838668,
    pin_col c3399855918,
    pin_col c3400105938,
    pin_col c3400125768,
    pin_col c3400141493,
    pin_col c3400180418,
    pin_col c3400244463⟩

theorem read_eq : ∀ i, ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
    (b S (w i) = b T (w i) ↔ p S (probe i) = p T (probe i)) :=
  readings pins_sub

end LP01
