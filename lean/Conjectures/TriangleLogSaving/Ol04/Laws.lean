import Conjectures.TriangleLogSaving.Ol04.LawFast
import Conjectures.TriangleLogSaving.Ol04.LawCert

namespace OL

/-- The four test sets exclude every other point. Conversely each
listed insertion has an explicit symmetric-difference expression. -/
theorem choices_iff (f : ℕ → ℕ) :
    (∀ i ∈ L, f i ∈ D ∧ f i ∉ r i ∧ ok (row f i)) ↔ ∀ i ∈ L, f i ∈ opts i := by
  constructor
  · intro h i hi
    obtain ⟨hd,hn,hok⟩ := h i hi
    rw [row,ite_eq_left hi] at hok
    exact Law.only_options hi hd hn hok
  · intro h i hi
    rw [row,ite_eq_left hi]
    exact Law.option_valid hi (h i hi)

end OL
