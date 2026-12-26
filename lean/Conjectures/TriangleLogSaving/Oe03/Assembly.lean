import Conjectures.TriangleLogSaving.Oe03.RankOne
import Conjectures.TriangleLogSaving.Oe03.Upper

namespace O3
open OE Finset

lemma conclusion
    (hfront : ∀ i j, i < j → j < 171 → mid i j = true)
    (hrear : ∀ a, 3 ≤ a → a < 173 → rear a = true)
    (hh : ∀ {U Y : ℕ → ℕ} {S M : Finset ℕ}, Model U Y S → M.card ≤ 81 →
      (∀ i < 16, D.filter (fun j => (U i ^^^ T i).testBit j) ⊆ M) →
      ∀ i < 16, ∀ j < 16, Y i ≠ 0 → Y j ≠ 0 → Y i = Y j) :
    (∃ f, bij f ∧ (miss f).card = 6 ∧ (changes f).card = 82) ∧
    ∀ f, bij f → (miss f).card = 6 → 82 ≤ (changes f).card := by
  classical
  refine ⟨upper, fun f hf h6 => ?_⟩
  have sub : miss f ⊆ I := filter_subset _ _
  obtain ⟨Y,h⟩ := model_of (relabel_profile hf) sub h6.le (relabel_supported hf)
  by_contra! hlt
  have h1 := hh h (show (changes f).card ≤ 81 by omega) (fun i _ => movement f i)
  exact (not_le.mpr hlt) (rank_one hfront hrear hf h h1)

end O3
