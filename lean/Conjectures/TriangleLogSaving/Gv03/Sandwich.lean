import Conjectures.TriangleLogSaving.Gv03.Hit
import Conjectures.TriangleLogSaving.Gv03.Cells
import Conjectures.TriangleLogSaving.Gv03.Geom

-- The eventual geometric bounds use the Gu03 scale of kamyururi via Geom.
open Finset Filter
open scoped Classical
namespace CellP

theorem squeezeBlock (n a k : ℕ) (hn : 1024 ≤ n) (ht : 2 ≤ tau n)
    (hy : 2 * boundP n < n) (hh : 0 < step n) (he : Even (step n)) :
    let f := fun Q => ∑ z ∈ Ico (edge n (a+1)) (edge n a),
      tw z * ((hits n a Q z).card.choose k : ℝ)
    let x := ∑ x ∈ block n a, tw (n-x) * ((seen n x - 1).choose k : ℝ)
    f (freq n) ≤ x ∧ x ≤ f (freq n+1) := by
  have point (x : ℕ) (hx : x ∈ block n a) :
      tw (n-x) * ((hits n a (freq n) (n-x)).card.choose k : ℝ) ≤
        tw (n-x) * ((seen n x - 1).choose k : ℝ) ∧
      tw (n-x) * ((seen n x - 1).choose k : ℝ) ≤
        tw (n-x) * ((hits n a (freq n+1) (n-x)).card.choose k : ℝ) := by
    by_cases hp : (n-x).Prime
    · obtain ⟨_, h₁, h₂⟩ := hitB n a x hn ht hy hh he hx hp
      have hw : 0 ≤ tw (n-x) := by
        rw [tw, ite_eq_left hp]
        exact Real.log_nonneg (by exact_mod_cast hp.one_le)
      exact ⟨mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_choose k h₁)) hw,
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_choose k h₂)) hw⟩
    · simp [tw, hp]
  have mir (Q : ℕ) := mirror n a hn hh
    (fun z => tw z * ((hits n a Q z).card.choose k : ℝ))
  dsimp only
  rw [← mir (freq n), ← mir (freq n+1)]
  exact ⟨sum_le_sum fun x hx => (point x hx).1, sum_le_sum fun x hx => (point x hx).2⟩

theorem seen_pos : ∀ᶠ n : ℕ in atTop, ∀ x ∈ bigB n, 0 < seen n x := by
  filter_upwards [geom] with n hg
  obtain ⟨hn, ht, hy, _, hh, _⟩ := hg
  intro x hx
  obtain ⟨hx, hp⟩ := mem_filter.mp hx
  have he : Even (step n) := even_two_mul _
  exact (hitB n ((x - start n) / step n) x hn ht hy hh he
    (mem_filter.mpr ⟨hx, rfl⟩) hp).1

end CellP
