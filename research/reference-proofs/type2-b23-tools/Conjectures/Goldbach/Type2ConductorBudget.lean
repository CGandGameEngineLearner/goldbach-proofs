import Mathlib

open scoped BigOperators

namespace Conjectures.Goldbach.Type2ConductorBudget_aux

def admissibleGcds (G : Finset ℕ) (B f k : ℕ) : Finset ℕ :=
  G.filter fun g => 0 < g ∧ g * f * k ≤ B

theorem admissibleGcds_card_le (G : Finset ℕ) (B : ℕ) {f k : ℕ}
    (hf : 0 < f) (hk : 0 < k) :
    (admissibleGcds G B f k).card ≤ min G.card (B / (f * k)) := by
  apply le_min
  · exact Finset.card_le_card (Finset.filter_subset _ _)
  · have hsub : admissibleGcds G B f k ⊆ Finset.Ioc 0 (B / (f * k)) := by
      intro g hg
      obtain ⟨_, hpos, hle⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_Ioc.mpr ⟨hpos,
        (Nat.le_div_iff_mul_le (Nat.mul_pos hf hk)).mpr (by simpa [Nat.mul_assoc] using hle)⟩
    simpa using Finset.card_le_card hsub

theorem coefficient_le_cap {B g f k : ℕ} (hk : 0 < k) (h : g * f * k ≤ B) :
    (g : ℝ) * f / k ≤ (B : ℝ) / (k : ℝ) ^ 2 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h' : (g : ℝ) * f * k ≤ B := by exact_mod_cast h
  calc
    (g : ℝ) * f / k = ((g : ℝ) * f * k) / (k : ℝ) ^ 2 := by
      field_simp
    _ ≤ (B : ℝ) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right h' (sq_nonneg _)

theorem conductorRow_le (G : Finset ℕ) (B : ℕ) {f k : ℕ}
    (hf : 0 < f) (hk : 0 < k) :
    (∑ g ∈ admissibleGcds G B f k, (g : ℝ) * f / k) ≤
      (min G.card (B / (f * k)) : ℕ) * ((B : ℝ) / (k : ℝ) ^ 2) := by
  have hcard : ((admissibleGcds G B f k).card : ℝ) ≤
      ((min G.card (B / (f * k)) : ℕ) : ℝ) := by
    exact_mod_cast admissibleGcds_card_le G B hf hk
  calc
    _ ≤ ∑ _ ∈ admissibleGcds G B f k, (B : ℝ) / (k : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro g hg
      exact coefficient_le_cap hk (Finset.mem_filter.mp hg).2.2
    _ = ((admissibleGcds G B f k).card : ℝ) * ((B : ℝ) / (k : ℝ) ^ 2) := by
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end Conjectures.Goldbach.Type2ConductorBudget_aux

namespace Conjectures.Goldbach

open Type2ConductorBudget_aux

/-- Sum a nonnegative conductor energy over the gcd and inflation factors under a common cap. -/
theorem Type2ConductorBudget (G F K : Finset ℕ) (B : ℕ) (energy : ℕ → ℝ)
    (hF : ∀ f ∈ F, 0 < f) (hK : ∀ k ∈ K, 0 < k)
    (hE : ∀ f ∈ F, 0 ≤ energy f) :
    (∑ f ∈ F, ∑ k ∈ K,
      (∑ g ∈ admissibleGcds G B f k, (g : ℝ) * f / k) * energy f) ≤
      (B : ℝ) * G.card * (∑ k ∈ K, ((k : ℝ) ^ 2)⁻¹) * (∑ f ∈ F, energy f) := by
  calc
    _ ≤ ∑ f ∈ F, ∑ k ∈ K,
        (((B : ℝ) * G.card) * ((k : ℝ) ^ 2)⁻¹) * energy f := by
      apply Finset.sum_le_sum
      intro f hf
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_right _ (hE f hf)
      have hcard : ((min G.card (B / (f * k)) : ℕ) : ℝ) ≤ (G.card : ℝ) := by
        exact_mod_cast min_le_left G.card (B / (f * k))
      calc
        _ ≤ (min G.card (B / (f * k)) : ℕ) * ((B : ℝ) / (k : ℝ) ^ 2) :=
          conductorRow_le G B (hF f hf) (hK k hk)
        _ ≤ (G.card : ℝ) * ((B : ℝ) / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        _ = _ := by rw [div_eq_mul_inv]; ring
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]

end Conjectures.Goldbach
