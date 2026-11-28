import Mathlib

namespace Goldbach.ResidueMassVariance

private theorem sum_lifts {p c : ℕ} (hp : 0 < p) (hc : c < p) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range p, f (c + p * j) =
      ∑ r ∈ (Finset.range (p ^ 2)).filter (fun r => r % p = c), f r := by
  have quotient (j : ℕ) : (c + p * j) / p = j := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hc, zero_add]
  refine Finset.sum_bij (fun j _ => c + p * j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · calc
        c + p * j < p + p * j := Nat.add_lt_add_right hc _
        _ = p * (j + 1) := by ring
        _ ≤ p * p := Nat.mul_le_mul_left _ (by omega)
        _ = p ^ 2 := by ring
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · intro i _ j _ h
    simpa only [quotient] using congrArg (fun k : ℕ => k / p) h
  · intro r hr
    obtain ⟨hrange, hmod⟩ := Finset.mem_filter.mp hr
    refine ⟨r / p, Finset.mem_range.mpr ?_, ?_⟩
    · apply (Nat.div_lt_iff_lt_mul hp).2
      simpa only [pow_two] using Finset.mem_range.mp hrange
    · rw [← hmod]
      exact Nat.mod_add_div r p
  · intros
    rfl

private theorem sum_squared_deviations {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range p, (f j - (∑ k ∈ Finset.range p, f k) / (p : ℝ)) ^ 2) =
      (∑ j ∈ Finset.range p, f j ^ 2) - (∑ j ∈ Finset.range p, f j) ^ 2 / (p : ℝ) := by
  let total := ∑ j ∈ Finset.range p, f j
  let mean := total / (p : ℝ)
  change (∑ j ∈ Finset.range p, (f j - mean) ^ 2) = _ - total ^ 2 / (p : ℝ)
  have expand (j : ℕ) : (f j - mean) ^ 2 = f j ^ 2 - (2 * mean) * f j + mean ^ 2 := by
    ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  change _ - 2 * mean * total + (p : ℝ) * mean ^ 2 = _
  dsimp only [mean]
  field_simp
  ring

end Goldbach.ResidueMassVariance

open Goldbach.ResidueMassVariance in
theorem Conjectures.Cuts.Task400f181c9c186da30062725c : (have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) =>   have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => ∑ x6 ∈ Finset.range x2 with x6 % x3 ^ (2 : ℕ) = x4 + x3 * x5, x1 x6;   ∑ x5 ∈ Finset.range x3, ∑ x6 ∈ Finset.range x3, (x4 x5 x6 - (∑ x7 ∈ Finset.range x3, x4 x5 x7) / ↑x3) ^ (2 : ℕ); have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.range x4, (∑ x6 ∈ Finset.range x3 with x6 % x4 = x5, x2 x6) ^ (2 : ℕ); ∀ (x3 : ℕ → ℝ) (x4 x5 : ℕ), (0 : ℕ) < x5 → x1 x3 x4 x5 = x2 x3 x4 (x5 ^ (2 : ℕ)) - x2 x3 x4 x5 / ↑x5) := by
  classical
  dsimp only
  intro w X p hp
  let mass (q r : ℕ) : ℝ := ∑ m ∈ (Finset.range X).filter (fun m => m % q = r), w m
  change
    (∑ c ∈ Finset.range p, ∑ j ∈ Finset.range p,
      (mass (p ^ 2) (c + p * j) -
        (∑ k ∈ Finset.range p, mass (p ^ 2) (c + p * k)) / (p : ℝ)) ^ 2) =
    (∑ r ∈ Finset.range (p ^ 2), mass (p ^ 2) r ^ 2) -
      (∑ c ∈ Finset.range p, mass p c ^ 2) / (p : ℝ)
  have hmod (m : ℕ) : (m % (p ^ 2)) % p = m % p :=
    Nat.mod_mod_of_dvd m (by exact ⟨p, pow_two p⟩)
  -- Summing over a row of lifted classes recovers the coarse class mass.
  have coarse (c : ℕ) (hc : c < p) :
      (∑ j ∈ Finset.range p, mass (p ^ 2) (c + p * j)) = mass p c := by
    rw [sum_lifts hp hc]
    have maps (m : ℕ) (hm : m ∈ (Finset.range X).filter (fun m => m % p = c)) :
        m % (p ^ 2) ∈ (Finset.range (p ^ 2)).filter (fun r => r % p = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp _)),
        (hmod m).trans (Finset.mem_filter.mp hm).2⟩
    unfold mass
    rw [← Finset.sum_fiberwise_of_maps_to maps w]
    apply Finset.sum_congr rfl
    intro r hr
    congr 1
    ext m
    have hrc := (Finset.mem_filter.mp hr).2
    simp only [Finset.mem_filter]
    constructor
    · intro hm
      exact ⟨⟨hm.1, by rw [← hmod m, hm.2, hrc]⟩, hm.2⟩
    · exact fun hm => ⟨hm.1.1, hm.2⟩
  have fine :
      (∑ c ∈ Finset.range p, ∑ j ∈ Finset.range p, mass (p ^ 2) (c + p * j) ^ 2) =
        ∑ r ∈ Finset.range (p ^ 2), mass (p ^ 2) r ^ 2 := by
    calc
      _ = ∑ c ∈ Finset.range p,
          ∑ r ∈ (Finset.range (p ^ 2)).filter (fun r => r % p = c), mass (p ^ 2) r ^ 2 := by
        exact Finset.sum_congr rfl
          (fun c hc => sum_lifts hp (Finset.mem_range.mp hc) (fun r => mass (p ^ 2) r ^ 2))
      _ = _ := Finset.sum_fiberwise_of_maps_to
        (fun r _ => Finset.mem_range.mpr (Nat.mod_lt r hp)) _
  calc
    _ = ∑ c ∈ Finset.range p,
        ((∑ j ∈ Finset.range p, mass (p ^ 2) (c + p * j) ^ 2) - mass p c ^ 2 / (p : ℝ)) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [sum_squared_deviations hp, coarse c (Finset.mem_range.mp hc)]
    _ = _ := by rw [Finset.sum_sub_distrib, fine, Finset.sum_div]
