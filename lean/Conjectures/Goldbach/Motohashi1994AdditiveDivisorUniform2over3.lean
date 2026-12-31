import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.UniformEstimate
-- SPDX-License-Identifier: Apache-2.0

open UniformDivisor UniformDivisor.Spectral

theorem Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3 : (letI := Classical.propDecidable;
∃ (γ : ℝ), 0 < γ ∧ γ < 1 ∧
  ∀ (ε : ℝ), 0 < ε →
    ∃ (C : ℝ), 0 < C ∧
      ∀ (M f : ℕ), 2 ≤ M → 1 ≤ f →
        (f : ℝ) ≤ ((M : ℝ) ^ ((64 : ℝ) / 39)) →
        let c_ram : ℕ → ℝ := fun q =>
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
            Real.cos (2 * Real.pi * (a : ℝ) * (f : ℝ) / (q : ℝ));
        let MT : ℝ :=
          ∑ q ∈ Finset.Icc 1 M,
            (c_ram q / ((q : ℝ) ^ 2)) *
              MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (1 : ℝ) (M : ℝ)))
                (fun x : ℝ =>
                  (Real.log x + 2 * γ - 2 * Real.log (q : ℝ)) *
                  (Real.log (x + (f : ℝ)) + 2 * γ - 2 * Real.log (q : ℝ)));
        let S : ℝ := ((M : ℝ) ^ 2) + (M : ℝ) * (f : ℝ);
        |(∑ n ∈ Finset.Icc 1 M,
            ((Nat.divisors n).card : ℝ) * ((Nat.divisors (n + f)).card : ℝ)) - MT| ≤
          C * (S ^ (((1 : ℝ) / 3) + ε) +
               ((f : ℝ) ^ ((23 : ℝ) / 128)) * (S ^ (((1 : ℝ) / 4) + ε)) +
               ((f : ℝ) ^ ((39 : ℝ) / 64)) * ((M : ℝ) ^ ε))) := by
  refine (show Motohashi ↔ _ from ?_).mp uniform_square.issued.1
  simp only [Motohashi, UniformBound, shifted, mainTerm, cosineSum, factor, motRate, size]
  congr! 30
