import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Spectral.Conclusion
-- SPDX-License-Identifier: Apache-2.0

theorem Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448 : (
letI := Classical.propDecidable;
(∀ (ε : ℝ), 0 < ε →
  ∀ (B : ℕ → ℝ), (∀ j : ℕ, 0 < B j) →
  ∃ C_abl : ℝ, 0 < C_abl ∧
    ∀ (C D N R S : ℝ) (a : ℤ) (q₀ c₀ d₀ : ℕ),
      1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 ≤ S →
      a ≠ 0 → 1 ≤ q₀ → Nat.Coprime (c₀ * d₀) q₀ →
      ∀ (b : ℕ → ℕ → ℕ → ℂ) (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ),
        (∀ n r s : ℕ,
          (¬(1 ≤ n ∧ (n : ℝ) ≤ N ∧ R < (r : ℝ) ∧ (r : ℝ) ≤ 2 * R ∧
             S < (s : ℝ) ∧ (s : ℝ) ≤ 2 * S)) → b n r s = 0) →
        (∀ c d n r s : ℝ,
          (c ≤ C ∨ 2 * C < c ∨ d ≤ D ∨ 2 * D < d ∨
           n < (1 : ℝ) / 2 ∨ 2 * N + 1 < n ∨
           r < R / 2 ∨ 3 * R < r ∨ s < S / 2 ∨ 3 * S < s) → g c d n r s = 0) →
        (let g₅ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
           fun j₅ c d n r s => iteratedDeriv j₅ (fun s' => g c d n r s') s;
         let g₄ : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
           fun j₄ j₅ c d n r s => iteratedDeriv j₄ (fun r' => g₅ j₅ c d n r' s) r;
         let g₃ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
           fun j₃ j₄ j₅ c d n r s => iteratedDeriv j₃ (fun n' => g₄ j₄ j₅ c d n' r s) n;
         let g₂ : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
           fun j₂ j₃ j₄ j₅ c d n r s => iteratedDeriv j₂ (fun d' => g₃ j₃ j₄ j₅ c d' n r s) d;
         let g₁ : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ :=
           fun j₁ j₂ j₃ j₄ j₅ c d n r s => iteratedDeriv j₁ (fun c' => g₂ j₂ j₃ j₄ j₅ c' d n r s) c;
         (∀ j₅ c d n r, Differentiable ℝ (fun s => g₅ j₅ c d n r s)) ∧
         (∀ j₄ j₅ c d n s, Differentiable ℝ (fun r => g₄ j₄ j₅ c d n r s)) ∧
         (∀ j₃ j₄ j₅ c d r s, Differentiable ℝ (fun n => g₃ j₃ j₄ j₅ c d n r s)) ∧
         (∀ j₂ j₃ j₄ j₅ c n r s, Differentiable ℝ (fun d => g₂ j₂ j₃ j₄ j₅ c d n r s)) ∧
         (∀ j₁ j₂ j₃ j₄ j₅ d n r s, Differentiable ℝ (fun c => g₁ j₁ j₂ j₃ j₄ j₅ c d n r s)) ∧
         (∀ j₁ j₂ j₃ j₄ j₅,
           Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
             g₁ j₁ j₂ j₃ j₄ j₅ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧
           ∀ c d n r s : ℝ,
             ‖g₁ j₁ j₂ j₃ j₄ j₅ c d n r s‖ ≤
               B (j₁ + j₂ + j₃ + j₄ + j₅) *
                 (C ^ (-(j₁ : ℝ))) * (D ^ (-(j₂ : ℝ))) *
                 (N ^ (-(j₃ : ℝ))) * (R ^ (-(j₄ : ℝ))) * (S ^ (-(j₅ : ℝ))))) →
        ‖∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c : ℕ => c % q₀ = c₀ % q₀),
          ∑ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d : ℕ => d % q₀ = d₀ % q₀),
            ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
              ∑ s ∈ (Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊).filter
                (fun s : ℕ => Nat.Coprime (q₀ * r * d) (s * c)),
                (let m_sc : ℕ := s * c;
                 let rd_val : ℕ := r * d;
                 let inv_rd : ℤ := (ZMod.val ((rd_val : ZMod m_sc)⁻¹) : ℕ);
                 ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
                   b n r s * g (c : ℝ) (d : ℝ) (n : ℝ) (r : ℝ) (s : ℝ) *
                     Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                       (((a * (n : ℤ) * inv_rd : ℤ) : ℂ) / (m_sc : ℂ))))‖ ≤
        C_abl * ((((Int.natAbs a : ℝ) * (q₀ : ℝ) * C * D * N * R * S)) ^ ε) *
          ((q₀ : ℝ) ^ ((3 : ℝ) / 2)) *
          Real.sqrt (
            (((Int.natAbs a : ℝ) ^ ((7 : ℝ) / 32)) * ((q₀ : ℝ) ^ 2) *
              ∑ npp ∈ (Finset.Icc 1 ⌊N⌋₊).filter
                (fun npp : ℕ => ∀ p : ℕ, p.Prime → p ∣ npp → p ∣ Int.natAbs a),
                ((npp : ℝ) ^ ((7 : ℝ) / 32)) *
                  (C * S * (R * S + N / (npp : ℝ)) * (C + R * D) +
                    (Int.natAbs a : ℝ) * S * N * R) *
                  ∑ np ∈ (Finset.Icc 1 ⌊N / (npp : ℝ)⌋₊).filter
                    (fun np : ℕ => Nat.Coprime np (Int.natAbs a)),
                    ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                      ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊,
                        ‖b (np * npp) r s‖ ^ 2) +
            ((q₀ : ℝ) * (C ^ 2 * D * S * Real.sqrt (R * (R * S + N)) + D ^ 2 * N * R) *
              ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
                ∑ r ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                  ∑ s ∈ Finset.Ioc ⌊S⌋₊ ⌊2 * S⌋₊,
                    ‖b n r s‖ ^ 2))) ∧
(∀ (ε A B_exp : ℝ), 0 < ε → 0 < A → 0 ≤ B_exp →
  ∃ C_mr : ℝ, 0 < C_mr ∧
    ∀ (x Q : ℝ) (a : ℤ) (w : ℕ → ℝ),
      3 ≤ x → 1 ≤ Q → Q ≤ x ^ (((249 : ℝ) / 448) - ε) →
      a ≠ 0 → (Int.natAbs a : ℝ) ≤ x * ((Real.log x) ^ B_exp) →
      (∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R * S = Q →
        ∃ α β : ℕ → ℝ,
          (∀ u : ℕ, (u = 0 ∨ R < (u : ℝ) → α u = 0) ∧ |α u| ≤ 1) ∧
          (∀ v : ℕ, (v = 0 ∨ S < (v : ℝ) → β v = 0) ∧ |β v| ≤ 1) ∧
          (∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            w q = ∑ u ∈ q.divisors, α u * β (q / u))) →
      |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        w q *
          ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
              ArithmeticFunction.vonMangoldt n) -
           (1 / (Nat.totient q : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
              ArithmeticFunction.vonMangoldt n))| ≤
      C_mr * x / ((Real.log x) ^ A))
) := MovingPlane.Hecke.Stage.assing
