import Mathlib

-- child 1 zh: 解析核心：扩宽弧区积分实部对任意正常数 c 有最终单侧下界 -c·n。
-- child 1 en: The analytic core: the real part of the widened-arc integral has the eventual one-sided floor -c·n for every positive constant c.
-- child 2 zh: 初等缩放：取 c = 9/11520 时，-c·n ≤ -9·n/11520 对一切 n ≥ 0 成立。
-- child 2 en: The elementary scaling: with c = 9/11520, -c·n ≤ -9·n/11520 holds for every n ≥ 0.
theorem Conjectures.Cuts.Task109b544ec4f00fec39df3435
    (core :
      have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (if x4 ^ (3 : ℕ) ≤ x2 then ↑(0 : ℝ) else if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * x1 (↑x4 * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x5 / (2 : ℕ)); have x6 : ℕ → ℝ → ℝ := fun (x6 : ℕ) (x7 : ℝ) => (∑ x8 ∈ Finset.range (x5 x6), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / ↑(x5 x6); ∀ (c : ℝ), (0 : ℝ) < c → ∃ (x7 : ℕ), ∀ x8 ≥ x7, Even x8 → (10 : ℕ) ^ (19 : ℕ) < x8 → (-c) * ↑x8 ≤ (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x4 x8)ᶜ.indicator (fun (x13 : ℝ) => ↑((1 : ℝ) - x6 x8 x13) * x2 x8 x13 * x2 x8 x13 * x1 (-↑x8 * x13)) x12).re)
    (scale :
      ∀ (n : ℝ), (0 : ℝ) ≤ n → (-9 : ℝ) * n / (11520 : ℝ) ≤ (-(9 / 11520 : ℝ)) * n) :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (if x4 ^ (3 : ℕ) ≤ x2 then ↑(0 : ℝ) else if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * x1 (↑x4 * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x5 / (2 : ℕ)); have x6 : ℕ → ℝ → ℝ := fun (x6 : ℕ) (x7 : ℝ) => (∑ x8 ∈ Finset.range (x5 x6), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / ↑(x5 x6); ∃ (x7 : ℕ), ∀ x8 ≥ x7, Even x8 → (10 : ℕ) ^ (19 : ℕ) < x8 → (-9 : ℝ) * ↑x8 / (11520 : ℝ) ≤ (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x4 x8)ᶜ.indicator (fun (x13 : ℝ) => ↑((1 : ℝ) - x6 x8 x13) * x2 x8 x13 * x2 x8 x13 * x1 (-↑x8 * x13)) x12).re := by
  have hcore := core (9 / 11520 : ℝ) (by norm_num)
  obtain ⟨x7, hN⟩ := hcore
  refine ⟨x7, fun x hx he hbig => ?_⟩
  have hI := hN x hx he hbig
  have hs := scale (↑x) (Nat.cast_nonneg x)
  exact le_trans hs hI
