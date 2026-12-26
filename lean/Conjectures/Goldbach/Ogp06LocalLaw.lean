import Mathlib
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual

/-! The proof applies also when the form has complex multiplication.
The distribution estimates and all limiting arguments are uniform in
the integer j for each fixed nonzero shift. -/

theorem Conjectures.Goldbach.Ogp06LocalLaw : (by
  classical
  exact
    let cusp := fun (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) =>
      let t := fun (z : ℂ) (n : ℕ) => a n * Complex.exp (2*Real.pi*Complex.I*n*z)
      let F := fun z => ∑' n, t z n
      a 0 = 0 ∧ a 1 = 1 ∧ (∀ z : ℂ, 0 < z.im → Summable (t z)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖F z‖ * z.im^((k : ℝ)/2) ≤ C) ∧
      (∀ u v w d : ℤ, u*d-v*w=1 → (N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
        F ((u*z+v)/(w*z+d)) = χ (d : ZMod N) * (w*z+d)^k * F z) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
        ∑ r ∈ (Nat.gcd m n).divisors, χ r * (r : ℂ)^(k-1) * a (m*n/(r^2)))
    let cm := fun (a : ℕ → ℂ) => ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p
    let coef := fun (k : ℕ) (a : ℕ → ℂ) (n : ℕ) => a n / Complex.ofReal (Real.rpow n (((k : ℝ)-1)/2))
    ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), 0 < N → 2 ≤ k → cusp N k χ a →
    ¬ cm a → let F := fun n => ‖coef k a n‖^2
    ∀ h : ℤ, h ≠ 0 →
    let mean := fun W : ℕ → ℝ => Filter.limUnder Filter.atTop (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, W n)/(X : ℝ))
    let localF := fun (W : ℕ → ℝ) (p : ℕ) => (1-1/(p : ℝ)) * ∑' j : ℕ, W (p^j)/(p : ℝ)^j
    let δ := (1-3*Real.sqrt 3/(2*Real.pi))/50
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ j : ℤ,
    let y := Real.log (Real.log X)
    |(∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => 0 < (n : ℤ)+h ∧ (((n : ℤ)+h).toNat.primeFactorsList.length : ℤ) = j), F n)
     - mean F * X / Real.sqrt (2*Real.pi*y) * Real.exp (-((j : ℝ)-y)^2/(2*y))| ≤ ε*X/Real.sqrt y) := by
  intro cusp cm coef N k χ a hN hk hf _ F h hh mean _localF _δ ε he
  obtain ⟨h0,h1,hs,hb,hm,hc⟩ := hf
  have f : OGP.Form N k χ a := ⟨hN,hk,h0,h1,hs,hb,hm,hc⟩
  exact OGP.CL.local_law f hh he
