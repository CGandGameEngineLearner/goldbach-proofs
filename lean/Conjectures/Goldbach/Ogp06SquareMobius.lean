import Mathlib
import Conjectures.Goldbach.Ogp06SquareMobius.Correlation

-- The auxiliary modules adapt Ogp06SquareLiouville by the Goldbach-Proofs contributors.
-- Apache-2.0. Source commit 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
open OgpMobiusProof

theorem Conjectures.Goldbach.Ogp06SquareMobius : (by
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
    let F := fun n => ‖coef k a n‖^2
    ∀ h : ℤ, h ≠ 0 →
    ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
    |∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => 0 < (n : ℤ)+h), F n * (ArithmeticFunction.moebius ((n : ℤ)+h).toNat : ℝ)| ≤ C*X*Real.log X ^ (-1/2+ε)) := by
  intro cusp cm coef N k χ a hN hk hf F
  obtain ⟨h0,h1,hs,hb,hm,hh⟩ := hf
  have f : OGP.Form N k χ a := ⟨hN,hk,h0,h1,hs,hb,hm,hh⟩
  exact OGP.Form.correlation f (g := fun n => (ArithmeticFunction.moebius n : ℝ)) OGP.moebius_sign
