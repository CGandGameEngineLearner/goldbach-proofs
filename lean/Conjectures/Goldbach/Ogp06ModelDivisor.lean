import Mathlib
import Conjectures.Goldbach.Ogp06ModelDivisor.Assemble.Match

/-! The small-prime model for the square coefficients against arbitrary
multiplicative tests dominated by generalized divisor functions.

The proof first isolates a convolution with a short factor supported on
two bands of primes. The long factor is centered in arithmetic progressions.
At high frequencies a sparse Fourier correction on primes makes the
short factor usable in the bilinear estimate. The contraction and second
moment bounds control the cost of that correction. Finally, averaging
over a prime divisor of the shifted argument and counting simultaneous
congruences evaluates the resulting truncated model. The transfer to
divisor weights takes place after each bounded-test estimate.
-/

theorem Conjectures.Goldbach.Ogp06ModelDivisor : (by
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
    let τ := fun (C : ℝ) (n : ℕ) => ∏ p ∈ n.primeFactors, ∏ j ∈ Finset.range (n.factorization p), (C+j)/(j+1 : ℝ)
    let mult := fun g : ℕ → ℂ => ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g (m*n) = g m*g n
    ∀ ρ : ℝ, 1 ≤ ρ →
    let G := τ ρ
    ∃ B₀ : ℝ, ∀ B ε : ℝ, B₀ ≤ B → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (g : ℕ → ℂ), X₀ ≤ X → mult g → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ G n) →
    let w := Real.log X ^ B
    let A := mean F * ∏ p ∈ (Finset.Icc 2 ⌊w⌋₊).filter Nat.Prime, (localF F p)⁻¹
    let s := fun n : ℕ => ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w), p^(n.factorization p)
    ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => 0 < (n : ℤ)+h), ((F n-A*F (s n) : ℝ) : ℂ)*g ((n : ℤ)+h).toNat‖ ≤ K*X*Real.log X ^ (ρ-1-δ+ε)) := by
  intro cusp cm coef N k χ a hN hk hf hn F h hh mean localF δ τ mult ρ hρ G
  obtain ⟨h0,h1,hs,hb,hm,hc⟩ := hf
  have f : OGP.Form N k χ a := ⟨hN,hk,h0,h1,hs,hb,hm,hc⟩
  obtain ⟨B₀,hB₀⟩ := OGP.Model.real_model f hn hh (OGP.Model.divisor_partner f hh hρ)
  refine ⟨B₀,fun B ε hB he => ?_⟩
  obtain ⟨K,X₀,hK,hX⟩ := hB₀ B ε hB he
  refine ⟨K,X₀,hK,fun X g hx hg hu => ?_⟩
  obtain ⟨hw,hg'⟩ := hX X hx
  have ht := hg' g ⟨hg,hu⟩
  simp only [OGP.Model.corr,OGP.Model.substitute,OGP.Model.model,OGP.Model.small_primes hw] at ht
  exact ht
