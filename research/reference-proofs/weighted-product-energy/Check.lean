import CrossedDivisor

example (A B : Finset ℕ) (f g : ℕ → ℝ) (K : ℕ)
    (hp : ∀ n ∈ (A.product B).image CrossedDivisor.label, n ≠ 0)
    (hK : ∀ n ∈ (A.product B).image CrossedDivisor.label, n.divisors.card ≤ K) :
    ∑ n ∈ (A.product B).image CrossedDivisor.label,
      (∑ x ∈ (A.product B).filter (fun x => CrossedDivisor.label x = n), f x.1*g x.2)^2 ≤
      (K : ℝ)*((∑ a ∈ A, (f a)^2)*∑ b ∈ B, (g b)^2) :=
  CrossedDivisor.product_energy A B f g K hp hK

#print axioms CrossedDivisor.fiber_card
#print axioms CrossedDivisor.square_mass
#print axioms CrossedDivisor.product_energy
