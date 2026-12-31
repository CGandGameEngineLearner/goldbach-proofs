import Mathlib
import Conjectures.Liuxiv.V1NewtonHyperplaneProduct.Finish
import Conjectures.Liuxiv.V1NewtonHyperplaneProduct.Weighted
import Conjectures.Liuxiv.V1NewtonHyperplaneProduct.Reduction

theorem Conjectures.Liuxiv.V1NewtonHyperplaneProduct : (∀ (K : Type) [Field K] [CharZero K] (n m s : ℕ),
  let J := Fin (n + 1)
  let R := MvPolynomial J K
  let lin := fun a : J → K => ∑ j, (MvPolynomial.C (a j) : R) * MvPolynomial.X j
  ∀ (a : Fin m → J → K),
  (∀ j : J, ∃ c : Fin m → K, ∑ i, (MvPolynomial.C (c i) : R) * lin (a i) = MvPolynomial.X j) →
  ∃ r : J → ℕ, Function.Injective r ∧ (∀ j, 1 ≤ r j ∧ r j ≤ m) ∧
    let t := fun j : J => ∑ i, (lin (a i)) ^ (r j)
    AlgebraicIndependent K t ∧
    ∀ (F : J → R) (b : Fin (s + 1) → J → K),
      (∀ j, (F j).IsHomogeneous (r j)) → (∀ i, b i ≠ 0) →
      ∃ (N : ℕ) (P : R), s + 1 ≤ N ∧ P.IsWeightedHomogeneous r N ∧
        (∏ i, lin (b i)) ∣ MvPolynomial.aeval F P ∧
        (N.factorial : K) • MvPolynomial.aeval t P ≠ (0 : R)) := by
  exact LiuNwt.finish (@LiuNwt.reduce) (@LiuWeighted.extract)
