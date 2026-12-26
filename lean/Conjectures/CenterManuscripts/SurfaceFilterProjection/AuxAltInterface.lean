import Mathlib

namespace SFD.Alt
noncomputable section
open Polynomial
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]

def val (t n : R) (u : K[X][X]) := u.eval₂ (aeval t : K[X] →ₐ[K] R).toRingHom n

def Reflects (t : R) (f : K[X]) : Prop :=
  aeval t f ≠ 0 ∧ ∀ p : K[X], aeval t f ∣ aeval t p → f ∣ p

def Shape (f : K[X]) (j : ℕ) (u : K[X][X]) : Prop :=
  f^j ∣ u.coeff 1 ∧ ∀ i : ℕ, 2 ≤ i → f^(j+1) ∣ u.coeff i

def Solution (f : K[X]) (k : ℕ) (u L : K[X][X]) (a : K[X]) (p : K[X][X])
    (t n x y : R) : Prop :=
  val t n u = aeval t f ^ k * x ∧
  val t n L = aeval t f ^ (k+1) * y ∧
  aeval t f ∣ aeval t a * y + val t x p

def Transport (f : K[X]) (j k : ℕ) (u L : K[X][X]) (a : K[X]) (p : K[X][X])
    (J : Ideal R) (t z n x y : R) : Prop :=
  Irreducible f → j ≤ k → Reflects t f → t - z ∈ J →
  Shape f j u → Shape f j L → ¬ f^(j+1) ∣ L.coeff 1 →
  Solution f k u L a p t n x y →
  ∃ n' x' y', Solution f k u L a p z n' x' y' ∧ n - n' ∈ J ∧ x - x' ∈ J ∧ y - y' ∈ J

end
end SFD.Alt
