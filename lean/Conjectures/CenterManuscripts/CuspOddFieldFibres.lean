import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Main

theorem Conjectures.CenterManuscripts.CuspOddFieldFibres : (by
  classical
  exact ∀ (m : ℕ) (H : Finset (MvPolynomial (Fin (m+1)) ℤ)), (∀ g ∈ H, g.totalDegree ≤ 2) → ∀ (K : Type) [Field K] [NumberField K], Odd (Module.finrank ℚ K) → let sol := fun (e : ℕ) (x y : RatFunc K) => let X := 31 + 219*x; let Y := 166 + 219*y; Y^2 = X^2*Y + 2*3^(12*(e+1))*X^3; ∃ A : Subalgebra ℤ (RatFunc K), A.FG ∧ (∀ a : K, algebraMap K (RatFunc K) a ∈ A ↔ IsIntegral ℤ a) ∧ ∀ e : ℕ, Nonempty ({n : Fin (m+1) → ℤ // n 0 = (e:ℤ)+1 ∧ ∀ f ∈ H, MvPolynomial.eval n f = 0} ≃ {p : RatFunc K × RatFunc K // p.1 ∈ A ∧ p.2 ∈ A ∧ sol e p.1 p.2})) :=
  COF.final
