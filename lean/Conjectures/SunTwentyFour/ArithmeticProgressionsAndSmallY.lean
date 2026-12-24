import Mathlib
import Conjectures.SunTwentyFour.ArithmeticProgressionsAndSmallY.Abundant
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne

/- The GRH theorem is due to Levent Alpöge with Claude, via the verified grh-lean library. -/

theorem Conjectures.SunTwentyFour.ArithmeticProgressionsAndSmallY : (by
  classical
  exact
    (∀ (Q r : ℕ), 1 ≤ Q → ¬ (16 ∣ Nat.gcd Q r) →
      ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℕ, 1 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
        c * (X : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD Q] ∧
            ∃ a ∈ ({1, 2} : Finset ℕ), ∃ y z w : ℕ,
              n = a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare (a ^ 2 + 24 * y))).card : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      (((Finset.Icc 7 X).filter (fun p => p.Prime ∧ p % 8 = 7 ∧
        ∃ x y z w : ℕ, p = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧
          IsSquare x ∧ IsSquare (x + 24 * y) ∧
          (y : ℝ) * Real.log (Real.log (p : ℝ)) ≤ η * Real.sqrt (Real.log (p : ℝ)))).card : ℝ) ≤
        ε * ((X : ℝ) / Real.log (X : ℝ))) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      c * ((X : ℝ) / Real.log (X : ℝ)) ≤
        (((Finset.Icc 7 X).filter (fun p => p.Prime ∧ p % 8 = 7 ∧
          ∃ x y z w : ℕ, p = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧
            IsSquare x ∧ IsSquare (x + 24 * y) ∧
            (y : ℝ) * Real.log (Real.log (p : ℝ)) ≤ C * Real.sqrt (Real.log (p : ℝ)))).card : ℝ))) := by
  have hG : SmallY.Shift.GRHInput := LFunction_eq_zero_re
  have hU := SmallY.Upper.upper_bound hG
    (IwaniecShift.mertens_reciprocal_mod_four (a := 3) (Or.inr rfl))
  have hL := SmallY.Shift.of_diagonal_lower hG SmallY.L.Kpos
    IwaniecShift.split_cofactor_bound
    (fun {_} he he' => IwaniecShift.inert_prime_window he he')
    IwaniecShift.lower_gain_over_endpoint
    (IwaniecShift.diagonal_of_comparison IwaniecShift.finiteDepth IwaniecShift.remainder)
  exact ⟨SmallY.progression, SmallY.U.upper_final hU, SmallY.L.lower_final hU hL⟩
