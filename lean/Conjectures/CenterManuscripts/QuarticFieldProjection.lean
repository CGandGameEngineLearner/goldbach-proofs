import Mathlib
import Conjectures.CenterManuscripts.QuarticFieldProjection.Polys
import Conjectures.CenterManuscripts.QuarticFieldProjection.RingJets
import Conjectures.CenterManuscripts.QuarticFieldProjection.Forward

theorem Conjectures.CenterManuscripts.QuarticFieldProjection : (by
  classical
  exact ∀ (m : ℕ) (H : Finset (MvPolynomial (Fin (m+1)) ℤ)), (∀ g ∈ H, g.totalDegree ≤ 2) → ∀ p : ℕ, Nat.Prime p → ∀ b : ℕ, 0 < b → let d : ℤ := 73^b; ∀ a c : ℤ, 0 ≤ a → a < d → 0 ≤ c → c < d → d ∣ 5*a-9 → d ∣ 5*c-81 → ∃ F : Polynomial ℤ, F ≠ 0 ∧ ∀ (K : Type) [Field K] [NumberField K], let h := Module.finrank ℚ K; ¬ p ∣ h → (Odd h ∨ 2^(4*h)+5^h < 73^b) → let T := (RatFunc.X : RatFunc K); let inc := algebraMap K (RatFunc K); let int := fun a : RatFunc K => ∃ k : K, IsIntegral ℤ k ∧ inc k = a; let rat := fun a : RatFunc K => ∃ f g : Polynomial ℤ, g ≠ 0 ∧ a = Polynomial.aeval T f / Polynomial.aeval T g; let B := Algebra.adjoin ℤ (insert T (insert (Polynomial.aeval T F)⁻¹ {a | int a})); let sol := fun z x y : RatFunc K => let U : Polynomial (RatFunc K) := Polynomial.X; Polynomial.resultant ((U-2)^4-Polynomial.C (c+d*y)*U) ((U-2)^2*(1+Polynomial.C (d*z)*(U-2))-Polynomial.C (a+d*x)*U) = 0; ∃ A : Subalgebra ℤ (RatFunc K), A.FG ∧ (∀ k : K, inc k ∈ A ↔ IsIntegral ℤ k) ∧ IsFractionRing A (RatFunc K) ∧ A ≤ B ∧ (∀ z : RatFunc K, IsIntegral A z ↔ z ∈ B) ∧ (∀ e : ℤ, ∃ x ∈ B, ∃ y ∈ B, sol e x y) ∧ (∀ e : ℤ, ∀ x y, int x → int y → ¬ sol e x y) ∧ (∀ e : ℤ, ∀ x ∈ A, ∀ y ∈ A, sol e x y → rat x ∧ rat y) ∧ ∃ π : A →+* K, (∀ a : A, ∀ k : K, a.val = inc k → π a = k) ∧ (∀ k : K, k ∈ Set.range π ↔ ∃ z : K, IsIntegral ℤ z ∧ ∃ n : ℕ, k = z/(2*(d:K))^n) ∧ ∀ z : A, Nonempty ({n : Fin (m+1) → ℤ // (n 0 : K) = π z ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0} ≃ {v : RatFunc K × RatFunc K // v.1 ∈ A ∧ v.2 ∈ A ∧ sol z.val v.1 v.2})) := by
  intro m H hH p hp b hb d a c ha0 hal hc0 hcl had hcd
  refine ⟨QFP.FZ p b m, QFP.FZ_ne_zero hp b m, ?_⟩
  intro K _ _ h hnd hcase T inc int rat B sol
  exact ⟨QFP.ASub hp b H K,
    QFP.ASub_FG hp b H K,
    QFP.inc_mem_ASub_iff hp b H,
    QFP.ASub_isFractionRing hp b H K,
    QFP.ASub_le_BSub hp b H K,
    QFP.ASub_integral_iff_mem_BSub hp b H K,
    QFP.sol_in_BSub hp had hcd,
    fun e x y hx hy => QFP.no_int_solution hb ha0 hal hc0 hcl had hcd hcase e hx hy,
    fun e x hx y hy hsol => QFP.sol_int_rat hp hnd hb ha0 hal hc0 hcl had hcd hcase H hH e hx hy hsol,
    QFP.piA hp b H K,
    QFP.piA_const hp b H,
    QFP.piA_range hp b H K,
    fun z => QFP.fibre_equiv hp hnd hb ha0 hal hc0 hcl had hcd hcase H hH z⟩
