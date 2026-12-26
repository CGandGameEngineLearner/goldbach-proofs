import Mathlib
import Conjectures.Goldbach.RoughFifthBridge
import Conjectures.Goldbach.RoughFifthMass

theorem Conjectures.Goldbach.RedFifthSplitFrontier : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let C (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ 1 < n-x ∧ n < (n-x).minFac^5
  let M (n : ℕ) : ℝ := (C n).card
  let L (n : ℕ) := ∑ x ∈ C n, (ArithmeticFunction.liouville (n-x) : ℝ)
  let T (n k : ℕ) : ℝ := ((C n).filter fun x => ArithmeticFunction.cardFactors (n-x) = k).card
  let P (n : ℕ) := (C n).filter fun x => (n-x).Prime
  exact ∀ a b : ℝ, a + 2*b < 1 → (Ev fun n => L n ≤ a*M n ∨ T n 3 ≤ b*M n) → Ev fun n => (P n).card = 0 → (L n > a*M n ∧ T n 3 ≤ b*M n) ∨ (L n ≤ a*M n ∧ T n 3 > b*M n)) := by
  intro Ev C M L T P a b hab hev
  obtain ⟨n₁, hn₁, h1⟩ := hev
  have hMass := Conjectures.Goldbach.RoughFifthMass
  dsimp only at hMass
  obtain ⟨c, hc, n₂, h2⟩ := hMass
  refine ⟨max n₁ (max n₂ 40003), by omega, fun n hn he hP0 => ?_⟩
  have hC : C n = (Finset.range n).filter (fun p => Nat.Prime p ∧ n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5) := by
    ext x; simp [C]
  have hP : P n = ((Finset.range n).filter (fun p => Nat.Prime p ∧ n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5)).filter (fun p => Nat.Prime (n - p)) := by
    ext x; simp [P, hC]
  have hM : M n = (((Finset.range n).filter (fun p => Nat.Prime p ∧ n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5)).card : ℝ) := by
    change ((C n).card : ℝ) = _
    rw [hC]
  have hL : L n = ((Finset.range n).filter (fun p => Nat.Prime p ∧ n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5)).sum (fun p => (ArithmeticFunction.liouville (n - p) : ℝ)) := by
    change (C n).sum (fun p => (ArithmeticFunction.liouville (n - p) : ℝ)) = _
    rw [hC]
  have hT : T n 3 = ((((Finset.range n).filter (fun p => Nat.Prime p ∧ n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5)).filter (fun p => ArithmeticFunction.cardFactors (n - p) = 3)).card : ℝ) := by
    change (((C n).filter fun x => ArithmeticFunction.cardFactors (n - x) = 3).card : ℝ) = _
    exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext x; simp [hC])
  have hbr : 2 * ((P n).card : ℝ) = M n - L n - 2 * T n 3 := by
    have hB := Conjectures.Goldbach.RoughFifthBridge
    dsimp only at hB
    rw [hP, hM, hL, hT]
    exact hB n
  have hsum : L n + 2 * T n 3 = M n := by
    rw [hP0] at hbr
    simp only [Nat.cast_zero, mul_zero] at hbr
    linarith
  have hmass : c * (n : ℝ) ≤ M n * (Real.log (n : ℝ)) ^ 2 := by
    rw [hM]
    exact h2 n (by omega) he
  have hMn : 0 < M n := by
    by_contra hle
    push_neg at hle
    have hmul : M n * (Real.log (n : ℝ)) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
    have hpos : 0 < c * (n : ℝ) := mul_pos hc (by exact_mod_cast (by omega : 0 < n))
    linarith
  rcases h1 n (by omega) he with hLle | hTle
  · exact Or.inr ⟨hLle, by nlinarith⟩
  · exact Or.inl ⟨by nlinarith, hTle⟩
