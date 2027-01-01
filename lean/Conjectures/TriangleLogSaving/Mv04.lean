import Mathlib
import Conjectures.TriangleLogSaving.Mv04.MassFinish
import Conjectures.TriangleLogSaving.Mv04.Sieve

theorem Conjectures.TriangleLogSaving.Mv04 : (open scoped Classical in
let Q := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ 4*q ≤ 3*n ∧ ¬ (n-q).Prime ∧ n < (n-q).minFac^3
let w := fun (n q : ℕ) =>
  if (n-q).minFac^5 ≤ n^2 then (-7:ℝ) else 3
let B := fun n : ℕ => ((n:ℝ) / (Real.log n)^2) *
  ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)
let cut := fun (n j : ℕ) => ((Finset.Icc 1 n).filter fun a => a^j ≤ n).card
let mu := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)
let vm := fun e : ℕ => ArithmeticFunction.vonMangoldt e
let V := fun (c q : ℕ) => ∑ e ∈ q.divisors.filter (c < ·),
  (∑ k ∈ (q/e).divisors.filter (c < ·), mu k) * vm e
let R := fun (n c h : ℕ) => ∑ q ∈ (Q n).filter (· ≤ h),
  w n q * V c q / Real.log q
let S := fun (c q : ℕ) => ∑ k ∈ q.divisors.filter (· ≤ c),
  mu k * (Real.log ((q/k : ℕ) : ℝ) - ∑ e ∈ (q/k).divisors.filter (· ≤ c), vm e)
let A := fun (n c : ℕ) => ∑ q ∈ Q n, w n q * S c q / Real.log q
∃ n₀ : ℕ, 1025 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → Even n →
∃ c : ℕ, n ≤ c^12 ∧ c^10 ≤ n ∧
  R n c n - R n (cut n 4) n ≤ B n / 16 + (7/8)*(-A n c - B n / 6)) := by
  exact MVFour.lower_cutoff MVFour.sieve
