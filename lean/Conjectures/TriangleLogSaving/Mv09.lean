import Mathlib
import Conjectures.TriangleLogSaving.Mv09.Conclusion
import Conjectures.TriangleLogSaving.Eb01
import Conjectures.TriangleLogSaving.Mv02
import Main
import Conjectures.NegMoments.ApAllModuliGrhClosure

/- SPDX-License-Identifier: Apache-2.0
   Moving Vaughan cutoffs in the three prime bands. Joint proof of MV08 and MV09.
   The two versions use disjoint namespaces for independent reuse.
-/

theorem Conjectures.TriangleLogSaving.Mv09 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let P := fun b : ℕ => (Finset.Icc 2 X).filter fun p =>
  Nat.Prime p ∧ X^b < p^100 ∧ p^100 ≤ 2^100 * X^b
let a := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
let h := fun b : ℕ => ∑ p ∈ P b, a p
let H := h 17 * h 20 * h 23
let J := fun d : ℕ => (Finset.Icc 1 X).filter fun t => 3*X ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*X
let w := fun n : ℕ => if Nat.Prime n then Real.log (n : ℝ) else 0
let total := fun g : ℕ → ℕ → ℕ → ℝ => ∑ p ∈ P 17, ∑ q ∈ P 20, ∑ r ∈ P 23, g p q r
let L := fun t : ℕ => (-1:ℝ) ^ t.primeFactorsList.length
let B := fun d : ℕ => ∑ t ∈ J d, L t * w (X-d*t)
let cut := fun (n j : ℕ) => ((Finset.Icc 1 n).filter fun a => a^j ≤ n).card
let mu := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)
let vm := fun e : ℕ => ArithmeticFunction.vonMangoldt e
let V := fun (c q : ℕ) => ∑ e ∈ q.divisors.filter (c < ·),
  (∑ k ∈ (q/e).divisors.filter (c < ·), mu k) * vm e
let R := fun (d c : ℕ) => ∑ t ∈ J d, L t * V c (X-d*t)
0 < H ∧ total (fun p q r =>
  let d := p*q*r
  (d:ℝ) * B d * (R d (cut (X/d) 5) - R d (cut X 4))) ≤ ε * (X:ℝ)^2 * H) := by
  exact (MvPairNine.solve Conjectures.TriangleLogSaving.Eb01
    (MvPairNine.Basic05.moving Conjectures.NegMoments.ApAllModuliGrhClosure LFunction_eq_zero_re)
    LFunction_eq_zero_re
    (EBMax.mob_est Conjectures.Goldbach.Davenport1937UniformMobiusExponentialSum)).2
