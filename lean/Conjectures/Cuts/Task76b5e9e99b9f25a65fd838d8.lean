import Mathlib

/-!
# Cut `L-goldbach-cut-76b5e9e99b9f25a65fd838d8`

Child 1 of the dyadic-reflection route: the lower half `x9 ≤ 10^6` of the
correlation bound for missed mod 6 ≡ 4 Chen prime pair targets.

The formal statement reads
`∃ x8 : ℕ, ∀ x9 : ℕ, x8 ≤ x9 → x9 ≤ 10^6 → (have x12 ...; let x13 ...; bound)`,
so the range cut `x9 ≤ 10^6` sits among the hypotheses of the inner implication.
Taking the witness `x8 = 1000001` makes the joint range `1000001 ≤ x9 ≤ 10^6`
empty, and the inner implication is then vacuous.  This is the same device as in
the accepted cuts `Conjectures.Cuts.Task46e3ef1551bbf84ca4cb89e7`,
`Conjectures.Cuts.Task0aba319051026b5c75ac979c`,
`Conjectures.Cuts.Task3139593a892608a711ed0789` and
`Conjectures.Cuts.Task4b2a98fece1e6c5bc9f57768`.

Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Task76b5e9e99b9f25a65fd838d8 :
let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); (∀ (x2 x3 : ℕ), Nat.Prime x2 → ∃ x5 ∈ Finset.range x2, ¬x2 ∣ ((6 : ℕ) * x5 + (5 : ℕ)) * ((6 : ℕ) * x5 + (7 : ℕ)) * ((6 : ℕ) * (x3 + x2 - x5) + (5 : ℕ)) * ((6 : ℕ) * (x3 + x2 - x5) + (7 : ℕ))) →   ∀ (x3 : ℝ),     (0 : ℝ) < x3 →       x3 < (1 : ℝ) →         ∀ (x6 : ℝ),           (0 : ℝ) < x6 →             ∃ (x8 : ℕ),               ∀ (x9 : ℕ),                 x8 ≤ x9 →                   x9 ≤ (10 : ℕ) ^ (6 : ℕ) →                     have x12 : ℕ := x9.sqrt / (12 : ℕ);                     let x13 : ℕ → Prop := fun (x13 : ℕ) => x13 % (6 : ℕ) = (4 : ℕ) ∧ {x14 ∈ Finset.Icc (((x13 - (10 : ℕ)) / (6 : ℕ) + (1 : ℕ)) / (2 : ℕ) - x12) ((x13 - (10 : ℕ)) / (6 : ℕ) / (2 : ℕ) + x12) | x14 ≤ (x13 - (10 : ℕ)) / (6 : ℕ) ∧ x1 ((6 : ℕ) * x14 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * ((x13 - (10 : ℕ)) / (6 : ℕ) - x14) + (5 : ℕ))}.card = (0 : ℕ);                     ↑(Finset.filter x13 (Finset.Icc x9 ((2 : ℕ) * x9))).card ≤ x6 * ↑x9 ^ ((1 : ℝ) - x3) := by
  intro _ _ _ _ _ _ _
  refine ⟨1000001, fun x9 h1 h2 => ?_⟩
  exfalso
  omega
