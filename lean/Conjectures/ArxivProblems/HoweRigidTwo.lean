import Mathlib
import Conjectures.ArxivProblems.HoweRigidTwo.Band33

/-!
Infinitely many rigid Carmichael numbers of order two.

The prime supply and the high order part of the character argument adapt
Mikhail Ivanov's MIT-licensed work (https://doi.org/10.5281/zenodo.25456332)
via Conjectures.ArxivProblems.HoweOrderTwo at commit
1f412fae2dfa930d84eb4d88c7bf314fe8da1b1c.

The rigid condition requires a product congruent to one at every factor.
We choose an odd representative in a class of large mass, project by the odd
part of the exponent at the last modulus, and control the resulting quadratic
obstructions by even moments of Legendre symbols. For a divisor of a²−1 we
use either the divisor or its complement as the averaging variable. Finally
the sieve excludes both signs of a square obstruction within a single
residue class, using the odd order of the subgroup. See OddClass, OddHit,
SmallOrder, Exceptions, JointBudget, Coset, and Rigid for these steps.
-/

theorem Conjectures.ArxivProblems.HoweRigidTwo : (by
  classical
  exact
    let m : ℕ := 2
    {n : ℕ | Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧ ∀ p ∈ n.primeFactors, ∀ r ∈ Finset.Icc 1 m, Nat.ModEq (p^r-1) n 1}.Infinite) := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, a, hB, h₁, h₂, _, hd, hs, hr⟩ :=
    RigidTwo.Variants.rigid_with_large_prime_divisor B
  refine ⟨n, ⟨hs, h₁.trans h₂, ?_, hr⟩, hB.trans h₂⟩
  intro hp
  exact h₂.ne ((hp.eq_one_or_self_of_dvd a hd).resolve_left h₁.ne')
