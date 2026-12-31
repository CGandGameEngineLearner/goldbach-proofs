import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.EndSquare
import Conjectures.ArxivProblems.PaleyCliqueGap.EndCube

/-!
# The Paley clique gap for every odd prime power

This proves the gap conjecture of Baker, Ebert, Hemmeter and Woldar in
the form of Chen, Goryainov and Hu, arXiv:2410.04024, Section 1.
The statement follows the Goldbach adaptation of Formal Conjectures,
PaleyMaximalCliques, no_maximal_clique_between.

The prime case combines a spectral obstruction with Hermite interpolation
in pairs of vertices. The pole argument is inspired by A. Cochrane,
arXiv:2612.36673, Sections 3 and 4. The spectral argument uses the verified
PowerDifferenceRigidity theorem. The other cases use signed projective
coordinates, bounds for intersections with sublines, and polynomial row
reduction in separate Frobenius coordinates. Small cases use explicit
finite calculations checked by the kernel.

The last step combines the prime, square, cubic and higher power ranges.
The endpoint here concerns the size of an inclusion-maximal clique.
-/

theorem Conjectures.ArxivProblems.PaleyCliqueGap : (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F], ∀ q : ℕ, IsPrimePow q → Odd q → Fintype.card F=q^2 → let C := fun S : Finset F => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y)
    ∀ S : Finset F, C S → (∀ T, C T → S ⊆ T → T=S) → ¬ ((q+q % 4)/2 < S.card ∧ S.card < q)) := by
  intro E _ _ q hq hodd ho
  exact SquareFields.finish_gap hq hodd ho SquareFields.square_final SquareFields.cubic_final
