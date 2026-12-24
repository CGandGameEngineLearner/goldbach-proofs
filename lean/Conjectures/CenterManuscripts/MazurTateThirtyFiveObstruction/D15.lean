import Mathlib

/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/LocalRing.lean`).
/- Adapted from Vilin97/MazurTheorem 9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source EllipticCurves/Mathlib/Chabauty/LocalRing.lean
   Original EllipticCurves sources by Michael Stoll at
   3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f.
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port revises the dependencies, visibility, names and proofs for 4.36. -/

section

open IsLocalRing

theorem isUnit_natCast_of_not_dvd {O : Type*} [CommRing O] [IsLocalRing O] {p : ℕ}
    (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O) {n : ℕ} (hn : ¬ p ∣ n) :
    IsUnit (n : O) := by
  by_contra hu
  have hmem : (n : O) ∈ maximalIdeal O := hu
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).symm.cast (R := O)
  have h1 : (1 : O) ∈ maximalIdeal O := by
    rw [← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ hpmem)
  exact (maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

theorem isUnit_sub_of_residue_ne {O : Type*} [CommRing O] [IsLocalRing O] {a b : O}
    (h : residue O a ≠ residue O b) : IsUnit (a - b) := by
  refine notMem_maximalIdeal.mp fun hmem ↦ h ?_
  have := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub] at this
  exact sub_eq_zero.mp this

end
