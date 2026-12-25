import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Finite rank bounds from the rows of the A060748 descent matrix. -/

namespace OEIS.A060748

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {I J : Type*} [Fintype I]

/-- The number of free exponent coordinates is the number of columns minus
the rank of the matrix of local conditions. -/
theorem selmerKernel_finrank (A : Matrix J I (ZMod 3)) :
    Module.finrank (ZMod 3) A.mulVecLin.ker = Fintype.card I - A.rank := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_pi] at h
  omega

/-- There are exactly `3 ^ corank` exponent vectors satisfying all the rows. -/
theorem selmerKernel_card (A : Matrix J I (ZMod 3)) :
    Nat.card A.mulVecLin.ker = 3 ^ (Fintype.card I - A.rank) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), selmerKernel_finrank,
    Nat.card_eq_fintype_card, ZMod.card]

/-- A left inverse of a square minor certifies a lower bound on the rank.
The certificate uses only matrix multiplication over `ZMod 3`. -/
theorem selmerMatrix_rank_ge_of_leftInverseMinor (A : Matrix J I (ZMod 3))
    {k : ℕ} (rows : Fin k → J) (cols : Fin k → I) (B : Matrix (Fin k) (Fin k) (ZMod 3))
    (hB : B * A.submatrix rows cols = 1) : k ≤ A.rank := by
  have h := Matrix.rank_mul_le_right B (A.submatrix rows cols)
  rw [hB, Matrix.rank_one, Fintype.card_fin] at h
  exact h.trans (A.rank_submatrix_le rows cols)

/-- A finite descent quotient whose size is at least `3 ^ (r + 1)` yields
the rank bound when its exponent vectors inject into the matrix kernel. -/
theorem rank_succ_le_of_selmerKernel_embedding (A : Matrix J I (ZMod 3))
    {Q : Type*} {r : ℕ} (hQ : 3 ^ (r + 1) ≤ Nat.card Q)
    (e : Q ↪ A.mulVecLin.ker) : r + 1 ≤ Fintype.card I - A.rank := by
  have h := hQ.trans (Nat.card_le_card_of_injective e e.injective)
  rw [selmerKernel_card] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h

/-- The two certificate inputs suffice for the rank bound used to filter
candidate parameters: an injective descent map and a checked pivot minor. -/
theorem rank_succ_add_minor_le_of_selmerCertificate (A : Matrix J I (ZMod 3))
    {Q : Type*} {r k : ℕ} (hQ : 3 ^ (r + 1) ≤ Nat.card Q)
    (e : Q ↪ A.mulVecLin.ker)
    (rows : Fin k → J) (cols : Fin k → I) (B : Matrix (Fin k) (Fin k) (ZMod 3))
    (hB : B * A.submatrix rows cols = 1) : r + 1 + k ≤ Fintype.card I := by
  have hlower := rank_succ_le_of_selmerKernel_embedding A hQ e
  have hpivot := selmerMatrix_rank_ge_of_leftInverseMinor A rows cols B hB
  omega

end OEIS.A060748

#print axioms OEIS.A060748.selmerKernel_card
#print axioms OEIS.A060748.rank_succ_le_of_selmerKernel_embedding
#print axioms OEIS.A060748.rank_succ_add_minor_le_of_selmerCertificate
