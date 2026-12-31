
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.ChevalleySp4


/-! # Rank-one calculations in C2

The block formula also covers opposite roots, where the ordinary
Chevalley commutator formula does not apply.
-/

namespace LFInfra.RootTits.C2

open Matrix
open scoped commutatorElement

variable {R : Type*} [CommRing R]

/-- Place the rank-one block `!![p, q; r, s]` on the oriented coordinate
pairs of the root. Unused coordinates are fixed. -/
def rankOne (a : C2) (p q r s : R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  match a with
  | .sub => four p q 0 0 r s 0 0 0 0 s (-r) 0 0 (-q) p
  | .negSub => four s r 0 0 q p 0 0 0 0 p (-q) 0 0 (-r) s
  | .add => four p 0 0 q 0 p q 0 0 r s 0 r 0 0 s
  | .negAdd => four s 0 0 r 0 s r 0 0 q p 0 q 0 0 p
  | .longOne => four p 0 q 0 0 1 0 0 r 0 s 0 0 0 0 1
  | .negLongOne => four s 0 r 0 0 1 0 0 q 0 p 0 0 0 0 1
  | .longTwo => four 1 0 0 0 0 p 0 q 0 0 1 0 0 r 0 s
  | .negLongTwo => four 1 0 0 0 0 s 0 r 0 0 1 0 0 q 0 p

theorem rankOne_id (a : C2) : rankOne a 1 0 0 1 = (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := by
  cases a <;> simp only [rankOne, four_one, neg_zero]

theorem rankOne_mul (a : C2) (p q r s p' q' r' s' : R) :
    rankOne a p q r s * rankOne a p' q' r' s' =
    rankOne a (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
  cases a <;> simp only [rankOne, four_mul, one_mul, zero_mul, mul_zero, add_zero, zero_add, add_comm, neg_add, neg_mul, mul_neg, neg_neg, neg_zero]

theorem x_block (a : C2) (t : R) :
    (x a t).val = rankOne a 1 t 0 1 := by
  cases a <;> simp only [rankOne, x_val, mat, neg_zero]

theorem x_opp_block (a : C2) (t : R) :
    (x a.opp t).val = rankOne a 1 0 t 1 := by
  cases a <;> simp only [opp, rankOne, x_val, mat, neg_zero]

/-- The complementary opposite-root formula needs no invertibility of `1 + t*u`. -/
theorem commutator_opp (a : C2) (t u : R) :
    (⁅x a t, x a.opp u⁆).val =
      rankOne a (1 + t*u + t^2*u^2) (-(t^2*u)) (t*u^2) (1 - t*u) := by
  rw [commutatorElement_def, x_inv, x_inv]
  simp only [val_mul, x_opp_block a, x_block a, rankOne_mul]
  congr 1 <;> ring

/-- The anti-diagonal Weyl block has the usual sign at its lower-left entry. -/
theorem w_val (a : C2) (u : Rˣ) :
    (w a u).val = rankOne a 0 (↑u) (-↑(u⁻¹)) 0 := by
  simp [w, x_opp_block a, x_block a, rankOne_mul]

theorem w_inv (a : C2) (u : Rˣ) : (w a u)⁻¹ = w a (-u) := by
  simp [w, DivisionMonoid.mul_inv_rev, x_inv, mul_assoc]

theorem h_block (a : C2) (u : Rˣ) :
    (h a u).val = rankOne a (↑u) 0 0 (↑(u⁻¹)) := by
  simp [h, w_val, rankOne_mul]

/-- The torus weights on each coordinate in the chosen basis. -/
def weights (a : C2) (u : Rˣ) : (Fin 2 ⊕ Fin 2) → R :=
  match a with
  | .sub => Sum.elim ![↑u, ↑(u⁻¹)] ![↑(u⁻¹), ↑u]
  | .negSub => Sum.elim ![↑(u⁻¹), ↑u] ![↑u, ↑(u⁻¹)]
  | .add => Sum.elim ![↑u, ↑u] ![↑(u⁻¹), ↑(u⁻¹)]
  | .negAdd => Sum.elim ![↑(u⁻¹), ↑(u⁻¹)] ![↑u, ↑u]
  | .longOne => Sum.elim ![↑u, 1] ![↑(u⁻¹), 1]
  | .negLongOne => Sum.elim ![↑(u⁻¹), 1] ![↑u, 1]
  | .longTwo => Sum.elim ![1, ↑u] ![1, ↑(u⁻¹)]
  | .negLongTwo => Sum.elim ![1, ↑(u⁻¹)] ![1, ↑u]

theorem h_diagonal (a : C2) (u : Rˣ) :
    (h a u).val = diagonal (weights a u) := by
  rw [h_block]
  cases a <;> simp only [weights, four_diagonal, rankOne, neg_zero]

theorem h_one (a : C2) : h a (1 : Rˣ) = 1 := by
  apply Subtype.ext
  simp only [h_block, inv_one, Units.val_one, rankOne_id, val_one]

theorem h_mul (a : C2) (u v : Rˣ) : h a (u * v) = h a u * h a v := by
  apply Subtype.ext
  simp [h_block, rankOne_mul, mul_comm]

/-- The coroot as a multiplicative homomorphism on points. -/
def coroot (a : C2) : Rˣ →* symplecticGroup (Fin 2) R where
  toFun := h a
  map_one' := h_one a
  map_mul' := h_mul a

end LFInfra.RootTits.C2
