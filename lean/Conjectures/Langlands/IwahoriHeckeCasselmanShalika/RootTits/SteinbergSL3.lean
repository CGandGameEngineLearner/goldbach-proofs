
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.ChevalleySL3


/-! # Rank-one calculations in A2

The block formula also covers opposite roots, where the ordinary
Chevalley commutator formula does not apply.
-/

namespace LFInfra.RootTits.A2

open Matrix
open scoped commutatorElement

variable {R : Type*} [CommRing R]

/-- Place the rank-one block `!![p, q; r, s]` on the oriented coordinate
pairs of the root. Unused coordinates are fixed. -/
def rankOne (a : A2) (p q r s : R) : Matrix (Fin 3) (Fin 3) R :=
  match a with
  | .r12 => !![p, q, 0; r, s, 0; 0, 0, 1]
  | .r21 => !![s, r, 0; q, p, 0; 0, 0, 1]
  | .r13 => !![p, 0, q; 0, 1, 0; r, 0, s]
  | .r31 => !![s, 0, r; 0, 1, 0; q, 0, p]
  | .r23 => !![1, 0, 0; 0, p, q; 0, r, s]
  | .r32 => !![1, 0, 0; 0, s, r; 0, q, p]

theorem rankOne_id (a : A2) : rankOne a 1 0 0 1 = (1 : Matrix (Fin 3) (Fin 3) R) := by
  cases a <;> simp only [rankOne, one_fin_three]

theorem rankOne_mul (a : A2) (p q r s p' q' r' s' : R) :
    rankOne a p q r s * rankOne a p' q' r' s' =
    rankOne a (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
  cases a <;> simp only [rankOne, mul_fin_three, one_mul, zero_mul, mul_zero, add_zero, zero_add, add_comm]

theorem x_block (a : A2) (t : R) :
    (x a t).val = rankOne a 1 t 0 1 := by
  cases a <;> simp only [rankOne, x_val, mat]

theorem x_opp_block (a : A2) (t : R) :
    (x a.opp t).val = rankOne a 1 0 t 1 := by
  cases a <;> simp only [opp, rankOne, x_val, mat]

/-- The complementary opposite-root formula needs no invertibility of `1 + t*u`. -/
theorem commutator_opp (a : A2) (t u : R) :
    (⁅x a t, x a.opp u⁆).val =
      rankOne a (1 + t*u + t^2*u^2) (-(t^2*u)) (t*u^2) (1 - t*u) := by
  rw [commutatorElement_def, x_inv, x_inv]
  simp only [val_mul, x_opp_block a, x_block a, rankOne_mul]
  congr 1 <;> ring

/-- The anti-diagonal Weyl block has the usual sign at its lower-left entry. -/
theorem w_val (a : A2) (u : Rˣ) :
    (w a u).val = rankOne a 0 (↑u) (-↑(u⁻¹)) 0 := by
  simp [w, x_opp_block a, x_block a, rankOne_mul]

theorem w_inv (a : A2) (u : Rˣ) : (w a u)⁻¹ = w a (-u) := by
  simp [w, DivisionMonoid.mul_inv_rev, x_inv, mul_assoc]

theorem h_block (a : A2) (u : Rˣ) :
    (h a u).val = rankOne a (↑u) 0 0 (↑(u⁻¹)) := by
  simp [h, w_val, rankOne_mul]

/-- The torus weights on each coordinate in the chosen basis. -/
def weights (a : A2) (u : Rˣ) : Fin 3 → R :=
  match a with
  | .r12 => ![↑u, ↑(u⁻¹), 1]
  | .r21 => ![↑(u⁻¹), ↑u, 1]
  | .r13 => ![↑u, 1, ↑(u⁻¹)]
  | .r31 => ![↑(u⁻¹), 1, ↑u]
  | .r23 => ![1, ↑u, ↑(u⁻¹)]
  | .r32 => ![1, ↑(u⁻¹), ↑u]

theorem h_diagonal (a : A2) (u : Rˣ) :
    (h a u).val = diagonal (weights a u) := by
  rw [h_block]
  cases a <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem h_one (a : A2) : h a (1 : Rˣ) = 1 := by
  apply Subtype.ext
  simp only [h_block, inv_one, Units.val_one, rankOne_id, val_one]

theorem h_mul (a : A2) (u v : Rˣ) : h a (u * v) = h a u * h a v := by
  apply Subtype.ext
  simp [h_block, rankOne_mul, mul_comm]

/-- The coroot as a multiplicative homomorphism on points. -/
def coroot (a : A2) : Rˣ →* SpecialLinearGroup (Fin 3) R where
  toFun := h a
  map_one' := h_one a
  map_mul' := h_mul a

end LFInfra.RootTits.A2
