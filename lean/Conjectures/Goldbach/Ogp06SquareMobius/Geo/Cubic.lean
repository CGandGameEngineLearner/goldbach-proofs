import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Build

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geo.Cubic.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! A monic integral cubic for the marked order-five family. -/
noncomputable section
namespace OGP.Geo
open Polynomial Dw Dw.Rows

def cubicDisc (a b c : ℤ[X]) := -4*a^3*c + a^2*b^2 + 18*a*b*c - 4*b^3 - 27*c^2

theorem cubic_bez (a b c : ℤ[X]) : Bez (cubic a b c) (derivative (cubic a b c))
    (cubicDisc a b c) := by
  let u : Poly := C a
  let v : Poly := C b
  let w : Poly := C c
  refine ⟨(-6*u^2+18*v)*X+(-4*u^3+15*u*v-27*w),
    (2*u^2-6*v)*X^2+(2*u^3-7*u*v+9*w)*X+(u^2*v+3*u*w-4*v^2),?_⟩
  simp only [cubic,derivative_add,derivative_mul,derivative_C,derivative_X_pow,
    derivative_X,zero_mul,zero_add,mul_one,cubicDisc,map_add,map_sub,map_mul,
    map_pow,map_neg,map_natCast,Nat.cast_ofNat,map_ofNat,u,v,w]
  ring

def qa : ℤ[X] := X^2+4*(X-1)
def qb : ℤ[X] := 8*X*(X-1)
def qc : ℤ[X] := 16*(X-1)^2
def fibre : Poly := cubic qa qb qc

theorem cubic_disc_ne : cubicDisc qa qb qc ≠ 0 := by
  intro h
  have z := congrArg (evalRingHom (0:ℤ)) h
  norm_num [cubicDisc,qa,qb,qc] at z

theorem fibre_regular : Regular fibre := by
  have d : inc (cubicDisc qa qb qc) ≠ 0 :=
    (map_ne_zero_iff inc incl).mpr cubic_disc_ne
  obtain ⟨l,r,h⟩ := cubic_bez qa qb qc
  have e := congrArg (Polynomial.map inc) h
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,← derivative_map] at e
  let a := inc (cubicDisc qa qb qc)
  refine ⟨C a⁻¹ * l.map inc, C a⁻¹ * r.map inc,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add]
  change C a⁻¹ * _ = (1:K[X])
  unfold fibre
  rw [e,← C_mul,inv_mul_cancel₀ d,C_1]

theorem fibre_le : fibre.natDegree ≤ 3 := by
  unfold fibre cubic
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · rw [natDegree_X_pow]
      exact (natDegree_C_mul_X_pow_le _ _).trans (by decide)
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X];decide)
  rw [natDegree_C]
  decide

theorem fibre_coeff : fibre.coeff 3 = 1 := by
  simp [fibre,cubic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
theorem fibre_monic : fibre.Monic := monic_of_natDegree_le_of_coeff_eq_one 3 fibre_le fibre_coeff
theorem fibre_degree : fibre.natDegree = 3 :=
  le_antisymm fibre_le (le_natDegree_of_ne_zero (by rw [fibre_coeff]; exact one_ne_zero))
end OGP.Geo
