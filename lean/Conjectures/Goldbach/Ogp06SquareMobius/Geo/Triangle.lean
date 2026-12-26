import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Translate
import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Bound

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geo.Triangle.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Triangular changes of variables preserve the fibre and derivative identities. -/
noncomputable section
namespace OGP.Geo
open Polynomial Filter Finset Dw Dw.Rows

def trans (a : ℤ) : ℤ[X] →+* ℤ[X] := (taylorAlgHom a).toRingHom
def tri (a : ℤ) (B : ℕ) (P : Poly) : Poly :=
  (taylor (X^B) P).map (trans a)

theorem tri_monic (a : ℤ) (B : ℕ) {P : Poly} (m : P.Monic) : (tri a B P).Monic := by
  apply Monic.map
  rw [Monic,leadingCoeff_taylor,m.leadingCoeff]

theorem tri_degree (a : ℤ) (B : ℕ) {P : Poly} (m : P.Monic) :
    (tri a B P).natDegree = P.natDegree := by
  have u : (taylor (X^B) P).Monic := by rw [Monic,leadingCoeff_taylor,m.leadingCoeff]
  rw [tri,u.natDegree_map,natDegree_taylor]

theorem tri_add (a : ℤ) (B : ℕ) (P Q : Poly) :
    tri a B (P+Q) = tri a B P + tri a B Q := by
  simp only [tri,map_add,Polynomial.map_add]
theorem tri_mul (a : ℤ) (B : ℕ) (P Q : Poly) :
    tri a B (P*Q) = tri a B P * tri a B Q := by
  simp only [tri,taylor_mul,Polynomial.map_mul]
theorem tri_C (a : ℤ) (B : ℕ) (R : ℤ[X]) : tri a B (C R) = C (trans a R) := by
  rw [tri,taylor_C,map_C]
theorem tri_diff (a : ℤ) (B : ℕ) (P : Poly) :
    tri a B (derivative P) = derivative (tri a B P) := by
  rw [tri,tri,taylor_derivative,derivative_map]

theorem Bez.tri_diff {P : Poly} {R : ℤ[X]} (e : Bez P (derivative P) R) (a : ℤ) (B : ℕ) :
    Bez (tri a B P) (derivative (tri a B P)) (trans a R) := by
  obtain ⟨L,H,h⟩ := e
  refine ⟨tri a B L,tri a B H,?_⟩
  simpa only [tri_add,tri_mul,Geo.tri_diff,tri_C] using congrArg (tri a B) h

theorem tri_pos (P : Poly) {B : ℕ}
    (h : ∀ k, 0 ≤ ((taylor (X^B) P).coeff k).leadingCoeff) :
    ∀ᶠ a : ℤ in atTop, ∀ k, Family.positiveCoeffs ((tri a B P).coeff k) := by
  filter_upwards [translate_inner (taylor (X^B) P) h] with a g k
  rw [tri,coeff_map]
  exact g k

theorem as_cubic {P : Poly} (m : P.Monic) (e : P.natDegree = 3) :
    ∃ A B U, P = cubic A B U := by
  refine ⟨P.coeff 2,P.coeff 1,P.coeff 0,?_⟩
  have z := P.as_sum_range_C_mul_X_pow
  have r : P.coeff 3 = 1 := by rw [← e];exact m.leadingCoeff
  rw [e,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one,r] at z
  simp only [pow_zero,pow_one,mul_one,C_1,one_mul] at z
  exact z.trans (by unfold cubic; ring)

variable {F : Type} [Field F]

@[simp] theorem atS_X (s : F) : atS s X = s := eval₂_X _ _
@[simp] theorem atS_C (s : F) (c : ℤ) : atS s (C c) = (c:F) := eval₂_C _ _
@[simp] theorem atXY_X (s y : F) : atXY s y X = y := eval₂_X _ _
@[simp] theorem atXY_C (s y : F) (c : ℤ[X]) : atXY s y (C c) = atS s c := eval₂_C _ _
theorem trans_at (s : F) (a : ℤ) (P : ℤ[X]) : atS s (trans a P) = atS (s+a) P := by
  change eval₂ (Int.castRingHom F) s (taylor a P) = _
  rw [taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C]
  rfl

theorem tri_at (s y : F) (a : ℤ) (B : ℕ) (P : Poly) :
    atXY s y (tri a B P) = atXY (s+a) (y+(s+a)^B) P := by
  have e : (atS s).comp (trans a) = atS (s+a) := RingHom.ext (trans_at s a)
  change eval₂ (atS s) y ((taylor (X^B) P).map (trans a)) = _
  rw [eval₂_map,e,taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,map_pow,atS_X]
  rfl

theorem Bez.open_ne {P Q : Poly} {R : ℤ[X]} (b : Bez P Q R)
    {s y : F} (e : atS s R ≠ 0) (a : atXY s y P = 0) : atXY s y Q ≠ 0 := by
  obtain ⟨L,H,h⟩ := b
  intro r
  apply e
  rw [← atXY_C s y,← h,map_add,map_mul,map_mul,a,r,mul_zero,mul_zero,zero_add]
end OGP.Geo
