import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Evaluate

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Quadratic.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Orthogonality and the even number of quadratic Gauss factors. -/
noncomputable section
namespace OGP.Dw
open Finset Rows R41 R40.PAdic
variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Field K]
def nroots (s : F) (P : Bi) : ℕ := (univ.filter fun y => atXY s y P = 0).card
def trace (s : F) (P : Bi) : ℤ := -(∑ y : F, quadraticChar F (atXY s y P))

namespace Family
def quad (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] : MulChar F K :=
  (quadraticChar F).ringHomComp (Int.castRingHom K)
theorem quad_eq (a : F) : quad F K a = (quadraticChar F a:K) := rfl
theorem quad_sq (a : F) (e : a ≠ 0) : quad F K a ^ 2 = 1 := by
  rw [quad_eq,← Int.cast_pow,quadraticChar_sq_one e,Int.cast_one]

variable (ψ : AddChar F K)
def gs := gaussSum (quad F K) ψ

theorem true_linear (e : ringChar F ≠ 2) (a : F) :
    linear ψ true a = quad F K a * gs ψ := by
  by_cases h : a = 0
  · simp only [h,linear,mask,ite_true,zero_mul,AddChar.map_zero_eq_one,mul_one,← Int.cast_sum,
      quadraticChar_sum_zero e,Int.cast_zero,quad_eq,quadraticChar_zero]
  have k := gaussSum_mulShift_eq (quad F K) ψ (Units.mk0 a h)
  have q : (quad F K).IsQuadratic := (quadraticChar_isQuadratic F).comp (Int.castRingHom K)
  rw [q.inv] at k
  exact k

theorem false_linear (a : F) (e : ψ.IsPrimitive) :
    linear ψ false a = if a = 0 then (Fintype.card F:K) else 0 := by
  simp only [linear,mask,Bool.false_eq_true,ite_false,one_mul,mul_comm a,
    AddChar.sum_mulShift _ e,apply_ite Nat.cast,Nat.cast_zero]

theorem true_section (s : F) (P : Bi) (e : ringChar F ≠ 2) :
    sectionSum ψ s true P = -(trace s P:K) * gs ψ := by
  simp only [sectionSum,true_linear ψ e,quad_eq,← sum_mul,trace,Int.cast_neg,neg_neg,
    Int.cast_sum]

theorem false_section (s : F) (P : Bi) (e : ψ.IsPrimitive) :
    sectionSum ψ s false P = (nroots s P:K) * (Fintype.card F:K) := by
  simp only [sectionSum,false_linear ψ _ e,nroots,← sum_filter,sum_const,nsmul_eq_mul]

theorem gs_sq [CharZero K] (e : ringChar F ≠ 2) (hp : ψ.IsPrimitive) :
    gs ψ ^ 2 = quad F K (-1) * Fintype.card F := by
  refine gaussSum_sq ?_ ((quadraticChar_isQuadratic F).comp (Int.castRingHom K)) hp
  obtain ⟨a,b⟩ := quadraticChar_exists_neg_one e
  have d : a ≠ 0 := by rintro rfl; simp at b
  intro h
  have u := DFunLike.congr_fun h a
  change (quadraticChar F a:K) = (1 : MulChar F K) a at u
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr d),b,Int.cast_neg,Int.cast_one] at u
  norm_num at u
end Family
end OGP.Dw
