import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Pencil

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Bound.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Uniform spectral bound on the counts of a fixed polynomial family. -/
noncomputable section
namespace OGP.Dw.Pencil
open R40.PAdic R41 Family Finset
variable (Z : Pencil) (w : ℕ) {p : ℕ} [hp : Fact p.Prime]
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] [CharP F p]

theorem product_cancel {K : Type} [Field K] (a b c d q : K)
    (h : b*c^2 = q) (t : K) :
    a^2*(b*c^2)*(b*c)^w * (d*q*(-t*c)^w) =
      (-1:K)^w * q^(w+2) * (a^2*(d*t^w)) := by
  rw [mul_mul_mul_comm (_ * (b*c^2)) ((b*c)^w),← mul_pow,
    show b*c*(-t*c) = -1 * (b*c^2) * t by ring,h]
  ring

theorem total_count (lp : 2 < p) {z : ℂ_[p]} (h : IsPrimitiveRoot z p) :
    total (Z.mult w p) h F =
      (-1:ℂ_[p])^w * (Fintype.card F:ℂ_[p])^(w+2) * (Z.count w F : ℂ_[p]) := by
  have e : ringChar F ≠ 2 := by rw [ringChar.eq F p];omega
  let ψ := absolute h F
  have a : ψ.IsPrimitive := absolute_primitive _ _
  have b : quad F ℂ_[p] (-1) * gs ψ^2 = (Fintype.card F:ℂ_[p]) := by
    rw [gs_sq ψ e a,← mul_assoc,← sq,quad_sq _ (neg_ne_zero.mpr one_ne_zero),one_mul]
  rw [total_eval _ _ (Z.good w),count,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [Z.aux_prod w ψ s e,Z.rel_prod w ψ s e a,product_cancel w _ _ _ _ _ b]
  by_cases v : atS s Z.R = 0
  · rw [value,ite_eq_left v,v,quad_eq,quadraticChar_zero]
    simp
  rw [quad_sq _ v,one_mul,value,ite_eq_right v,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

open Classical in
def terms (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ :=
  letI := Fintype.ofFinite (GaloisField p n)
  (p^n:ℤ)^(w+2) * Z.count w (GaloisField p n)

theorem terms_eq {n : ℕ} [Fintype (GaloisField p n)] [DecidableEq (GaloisField p n)] :
    Z.terms w p n = (p^n:ℤ)^(w+2) * Z.count w (GaloisField p n) := by
  unfold terms
  congr!

theorem estimate (lp : (Z.system w).threshold ≤ p)
    (u : ‖(Z.R.leadingCoeff : ℂ_[p])‖ = 1) :
    BoundedBelow p (w+1+2*(w+2)) (Z.terms w p) := by
  classical
  let D := chooseScale p
  let m := Z.mult w p
  let r := Family.room m lp
  let C := curveChart r.fine
  have b : 2 < p := lt_of_lt_of_le (by decide) (Family.large m r)
  have c := Family.clear D m lp rfl u (Z.units w) (formulas D m (Z.good w))
  rw [← Z.size w]
  apply ceiling D r c (all_other _) (by exact fun e => e rfl)
  intro n hn
  letI := Fintype.ofFinite (GaloisField p n)
  have t := Family.actual m D C hn
  rw [Z.total_count w b] at t
  rw [terms_eq,orient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_natCast,← mul_assoc]
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hn.ne',Nat.cast_pow] at t
  exact t

def threshold := max (Z.system w).threshold (Z.R.leadingCoeff.natAbs+1)
theorem bounded (b : Z.threshold w ≤ p) :
    BoundedBelow p (w+1+2*(w+2)) (Z.terms w p) := by
  obtain ⟨l,a⟩ := max_le_iff.mp b
  apply Z.estimate w l
  have t := cp_unit p (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr Z.nz)) a
  rcases Int.natAbs_eq Z.R.leadingCoeff with e|e
  · rw [e,Int.cast_natCast]
    exact t
  rw [e,Int.cast_neg,Int.cast_natCast,norm_neg]
  exact t
end OGP.Dw.Pencil
