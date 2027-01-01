
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Shells
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open scoped Classical Topology
namespace Lines
open VectorRR
open scoped LFInfra.ParabolicEisensteinTheta.VectorRR.CurveInst LFInfra.ParabolicEisensteinTheta LFInfra.ParabolicEisensteinTheta.VectorRR LFInfra.ParabolicEisensteinTheta.Lines
variable {X : Curve} (T : Picard X)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem unit_away {t : ℂ} (h : ‖t‖ < 1) : 1-t ≠ 0 :=
  sub_ne_zero.mpr fun e => by rw [← e,norm_one] at h; exact lt_irrefl _ h

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem shrink {u : ℂ} (h : ‖((X.q : ℂ))*u‖ < 1) : ‖u‖ < 1 := by
  rw [norm_mul,Complex.norm_natCast] at h
  exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _)
    (show 1 ≤ (X.q : ℝ) by exact_mod_cast X.large.le)) h

namespace Picard

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def coeff (m : ℤ) : ℂ := T.eff m

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem effective (m : ℤ) : coeff T m = ∑ i, mass (T.C m i) := by
  simpa [coeff] using (T.translate_mass 0 m).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem below (m : ℤ) (h : m < 0) : coeff T m = 0 := by
  rw [effective]
  apply Finset.sum_eq_zero
  intro i _
  let : Subsingleton (LSpace X (T.C m i)) := by
    have z (x : LSpace X (T.C m i)) : x.val = 0 :=
      X.negative _ (by rw [T.degree]; exact h) _ x.property
    exact ⟨fun x y => Subtype.ext ((z x).trans (z y).symm)⟩
  rw [mass,Nat.card_eq_fintype_card,Fintype.card_eq_one_iff.mpr ⟨0,fun _ => Subsingleton.elim _ _⟩]
  simp

include T in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem scalar_count (U : X.Div) :
    (Nat.card (LSpace X U) : ℂ) = rrPower X U * Nat.card (LSpace X (X.K-U)) := by
  let e : fiber X U 0 ≃ LSpace X U := {
    toFun z := ⟨z.val,by have t := z.property; rw [zero_add] at t; exact t⟩
    invFun z := ⟨z.val,by rw [zero_add]; exact z.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [← Nat.card_congr e,T.rr]
  rw [Nat.card_eq_fintype_card]; simp

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem law : Mirror T.coeff T.coeff ((X.q : ℂ)) (((X.q : ℂ))^(1-(X.genus : ℤ))) (H T) ((2*(X.genus : ℤ)-2)) 0 where
  nz := q0 X
  low := T.below
  other := T.below
  reflect m := by
    have t : ∑ i, mass (X.K-T.C m i) = coeff T (((2*(X.genus : ℤ)-2))-m) := by
      rw [effective]
      apply Fintype.sum_equiv (T.dualClass m)
      intro i
      simpa [X.canonical] using T.duality m i 0
    have e : H T = ∑ _ : T.J, 1/(((X.q : ℂ))-1) := by simp [H,nsmul_eq_mul,div_eq_mul_inv]
    rw [effective,← t,e,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Fintype.sum_congr
    intro i
    rw [mass,mass,scalar_count T,rrPower,T.degree,
      show m+1-(X.genus : ℤ) = 1-X.genus+m by omega,zpow_add₀ (q0 X)]
    ring

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- The scalar Picard polynomial, constructed by second differences. -/
def P : Polynomial ℂ :=
  ∑ m ∈ Finset.Icc 0 (((2*(X.genus : ℤ)-2))+2), Polynomial.C (diff ((X.q : ℂ)) T.coeff m) * Polynomial.X ^ m.toNat

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem eval (u : ℂ) : T.P.eval u = num ((X.q : ℂ)) T.coeff u := by
  rw [P,Polynomial.eval_finsetSum,T.law.finite,sub_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    ← zpow_natCast, Int.toNat_of_nonneg (Finset.mem_Icc.mp hm).1]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem near_pole : T.P.eval ((X.q : ℂ))⁻¹ ≠ 0 := by
  rw [T.eval,T.law.top]
  exact mul_ne_zero (mul_ne_zero (H0 T) (zpow_ne_zero _ (q0 X)))
    (sub_ne_zero.mpr fun e => (show ((X.q : ℂ)) ≠ 1 by exact_mod_cast X.large.ne')
      (inv_eq_one.mp e.symm))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem series {u : ℂ} (hu : u ≠ 0) (hs : ‖((X.q : ℂ))*u‖ < 1) :
    HasSum (fun m : ℤ => (T.eff m : ℂ)*u^m) (zeta X.q T.P u) := by
  have h := (T.law.summable hs (shrink hs)).hasSum
  rw [zeta,T.eval,T.law.value hu h,mul_assoc, mul_div_cancel_right₀ _
    (mul_ne_zero (unit_away (shrink hs)) (unit_away hs))]
  exact h

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem disk_P {u : ℂ} (hu : u ≠ 0) (hs : ‖((X.q : ℂ))*u‖ < 1) : T.P.eval u ≠ 0 := by
  obtain ⟨c,bd,conv⟩ := T.mobius
  let f := fun m : ℕ => (T.eff m : ℂ) * u^m
  let g := fun m : ℕ => c m * u^m
  have h : HasSum f (zeta X.q T.P u) := by
    have t := (Nat.cast_injective (R := ℤ)).hasSum_iff (a := zeta X.q T.P u)
      (f := fun m : ℤ => T.coeff m * u^m) (by
        intro m hm
        rw [T.below m (by by_contra! h; exact hm ⟨m.toNat,Int.toNat_of_nonneg h⟩),zero_mul])
    exact (t.mpr (T.series hu hs)).congr_fun fun m => by simp only [Function.comp_apply,coeff,zpow_natCast,f]
  have sg : Summable g := by
    apply Summable.of_norm_bounded h.summable.norm
    intro m
    simp only [g,f,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (bd m) (norm_nonneg _)
  have e : (∑' m, f m) * (∑' m, g m) = 1 := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.summable.norm sg.norm]
    have step (m : ℕ) : (∑ ij ∈ Finset.antidiagonal m, f ij.1 * g ij.2) =
        if m = 0 then 1 else 0 := by
      calc
        _ = (∑ ij ∈ Finset.antidiagonal m, (T.eff ij.1 : ℂ) * c ij.2) * u^m := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij h' => ?_
          rw [← Finset.mem_antidiagonal.mp h',pow_add]
          exact mul_mul_mul_comm _ _ _ _
        _ = _ := by rw [conv]; split <;> simp_all only [pow_zero,mul_one,zero_mul]
    simp_rw [step]
    simp
  intro a
  rw [h.tsum_eq,zeta,a,zero_div,zero_mul] at e
  exact zero_ne_one e

end Picard
end Lines

end LFInfra.ParabolicEisensteinTheta
end
