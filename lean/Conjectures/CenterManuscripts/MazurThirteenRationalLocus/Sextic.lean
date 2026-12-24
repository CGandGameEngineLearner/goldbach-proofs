import Mathlib
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionSmallDiscriminant.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Only the two general resultant recursion lemmas are adapted here.
   The new computation below is for a degree six polynomial.
-/


namespace X13
open Polynomial
noncomputable section

def G : ℚ[X] := X^6 - 4*X^5 + 9*X^4 - 12*X^3 + 10*X^2 - 4*X + 1

theorem G_monic : G.Monic := by
  unfold G
  monicity <;> norm_num

theorem G_deg : G.natDegree = 6 := by
  unfold G
  compute_degree!

private theorem resultant_step {f g r q : Polynomial ℚ} {c : ℚ} {k : ℕ}
    (hf : f.natDegree = k + 2) (hg : g.natDegree = k + 1)
    (hr : r.natDegree = k) (hq : q.natDegree ≤ 1)
    (hrel : f = C c * r + g * q) :
    f.resultant g =
      g.leadingCoeff ^ 2 * c ^ (k + 1) * g.resultant r := by
  change resultant f g f.natDegree g.natDegree = _
  rw [hf, hg, hrel]
  rw [resultant_add_mul_left (f := C c * r) (g := g) (p := q)
    (m := k + 2) (n := k + 1)]
  · rw [show k + 2 = k + 2 by rfl]
    rw [resultant_add_left_deg (f := C c * r) (g := g)
      (m := k) (n := k + 1) (k := 2)]
    · rw [resultant_C_mul_left, resultant_comm]
      rw [Even.neg_one_pow (⟨k + 1, by omega⟩),
        Even.neg_one_pow (Nat.even_mul_succ_self k)]
      rw [← hg, coeff_natDegree]
      rw [← hr]
      simp only [one_mul]
      ring
    · exact (natDegree_C_mul_le c r).trans_eq hr
  · omega
  · omega

private theorem resultant_step_scaled {f g r q : Polynomial ℚ}
    {c d : ℚ} {k : ℕ}
    (hf : f.natDegree = k + 2) (hg : g.natDegree = k + 1)
    (hr : r.natDegree = k) (hq : q.natDegree ≤ 1)
    (hrel : C d * f = C c * r + g * q) (hd : d ≠ 0) :
    f.resultant g =
      g.leadingCoeff ^ 2 * (c / d) ^ (k + 1) * g.resultant r := by
  have hscaledDegree : (C d * f).natDegree = k + 2 := by
    rw [natDegree_C_mul hd, hf]
  have hstep := resultant_step hscaledDegree hg hr hq hrel
  have hscaleResultant :
      (C d * f).resultant g = d ^ (k + 1) * f.resultant g := by
    change resultant (C d * f) g (C d * f).natDegree g.natDegree = _
    rw [natDegree_C_mul hd, hf, hg, resultant_C_mul_left]
  rw [hscaleResultant] at hstep
  apply mul_left_cancel₀ (pow_ne_zero (k + 1) hd)
  calc
    d ^ (k + 1) * f.resultant g =
        g.leadingCoeff ^ 2 * c ^ (k + 1) * g.resultant r := hstep
    _ = d ^ (k + 1) *
        (g.leadingCoeff ^ 2 * (c / d) ^ (k + 1) *
          g.resultant r) := by
      rw [div_pow]
      field_simp [pow_ne_zero (k + 1) hd]

private def R0 : ℚ[X] := G
private theorem deg0 : R0.natDegree = 6 := by
  simp only [R0, G]
  compute_degree!

private def R1 : ℚ[X] := 6*X^5 - 20*X^4 + 36*X^3 - 36*X^2 + 20*X - 4
private theorem deg1 : R1.natDegree = 5 := by
  simp only [R1, G]
  compute_degree!

private def R2 : ℚ[X] := 7*X^4 - 18*X^3 + 24*X^2 - 10*X + 5
private theorem deg2 : R2.natDegree = 4 := by
  simp only [R2, G]
  compute_degree!

private def R3 : ℚ[X] := 10*X^3 - 32*X^2 + 25*X - 2
private theorem deg3 : R3.natDegree = 3 := by
  simp only [R3, G]
  compute_degree!

private def R4 : ℚ[X] := 21*X^2 - 20*X + 6
private theorem deg4 : R4.natDegree = 2 := by
  simp only [R4, G]
  compute_degree!

private def R5 : ℚ[X] := X + 6
private theorem deg5 : R5.natDegree = 1 := by
  simp only [R5, G]
  compute_degree!

private def R6 : ℚ[X] := 1
private theorem deg6 : R6.natDegree = 0 := by
  simp only [R6, G]
  compute_degree!

private theorem lc1 : R1.leadingCoeff = 6 := by
  rw [← coeff_natDegree, deg1]
  norm_num [R1, coeff_X, coeff_one]

private theorem lc2 : R2.leadingCoeff = 7 := by
  rw [← coeff_natDegree, deg2]
  norm_num [R2, coeff_X, coeff_one]

private theorem lc3 : R3.leadingCoeff = 10 := by
  rw [← coeff_natDegree, deg3]
  norm_num [R3, coeff_X, coeff_one]

private theorem lc4 : R4.leadingCoeff = 21 := by
  rw [← coeff_natDegree, deg4]
  norm_num [R4, coeff_X, coeff_one]

private theorem lc5 : R5.leadingCoeff = 1 := by
  rw [← coeff_natDegree, deg5]
  norm_num [R5, coeff_X, coeff_one]

private theorem res0 : R0.resultant R1 =
    R1.leadingCoeff^2 * ((2:ℚ)/18)^5 * R1.resultant R2 := by
  apply resultant_step_scaled (q := 3*X-2) (c := 2) (d := 18) (k := 4)
  · exact deg0
  · exact deg1
  · exact deg2
  · compute_degree!
  · simp only [R0, R1, R2, G, Polynomial.C_ofNat, map_one]
    ring
  · norm_num

private theorem res1 : R1.resultant R2 =
    R2.leadingCoeff^2 * ((18:ℚ)/49)^4 * R2.resultant R3 := by
  apply resultant_step_scaled (q := 42*X-32) (c := 18) (d := 49) (k := 3)
  · exact deg1
  · exact deg2
  · exact deg3
  · compute_degree!
  · simp only [R1, R2, R3, G, Polynomial.C_ofNat, map_one]
    ring
  · norm_num

private theorem res2 : R2.resultant R3 =
    R3.leadingCoeff^2 * ((49:ℚ)/50)^3 * R3.resultant R4 := by
  apply resultant_step_scaled (q := 35*X+22) (c := 49) (d := 50) (k := 2)
  · exact deg2
  · exact deg3
  · exact deg4
  · compute_degree!
  · simp only [R2, R3, R4, G, Polynomial.C_ofNat, map_one]
    ring
  · norm_num

private theorem res3 : R3.resultant R4 =
    R4.leadingCoeff^2 * ((325:ℚ)/441)^2 * R4.resultant R5 := by
  apply resultant_step_scaled (q := 210*X-472) (c := 325) (d := 441) (k := 1)
  · exact deg3
  · exact deg4
  · exact deg5
  · compute_degree!
  · simp only [R3, R4, R5, G, Polynomial.C_ofNat, map_one]
    ring
  · norm_num

private theorem res4 : R4.resultant R5 =
    R5.leadingCoeff^2 * ((882:ℚ)/1)^1 * R5.resultant R6 := by
  apply resultant_step_scaled (q := 21*X-146) (c := 882) (d := 1) (k := 0)
  · exact deg4
  · exact deg5
  · exact deg6
  · compute_degree!
  · simp only [R4, R5, R6, G, Polynomial.C_ofNat, map_one]
    ring
  · norm_num

private theorem deriv_G : G.derivative = R1 := by
  simp only [G, R1, derivative_add, derivative_sub, derivative_one,
    derivative_mul, derivative_pow, derivative_X, derivative_ofNat,
    Nat.cast_ofNat, mul_one, zero_mul, Polynomial.C_ofNat]
  norm_num
  ring

theorem deriv_G_deg : G.derivative.natDegree = G.natDegree - 1 := by
  rw [deriv_G, deg1, G_deg]

theorem G_discr : G.discr = -10816 := by
  have hp : 0 < G.degree := natDegree_pos_iff_degree_pos.mp (by rw [G_deg]; norm_num)
  have he : R0.resultant R1 = 10816 := by
    rw [res0, res1, res2, res3, res4, lc1, lc2, lc3, lc4, lc5]
    norm_num [R6, resultant_C_right, deg5]
  have hr := Polynomial.resultant_deriv (f := G) hp
  rw [G_deg, G_monic.leadingCoeff, deriv_G] at hr
  change resultant R0 R1 R0.natDegree R1.natDegree = 10816 at he
  rw [deg0, deg1] at he
  change resultant G R1 6 5 = 10816 at he
  norm_num [he] at hr
  linarith

end
end X13
