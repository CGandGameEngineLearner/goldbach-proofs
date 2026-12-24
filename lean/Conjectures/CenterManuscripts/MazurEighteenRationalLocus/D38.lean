import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D37

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/Kubert/OrderEighteenModel.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def orderNineParameterD (b c : ℚ) : ℚ :=
  c ^ 2 / (b - c)

def orderEighteenAuxiliaryS (b c r : ℚ) : ℚ :=
  ((1 - c) * r - b) / (2 * r * c)

def orderEighteenAuxiliaryPolynomial (d s : ℚ) : ℚ :=
  (2 * s + 1) *
      (d ^ 2 * (d - 1) * s ^ 2 - (d ^ 2 - d + 1)) -
    s ^ 2

def orderEighteenModelX (d s : ℚ) : ℚ :=
  (d - s + 2 * d * s) / (1 + d * s)

def orderEighteenModelY (d s : ℚ) : ℚ :=
  let X := orderEighteenModelX d s
  2 * X * d - (X ^ 3 - 2 * X ^ 2 + 3 * X - 1)

def orderEighteenHyperellipticPolynomial (X : ℚ) : ℚ :=
  X ^ 6 - 4 * X ^ 5 + 10 * X ^ 4 - 10 * X ^ 3 +
    5 * X ^ 2 - 2 * X + 1

lemma orderNinePolynomial_eq_difference_form (b c : ℚ) :
    orderNinePolynomial b c =
      c ^ 5 - (b - c) * c ^ 3 - (b - c) ^ 3 := by
  simp only [orderNinePolynomial]
  ring

lemma orderNineParameterD_ne_zero
    (b c : ℚ) (hc : c ≠ 0) (hbc : b ≠ c) :
    orderNineParameterD b c ≠ 0 := by
  exact div_ne_zero (pow_ne_zero 2 hc) (sub_ne_zero.mpr hbc)

theorem orderNine_parameterization
    (b c : ℚ) (hc : c ≠ 0) (hbc : b ≠ c)
    (hnine : orderNinePolynomial b c = 0) :
    c =
        orderNineParameterD b c ^ 2 *
          (orderNineParameterD b c - 1) ∧
      b =
        c *
          (orderNineParameterD b c ^ 2 -
            orderNineParameterD b c + 1) := by
  let d := orderNineParameterD b c
  have hnine' :
      c ^ 5 - (b - c) * c ^ 3 - (b - c) ^ 3 = 0 := by
    rw [← orderNinePolynomial_eq_difference_form]
    exact hnine
  have hcparam : c = d ^ 2 * (d - 1) := by
    dsimp [d, orderNineParameterD]
    field_simp [sub_ne_zero.mpr hbc]
    ring_nf at hnine' ⊢
    linear_combination -hnine'
  have hbparam : b = c * (d ^ 2 - d + 1) := by
    dsimp [d, orderNineParameterD]
    field_simp [sub_ne_zero.mpr hbc]
    ring_nf at hnine' ⊢
    linear_combination -hnine'
  exact ⟨hcparam, hbparam⟩

lemma orderNineParameterD_ne_one
    (b c : ℚ) (hc : c ≠ 0) (hbc : b ≠ c)
    (hnine : orderNinePolynomial b c = 0) :
    orderNineParameterD b c ≠ 1 := by
  intro hd1
  have hcparam :=
    (orderNine_parameterization b c hc hbc hnine).1
  rw [hd1] at hcparam
  norm_num at hcparam
  exact hc hcparam

lemma root_ne_zero_of_tateTwoDivisionPolynomial
    (b c r : ℚ) (hb : b ≠ 0)
    (htwo : tateTwoDivisionPolynomial b c r = 0) :
    r ≠ 0 := by
  intro hr
  subst r
  simp [tateTwoDivisionPolynomial, hb] at htwo

theorem orderEighteenAuxiliaryPolynomial_eq_zero
    (b c r d : ℚ) (hc : c ≠ 0) (hr : r ≠ 0)
    (hcparam : c = d ^ 2 * (d - 1))
    (hbparam : b = c * (d ^ 2 - d + 1))
    (htwo : tateTwoDivisionPolynomial b c r = 0) :
    orderEighteenAuxiliaryPolynomial d
        (orderEighteenAuxiliaryS b c r) = 0 := by
  calc
    orderEighteenAuxiliaryPolynomial d
          (orderEighteenAuxiliaryS b c r) =
        -(d ^ 2 - d + 1) *
            tateTwoDivisionPolynomial b c r /
          (4 * r ^ 3 * c) := by
      simp only [orderEighteenAuxiliaryPolynomial,
        orderEighteenAuxiliaryS, tateTwoDivisionPolynomial]
      field_simp [hr, hc]
      rw [hbparam, hcparam]
      ring
    _ = 0 := by rw [htwo]; simp

lemma one_add_mul_ne_zero_of_orderEighteenAuxiliary
    (d s : ℚ) (hd : d ≠ 0) (hd1 : d ≠ 1)
    (haux : orderEighteenAuxiliaryPolynomial d s = 0) :
    1 + d * s ≠ 0 := by
  intro hden
  have hs : s = -1 / d := by
    field_simp [hd]
    linear_combination hden
  have hspecial :
      orderEighteenAuxiliaryPolynomial d (-1 / d) =
        -(d - 1) ^ 4 / d ^ 2 := by
    simp only [orderEighteenAuxiliaryPolynomial]
    field_simp [hd]
    ring
  rw [hs, hspecial] at haux
  have hpow : (d - 1) ^ 4 = 0 := by
    field_simp [hd] at haux
    exact neg_eq_zero.mp (by simpa using haux)
  exact (pow_ne_zero 4 (sub_ne_zero.mpr hd1)) hpow

theorem orderEighteenModel_equation
    (d s : ℚ) (hden : 1 + d * s ≠ 0)
    (haux : orderEighteenAuxiliaryPolynomial d s = 0) :
    orderEighteenModelY d s ^ 2 =
      orderEighteenHyperellipticPolynomial
        (orderEighteenModelX d s) := by
  have hidentity :
      orderEighteenModelY d s ^ 2 -
          orderEighteenHyperellipticPolynomial
            (orderEighteenModelX d s) =
        4 * (d - 1) ^ 2 *
            (2 * d * s + d - s) *
            orderEighteenAuxiliaryPolynomial d s /
          (1 + d * s) ^ 4 := by
    simp only [orderEighteenModelY, orderEighteenModelX,
      orderEighteenHyperellipticPolynomial,
      orderEighteenAuxiliaryPolynomial]
    field_simp [hden]
    ring
  apply sub_eq_zero.mp
  calc
    orderEighteenModelY d s ^ 2 -
          orderEighteenHyperellipticPolynomial
            (orderEighteenModelX d s) =
        4 * (d - 1) ^ 2 *
            (2 * d * s + d - s) *
            orderEighteenAuxiliaryPolynomial d s /
          (1 + d * s) ^ 4 := hidentity
    _ = 0 := by rw [haux]; simp

lemma orderEighteenModelX_ne_zero
    (d s : ℚ) (hd1 : d ≠ 1)
    (hden : 1 + d * s ≠ 0)
    (haux : orderEighteenAuxiliaryPolynomial d s = 0) :
    orderEighteenModelX d s ≠ 0 := by
  intro hX
  have hnum : d - s + 2 * d * s = 0 := by
    simp only [orderEighteenModelX] at hX
    field_simp [hden] at hX
    simpa [mul_comm, mul_left_comm, mul_assoc] using hX
  have hcoef : 2 * d - 1 ≠ 0 := by
    intro hcoef
    have hdhalf : d = 1 / 2 := by linarith
    rw [hdhalf] at hnum
    norm_num at hnum
  have hs : s = -d / (2 * d - 1) := by
    apply (eq_div_iff hcoef).2
    linear_combination hnum
  have hspecial :
      orderEighteenAuxiliaryPolynomial d
          (-d / (2 * d - 1)) =
        -(d - 1) ^ 5 / (2 * d - 1) ^ 3 := by
    simp only [orderEighteenAuxiliaryPolynomial]
    field_simp [hcoef]
    ring
  rw [hs, hspecial] at haux
  have hpow : (d - 1) ^ 5 = 0 := by
    rcases (div_eq_zero_iff.mp haux) with hneg | hdenzero
    · exact neg_eq_zero.mp hneg
    · exact (pow_ne_zero 3 hcoef hdenzero).elim
  exact (pow_ne_zero 5 (sub_ne_zero.mpr hd1)) hpow

lemma orderEighteenModelX_ne_one
    (d s : ℚ) (hd : d ≠ 0) (hd1 : d ≠ 1)
    (hden : 1 + d * s ≠ 0)
    (haux : orderEighteenAuxiliaryPolynomial d s = 0) :
    orderEighteenModelX d s ≠ 1 := by
  intro hX
  have hnum :
      d - s + 2 * d * s = 1 + d * s := by
    simp only [orderEighteenModelX] at hX
    field_simp [hden] at hX
    simpa [mul_comm, mul_left_comm, mul_assoc] using hX
  have hfac : (d - 1) * (s + 1) = 0 := by
    linear_combination hnum
  have hsadd : s + 1 = 0 := by
    rcases mul_eq_zero.mp hfac with hdsub | hsadd
    · exact (sub_ne_zero.mpr hd1 hdsub).elim
    · exact hsadd
  have hs : s = -1 := by linarith
  have hspecial :
      orderEighteenAuxiliaryPolynomial d (-1) =
        -d * (d - 1) ^ 2 := by
    simp only [orderEighteenAuxiliaryPolynomial]
    ring
  rw [hs, hspecial] at haux
  rcases mul_eq_zero.mp haux with hnegd | hpow
  · exact hd (neg_eq_zero.mp hnegd)
  · exact (pow_ne_zero 2 (sub_ne_zero.mpr hd1)) hpow

theorem exists_orderEighteen_genusTwo_certificate
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) (hQ : addOrderOf Q = 18) :
    ∃ b c u r d s : ℚ,
      u ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c ∧ r ≠ 0 ∧
      d = orderNineParameterD b c ∧ d ≠ 0 ∧ d ≠ 1 ∧
      c = d ^ 2 * (d - 1) ∧
      b = c * (d ^ 2 - d + 1) ∧
      s = orderEighteenAuxiliaryS b c r ∧
      orderNinePolynomial b c = 0 ∧
      tateTwoDivisionPolynomial b c r = 0 ∧
      orderEighteenAuxiliaryPolynomial d s = 0 ∧
      1 + d * s ≠ 0 ∧
      orderEighteenModelX d s ≠ 0 ∧
      orderEighteenModelX d s ≠ 1 ∧
      orderEighteenModelY d s ^ 2 =
        orderEighteenHyperellipticPolynomial
          (orderEighteenModelX d s) ∧
      u ^ 12 * E.Δ = (tateNormalCurve b c).Δ := by
  obtain ⟨b, c, u, r, hu, hb, hc, hbc, hnine, htwo, hdisc⟩ :=
    exists_tateOrderEighteen_certificate E Q hQ
  let d := orderNineParameterD b c
  let s := orderEighteenAuxiliaryS b c r
  have hd : d ≠ 0 :=
    orderNineParameterD_ne_zero b c hc hbc
  have hd1 : d ≠ 1 :=
    orderNineParameterD_ne_one b c hc hbc hnine
  obtain ⟨hcparam, hbparam⟩ :=
    orderNine_parameterization b c hc hbc hnine
  have hr : r ≠ 0 :=
    root_ne_zero_of_tateTwoDivisionPolynomial b c r hb htwo
  have haux : orderEighteenAuxiliaryPolynomial d s = 0 :=
    orderEighteenAuxiliaryPolynomial_eq_zero
      b c r d hc hr hcparam hbparam htwo
  have hden : 1 + d * s ≠ 0 :=
    one_add_mul_ne_zero_of_orderEighteenAuxiliary
      d s hd hd1 haux
  have hX0 : orderEighteenModelX d s ≠ 0 :=
    orderEighteenModelX_ne_zero d s hd1 hden haux
  have hX1 : orderEighteenModelX d s ≠ 1 :=
    orderEighteenModelX_ne_one d s hd hd1 hden haux
  have hmodel :
      orderEighteenModelY d s ^ 2 =
        orderEighteenHyperellipticPolynomial
          (orderEighteenModelX d s) :=
    orderEighteenModel_equation d s hden haux
  exact
    ⟨b, c, u, r, d, s, hu, hb, hc, hbc, hr, rfl, hd, hd1,
      hcparam, hbparam, rfl, hnine, htwo, haux, hden, hX0, hX1,
      hmodel, hdisc⟩

theorem rationalPoint_addOrderOf_ne_eighteen_of_noNoncuspidalPoint
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point)
    (hNoNoncuspidal :
      ∀ x y : ℚ, x ≠ 0 → x ≠ 1 →
        y ^ 2 = orderEighteenHyperellipticPolynomial x → False) :
    addOrderOf Q ≠ 18 := by
  intro hQ
  obtain ⟨_b, _c, _u, _r, d, s, _hu, _hb, _hc, _hbc, _hr,
    _hd, _hd0, _hd1, _hcparam, _hbparam, _hs, _hnine, _htwo,
    _haux, _hden, hX0, hX1, hcurve, _hdisc⟩ :=
    exists_orderEighteen_genusTwo_certificate E Q hQ
  exact hNoNoncuspidal
    (orderEighteenModelX d s) (orderEighteenModelY d s)
    hX0 hX1 hcurve

end MazurTorsion.Kubert
