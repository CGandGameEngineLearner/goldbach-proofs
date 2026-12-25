import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748ChordDescent
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748DoublingDescent
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748PointDescentValues
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace OEIS.A060748

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [CharZero F]

private theorem short_equation {m x y : ℚ} (h : (cubeSumWeierstrass m).toAffine.Equation x y) :
    y ^ 2 = x ^ 3 - 432 * m ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simpa [cubeSumWeierstrass, sub_eq_add_neg, neg_mul] using h

private theorem short_equation_cast {m x y : ℚ} {j : F} (hj : j ^ 2 = -432 * (m : F) ^ 2)
    (h : (cubeSumWeierstrass m).toAffine.Equation x y) :
    (y : F) ^ 2 = (x : F) ^ 3 + j ^ 2 := by
  rw [hj]
  simpa [Rat.cast_pow, sub_eq_add_neg, neg_mul] using congrArg (Rat.castHom F) (short_equation h)

/-- Evaluate the flex tangent at a rational point, with value `1` at infinity. -/
noncomputable def pointDescentUnit {m : ℚ} (hm : m ≠ 0) {ω : F} (hω : IsPrimitiveRoot ω 3) :
    (cubeSumWeierstrass m).toAffine.Point → Fˣ
  | .zero => 1
  | .some _ y h => Units.mk0 ((y : F) + descentOrdinate m ω)
      (rational_point_opposite_descent_values hm hω h.1).1

private theorem pointDescentUnit_add {m : ℚ} (hm : m ≠ 0) {ω : F} (hω : IsPrimitiveRoot ω 3)
    (P Q : (cubeSumWeierstrass m).toAffine.Point) :
    ∃ t : F, t ≠ 0 ∧ (pointDescentUnit hm hω P : F) * (pointDescentUnit hm hω Q : F) =
      (pointDescentUnit hm hω (P + Q) : F) * t ^ 3 := by
  let W := (cubeSumWeierstrass m).toAffine
  let j := descentOrdinate m ω
  have hj : j ^ 2 = -432 * (m : F) ^ 2 := descentOrdinate_sq m hω
  have hx_ne {x y : ℚ} (h : W.Equation x y) : x ≠ 0 :=
    short_affine_x_ne_zero hm (short_equation h)
  cases P with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    change 1 * (pointDescentUnit hm hω Q : F) = (pointDescentUnit hm hω (0 + Q) : F) * 1 ^ 3
    simp
  | some x y hP =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (pointDescentUnit hm hω (.some x y hP) : F) * 1 =
        (pointDescentUnit hm hω (.some x y hP + 0) : F) * 1 ^ 3
      simp
    | some u v hQ =>
      by_cases hOpp : x = u ∧ y = W.negY u v
      · obtain ⟨rfl, hy⟩ := hOpp
        rw [Point.add_of_Y_eq rfl hy]
        have hneg : y = -v := by simpa [W, cubeSumWeierstrass] using hy
        have hxF : (x : F) ≠ 0 := by
          simpa using (Rat.castHom F).injective.ne (hx_ne hP.1)
        refine ⟨-(x : F), neg_ne_zero.mpr hxF, ?_⟩
        change ((y : F) + j) * ((v : F) + j) = 1 * (-(x : F)) ^ 3
        rw [hneg, Rat.cast_neg, one_mul, mul_comm]
        exact (rational_point_opposite_descent_values hm hω hQ.1).2.2
      · let a := W.slope x u y v
        let b := y - a * x
        let z := a ^ 2 - x - u
        have hX : W.addX x u a = z := by simp [W, cubeSumWeierstrass, z]
        have hY : W.addY x u y a = -(a * z + b) := by
          rw [addY, negY, negAddY, hX]
          simp only [W, cubeSumWeierstrass, zero_mul, sub_zero]
          dsimp only [b]
          ring
        have hPQ := nonsingular_add hP hQ hOpp
        have hz : z ≠ 0 := by
          rw [← hX]
          exact hx_ne hPQ.1
        have hxF : (x : F) ≠ 0 := by
          simpa using (Rat.castHom F).injective.ne (hx_ne hP.1)
        have huF : (u : F) ≠ 0 := by
          simpa using (Rat.castHom F).injective.ne (hx_ne hQ.1)
        have hzF : (a : F) ^ 2 - (x : F) - (u : F) ≠ 0 := by
          simpa [z, Rat.cast_pow] using (Rat.castHom F).injective.ne hz
        have hyF := short_equation_cast hj hP.1
        have hvF := short_equation_cast hj hQ.1
        rw [Point.add_some hOpp]
        change ∃ t : F, t ≠ 0 ∧ ((y : F) + j) * ((v : F) + j) =
          ((W.addY x u y a : F) + j) * t ^ 3
        simp only [hY, Rat.cast_neg, Rat.cast_add, Rat.cast_mul, z, Rat.cast_sub, Rat.cast_pow]
        by_cases hx : x = u
        · have hy : y = v := Y_eq_of_Y_ne hP.1 hQ.1 hx (fun h => hOpp ⟨hx, h⟩)
          subst u
          subst v
          have hy0 : y ≠ 0 := by
            intro hy0
            exact hOpp ⟨rfl, by simp [W, cubeSumWeierstrass, hy0]⟩
          have hneg : y ≠ W.negY x y := fun h => hOpp ⟨rfl, h⟩
          have ha : 2 * a * y = 3 * x ^ 2 := by
            have hd : y - -y ≠ 0 := by
              rw [sub_neg_eq_add, ← two_mul]
              exact mul_ne_zero (by norm_num) hy0
            have hslope : a = 3 * x ^ 2 / (y - -y) := by
              simpa [a, W, cubeSumWeierstrass] using slope_of_Y_ne rfl hneg
            have he := (div_eq_iff hd).mp hslope.symm
            linear_combination -he
          have hTan : 2 * (a : F) * (y : F) = 3 * (x : F) ^ 2 := by
            simpa [Rat.cast_pow] using congrArg (Rat.castHom F) ha
          have hz' : (a : F) ^ 2 - 2 * (x : F) ≠ 0 := by
            rw [show (a : F) ^ 2 - 2 * (x : F) = (a : F) ^ 2 - (x : F) - (x : F) by ring]
            exact hzF
          have hy0F : (y : F) ≠ 0 := by
            simpa using (Rat.castHom F).injective.ne hy0
          have h := doubling_tangent_value_sq_eq_cube hxF hy0F hyF hTan hz'
          rw [show (a : F) ^ 2 - (x : F) - (x : F) = (a : F) ^ 2 - 2 * (x : F) by ring]
          simpa [b, Rat.cast_sub, Rat.cast_mul, pow_two] using h
        · have hLine₁ : a * x + b = y := by dsimp only [b]; ring
          have hLine₂ : a * u + b = v := by
            have hslope : a = (y - v) / (x - u) := slope_of_X_ne hx
            have ha := (div_eq_iff (sub_ne_zero.mpr hx)).mp hslope.symm
            dsimp only [b]
            linear_combination ha
          have hLine₁F : (a : F) * (x : F) + (b : F) = (y : F) := by
            simpa using congrArg (Rat.castHom F) hLine₁
          have hLine₂F : (a : F) * (u : F) + (b : F) = (v : F) := by
            simpa using congrArg (Rat.castHom F) hLine₂
          have hxFne : (x : F) ≠ (u : F) := (Rat.castHom F).injective.ne hx
          have h := chord_tangent_values_mul_eq_cube (a := (a : F)) (b := (b : F)) (j := j)
            hxFne hxF huF (by rwa [hLine₁F]) (by rwa [hLine₂F]) hzF
          simpa only [hLine₁F, hLine₂F] using h

/-- The multiplicative group of the field modulo nonzero cubes. -/
abbrev CubeClasses (F : Type*) [Field F] := Fˣ ⧸ (powMonoidHom (α := Fˣ) 3).range

/-- The tangent value modulo cubes defines a homomorphism on rational points. -/
noncomputable def pointDescentHom {m : ℚ} (hm : m ≠ 0) {ω : F} (hω : IsPrimitiveRoot ω 3) :
    (cubeSumWeierstrass m).toAffine.Point →+ Additive (CubeClasses F) where
  toFun P := Additive.ofMul ((pointDescentUnit hm hω P : Fˣ) : CubeClasses F)
  map_zero' := rfl
  map_add' P Q := by
    obtain ⟨t, ht, he⟩ := pointDescentUnit_add hm hω P Q
    change Additive.ofMul ((pointDescentUnit hm hω (P + Q) : Fˣ) : CubeClasses F) =
      Additive.ofMul ((pointDescentUnit hm hω P * pointDescentUnit hm hω Q : Fˣ) : CubeClasses F)
    apply congrArg Additive.ofMul
    apply (QuotientGroup.mk'_eq_mk' ((powMonoidHom (α := Fˣ) 3).range)).mpr
    refine ⟨Units.mk0 t ht ^ 3, ⟨Units.mk0 t ht, rfl⟩, ?_⟩
    exact Units.ext (by simpa using he.symm)

end OEIS.A060748

#print axioms OEIS.A060748.pointDescentHom
