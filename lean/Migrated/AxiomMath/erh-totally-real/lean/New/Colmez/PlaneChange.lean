import New.Colmez.WeilIndex

/-!
# Linear change of variables on the plane `K_w × K_w`

For a finite place `w` of a number field `K` and a matrix `(p q; r s)` over `K_w` with determinant
`D ≠ 0`, the linear map `(x, z) ↦ (p x + q z, r x + s z)` of `K_w × K_w` scales the Haar measure by
the modulus of `D`:

* `map_plane_linear`: the image measure is `(distribHaarChar D)⁻¹ • volume`;
* `integral_plane_linear`: `∫ f (p x + q z, r x + s z) = (haarMod D)⁻¹ ∫ f` for every `f`.

Proof: the map is a product of a shear, a diagonal scaling and a shear (or a swap), each of which
is treated on the product measure.

Consumer: the invariance of the stable Gauss integral of a binary form `t (x² - a z²)` under
multiplication by an element of norm `t` of `K_w[√a]` (`New/Colmez/NormCovariance.lean`), which is
the analytic half of "Weil index = Hilbert symbol" (Yuan–Zhang §6.1, the Weil representation of
YZZ §2.1.3 at a finite place).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory
open scoped NNReal ENNReal

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- The modulus of `-1` is `1`. -/
lemma distribHaarChar_neg_one : distribHaarChar (LocField w) (-1 : (LocField w)ˣ) = 1 := by
  have h : distribHaarChar (LocField w) (-1 : (LocField w)ˣ) *
      distribHaarChar (LocField w) (-1 : (LocField w)ˣ) = 1 := by
    rw [← map_mul]
    simp
  have h' : ((distribHaarChar (LocField w) (-1 : (LocField w)ˣ) : ℝ≥0) : ℝ) *
      (distribHaarChar (LocField w) (-1 : (LocField w)ˣ) : ℝ≥0) = 1 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ (distribHaarChar (LocField w) (-1 : (LocField w)ˣ) : ℝ≥0) := NNReal.coe_nonneg _
  have h1 : ((distribHaarChar (LocField w) (-1 : (LocField w)ˣ) : ℝ≥0) : ℝ) = 1 := by nlinarith
  exact_mod_cast h1

lemma distribHaarChar_neg (c : (LocField w)ˣ) :
    distribHaarChar (LocField w) (-c) = distribHaarChar (LocField w) c := by
  rw [← neg_one_mul, map_mul, distribHaarChar_neg_one, one_mul]

lemma haarMod_neg (c : (LocField w)ˣ) : haarMod K w (-c) = haarMod K w c := by
  rw [haarMod, haarMod, distribHaarChar_neg]

/-- A diagonal scaling of the plane. -/
lemma map_plane_scale (α β : (LocField w)ˣ) :
    Measure.map (fun v : LocField w × LocField w ↦ ((α : LocField w) * v.1, (β : LocField w) * v.2))
        volume =
      ((distribHaarChar (LocField w) α)⁻¹ * (distribHaarChar (LocField w) β)⁻¹) •
        (volume : Measure (LocField w × LocField w)) := by
  have hα : Measurable fun y : LocField w ↦ (α : LocField w) * y :=
    (continuous_const.mul continuous_id).measurable
  have hβ : Measurable fun y : LocField w ↦ (β : LocField w) * y :=
    (continuous_const.mul continuous_id).measurable
  have h := Measure.map_prod_map (volume : Measure (LocField w)) (volume : Measure (LocField w))
    hα hβ
  rw [map_units_mul_volume, map_units_mul_volume, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul] at h
  rw [Measure.volume_eq_prod]
  exact h.symm

/-- A lower shear preserves the measure of the plane. -/
lemma measurePreserving_plane_shear (l : LocField w) :
    MeasurePreserving (fun v : LocField w × LocField w ↦ (v.1, l * v.1 + v.2)) volume volume := by
  have hm : Measurable (Function.uncurry fun x z : LocField w ↦ l * x + z) :=
    (by fun_prop : Continuous (Function.uncurry fun x z : LocField w ↦ l * x + z)).measurable
  exact MeasurePreserving.skew_product (μa := (volume : Measure (LocField w)))
    (μc := (volume : Measure (LocField w))) (μd := (volume : Measure (LocField w)))
    (MeasurePreserving.id (volume : Measure (LocField w))) (g := fun x z ↦ l * x + z) hm
    (Filter.Eventually.of_forall fun x ↦ map_add_left_eq_self _ _)

/-- An upper shear preserves the measure of the plane. -/
lemma measurePreserving_plane_shear' (l : LocField w) :
    MeasurePreserving (fun v : LocField w × LocField w ↦ (v.1 + l * v.2, v.2)) volume volume := by
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure (LocField w)))
    (ν := (volume : Measure (LocField w)))).comp
    ((measurePreserving_plane_shear K w l).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure (LocField w)))
        (ν := (volume : Measure (LocField w)))))
  have he : (Prod.swap ∘ (fun v : LocField w × LocField w ↦ (v.1, l * v.1 + v.2)) ∘ Prod.swap) =
      fun v : LocField w × LocField w ↦ (v.1 + l * v.2, v.2) := by
    funext v
    simp [add_comm]
  rw [he] at h
  exact h

/-- **The image of the Haar measure of the plane under an invertible linear map** is
`(modulus of the determinant)⁻¹` times the Haar measure. -/
theorem map_plane_linear (p q r s : LocField w) (D : (LocField w)ˣ)
    (hD : (D : LocField w) = p * s - q * r) :
    Measure.map (fun v : LocField w × LocField w ↦ (p * v.1 + q * v.2, r * v.1 + s * v.2)) volume =
      (distribHaarChar (LocField w) D)⁻¹ • (volume : Measure (LocField w × LocField w)) := by
  by_cases hp : p = 0
  · -- `p = 0`: swap, scale by `(q, r)`, shear by `s / q`
    have hq : q ≠ 0 := by
      rintro rfl
      exact D.ne_zero (by rw [hD, hp]; ring)
    have hr : r ≠ 0 := by
      rintro rfl
      exact D.ne_zero (by rw [hD, hp]; ring)
    let Q : (LocField w)ˣ := Units.mk0 q hq
    let R : (LocField w)ˣ := Units.mk0 r hr
    have hQR : Q * R = -D := by
      ext
      simp only [Units.val_mul, Units.val_neg, hD, hp, Q, R, Units.val_mk0]
      rw [zero_mul, zero_sub, neg_neg]
    have hfun : (fun v : LocField w × LocField w ↦ (p * v.1 + q * v.2, r * v.1 + s * v.2)) =
        (fun v : LocField w × LocField w ↦ (v.1, s / q * v.1 + v.2)) ∘
          (fun v : LocField w × LocField w ↦ ((Q : LocField w) * v.1, (R : LocField w) * v.2)) ∘
          Prod.swap := by
      funext v
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, hp, Q, R, Units.val_mk0,
        zero_mul, zero_add, Prod.mk.injEq, true_and]
      have h1 : s / q * (q * v.2) = s * v.2 := by field_simp
      rw [h1, add_comm]
    have hm1 : Measurable fun v : LocField w × LocField w ↦ (v.1, s / q * v.1 + v.2) :=
      (measurePreserving_plane_shear K w (s / q)).measurable
    have hm2 : Measurable fun v : LocField w × LocField w ↦
        ((Q : LocField w) * v.1, (R : LocField w) * v.2) :=
      (by fun_prop : Continuous fun v : LocField w × LocField w ↦
        ((Q : LocField w) * v.1, (R : LocField w) * v.2)).measurable
    rw [hfun, ← Measure.map_map hm1 (hm2.comp measurable_swap), ← Measure.map_map hm2 measurable_swap,
      Measure.volume_eq_prod, (Measure.measurePreserving_swap (μ := (volume : Measure (LocField w)))
        (ν := (volume : Measure (LocField w)))).map_eq, ← Measure.volume_eq_prod, map_plane_scale,
      Measure.map_smul _ hm1.aemeasurable, (measurePreserving_plane_shear K w (s / q)).map_eq,
      ← mul_inv, ← map_mul, hQR, distribHaarChar_neg]
  · -- `p ≠ 0`: shear by `q / p`, scale by `(p, D / p)`, shear by `r / p`
    let P : (LocField w)ˣ := Units.mk0 p hp
    have hfun : (fun v : LocField w × LocField w ↦ (p * v.1 + q * v.2, r * v.1 + s * v.2)) =
        (fun v : LocField w × LocField w ↦ (v.1, r / p * v.1 + v.2)) ∘
          (fun v : LocField w × LocField w ↦
            ((P : LocField w) * v.1, ((D * P⁻¹ : (LocField w)ˣ) : LocField w) * v.2)) ∘
          (fun v : LocField w × LocField w ↦ (v.1 + q / p * v.2, v.2)) := by
      funext v
      simp only [Function.comp_apply, P, Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val,
        hD, Prod.mk.injEq]
      constructor
      · field_simp
      · field_simp
        ring
    have hm1 : Measurable fun v : LocField w × LocField w ↦ (v.1, r / p * v.1 + v.2) :=
      (measurePreserving_plane_shear K w (r / p)).measurable
    have hm2 : Measurable fun v : LocField w × LocField w ↦
        ((P : LocField w) * v.1, ((D * P⁻¹ : (LocField w)ˣ) : LocField w) * v.2) :=
      (by fun_prop : Continuous fun v : LocField w × LocField w ↦
        ((P : LocField w) * v.1, ((D * P⁻¹ : (LocField w)ˣ) : LocField w) * v.2)).measurable
    have hPD : P * (D * P⁻¹) = D := by rw [mul_comm D, mul_inv_cancel_left]
    have hm3 : Measurable fun v : LocField w × LocField w ↦ (v.1 + q / p * v.2, v.2) :=
      (measurePreserving_plane_shear' K w (q / p)).measurable
    rw [hfun, ← Measure.map_map hm1 (hm2.comp hm3), ← Measure.map_map hm2 hm3,
      (measurePreserving_plane_shear' K w (q / p)).map_eq, map_plane_scale,
      Measure.map_smul _ hm1.aemeasurable, (measurePreserving_plane_shear K w (r / p)).map_eq,
      ← mul_inv, ← map_mul, hPD]

/-- The linear map `(x, z) ↦ (p x + q z, r x + s z)` of nonzero determinant, as a homeomorphism
of the plane. -/
def planeLinear (p q r s : LocField w) (D : (LocField w)ˣ)
    (hD : (D : LocField w) = p * s - q * r) : LocField w × LocField w ≃ₜ LocField w × LocField w where
  toFun v := (p * v.1 + q * v.2, r * v.1 + s * v.2)
  invFun v := (((D⁻¹ : (LocField w)ˣ) : LocField w) * (s * v.1 - q * v.2),
    ((D⁻¹ : (LocField w)ˣ) : LocField w) * (p * v.2 - r * v.1))
  left_inv v := by
    have h1 : s * (p * v.1 + q * v.2) - q * (r * v.1 + s * v.2) = (D : LocField w) * v.1 := by
      rw [hD]; ring
    have h2 : p * (r * v.1 + s * v.2) - r * (p * v.1 + q * v.2) = (D : LocField w) * v.2 := by
      rw [hD]; ring
    simp only [h1, h2, Units.inv_mul_cancel_left]
  right_inv v := by
    have hD0 : (D : LocField w) ≠ 0 := D.ne_zero
    have h1 : p * (((D⁻¹ : (LocField w)ˣ) : LocField w) * (s * v.1 - q * v.2)) +
        q * (((D⁻¹ : (LocField w)ˣ) : LocField w) * (p * v.2 - r * v.1)) = v.1 := by
      rw [Units.val_inv_eq_inv_val]
      field_simp
      rw [hD]; ring
    have h2 : r * (((D⁻¹ : (LocField w)ˣ) : LocField w) * (s * v.1 - q * v.2)) +
        s * (((D⁻¹ : (LocField w)ˣ) : LocField w) * (p * v.2 - r * v.1)) = v.2 := by
      rw [Units.val_inv_eq_inv_val]
      field_simp
      rw [hD]; ring
    simp only [h1, h2]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Linear change of variables on the plane.** -/
theorem integral_plane_linear (p q r s : LocField w) (D : (LocField w)ˣ)
    (hD : (D : LocField w) = p * s - q * r) (f : LocField w × LocField w → ℂ) :
    ∫ v : LocField w × LocField w, f (p * v.1 + q * v.2, r * v.1 + s * v.2) =
      ((haarMod K w D)⁻¹ : ℝ) * ∫ v, f v := by
  have he : MeasurableEmbedding fun v : LocField w × LocField w ↦
      (p * v.1 + q * v.2, r * v.1 + s * v.2) :=
    (planeLinear K w p q r s D hD).measurableEmbedding
  rw [← he.integral_map, map_plane_linear K w p q r s D hD, integral_smul_nnreal_measure]
  simp [haarMod, NNReal.smul_def]

end ERH.Colmez
