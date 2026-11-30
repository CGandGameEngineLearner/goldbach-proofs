import New.Colmez.LocalWeilGL2

/-!
# The Weil representation of `GL₂(K_w)` on `S(V × K_w^×)` as a homomorphism

`GL₂(F) = SL₂(F) ⋊ {d(a)}`: every `g ∈ GL₂(F)` is `h · d(det g)` with
`h = g · d(det g)⁻¹ ∈ SL₂(F)` (`gl2ToSL g`), and
`gl2ToSL (g g') = gl2ToSL g · d(det g) (gl2ToSL g') d(det g)⁻¹` (`gl2ToSL_mul`).
With `WeilDatum.simRep_mul` this gives

`WeilDatum.simRepGL D : GL (Fin 2) (LocField w) →* Module.End ℂ (simSpace K w n)`,

the Weil representation `r` of `GL₂(F_v)` of Yuan–Zhang §6.1 (YZZ §2.1.3) at a finite place, on
functions `Φ(x, u)` with Schwartz–Bruhat slices: `r(g) = r(h) r(d(det g))`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix

section GL2

variable {F : Type*} [Field F]

/-- The `SL₂`-part `g · d(det g)⁻¹` of `g ∈ GL₂(F)`. -/
def gl2ToSL (g : GL (Fin 2) F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![g.1 0 0, g.1 0 1 * (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F);
      g.1 1 0, g.1 1 1 * (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F)], by
    have h : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = ((GeneralLinearGroup.det g : Fˣ) : F) := by
      rw [GeneralLinearGroup.val_det_apply, det_fin_two]
    rw [det_fin_two_of]
    have h1 : g.1 0 0 * (g.1 1 1 * (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F)) -
        g.1 0 1 * (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F) * g.1 1 0 =
        (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F) := by
      ring
    rw [h1, h, Units.mul_inv]⟩

lemma gl2ToSL_00 (g : GL (Fin 2) F) : (gl2ToSL g).1 0 0 = g.1 0 0 := rfl

lemma gl2ToSL_01 (g : GL (Fin 2) F) :
    (gl2ToSL g).1 0 1 = g.1 0 1 * (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F) := rfl

lemma gl2ToSL_10 (g : GL (Fin 2) F) : (gl2ToSL g).1 1 0 = g.1 1 0 := rfl

lemma gl2ToSL_11 (g : GL (Fin 2) F) :
    (gl2ToSL g).1 1 1 = g.1 1 1 * (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F) := rfl

lemma gl2_mul_apply (g g' : GL (Fin 2) F) (i j : Fin 2) :
    (g * g').1 i j = g.1 i 0 * g'.1 0 j + g.1 i 1 * g'.1 1 j := by
  change (g.1 * g'.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The semidirect product structure of `GL₂(F)`.** -/
theorem gl2ToSL_mul (g g' : GL (Fin 2) F) :
    gl2ToSL (g * g') = gl2ToSL g * sl2ConjD (GeneralLinearGroup.det g) (gl2ToSL g') := by
  have ha : ((GeneralLinearGroup.det g : Fˣ) : F) *
      (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F) = 1 := Units.mul_inv _
  have hdet : (((GeneralLinearGroup.det (g * g'))⁻¹ : Fˣ) : F) =
      (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F) * (((GeneralLinearGroup.det g')⁻¹ : Fˣ) : F) := by
    rw [map_mul, _root_.mul_inv, Units.val_mul]
  refine sl2_ext ?_ ?_ ?_ ?_
  · simp only [sl2_mul_apply, sl2ConjD_apply, sl2ConjDFun_00, sl2ConjDFun_10, gl2ToSL_00,
      gl2ToSL_01, gl2ToSL_10, gl2_mul_apply]
    linear_combination (-(g.1 0 1 * g'.1 1 0)) * ha
  · simp only [sl2_mul_apply, sl2ConjD_apply, sl2ConjDFun_01, sl2ConjDFun_11, gl2ToSL_00,
      gl2ToSL_01, gl2ToSL_11, gl2_mul_apply, hdet]
    ring
  · simp only [sl2_mul_apply, sl2ConjD_apply, sl2ConjDFun_00, sl2ConjDFun_10, gl2ToSL_00,
      gl2ToSL_10, gl2ToSL_11, gl2_mul_apply]
    linear_combination (-(g.1 1 1 * g'.1 1 0)) * ha
  · simp only [sl2_mul_apply, sl2ConjD_apply, sl2ConjDFun_01, sl2ConjDFun_11, gl2ToSL_01,
      gl2ToSL_10, gl2ToSL_11, gl2_mul_apply, hdet]
    ring

lemma gl2ToSL_one : gl2ToSL (1 : GL (Fin 2) F) = 1 := by
  refine sl2_ext ?_ ?_ ?_ ?_ <;> simp [gl2ToSL_00, gl2ToSL_01, gl2ToSL_10, gl2ToSL_11]

end GL2

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- **The Weil representation of `GL₂(K_w)`** on functions `Φ(x, u)` with Schwartz–Bruhat slices:
`r(g) = r(g d(det g)⁻¹) r(d(det g))`. -/
def simRepGL : GL (Fin 2) (LocField w) →* Module.End ℂ (simSpace K w n) where
  toFun g := D.simRep (gl2ToSL g, GeneralLinearGroup.det g)
  map_one' := by
    rw [gl2ToSL_one, map_one]
    exact D.simRep_one
  map_mul' g g' := by
    rw [gl2ToSL_mul, map_mul, simRep_mul]

lemma simRepGL_apply (g : GL (Fin 2) (LocField w)) :
    D.simRepGL g = D.RS (gl2ToSL g) * D.RD (GeneralLinearGroup.det g) := rfl

end WeilDatum

end ERH.Colmez
