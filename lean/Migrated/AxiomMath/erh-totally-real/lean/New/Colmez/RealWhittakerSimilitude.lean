import New.Colmez.LocalWeilUnipotent
import New.Colmez.RealWhittakerSection

/-!
# The real Whittaker function with the similitude variable `u`

On erh-26's Weil representation `RealWeilDatum.simRepGL` of `GL₂(ℝ)` on functions of
`(x, u) ∈ ℝ^ι × ℝ^×` (`New/Colmez/RealWeilGL2.lean`), the archimedean Schwartz function of
Yuan–Zhang §6.1 is the standard Gaussian `Φ(x, u) = e^{-2π u q(x)}` for `u > 0` and `0` for
`u < 0` (`stdSim`). The section of the Eisenstein series is
`f_s(g, u) = δ(g)^s (r(g) Φ)(0, u)` (`eisSecGL`).

* On `SL₂(ℝ)`: `f_s(g, u) = f_s(g)` (the section of `RealWhittakerSection.lean`) for `u > 0`,
  and `0` for `u < 0` (`eisSecGL_toGL_of_pos`, `eisSecGL_toGL_of_neg`), so that the Whittaker
  integrals are those of that file.
* On `GL₂(ℝ)`, with `d = det g` and `g₁ = d(d)⁻¹ g ∈ SL₂(ℝ)` (`gl2NormSL`, the second row of
  `g` divided by `d`): `(r(g) Φ)(0, u) = |d|^{-m/2} (r(g₁) φ)(0)` if `u / d > 0` and `0` if
  `u / d < 0` (`simRepGL_stdSim_zero_of_pos`, `_of_neg`); `δ(g) = |d|^{-1/2} δ(g₁)`
  (`realDelta_eq_gl2NormSL`); hence `f_s(g, u) = |d|^{-(s+m)/2} f_s(g₁)` (`eisSecGL_of_pos`).
* The Whittaker function `W_a(s, g, u) = ∫ f_s(w n(b) g, u) ψ_∞(-a b) db`: it is `0` for
  `u / d < 0`, and for `u / d > 0` it is
  `|d|^{-s/2} |d|^{-m/2} · |d|^s d^m · |d|⁻¹ · ∫ f_s(w n(b) g₁) ψ_∞(-(a/d) b) db`
  (`integral_eisSecGL_mul_cexp_of_pos`), from `d(d)⁻¹ w n(b) g = m(d) w n(d b) g₁`
  (`gl2NormSL_mul_left`) and `f_s(m(t) h) = |t|^s t^m f_s(h)` (`eisSecG_sl2M_mul`). With
  `g₁ = n(x) m(t) k_θ`, `m = 1`, `Re s > 0`, `a ≠ 0` the last integral is
  `e^{-iθ} |t|^{-s} t e^{-2πi(a/d)x} (-i) realWhittaker (a t²/d) s`
  (`integral_eisSecGL_mul_cexp_iwasawa`).
-/

noncomputable section

namespace ERH.Colmez

open Complex MeasureTheory Matrix

open scoped Real

variable {ι : Type*} [Fintype ι]

namespace RealWeilDatum

variable (D : RealWeilDatum ι)

lemma rDil_apply_zero {t : ℝ} (ht : 0 < t) (ψ : D.gaussSpace) :
    (D.rDil t ht ψ : (ι → ℝ) → ℂ) 0 = (ψ : (ι → ℝ) → ℂ) 0 := by
  have h0 : (fun i ↦ Real.sqrt t * (0 : ι → ℝ) i) = 0 := by
    funext i
    simp
  change (ψ : (ι → ℝ) → ℂ) (fun i ↦ Real.sqrt t * (0 : ι → ℝ) i) = _
  rw [h0]

/-- The Gaussian `e^{-2π |u| q}` (the slice at `u` of the standard function, for `u > 0`). -/
def stdSlice (u : ℝˣ) : D.gaussSpace := D.rDil ((absU u : ℝˣ) : ℝ) (absU_pos u) D.stdGauss

/-- The value at `0` of the Weil representation of the form `u q` on the Gaussian
`e^{-2π|u|q}`. -/
theorem realScaleRep_stdSlice_zero (u : ℝˣ) (g : SpecialLinearGroup (Fin 2) ℝ) :
    (D.realScaleRep u g (D.stdSlice u) : (ι → ℝ) → ℂ) 0 =
      (D.weilRep (sl2ConjD (sgnU u) g) D.stdGauss : (ι → ℝ) → ℂ) 0 := by
  have hinv : D.rDil ((absU u : ℝˣ) : ℝ)⁻¹ (inv_pos.2 (absU_pos u)) (D.stdSlice u) = D.stdGauss :=
    LinearMap.congr_fun (D.rDil_inv_mul (absU_pos u)) D.stdGauss
  change (D.rDil ((absU u : ℝˣ) : ℝ) (absU_pos u) (D.weilRep (sl2ConjD (sgnU u) g)
    (D.rDil ((absU u : ℝˣ) : ℝ)⁻¹ (inv_pos.2 (absU_pos u)) (D.stdSlice u))) : (ι → ℝ) → ℂ) 0 = _
  rw [rDil_apply_zero, hinv]

/-- **The standard function at a real place**: `Φ(x, u) = e^{-2π u q(x)}` for `u > 0`, `0` for
`u < 0`. -/
def stdSim : D.simSpace :=
  ⟨fun p ↦ if 0 < (p.2 : ℝ) then (D.stdSlice p.2 : (ι → ℝ) → ℂ) p.1 else 0, fun u ↦ by
    by_cases hu : 0 < (u : ℝ)
    · simp only [hu, ↓reduceIte]
      exact (D.stdSlice u).2
    · simp only [hu, ↓reduceIte]
      exact D.gaussSpace.zero_mem⟩

lemma slice_stdSim_of_pos {u : ℝˣ} (hu : 0 < (u : ℝ)) : D.slice D.stdSim u = D.stdSlice u :=
  Subtype.ext (funext fun _ ↦ ite_eq_left hu)

lemma slice_stdSim_of_neg {u : ℝˣ} (hu : (u : ℝ) < 0) : D.slice D.stdSim u = 0 :=
  Subtype.ext (funext fun _ ↦ ite_eq_right (not_lt.2 hu.le))

omit [Fintype ι] in
lemma sgnU_of_pos {u : ℝˣ} (hu : 0 < (u : ℝ)) : sgnU u = 1 := by
  ext
  simp [sgnU, absU, abs_of_pos hu]

omit [Fintype ι] in
lemma sl2ConjD_one_apply (g : SpecialLinearGroup (Fin 2) ℝ) : sl2ConjD (1 : ℝˣ) g = g := by
  rw [sl2ConjD_apply]
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp [sl2ConjDFun_00, sl2ConjDFun_01, sl2ConjDFun_10, sl2ConjDFun_11]

/-- `(r(g) Φ)(0, u) = (r(g) φ)(0)` for `g ∈ SL₂(ℝ)` and `u > 0`. -/
theorem simRepGL_toGL_stdSim_zero_of_pos (g : SpecialLinearGroup (Fin 2) ℝ) {u : ℝˣ}
    (hu : 0 < (u : ℝ)) :
    (D.simRepGL (SpecialLinearGroup.toGL g) D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (0, u) =
      (D.weilRep g D.stdGauss : (ι → ℝ) → ℂ) 0 := by
  rw [simRepGL_toGL]
  change (D.realScaleRep u g (D.slice D.stdSim u) : (ι → ℝ) → ℂ) 0 = _
  rw [slice_stdSim_of_pos D hu, realScaleRep_stdSlice_zero, sgnU_of_pos hu, sl2ConjD_one_apply]

/-- `(r(g) Φ)(0, u) = 0` for `g ∈ SL₂(ℝ)` and `u < 0`. -/
theorem simRepGL_toGL_stdSim_zero_of_neg (g : SpecialLinearGroup (Fin 2) ℝ) {u : ℝˣ}
    (hu : (u : ℝ) < 0) :
    (D.simRepGL (SpecialLinearGroup.toGL g) D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (0, u) = 0 := by
  rw [simRepGL_toGL]
  change (D.realScaleRep u g (D.slice D.stdSim u) : (ι → ℝ) → ℂ) 0 = _
  rw [slice_stdSim_of_neg D hu, map_zero]
  rfl

/-- The section of the Eisenstein series on `GL₂(ℝ) × ℝ^×`: `δ(g)^s (r(g) Φ)(0, u)`. -/
def eisSecGL (s : ℂ) (g : GL (Fin 2) ℝ) (u : ℝˣ) : ℂ :=
  ((realDelta g.1 : ℝ) : ℂ) ^ s * (D.simRepGL g D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (0, u)

theorem eisSecGL_toGL_of_pos (s : ℂ) (g : SpecialLinearGroup (Fin 2) ℝ) {u : ℝˣ}
    (hu : 0 < (u : ℝ)) : D.eisSecGL s (SpecialLinearGroup.toGL g) u = D.eisSecG s g := by
  rw [eisSecGL, simRepGL_toGL_stdSim_zero_of_pos D g hu]
  rfl

theorem eisSecGL_toGL_of_neg (s : ℂ) (g : SpecialLinearGroup (Fin 2) ℝ) {u : ℝˣ}
    (hu : (u : ℝ) < 0) : D.eisSecGL s (SpecialLinearGroup.toGL g) u = 0 := by
  rw [eisSecGL, simRepGL_toGL_stdSim_zero_of_neg D g hu, mul_zero]

/-! ### General `g ∈ GL₂(ℝ)` -/

/-- `(r(g) (dilated ψ))(0) = (r(d(a) g d(a)⁻¹) ψ)(0)`. -/
lemma weilRep_rDil_zero (a : ℝˣ) (ha : 0 < (a : ℝ)) (g : SpecialLinearGroup (Fin 2) ℝ)
    (ψ : D.gaussSpace) :
    (D.weilRep g (D.rDil (a : ℝ) ha ψ) : (ι → ℝ) → ℂ) 0 =
      (D.weilRep (sl2ConjD a g) ψ : (ι → ℝ) → ℂ) 0 := by
  have h : D.rDil (a : ℝ)⁻¹ (inv_pos.2 ha) (D.weilRep g (D.rDil (a : ℝ) ha ψ)) =
      D.weilRep (sl2ConjD a g) ψ := LinearMap.congr_fun (D.weilRep_dil_conj a ha g) ψ
  rw [← h, rDil_apply_zero]

lemma realScaleRep_rDil_stdGauss_zero (u c : ℝˣ) (hc : 0 < (c : ℝ))
    (g : SpecialLinearGroup (Fin 2) ℝ) :
    (D.realScaleRep u g (D.rDil (c : ℝ) hc D.stdGauss) : (ι → ℝ) → ℂ) 0 =
      (D.weilRep (sl2ConjD ((absU u)⁻¹ * c) (sl2ConjD (sgnU u) g)) D.stdGauss :
        (ι → ℝ) → ℂ) 0 := by
  have hpos : 0 < (((absU u)⁻¹ * c : ℝˣ) : ℝ) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    exact mul_pos (inv_pos.2 (absU_pos u)) hc
  have hmul : D.rDil ((absU u : ℝˣ) : ℝ)⁻¹ (inv_pos.2 (absU_pos u))
      (D.rDil (c : ℝ) hc D.stdGauss) =
      D.rDil (((absU u)⁻¹ * c : ℝˣ) : ℝ) hpos D.stdGauss := by
    have h1 := LinearMap.congr_fun (D.rDil_mul (inv_pos.2 (absU_pos u)) hc) D.stdGauss
    rw [show D.rDil (((absU u)⁻¹ * c : ℝˣ) : ℝ) hpos =
      D.rDil (((absU u : ℝˣ) : ℝ)⁻¹ * (c : ℝ)) (mul_pos (inv_pos.2 (absU_pos u)) hc) from
      D.rDil_congr (by rw [Units.val_mul, Units.val_inv_eq_inv_val]) _ _]
    exact h1.symm
  change (D.rDil ((absU u : ℝˣ) : ℝ) (absU_pos u) (D.weilRep (sl2ConjD (sgnU u) g)
    (D.rDil ((absU u : ℝˣ) : ℝ)⁻¹ (inv_pos.2 (absU_pos u))
      (D.rDil (c : ℝ) hc D.stdGauss))) : (ι → ℝ) → ℂ) 0 = _
  rw [rDil_apply_zero, hmul, weilRep_rDil_zero]

/-- The element `d(det g)⁻¹ g` of `SL₂(ℝ)` (second row of `g` divided by `det g`). -/
def gl2NormSL (g : GL (Fin 2) ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
  sl2ConjD (GeneralLinearGroup.det g)⁻¹ (gl2ToSL g)

/-- **`(r(g) Φ)(0, u)` for `g ∈ GL₂(ℝ)`, `u / det g > 0`**:
`|det g|^{-m/2} (r(d(det g)⁻¹ g) φ)(0)`. -/
theorem simRepGL_stdSim_zero_of_pos (g : GL (Fin 2) ℝ) {u : ℝˣ}
    (hu : 0 < (((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ) : ℝ)) :
    (D.simRepGL g D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (0, u) =
      D.simScalar (GeneralLinearGroup.det g) *
        (D.weilRep (gl2NormSL g) D.stdGauss : (ι → ℝ) → ℂ) 0 := by
  have hu' : 0 < ((GeneralLinearGroup.det g : ℝˣ) : ℝ)⁻¹ * (u : ℝ) := by
    simpa only [Units.val_mul, Units.val_inv_eq_inv_val] using hu
  have hunit : (absU u)⁻¹ * absU ((GeneralLinearGroup.det g)⁻¹ * u) * sgnU u =
      (GeneralLinearGroup.det g)⁻¹ := by
    refine Units.ext ?_
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, sgnU, absU, Units.val_mk0]
    rw [abs_of_pos hu']
    have h2 : |(u : ℝ)|⁻¹ * |(u : ℝ)|⁻¹ * ((u : ℝ) * (u : ℝ)) = 1 := by
      rw [← mul_inv, abs_mul_abs_self, inv_mul_cancel₀ (mul_self_ne_zero.2 u.ne_zero)]
    linear_combination ((GeneralLinearGroup.det g : ℝˣ) : ℝ)⁻¹ * h2
  rw [simRepGL_apply]
  change (D.realScaleRep u (gl2ToSL g)
    (D.slice (D.RD (GeneralLinearGroup.det g) D.stdSim) u) : (ι → ℝ) → ℂ) 0 = _
  rw [slice_RD, map_smul, slice_stdSim_of_pos D hu]
  change D.simScalar (GeneralLinearGroup.det g) * (D.realScaleRep u (gl2ToSL g)
    (D.rDil ((absU ((GeneralLinearGroup.det g)⁻¹ * u) : ℝˣ) : ℝ) (absU_pos _) D.stdGauss) :
      (ι → ℝ) → ℂ) 0 = _
  rw [realScaleRep_rDil_stdGauss_zero, ← sl2ConjD_mul, hunit]
  rfl

/-- `(r(g) Φ)(0, u) = 0` for `u / det g < 0`. -/
theorem simRepGL_stdSim_zero_of_neg (g : GL (Fin 2) ℝ) {u : ℝˣ}
    (hu : (((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ) : ℝ) < 0) :
    (D.simRepGL g D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (0, u) = 0 := by
  rw [simRepGL_apply]
  change (D.realScaleRep u (gl2ToSL g)
    (D.slice (D.RD (GeneralLinearGroup.det g) D.stdSim) u) : (ι → ℝ) → ℂ) 0 = _
  rw [slice_RD, slice_stdSim_of_neg D hu, smul_zero, map_zero]
  rfl

omit [Fintype ι] in
lemma gl2NormSL_one_zero (g : GL (Fin 2) ℝ) :
    (gl2NormSL g).1 1 0 = (((GeneralLinearGroup.det g)⁻¹ : ℝˣ) : ℝ) * g.1 1 0 := by
  rw [gl2NormSL, sl2ConjD_apply, sl2ConjDFun_10, gl2ToSL_10]

omit [Fintype ι] in
lemma gl2NormSL_one_one (g : GL (Fin 2) ℝ) :
    (gl2NormSL g).1 1 1 = g.1 1 1 * (((GeneralLinearGroup.det g)⁻¹ : ℝˣ) : ℝ) := by
  rw [gl2NormSL, sl2ConjD_apply, sl2ConjDFun_11, gl2ToSL_11]

omit [Fintype ι] in
lemma realDelta_nonneg (g : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ realDelta g :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

omit [Fintype ι] in
/-- `δ(g) = |det g|^{-1/2} δ(d(det g)⁻¹ g)`. -/
lemma realDelta_eq_gl2NormSL (g : GL (Fin 2) ℝ) :
    realDelta g.1 = (Real.sqrt |((GeneralLinearGroup.det g : ℝˣ) : ℝ)|)⁻¹ *
      realDelta (gl2NormSL g).1 := by
  have hdet : g.1.det = ((GeneralLinearGroup.det g : ℝˣ) : ℝ) :=
    (GeneralLinearGroup.val_det_apply g).symm
  have hd0 : ((GeneralLinearGroup.det g : ℝˣ) : ℝ) ≠ 0 := (GeneralLinearGroup.det g).ne_zero
  rw [realDelta, realDelta, gl2NormSL_one_zero, gl2NormSL_one_one, (gl2NormSL g).2, abs_one,
    Real.sqrt_one, hdet, Units.val_inv_eq_inv_val]
  generalize ((GeneralLinearGroup.det g : ℝˣ) : ℝ) = d at hd0 ⊢
  have hrow : (d⁻¹ * g.1 1 0) ^ 2 + (g.1 1 1 * d⁻¹) ^ 2 =
      (d⁻¹) ^ 2 * (g.1 1 0 ^ 2 + g.1 1 1 ^ 2) := by ring
  have hs : Real.sqrt |d| * Real.sqrt |d| = |d| := Real.mul_self_sqrt (abs_nonneg d)
  have hs0 : Real.sqrt |d| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hd0)).ne'
  rw [hrow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_inv, one_div, mul_inv, inv_inv,
    div_eq_mul_inv, ← mul_assoc]
  congr 1
  rw [eq_inv_mul_iff_mul_eq₀ hs0]
  exact hs

/-- **The section on `GL₂(ℝ) × ℝ^×`** for `u / det g > 0`:
`f_s(g, u) = |det g|^{-s/2} |det g|^{-m/2} f_s(d(det g)⁻¹ g)`. -/
theorem eisSecGL_of_pos (s : ℂ) (g : GL (Fin 2) ℝ) {u : ℝˣ}
    (hu : 0 < (((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ) : ℝ)) :
    D.eisSecGL s g u =
      (((Real.sqrt |((GeneralLinearGroup.det g : ℝˣ) : ℝ)|)⁻¹ : ℝ) : ℂ) ^ s *
        D.simScalar (GeneralLinearGroup.det g) * D.eisSecG s (gl2NormSL g) := by
  rw [eisSecGL, simRepGL_stdSim_zero_of_pos D g hu, realDelta_eq_gl2NormSL, ofReal_mul,
    mul_cpow_ofReal_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (realDelta_nonneg _), eisSecG]
  ring

/-- The section vanishes for `u / det g < 0`. -/
theorem eisSecGL_of_neg (s : ℂ) (g : GL (Fin 2) ℝ) {u : ℝˣ}
    (hu : (((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ) : ℝ) < 0) : D.eisSecGL s g u = 0 := by
  rw [eisSecGL, simRepGL_stdSim_zero_of_neg D g hu, mul_zero]

/-- `f_s(m(t) h) = |t|^s t^m f_s(h)`. -/
theorem eisSecG_sl2M_mul (s : ℂ) (t : ℝˣ) (h : SpecialLinearGroup (Fin 2) ℝ) :
    D.eisSecG s (sl2M t * h) =
      ((|(t : ℝ)| : ℝ) : ℂ) ^ s * ((t : ℝ) : ℂ) ^ D.m * D.eisSecG s h := by
  have hδ : realDelta (sl2M t * h : SpecialLinearGroup (Fin 2) ℝ).1 =
      |(t : ℝ)| * realDelta h.1 := by
    have hmat : (sl2M t * h : SpecialLinearGroup (Fin 2) ℝ).1 =
        upperTriangular (t : ℝ) 0 ((t⁻¹ : ℝˣ) : ℝ) * h.1 := rfl
    rw [hmat, realDelta_upperTriangular_mul _ _ _ (t⁻¹).ne_zero, Units.val_inv_eq_inv_val,
      abs_inv, div_inv_eq_mul, Real.sqrt_mul_self (abs_nonneg _)]
  have hW : (D.weilRep (sl2M t * h) D.stdGauss : (ι → ℝ) → ℂ) 0 =
      ((t : ℝ) : ℂ) ^ D.m * (D.weilRep h D.stdGauss : (ι → ℝ) → ℂ) 0 := by
    have h0 : (fun i ↦ (t : ℝ) * (0 : ι → ℝ) i) = 0 := by
      funext i
      simp
    rw [map_mul, mul_apply_eq_comp, weilRep_sl2M]
    change ((t : ℝ) : ℂ) ^ D.m *
      (D.weilRep h D.stdGauss : (ι → ℝ) → ℂ) (fun i ↦ (t : ℝ) * (0 : ι → ℝ) i) = _
    rw [h0]
  rw [eisSecG, hδ, hW, ofReal_mul, mul_cpow_ofReal_nonneg (abs_nonneg _) (realDelta_nonneg _),
    eisSecG]
  ring

omit [Fintype ι] in
/-- `d(det g)⁻¹ · w n(b) g = m(det g) · w n(det g · b) · d(det g)⁻¹ g`. -/
lemma gl2NormSL_mul_left (b : ℝ) (g : GL (Fin 2) ℝ) :
    gl2NormSL (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) =
      sl2M (GeneralLinearGroup.det g) *
        (sl2W * sl2N (((GeneralLinearGroup.det g : ℝˣ) : ℝ) * b) * gl2NormSL g) := by
  have hdet : GeneralLinearGroup.det (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) =
      GeneralLinearGroup.det g := by
    rw [map_mul, SpecialLinearGroup.coeToGL_det, one_mul]
  rw [gl2NormSL, hdet, gl2ToSL_mul, gl2ToSL_toGL, SpecialLinearGroup.coeToGL_det,
    sl2ConjD_one_apply, map_mul, map_mul, sl2ConjD_sl2W, sl2ConjD_sl2N, inv_inv, gl2NormSL,
    mul_assoc (sl2M _), mul_assoc (sl2M _)]

/-- **The Whittaker function on `GL₂(ℝ) × ℝ^×`** (`u / det g > 0`), reduced to `SL₂(ℝ)`:
with `d = det g` and `g₁ = d(d)⁻¹ g`,
`W_a(s, g, u) = |d|^{-s/2} |d|^{-m/2} |d|^s d^m |d|⁻¹ · W_{a/d}(s, g₁)`. -/
theorem integral_eisSecGL_mul_cexp_of_pos (s : ℂ) (g : GL (Fin 2) ℝ) {u : ℝˣ}
    (hu : 0 < (((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ) : ℝ)) (a : ℝ) :
    ∫ b : ℝ, D.eisSecGL s (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) u *
        cexp (2 * π * I * a * b) =
      (((Real.sqrt |((GeneralLinearGroup.det g : ℝˣ) : ℝ)|)⁻¹ : ℝ) : ℂ) ^ s *
        D.simScalar (GeneralLinearGroup.det g) *
        ((|((GeneralLinearGroup.det g : ℝˣ) : ℝ)| : ℝ) : ℂ) ^ s *
        ((((GeneralLinearGroup.det g : ℝˣ) : ℝ) : ℂ)) ^ D.m *
        ((|((GeneralLinearGroup.det g : ℝˣ) : ℝ)|⁻¹ : ℝ) : ℂ) *
        ∫ b : ℝ, D.eisSecG s (sl2W * sl2N b * gl2NormSL g) *
          cexp (2 * π * I * (a / ((GeneralLinearGroup.det g : ℝˣ) : ℝ) : ℝ) * b) := by
  have hd0 : ((GeneralLinearGroup.det g : ℝˣ) : ℝ) ≠ 0 := (GeneralLinearGroup.det g).ne_zero
  have hdC : ((((GeneralLinearGroup.det g : ℝˣ) : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.2 hd0
  have hdet : ∀ b : ℝ, GeneralLinearGroup.det (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) =
      GeneralLinearGroup.det g := fun b ↦ by
    rw [map_mul, SpecialLinearGroup.coeToGL_det, one_mul]
  have hsc := MeasureTheory.Measure.integral_comp_mul_left
    (fun b' : ℝ ↦ D.eisSecG s (sl2W * sl2N b' * gl2NormSL g) *
      cexp (2 * π * I * (a / ((GeneralLinearGroup.det g : ℝˣ) : ℝ) : ℝ) * b'))
    ((GeneralLinearGroup.det g : ℝˣ) : ℝ)
  have hpt : ∀ b : ℝ, D.eisSecGL s (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) u *
      cexp (2 * π * I * a * b) =
      ((((Real.sqrt |((GeneralLinearGroup.det g : ℝˣ) : ℝ)|)⁻¹ : ℝ) : ℂ) ^ s *
        D.simScalar (GeneralLinearGroup.det g) *
        ((|((GeneralLinearGroup.det g : ℝˣ) : ℝ)| : ℝ) : ℂ) ^ s *
        ((((GeneralLinearGroup.det g : ℝˣ) : ℝ) : ℂ)) ^ D.m) *
      (fun b' : ℝ ↦ D.eisSecG s (sl2W * sl2N b' * gl2NormSL g) *
        cexp (2 * π * I * (a / ((GeneralLinearGroup.det g : ℝˣ) : ℝ) : ℝ) * b'))
        (((GeneralLinearGroup.det g : ℝˣ) : ℝ) * b) := by
    intro b
    have he : cexp (2 * π * I * a * b) =
        cexp (2 * π * I * (a / ((GeneralLinearGroup.det g : ℝˣ) : ℝ) : ℝ) *
          ((((GeneralLinearGroup.det g : ℝˣ) : ℝ) * b : ℝ) : ℂ)) := by
      congr 1
      push_cast
      field_simp
    rw [D.eisSecGL_of_pos s _ (by rw [hdet b]; exact hu), hdet b, gl2NormSL_mul_left,
      eisSecG_sl2M_mul, he]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, hsc, abs_inv,
    Complex.real_smul]
  ring

/-- The Whittaker function vanishes for `u / det g < 0`. -/
theorem integral_eisSecGL_mul_cexp_of_neg (s : ℂ) (g : GL (Fin 2) ℝ) {u : ℝˣ}
    (hu : (((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ) : ℝ) < 0) (a : ℝ) :
    ∫ b : ℝ, D.eisSecGL s (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) u *
        cexp (2 * π * I * a * b) = 0 := by
  have hpt : ∀ b : ℝ, D.eisSecGL s (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) u *
      cexp (2 * π * I * a * b) = 0 := fun b ↦ by
    rw [D.eisSecGL_of_neg s _ (by
      rw [map_mul, SpecialLinearGroup.coeToGL_det, one_mul]
      exact hu), zero_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_zero]

/-- **The Whittaker function at a real place on `GL₂(ℝ) × ℝ^×`, explicitly** (binary form,
`Re s > 0`, `a ≠ 0`, `u / det g > 0`, `d(det g)⁻¹ g = n(x) m(t) k_θ`). -/
theorem integral_eisSecGL_mul_cexp_iwasawa (hm : D.m = 1) {s : ℂ} (hs : 0 < s.re)
    (g : GL (Fin 2) ℝ) {u : ℝˣ} (hu : 0 < (((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ) : ℝ))
    {a : ℝ} (ha : a ≠ 0) {x θ : ℝ} {t : ℝˣ} (hg : gl2NormSL g = sl2N x * sl2M t * sl2Rot θ) :
    ∫ b : ℝ, D.eisSecGL s (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) u *
        cexp (2 * π * I * a * b) =
      (((Real.sqrt |((GeneralLinearGroup.det g : ℝˣ) : ℝ)|)⁻¹ : ℝ) : ℂ) ^ s *
        D.simScalar (GeneralLinearGroup.det g) *
        ((|((GeneralLinearGroup.det g : ℝˣ) : ℝ)| : ℝ) : ℂ) ^ s *
        ((((GeneralLinearGroup.det g : ℝˣ) : ℝ) : ℂ)) ^ D.m *
        ((|((GeneralLinearGroup.det g : ℝˣ) : ℝ)|⁻¹ : ℝ) : ℂ) *
        (cexp (-(θ * I)) * ((|(t : ℝ)| : ℝ) : ℂ) ^ (-s) * ((t : ℝ) : ℂ) *
          cexp (-(2 * π * I * (a / ((GeneralLinearGroup.det g : ℝˣ) : ℝ) : ℝ) * x)) *
          (-I * realWhittaker (a / ((GeneralLinearGroup.det g : ℝˣ) : ℝ) * (t : ℝ) ^ 2) s)) := by
  rw [D.integral_eisSecGL_mul_cexp_of_pos s g hu a, hg,
    D.integral_eisSecG_mul_cexp hm hs (div_ne_zero ha (GeneralLinearGroup.det g).ne_zero)]

end RealWeilDatum

end ERH.Colmez
