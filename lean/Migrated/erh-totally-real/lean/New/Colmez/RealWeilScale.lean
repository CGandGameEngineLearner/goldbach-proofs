import New.Colmez.RealWeilConj

/-!
# The Weil representations of the forms `u q`, `u ∈ ℝ^×`, at a real place

For a positive definite diagonal form `q` of dimension `2m` on `ℝ^ι` and `u ∈ ℝ^×`:

* `scaleRep t` (`t > 0`): `g ↦ rDil t * weilRep g * rDil t⁻¹`, the Weil representation of `t q` on
  the span of Gaussians (`t q = q(√t ·)`);
* `realScaleRep u`: `g ↦ scaleRep |u| (d(sgn u) g d(sgn u)⁻¹)` — for `u < 0` this is the complex
  conjugate of `scaleRep |u|` (`RealWeilDatum.cvec_weilRep_cvec`), i.e. the Weil representation of
  the negative definite form `u q` for the character `ψ_∞`;
* **`realScaleRep_conj`**: `realScaleRep (a⁻¹ u) g = realScaleRep u (d(a) g d(a)⁻¹)` for all
  `a, u ∈ ℝ^×` — the compatibility that makes Waldspurger's extension to `GL₂(ℝ)` on functions of
  `(x, u)` a representation (Yuan–Zhang §6.1; the archimedean analogue of
  `WeilDatum.weilRep_scale_conj`).
-/

noncomputable section

namespace ERH.Colmez

open Complex MeasureTheory Matrix

section SL2

variable {F : Type*} [Field F]

lemma sl2ConjD_mul (a a' : Fˣ) (g : SpecialLinearGroup (Fin 2) F) :
    sl2ConjD (a * a') g = sl2ConjD a (sl2ConjD a' g) := by
  simp only [sl2ConjD_apply]
  refine sl2_ext ?_ ?_ ?_ ?_
  · simp only [sl2ConjDFun_00]
  · simp only [sl2ConjDFun_01, _root_.mul_inv_rev, Units.val_mul]
    ring
  · simp only [sl2ConjDFun_10, Units.val_mul]
    ring
  · simp only [sl2ConjDFun_11]

end SL2

variable {ι : Type*} [Fintype ι]

namespace RealWeilDatum

variable (D : RealWeilDatum ι)

lemma rDil_congr {t t' : ℝ} (h : t = t') (ht : 0 < t) (ht' : 0 < t') :
    D.rDil t ht = D.rDil t' ht' := by
  subst h
  rfl

lemma rDil_mul {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    D.rDil (t * t') (mul_pos ht ht') = D.rDil t ht * D.rDil t' ht' :=
  D.end_ext fun a ha ↦ by
    change D.rDil (t * t') (mul_pos ht ht') (D.gvec a ha) = D.rDil t ht (D.rDil t' ht' (D.gvec a ha))
    rw [rDil_gvec, rDil_gvec, rDil_gvec]
    refine D.gvec_congr ?_
    push_cast
    ring

/-- The Weil representation of the form `t q`, `t > 0`. -/
def scaleRep (t : ℝ) (ht : 0 < t) : SpecialLinearGroup (Fin 2) ℝ →* Module.End ℂ D.gaussSpace where
  toFun g := D.rDil t ht * D.weilRep g * D.rDil t⁻¹ (inv_pos.2 ht)
  map_one' := by rw [map_one, mul_one, rDil_mul_inv]
  map_mul' g g' := by
    rw [map_mul]
    calc D.rDil t ht * (D.weilRep g * D.weilRep g') * D.rDil t⁻¹ (inv_pos.2 ht)
        = D.rDil t ht * D.weilRep g * 1 * D.weilRep g' * D.rDil t⁻¹ (inv_pos.2 ht) := by
          rw [mul_one]
          simp only [mul_assoc]
      _ = D.rDil t ht * D.weilRep g * D.rDil t⁻¹ (inv_pos.2 ht) *
            (D.rDil t ht * D.weilRep g' * D.rDil t⁻¹ (inv_pos.2 ht)) := by
          rw [← D.rDil_inv_mul ht]
          simp only [mul_assoc]

/-- Positive scalars: `scaleRep (a⁻¹ t) g = scaleRep t (d(a) g d(a)⁻¹)`. -/
theorem scaleRep_conj (a : ℝˣ) (ha : 0 < (a : ℝ)) {t : ℝ} (ht : 0 < t)
    (g : SpecialLinearGroup (Fin 2) ℝ) :
    D.scaleRep ((a : ℝ)⁻¹ * t) (mul_pos (inv_pos.2 ha) ht) g = D.scaleRep t ht (sl2ConjD a g) := by
  change D.rDil ((a : ℝ)⁻¹ * t) _ * D.weilRep g * D.rDil ((a : ℝ)⁻¹ * t)⁻¹ _ =
    D.rDil t ht * D.weilRep (sl2ConjD a g) * D.rDil t⁻¹ (inv_pos.2 ht)
  have h1 : D.rDil ((a : ℝ)⁻¹ * t) (mul_pos (inv_pos.2 ha) ht) =
      D.rDil t ht * D.rDil (a : ℝ)⁻¹ (inv_pos.2 ha) := by
    rw [← rDil_mul]
    exact D.rDil_congr (mul_comm _ _) _ _
  have h2 : D.rDil ((a : ℝ)⁻¹ * t)⁻¹ (inv_pos.2 (mul_pos (inv_pos.2 ha) ht)) =
      D.rDil (a : ℝ) ha * D.rDil t⁻¹ (inv_pos.2 ht) := by
    rw [← rDil_mul]
    exact D.rDil_congr (by rw [mul_inv, inv_inv]) _ _
  rw [h1, h2, ← D.weilRep_dil_conj a ha g]
  simp only [mul_assoc]

/-- `|u|` as a unit. -/
def absU (u : ℝˣ) : ℝˣ := Units.mk0 |(u : ℝ)| (abs_pos.2 u.ne_zero).ne'

/-- The sign of `u` as a unit: `u / |u|`. -/
def sgnU (u : ℝˣ) : ℝˣ := u * (absU u)⁻¹

omit [Fintype ι] in
lemma absU_pos (u : ℝˣ) : 0 < ((absU u : ℝˣ) : ℝ) := abs_pos.2 u.ne_zero

omit [Fintype ι] in
lemma absU_mul (a u : ℝˣ) : absU (a * u) = absU a * absU u := by
  ext
  simp [absU, abs_mul]

omit [Fintype ι] in
lemma absU_inv (a : ℝˣ) : absU a⁻¹ = (absU a)⁻¹ := by
  ext
  simp [absU, abs_inv]

omit [Fintype ι] in
lemma absU_mul_self (a : ℝˣ) : absU a * absU a = a * a := by
  ext
  simp [absU]

/-- **The Weil representation of the form `u q`, `u ∈ ℝ^×`**, on the span of Gaussians. -/
def realScaleRep (u : ℝˣ) : SpecialLinearGroup (Fin 2) ℝ →* Module.End ℂ D.gaussSpace :=
  (D.scaleRep ((absU u : ℝˣ) : ℝ) (absU_pos u)).comp (sl2ConjD (sgnU u))

/-- **Conjugation by `d(a)` changes the similitude parameter at a real place**:
`realScaleRep (a⁻¹ u) g = realScaleRep u (d(a) g d(a)⁻¹)` for all `a, u ∈ ℝ^×`. -/
theorem realScaleRep_conj (a u : ℝˣ) (g : SpecialLinearGroup (Fin 2) ℝ) :
    D.realScaleRep (a⁻¹ * u) g = D.realScaleRep u (sl2ConjD a g) := by
  change D.scaleRep ((absU (a⁻¹ * u) : ℝˣ) : ℝ) (absU_pos _) (sl2ConjD (sgnU (a⁻¹ * u)) g) =
    D.scaleRep ((absU u : ℝˣ) : ℝ) (absU_pos u) (sl2ConjD (sgnU u) (sl2ConjD a g))
  have h1 := D.scaleRep_conj (absU a) (absU_pos a) (absU_pos u) (sl2ConjD (sgnU (a⁻¹ * u)) g)
  have h2 : D.scaleRep ((absU (a⁻¹ * u) : ℝˣ) : ℝ) (absU_pos _) =
      D.scaleRep (((absU a : ℝˣ) : ℝ)⁻¹ * ((absU u : ℝˣ) : ℝ))
        (mul_pos (inv_pos.2 (absU_pos a)) (absU_pos u)) := by
    have h3 : ((absU (a⁻¹ * u) : ℝˣ) : ℝ) = ((absU a : ℝˣ) : ℝ)⁻¹ * ((absU u : ℝˣ) : ℝ) := by
      rw [absU_mul, absU_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    refine MonoidHom.ext fun g' ↦ ?_
    change D.rDil _ _ * D.weilRep g' * D.rDil _ _ = D.rDil _ _ * D.weilRep g' * D.rDil _ _
    rw [D.rDil_congr h3 (absU_pos _) (mul_pos (inv_pos.2 (absU_pos a)) (absU_pos u)),
      D.rDil_congr (congrArg (·⁻¹) h3) (inv_pos.2 (absU_pos _))
        (inv_pos.2 (mul_pos (inv_pos.2 (absU_pos a)) (absU_pos u)))]
  rw [h2, h1, ← sl2ConjD_mul, ← sl2ConjD_mul]
  congr 2
  -- `|a| · sgn(a⁻¹ u) = sgn(u) · a`
  have h4 := absU_mul_self a
  unfold sgnU
  rw [absU_mul, absU_inv]
  have h5 : absU a * (a⁻¹ * u * ((absU a)⁻¹ * absU u)⁻¹) =
      absU a * absU a * a⁻¹ * (u * (absU u)⁻¹) := by
    rw [_root_.mul_inv_rev, inv_inv]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [h5, h4]
  simp only [mul_assoc, mul_comm, mul_left_comm, mul_inv_cancel_left]

end RealWeilDatum

end ERH.Colmez
