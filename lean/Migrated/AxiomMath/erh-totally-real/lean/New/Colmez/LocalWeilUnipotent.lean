import New.Colmez.LocalWeilGL2Hom
import New.Colmez.RealWeilGL2

/-!
# The upper unipotent subgroup in the Weil representation of `GL₂`, in coordinates

For `h ∈ SL₂(F)` viewed in `GL₂(F)` the Weil representation on functions of `(x, u)` is the
slice-wise action (`simRepGL_toGL`).  For `n(b) = (1 b; 0 1)` this is multiplication by the
character of `b · u · q(x)`:

* finite place (`WeilDatum.simRepGL_sl2N_apply`): `r(n(b)) Φ(x, u) = ψ_w(b u q(x)) Φ(x, u)`;
* real place (`RealWeilDatum.simRepGL_sl2N_apply`): `r(n(b)) Φ(x, u) = e^{-2πi b u q(x)} Φ(x, u)`,
  for `u` of either sign.

Yuan–Zhang §6.1 (YZZ §2.1.3): `r(n(b)) φ(x, u) = ψ(b u q(x)) φ(x, u)`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix Complex

section GL2

variable {F : Type*} [Field F]

/-- The `SL₂`-part of an element of `SL₂(F) ⊂ GL₂(F)` is the element. -/
lemma gl2ToSL_toGL (h : SpecialLinearGroup (Fin 2) F) :
    gl2ToSL (SpecialLinearGroup.toGL h) = h := by
  have hdet : GeneralLinearGroup.det (SpecialLinearGroup.toGL h) = 1 :=
    SpecialLinearGroup.coeToGL_det h
  refine sl2_ext rfl ?_ rfl ?_
  · rw [gl2ToSL_01, hdet, inv_one, Units.val_one, mul_one]
    rfl
  · rw [gl2ToSL_11, hdet, inv_one, Units.val_one, mul_one]
    rfl

end GL2

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- On `SL₂(K_w) ⊂ GL₂(K_w)` the Weil representation is the slice-wise action. -/
lemma simRepGL_toGL (h : SpecialLinearGroup (Fin 2) (LocField w)) :
    D.simRepGL (SpecialLinearGroup.toGL h) = D.RS h := by
  rw [simRepGL_apply, gl2ToSL_toGL, SpecialLinearGroup.coeToGL_det, RD_one, mul_one]

/-- **`r(n(b)) Φ(x, u) = ψ_w(b u q(x)) Φ(x, u)`** at a finite place. -/
theorem simRepGL_sl2N_apply (b : LocField w) (Φ : simSpace K w n)
    (p : (n → LocField w) × (LocField w)ˣ) :
    (D.simRepGL (SpecialLinearGroup.toGL (sl2N b)) Φ : (n → LocField w) × (LocField w)ˣ → ℂ) p =
      localAddCharC K w (∑ i, b * (p.2 : LocField w) * (D.s i : LocField w) * p.1 i * p.1 i) *
        (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) p := by
  rw [simRepGL_toGL]
  change ((D.scale p.2).weilRep (sl2N b) (simSlice Φ p.2) : (n → LocField w) → ℂ) p.1 = _
  rw [weilRep_sl2N, scale_rN]
  rfl

end WeilDatum

namespace RealWeilDatum

variable {ι : Type*} [Fintype ι] (D : RealWeilDatum ι)

/-- On `SL₂(ℝ) ⊂ GL₂(ℝ)` the Weil representation is the slice-wise action. -/
lemma simRepGL_toGL (h : SpecialLinearGroup (Fin 2) ℝ) :
    D.simRepGL (SpecialLinearGroup.toGL h) = D.RS h := by
  rw [simRepGL_apply, gl2ToSL_toGL, SpecialLinearGroup.coeToGL_det, RD_one, mul_one]

/-- **`r(n(b)) Φ(x, u) = e^{-2πi b u q(x)} Φ(x, u)`** at a real place, for `u` of either sign. -/
theorem simRepGL_sl2N_apply (b : ℝ) (Φ : D.simSpace) (p : (ι → ℝ) × ℝˣ) :
    (D.simRepGL (SpecialLinearGroup.toGL (sl2N b)) Φ : (ι → ℝ) × ℝˣ → ℂ) p =
      cexp (-(2 * Real.pi * I * (b * (p.2 : ℝ) : ℝ)) * (D.q p.1 : ℂ)) *
        (Φ : (ι → ℝ) × ℝˣ → ℂ) p := by
  rw [simRepGL_toGL]
  obtain ⟨x, u⟩ := p
  set t : ℝ := ((absU u : ℝˣ) : ℝ) with ht
  have htpos : 0 < t := absU_pos u
  change (D.realScaleRep u (sl2N b) (D.slice Φ u) : (ι → ℝ) → ℂ) x = _
  have h1 : D.realScaleRep u (sl2N b) =
      D.rDil t htpos * D.rN ((((sgnU u)⁻¹ : ℝˣ) : ℝ) * b) * D.rDil t⁻¹ (inv_pos.2 htpos) := by
    change D.rDil t htpos * D.weilRep (sl2ConjD (sgnU u) (sl2N b)) * D.rDil t⁻¹ _ = _
    rw [sl2ConjD_sl2N, weilRep_sl2N]
  rw [h1]
  change cexp (-(2 * Real.pi * I * ((((sgnU u)⁻¹ : ℝˣ) : ℝ) * b : ℝ)) *
      (D.q (fun i ↦ Real.sqrt t * x i) : ℂ)) *
    (Φ : (ι → ℝ) × ℝˣ → ℂ) ((fun i ↦ Real.sqrt t⁻¹ * (Real.sqrt t * x i)), u) = _
  have hx : (fun i ↦ Real.sqrt t⁻¹ * (Real.sqrt t * x i)) = x := by
    funext i
    rw [← mul_assoc, ← Real.sqrt_mul (inv_pos.2 htpos).le, inv_mul_cancel₀ htpos.ne',
      Real.sqrt_one, one_mul]
  have hs : (((sgnU u)⁻¹ : ℝˣ) : ℝ) * t = (u : ℝ) := by
    have habs : t * t = (u : ℝ) * u := by
      have := congrArg (fun a : ℝˣ ↦ (a : ℝ)) (absU_mul_self u)
      simpa using this
    have hu : (u : ℝ) ≠ 0 := u.ne_zero
    simp only [sgnU, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, ← ht]
    field_simp
    linear_combination habs
  rw [hx, D.q_smul, Real.sq_sqrt htpos.le]
  congr 2
  have hs' : (((sgnU u : ℝˣ) : ℝ) : ℂ)⁻¹ * (t : ℂ) = ((u : ℝ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val] at hs
    exact_mod_cast hs
  push_cast
  linear_combination (-(2 * (Real.pi : ℂ) * I * b * (D.q x : ℂ))) * hs'

end RealWeilDatum

end ERH.Colmez
