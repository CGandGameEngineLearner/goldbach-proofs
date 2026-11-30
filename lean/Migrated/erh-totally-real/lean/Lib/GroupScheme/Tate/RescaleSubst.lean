import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Rescaling the variables and substitution (node H1.R-S)

Source: `h1-full-proof-audit.md`, §3, line 112: "Scale `X_(s,i) = t_s pi0^i Y_(s,i)`". An
identity between power series in the parameters `X`, such as `[p] ∘ [π] = [π] ∘ [p]` or
`χ ∘ [p] = χ ^ p`, has to be read in the scaled variables `Y`. This file proves the two
identities which do this.

For a family of scalars `lam : σ → K` in a field, the series `f` in the variables `X` becomes
`rescale lam f` in the variables `Y`, and a family `F` of series (an endomorphism in the
coordinates `X`) becomes `scaledFam lam F x = C (lam x)⁻¹ * rescale lam (F x)`.

* `rescale_subst`: `rescale a (f.subst F) = f.subst (fun t ↦ rescale a (F t))`.
* `subst_rescale`: `(rescale b f).subst G = f.subst (fun t ↦ b t • G t)`.
* `rescale_subst_eq`: `rescale lam (f.subst F) = (rescale lam f).subst (scaledFam lam F)`.
* `scaledFam_subst`: the scaled family of a composition is the composition of the scaled
  families; `scaledFam_comm`: commuting families have commuting scaled families.
-/

open MvPowerSeries

namespace Tate.RescaleSubst

variable {σ τ : Type*}

section CommRing

variable {R : Type*} [CommRing R]

/-- Rescaling the variables of a substitution: `(f ∘ F)(a Y) = f (F (a Y))`. -/
theorem rescale_subst (a : σ → R) {F : τ → MvPowerSeries σ R} (hF : HasSubst F)
    (f : MvPowerSeries τ R) :
    rescale a (f.subst F) = f.subst (fun t ↦ rescale a (F t)) := by
  rw [rescale_eq_subst, subst_comp_subst_apply hF (HasSubst.smul_X a)]
  congr 1
  funext t
  rw [rescale_eq_subst]

/-- Substituting in a rescaled series: `f (b Y)` at `Y = G` is `f (b G)`. -/
theorem subst_rescale (b : τ → R) {G : τ → MvPowerSeries σ R} (hG : HasSubst G)
    (f : MvPowerSeries τ R) :
    (rescale b f).subst G = f.subst (fun t ↦ b t • G t) := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X b) hG]
  congr 1
  funext t
  rw [Pi.smul_apply', subst_smul hG, subst_X hG]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- The family `F` of series in the variables `X_x = lam x · Y_x`, read in the variables `Y`:
`scaledFam lam F x = (lam x)⁻¹ · F x (lam Y)`. -/
noncomputable def scaledFam (lam : σ → K) (F : σ → MvPowerSeries σ K) (x : σ) :
    MvPowerSeries σ K :=
  C (lam x)⁻¹ * rescale lam (F x)

/-- The scaled family of a family with zero constant terms has zero constant terms. -/
theorem constantCoeff_scaledFam (lam : σ → K) {F : σ → MvPowerSeries σ K}
    (hF : ∀ x, constantCoeff (F x) = 0) (x : σ) : constantCoeff (scaledFam lam F x) = 0 := by
  rw [scaledFam, map_mul, ← coeff_zero_eq_constantCoeff_apply (rescale lam (F x)),
    coeff_rescale, coeff_zero_eq_constantCoeff_apply, hF, mul_zero, mul_zero]

variable [Finite σ]

/-- A series `f ∘ F` read in the scaled variables is the scaled series `f` composed with the
scaled family `F`. -/
theorem rescale_subst_eq {lam : σ → K} (hlam : ∀ x, lam x ≠ 0) {F : σ → MvPowerSeries σ K}
    (hF : ∀ x, constantCoeff (F x) = 0) (f : MvPowerSeries σ K) :
    rescale lam (f.subst F) = (rescale lam f).subst (scaledFam lam F) := by
  have h1 : HasSubst F := hasSubst_of_constantCoeff_zero hF
  have h2 : HasSubst (scaledFam lam F) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_scaledFam lam hF)
  rw [rescale_subst lam h1, subst_rescale lam h2]
  congr 1
  funext t
  rw [scaledFam, smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hlam t), map_one,
    one_mul]

/-- The scaled family of a composition is the composition of the scaled families. -/
theorem scaledFam_subst {lam : σ → K} (hlam : ∀ x, lam x ≠ 0) {F G : σ → MvPowerSeries σ K}
    (hG : ∀ x, constantCoeff (G x) = 0) (x : σ) :
    scaledFam lam (fun y ↦ (F y).subst G) x = (scaledFam lam F x).subst (scaledFam lam G) := by
  have h2 : HasSubst (scaledFam lam G) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_scaledFam lam hG)
  rw [scaledFam, scaledFam, rescale_subst_eq hlam hG, subst_mul h2, subst_C]

/-- Commuting families have commuting scaled families. -/
theorem scaledFam_comm {lam : σ → K} (hlam : ∀ x, lam x ≠ 0) {F G : σ → MvPowerSeries σ K}
    (hF : ∀ x, constantCoeff (F x) = 0) (hG : ∀ x, constantCoeff (G x) = 0)
    (hcomm : ∀ x, (F x).subst G = (G x).subst F) (x : σ) :
    (scaledFam lam F x).subst (scaledFam lam G) =
      (scaledFam lam G x).subst (scaledFam lam F) := by
  rw [← scaledFam_subst hlam hG, ← scaledFam_subst hlam hF]
  simp only [scaledFam, hcomm x]

end Field

end Tate.RescaleSubst
