import New.Colmez.WeilHilbert
import Lib.ClassField.Global.QuadraticHeckeFamily

/-!
# The Weil index of a binary form and the Hilbert symbol

For a number field `K`, a finite place `w` (dyadic places included), `a ∈ K^×` and `t ∈ K_w^×`,
with `(a, t)_w` the quadratic Hilbert symbol of the tree (`New.hilbertSymbol`, defined through the
local Artin map):

* `weilGauss_mul_eq_hilbertSymbol`:
  `weilGauss d t · weilGauss d (-t a) = (a, t)_w · |t|⁻¹ · weilGauss d 1 · weilGauss d (-a)`;
* `weilGauss_mul_smul`: the same with a scalar `s`:
  `weilGauss d (t s) · weilGauss d (-t s a) = (a, t)_w · |t|⁻¹ · weilGauss d s · weilGauss d (-s a)`;
* `weilGauss_mul_pair`: for `s₁, s₂ ∈ K^×`,
  `weilGauss d (t s₁) · weilGauss d (t s₂) = (-s₂/s₁, t)_w · |t|⁻¹ · weilGauss d s₁ · weilGauss d s₂`;
* `exists_quadChar_weilGauss`: hence there is a quadratic character `χ : K_w^× →* ℤˣ` with
  `weilGauss d (t s₁) · weilGauss d (t s₂) = χ(t) · |t|⁻¹ · weilGauss d s₁ · weilGauss d s₂`
  (no reference to an algebraic closure in the statement).

This is the fact that makes `t ↦ γ(t q) / γ(q)` a character for a quadratic form `q` of even
dimension: the scalars of the Weil representation of `SL₂(K_w)` on `S(V(K_w))`
(`r(m(t)) φ(x) = χ_V(t) |t|^{n/2} φ(t x)`; Yuan–Zhang §6.1, YZZ §2.1.3; Weil 1964, n° 25–28).

Proof: `(a, t)_w = 1` iff `t = x² - a z²` (`hilbertSymbol_eq_one_iff_exists_sq_sub_mul_sq`); on
such `t` the value is `+1` by isometry invariance (`weilGauss_norm_mul`); the symbol is
multiplicative in `t`, so the norms and one further class exhaust `K_w^×`, and on that class the
value is `-1` (`weilGauss_add_nonnorm`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

section

variable {K : Type} [Field K] [NumberField K] (w : FinPlace K)

/-- An element of `K^×` as a unit of `K_w`. -/
def locUnit (a : Kˣ) : (LocField w)ˣ := Units.map (algebraMap K (LocField w)).toMonoidHom a

lemma coe_locUnit (a : Kˣ) :
    ((locUnit w a : (LocField w)ˣ) : LocField w) = algebraMap K (LocField w) a.val := rfl

variable [Algebra K Ω]

lemma isNormOf_iff_hilbertSymbol (a : Kˣ) (t : (LocField w)ˣ) :
    IsNormOf K w (locUnit w a) t ↔ hilbertSymbol w a t = 1 := by
  rw [hilbertSymbol_eq_one_iff_exists_sq_sub_mul_sq]
  constructor
  · rintro ⟨x, z, h⟩
    exact ⟨x, z, h.symm⟩
  · rintro ⟨x, z, h⟩
    exact ⟨x, z, h.symm⟩

variable {w} in
/-- **The Weil index of `t (x² - a z²)` is the Hilbert symbol `(a, t)_w` times that of
`x² - a z²`** (stable Gauss integrals; every finite place). -/
theorem weilGauss_mul_eq_hilbertSymbol {d : (LocField w)ˣ} (hd : IsDualGen K w d) (a : Kˣ)
    (t : (LocField w)ˣ) :
    weilGauss K w d t * weilGauss K w d (-(t * locUnit w a)) =
      (((hilbertSymbol w a t : ℤˣ) : ℤ) : ℂ) * ((haarMod K w t)⁻¹ : ℝ) *
        (weilGauss K w d 1 * weilGauss K w d (-(locUnit w a))) := by
  have hm0 : ((haarMod K w t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (haarMod_pos K w t).ne'
  rcases Int.units_eq_one_or (hilbertSymbol w a t) with h | h
  · obtain ⟨x, z, hxz⟩ := (isNormOf_iff_hilbertSymbol w a t).2 h
    rw [h, weilGauss_norm_mul hd (locUnit w a) t x z hxz]
    push_cast
    ring
  · have ha : ¬ IsSquare ((locUnit w a : (LocField w)ˣ) : LocField w) := by
      intro hsq
      have h1 := hilbertSymbol_eq_one_of_isSquare_loc (v := w) (a := a) (b := t) hsq
      rw [h1] at h
      exact absurd h (by decide)
    have H2 : ∀ u₀ : (LocField w)ˣ, IsNormOf K w (locUnit w a) u₀ ∨
        IsNormOf K w (locUnit w a) (u₀ * t⁻¹) := by
      intro u₀
      rcases Int.units_eq_one_or (hilbertSymbol w a u₀) with h1 | h1
      · exact Or.inl ((isNormOf_iff_hilbertSymbol w a u₀).2 h1)
      · refine Or.inr ((isNormOf_iff_hilbertSymbol w a _).2 ?_)
        rw [hilbertSymbol_mul_right, hilbertSymbol_inv_right, h1, h]
        decide
    have h0 := weilGauss_add_nonnorm hd ha H2
    have h2 : weilGauss K w d t * weilGauss K w d (-(t * locUnit w a)) =
        -(((haarMod K w t : ℝ) : ℂ)⁻¹ *
          (weilGauss K w d 1 * weilGauss K w d (-(locUnit w a)))) := by
      apply mul_left_cancel₀ hm0
      rw [mul_neg, mul_inv_cancel_left₀ hm0]
      linear_combination h0
    rw [h, h2]
    push_cast
    ring

variable {w} in
/-- The same with a scalar: the function `t ↦ weilGauss d (t s) · weilGauss d (-t s a) · |t|` is
`(a, t)_w` times its value at `t = 1`. -/
theorem weilGauss_mul_smul {d : (LocField w)ˣ} (hd : IsDualGen K w d) (a : Kˣ)
    (s t : (LocField w)ˣ) :
    weilGauss K w d (t * s) * weilGauss K w d (-(t * s * locUnit w a)) =
      (((hilbertSymbol w a t : ℤˣ) : ℤ) : ℂ) * ((haarMod K w t)⁻¹ : ℝ) *
        (weilGauss K w d s * weilGauss K w d (-(s * locUnit w a))) := by
  have h1 := weilGauss_mul_eq_hilbertSymbol hd a (t * s)
  have h2 := weilGauss_mul_eq_hilbertSymbol hd a s
  rw [h1, h2, hilbertSymbol_mul_right, haarMod_mul]
  push_cast
  ring

variable {w} in
/-- **The Weil index of a scaled binary form `t ⟨s₁, s₂⟩`**, `s₁, s₂ ∈ K^×`. -/
theorem weilGauss_mul_pair {d : (LocField w)ˣ} (hd : IsDualGen K w d) (s₁ s₂ : Kˣ)
    (t : (LocField w)ˣ) :
    weilGauss K w d (t * locUnit w s₁) * weilGauss K w d (t * locUnit w s₂) =
      (((hilbertSymbol w (-(s₂ * s₁⁻¹)) t : ℤˣ) : ℤ) : ℂ) * ((haarMod K w t)⁻¹ : ℝ) *
        (weilGauss K w d (locUnit w s₁) * weilGauss K w d (locUnit w s₂)) := by
  have hs₁ : algebraMap K (LocField w) s₁.val ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact s₁.ne_zero
  have e (t : (LocField w)ˣ) :
      -(t * locUnit w s₁ * locUnit w (-(s₂ * s₁⁻¹))) = t * locUnit w s₂ := by
    ext
    simp only [Units.val_neg, Units.val_mul, coe_locUnit, Units.val_inv_eq_inv_val, map_neg,
      map_mul, map_inv₀]
    field_simp
  have h := weilGauss_mul_smul hd (-(s₂ * s₁⁻¹)) (locUnit w s₁) t
  rw [e t] at h
  have e1 := e 1
  rw [one_mul, one_mul] at e1
  rw [e1] at h
  exact h

end

/-- **The quadratic character of a binary form**: for `s₁, s₂ ∈ K^×` and a finite place `w` there
is a character `χ : K_w^× →* ℤˣ` with
`weilGauss d (t s₁) · weilGauss d (t s₂) = χ(t) · |t|⁻¹ · weilGauss d s₁ · weilGauss d s₂`
for every generator `d` of the dual lattice and every `t`. -/
theorem exists_quadChar_weilGauss {K : Type} [Field K] [NumberField K] (w : FinPlace K)
    (s₁ s₂ : Kˣ) :
    ∃ χ : (LocField w)ˣ →* ℤˣ, ∀ (d : (LocField w)ˣ), IsDualGen K w d → ∀ t : (LocField w)ˣ,
      weilGauss K w d (t * locUnit w s₁) * weilGauss K w d (t * locUnit w s₂) =
        (((χ t : ℤˣ) : ℤ) : ℂ) * ((haarMod K w t)⁻¹ : ℝ) *
          (weilGauss K w d (locUnit w s₁) * weilGauss K w d (locUnit w s₂)) := by
  let : Algebra K Ω := (Ω.fieldEmb K).toAlgebra
  exact ⟨MonoidHom.mk' (fun t ↦ hilbertSymbol w (-(s₂ * s₁⁻¹)) t)
    (hilbertSymbol_mul_right w (-(s₂ * s₁⁻¹))), fun d hd t ↦ weilGauss_mul_pair hd s₁ s₂ t⟩

end ERH.Colmez
