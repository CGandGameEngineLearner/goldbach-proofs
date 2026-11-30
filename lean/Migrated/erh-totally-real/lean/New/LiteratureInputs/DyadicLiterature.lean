import New.Congruences.FirstOrder.RayClassIndicator
import New.Congruences.FirstOrder.RitterWeissLayerGroup

/-!
# The character-to-divisor step in DKSW Theorem 1.1

Source: Dasgupta–Kakde–Silliman–Wang, arXiv:2310.16399v1, Theorem 1.1,
printed page 4, equation (3). This file proves Fourier inversion for that
characterwise valuation conclusion on the ACTUAL cyclotomic layer.

It introduces no literature axiom. The common character readings still have to
be identified with the paper's smoothed/depleted Artin L-values, and the field,
splitting and smoothing hypotheses still have to be supplied. In particular,
this lemma alone does not prove `LayerUnitSpecialization`.
-/

noncomputable section
open scoped Classical
open New NumberField New.OddPart New.OddPart.RitterWeiss.Tate

namespace ERH.LiteratureInputs

/-- All finite character readings determine every coefficient, with no loss at two. -/
theorem eq_of_character_sums {Q : Type*} [CommGroup Q] [Fintype Q]
    (f g : Q → ℂ)
    (h : ∀ χ : Q →* ℂˣ, ∑ t, (χ t : ℂ) * f t = ∑ t, (χ t : ℂ) * g t) :
    f = g := by
  let : Finite (Q →* ℂˣ) := finite_monoidHom_units_complex Q
  let : Fintype (Q →* ℂˣ) := Fintype.ofFinite _
  have inversion (a : Q → ℂ) (x : Q) :
      ∑ χ : Q →* ℂˣ, (χ x⁻¹ : ℂ) * ∑ t, (χ t : ℂ) * a t =
        (Nat.card Q : ℂ) * a x := by
    have ht (χ : Q →* ℂˣ) (t : Q) :
        (χ x⁻¹ : ℂ) * ((χ t : ℂ) * a t) = (χ (x⁻¹ * t) : ℂ) * a t := by
      rw [map_mul, Units.val_mul, mul_assoc]
    simp_rw [Finset.mul_sum, ht]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_monoidHom_apply]
    have he (t : Q) : x⁻¹ * t = 1 ↔ t = x := by
      constructor
      · intro hxt
        have hh := congrArg (fun a : Q ↦ x * a) hxt
        simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using hh
      · rintro rfl
        exact inv_mul_cancel _
    simp_rw [he]
    simp
  funext x
  have hsum := congrArg (fun a : (Q →* ℂˣ) → ℂ ↦
    ∑ χ, (χ x⁻¹ : ℂ) * a χ) (funext h)
  rw [inversion, inversion] at hsum
  have hcard : (Nat.card Q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Q)).ne'
  exact mul_left_cancel₀ hcard hsum

section Layer
variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ)
local instance : Algebra (maximalRealSubfield E) (layerField ℓ E b) := layerBaseAlgebra b
local notation "H" => layerField ℓ E b
local notation "Q" => layerLabelSubgroup (ℓ := ℓ) (E := E) b

/-- Exact coefficient conclusion of the paper's characterwise valuation identity.
The character parameter is transported through the proved `layerLabelEquiv`.
The inverse on the prime in equation (3) becomes the inverse on the label in
the coefficient-wise divisor. Both the original unit and prime are retained. -/
theorem layer_divisor_coeff_of_character_readings
    (P : FinPlace H) (u : Hˣ)
    (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ)
    (h : ∀ χ : Q →* ℂˣ,
      ∑ t : Q, (χ t : ℂ) *
        (-(((layerLabelEquiv (ℓ := ℓ) (E := E) b).symm t⁻¹ • P).valuation H (u : H)).log : ℤ) =
      ∑ t : Q, (χ t : ℂ) * (θ t.val : ℂ))
    (t : Q) :
    -(((layerLabelEquiv (ℓ := ℓ) (E := E) b).symm t • P).valuation H (u : H)).log =
      θ t.val⁻¹ := by
  have heq := eq_of_character_sums
    (fun t : Q ↦ ((-(((layerLabelEquiv (ℓ := ℓ) (E := E) b).symm t⁻¹ • P).valuation H
      (u : H)).log : ℤ) : ℂ))
    (fun t : Q ↦ (θ t.val : ℂ)) h
  have ht := congrFun heq t⁻¹
  simpa using (Int.cast_inj.mp ht)
end Layer
end ERH.LiteratureInputs
