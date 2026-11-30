import New.LiteratureInputs.DyadicUnitStatement
import New.LiteratureInputs.DyadicLValueDictionary
import New.LiteratureInputs.DyadicLiterature

/-! # Literal dyadic units give the original coefficient divisor on their prime orbit
The L-value equality is proved by the all-character dictionary, not an added
hypothesis. The original theta coefficients, unit and prime are retained.
-/

noncomputable section
open scoped Classical
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace ERH.LiteratureInputs
private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    [HasUnitSubStar E] (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local instance : Algebra F H := layerBaseAlgebra b
local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b
local instance : Finite Q := (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
  (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype Q := Fintype.ofFinite _

/-- Exact original coefficient divisor on the complete-split prime orbit,
from the actual DKSW unit statement and the proved analytic dictionary. -/
theorem exists_unit_with_original_orbit_coefficients
    (hUnit : ERHLiteratureInputs.DKSWDyadicUnits E b)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol 2 E η)
    {q : FinPlace F} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    (hqchar : ∀ r : ℕ, r.Prime → (r : 𝓞 F) ∈ q.asIdeal → Module.finrank ℚ F + 1 < r)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (z t))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z t - (q.q : ℂ) * z (t * q₀⁻¹))
    (p : FinPlace F) (hp : (2 : 𝓞 F) ∉ p.asIdeal) (hpq : p ≠ q)
    (P : FinPlace H) (hP : P.below F = p)
    (hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1) :
    ∃ u : Hˣ,
      (∀ w : FinPlace H, w.below F ≠ p → w.valuation H (u : H) = 1) ∧
      (∀ g : Q, -(((layerQuotientRestriction 2 E b g) • P).valuation H (u : H)).log =
        θ (layerPlusEmb 2 E b g)⁻¹) := by
  have hq : (2 : 𝓞 F) ∉ q.asIdeal := by
    intro h
    have hzq := hη.apply_of_dvd q h
    rw [← hq₂] at hzq
    exact Units.ne_zero q₀.2 hzq
  obtain ⟨u, hoff, -, hread, -⟩ := hUnit inferInstance q hq hqchar p hp hpq P hP hsplit
  let S := (finite_natCast_mem (K := F) 2).toFinset
  have hS (v : FinPlace F) : v ∈ S ↔ η v.asIdeal = 0 := by
    rw [Set.Finite.mem_toFinset]
    exact (hη.apply_eq_zero_iff_mem v).symm
  let : CommGroup Q := { (inferInstance : Group Q) with
    mul_comm := fun a c ↦ IsMulCommutative.is_comm.comm a c }
  have heq := eq_of_character_sums
    (fun g : Q ↦ ((-(((layerQuotientRestriction 2 E b g⁻¹) • P).valuation H
      (u : H)).log : ℤ) : ℂ))
    (fun g : Q ↦ (θ (layerPlusEmb 2 E b g) : ℂ))
    (fun χ ↦ (hread χ).trans
      (dyadic_theta_all_complex_readings b hη S hS hq₁ hq₂ hz hθ χ).symm)
  refine ⟨u, hoff, fun g ↦ ?_⟩
  have hg := congrFun heq g⁻¹
  simpa only [inv_inv, map_inv] using (Int.cast_inj.mp hg)
end ERH.LiteratureInputs
