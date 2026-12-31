import Conjectures.LanglandsBridges.Assembly.PlacesArithmetic
noncomputable section
open IsDedekindDomain Filter
namespace DanusWeil.Places
variable (F : Type) [Field F]

theorem extend_place (V : ValuationSubring F) :
    ∃ A : ValuationSubring (AlgebraicClosure F), ∀ x : F,
      algebraMap F (AlgebraicClosure F) x ∈ A ↔ x ∈ V := by
  let : IsLocalRing V.toSubring := inferInstanceAs (IsLocalRing V)
  let f := (algebraMap F (AlgebraicClosure F)).comp V.toSubring.subtype
  obtain ⟨A,h,hl⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, fun x => ⟨fun hx => ?_,fun hx => h ⟨x,hx⟩⟩⟩
  by_contra hn
  have hx0 : x ≠ 0 := by intro e;exact hn (e.symm ▸ V.zero_mem)
  let y : V.toSubring := ⟨x⁻¹,(V.mem_or_inv_mem x).resolve_left hn⟩
  let g := f.codRestrict A.toSubring h
  have hu : IsUnit (g y) := by
    refine isUnit_iff_exists_inv.mpr ⟨(⟨algebraMap F (AlgebraicClosure F) x,hx⟩ : A.toSubring),?_⟩
    apply Subtype.ext
    change algebraMap F (AlgebraicClosure F) x⁻¹ * algebraMap F (AlgebraicClosure F) x = 1
    rw [← map_mul,inv_mul_cancel₀ hx0,map_one]
  obtain ⟨z,hz⟩ := (isUnit_map_iff g y).mp hu |>.exists_right_inv
  have hzx : x⁻¹ * (z : F) = 1 := congrArg Subtype.val hz
  have he : (z : F) = x := by
    have e := congrArg (x * ·) hzx
    rwa [← mul_assoc,mul_inv_cancel₀ hx0,one_mul,mul_one] at e
  exact hn (he ▸ z.property)

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
def above (i : HeightOneSpectrum R) :=
  (extend_place F (i.valuation F).valuationSubring).choose

theorem finite_poles (x : F) :
    ∀ᶠ i in cofinite, (above F R i).valuation (algebraMap F _ x) ≤ 1 := by
  have h : ∀ᶠ i : HeightOneSpectrum R in cofinite, ¬ 1 < i.valuation F x := by
    simpa [Filter.eventually_cofinite, HeightOneSpectrum.Support] using
      HeightOneSpectrum.Support.finite R x
  filter_upwards [h] with i hi
  rw [ValuationSubring.valuation_le_one_iff]
  exact (Classical.choose_spec (extend_place F (i.valuation F).valuationSubring) x).mpr
    ((i.valuation F).mem_valuationSubring_iff x |>.mpr (not_lt.mp hi))
#print axioms finite_poles
end DanusWeil.Places
