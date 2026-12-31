
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.LaurentModel
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.Gauss


/-! The tame quadratic character on the Laurent series field over the three-element field. -/

noncomputable section
open HahnSeries
open scoped Classical

namespace LFInfra.TateFourier.LaurentThree

abbrev K := LaurentSeries (ZMod 3)

theorem trichotomy : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 := by decide

theorem minus_ne_one : (-1 : ZMod 3) ≠ 1 := by decide

/-- The unique nontrivial multiplicative character of the residue field. -/
def sign : ZMod 3 →*₀ ℂ where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    rcases trichotomy x with rfl | rfl | rfl <;>
      rcases trichotomy y with rfl | rfl | rfl <;> simp [minus_ne_one]

/-- The tame lift, trivial on the chosen uniformizer. -/
def χ : K →*₀ ℂ where
  toFun x := sign x.leadingCoeff
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by rw [leadingCoeff_mul, map_mul]

theorem chi_inv (x : K) : (χ x)⁻¹ = χ x := by
  change (sign x.leadingCoeff)⁻¹ = sign x.leadingCoeff
  rcases trichotomy x.leadingCoeff with h | h | h <;> simp [h, sign, minus_ne_one]

theorem chi_neg_one : χ (-1) = -1 := by
  change sign ((-1 : K).leadingCoeff) = -1
  rw [leadingCoeff_neg, leadingCoeff_one]
  simp [sign, minus_ne_one]

theorem chi_t : χ (single 1 1) = 1 := by
  change sign ((single 1 1 : K).leadingCoeff) = 1
  rw [leadingCoeff_of_single, map_one]

def R : Finset K := {1, -1}

theorem one_ne_minus : (1 : K) ≠ -1 := by
  intro h
  have he := congrArg HahnSeries.leadingCoeff h.symm
  exact minus_ne_one (by simpa only [leadingCoeff_neg, leadingCoeff_one] using he)

def ζ : ℂ := ZMod.stdAddChar (1 : ZMod 3)

def g : ℂ := ζ - ζ⁻¹

theorem zeta_ne_one : ζ ≠ 1 := by
  intro he
  exact one_ne_zero (ZMod.injective_stdAddChar (he.trans (ZMod.stdAddChar.map_zero_eq_one.symm)))

theorem zeta_square : ζ ^ 2 = ζ⁻¹ := by
  unfold ζ
  rw [pow_two, ← AddChar.map_add_eq_mul, show (1 : ZMod 3) + 1 = -1 by decide,
    AddChar.map_neg_eq_inv]

theorem zeta_cube : ζ ^ 3 = 1 := by
  unfold ζ
  rw [pow_succ, pow_two, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    show (1 : ZMod 3) + 1 + 1 = 0 by decide, AddChar.map_zero_eq_one]

/-- In particular the squared modulus is three and the phase is imaginary. -/
theorem g_sq : g ^ 2 = -3 := by
  have h : ζ ^ 2 + ζ + 1 = 0 := by
    apply (mul_eq_zero.mp (show (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 by
      rw [show (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 by ring, zeta_cube, sub_self])).resolve_left
    exact sub_ne_zero.mpr zeta_ne_one
  unfold g
  rw [← zeta_square, show (ζ - ζ ^ 2) ^ 2 = (ζ ^ 2 + ζ + 1) * (ζ ^ 2 - 3 * ζ + 2)
      + (ζ ^ 2 + ζ + 1) - 3 by ring, h, zero_mul, add_zero, zero_sub]

open scoped Laurent

abbrev fieldData := Laurent.datum 3

theorem chi_uniformizer : χ fieldData.p = 1 := chi_t

theorem coeff_unit {x : K} (hx : x ∈ fieldData.U) : x.leadingCoeff = x.coeff 0 := by
  rw [leadingCoeff_eq, show x.order = 0 from (fieldData.unit_iff.mp hx).2]

/-- On the integral ball, vanishing constant coefficient characterizes its maximal ideal. -/
theorem mem_maximal {x : K} (hx : x ∈ fieldData.B 0) : x ∈ fieldData.B 1 ↔ x.coeff 0 = 0 := by
  rw [Laurent.mem_ball]
  refine ⟨fun h => h 0 (by decide), fun h i hi => ?_⟩
  rcases le_iff_eq_or_lt.mp (show i ≤ 0 by omega) with rfl | hi'
  · exact h
  · exact Laurent.mem_ball.mp hx i hi'

theorem same_class {x y : K} (hx : x ∈ fieldData.U) (hy : y ∈ fieldData.U) :
    x - y ∈ fieldData.B 1 ↔ x.leadingCoeff = y.leadingCoeff := by
  rw [mem_maximal ((fieldData.B 0).sub_mem hx.1 hy.1), coeff_sub, sub_eq_zero,
    coeff_unit hx, coeff_unit hy]

theorem minus_unit : (-1 : K) ∈ fieldData.U :=
  fieldData.unit_iff.mpr ⟨neg_ne_zero.mpr one_ne_zero, by
    change (-1 : K).order = 0
    rw [order_neg, order_one]⟩

theorem primitive : Primitive fieldData.B fieldData.U χ 1 := by
  refine ⟨le_rfl, ?_, -1, minus_unit, ?_, ?_⟩
  · intro x hx y hy hxy
    exact congrArg sign ((same_class hx hy).mp hxy)
  · rw [sub_self]
    exact (fieldData.B 0).sub_mem minus_unit.1 fieldData.one_unit.1
  · rw [chi_neg_one]
    norm_num

theorem residues : Residues fieldData.B fieldData.U 1 R := by
  have hr (x : K) : x ∈ R ↔ x = 1 ∨ x = -1 := by simp [R]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases (hr a).mp ha with rfl | rfl
    · exact fieldData.one_unit
    · exact minus_unit
  · intro x hx
    rcases trichotomy x.leadingCoeff with h0 | h | h
    · exact ((fieldData.unit_iff.mp hx).1 (leadingCoeff_eq_zero.mp h0)).elim
    · exact ⟨1, (hr 1).mpr (.inl rfl), (same_class hx fieldData.one_unit).mpr
        (h.trans leadingCoeff_one.symm)⟩
    · refine ⟨-1, (hr _).mpr (.inr rfl), (same_class hx minus_unit).mpr ?_⟩
      rw [leadingCoeff_neg, leadingCoeff_one, h]
  · intro a ha b hb hab
    rcases (hr a).mp ha with rfl | rfl <;> rcases (hr b).mp hb with rfl | rfl
    · rfl
    · have h := (same_class fieldData.one_unit minus_unit).mp hab
      rw [leadingCoeff_neg, leadingCoeff_one] at h
      exact (minus_ne_one h.symm).elim
    · have h := (same_class minus_unit fieldData.one_unit).mp hab
      rw [leadingCoeff_neg, leadingCoeff_one] at h
      exact (minus_ne_one h).elim
    · rfl

theorem gauss_residue (ψ : AddChar K ℂ)
    (hψ : ∀ x : K, ψ x = ZMod.stdAddChar (x.coeff (-1))) :
    gauss R χ ψ ((single 1 1 : K) ^ (-1 : ℤ)) = g := by
  have hp : ψ ((single 1 1 : K) ^ (-1 : ℤ)) = ζ := by
    rw [hψ, zpow_neg, zpow_one, inv_single, inv_one, coeff_single, ite_eq_left rfl]
    rfl
  rw [gauss, R, Finset.sum_insert (by simpa using one_ne_minus), Finset.sum_singleton,
    one_mul, neg_one_mul, AddChar.map_neg_eq_inv, hp, map_one, chi_neg_one, inv_one, one_mul,
    inv_neg, inv_one, neg_one_mul, ← sub_eq_add_neg]
  rfl

/-- Actual conductor-one Gauss sum in the three-element Laurent field. -/
theorem gauss_eq : gauss R χ fieldData.ψ (fieldData.p ^ (-1 : ℤ)) = g :=
  gauss_residue fieldData.ψ (fun x => Laurent.psi_apply x)

end LFInfra.TateFourier.LaurentThree
