import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeField
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexCharts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelResidue
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBezout
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBase

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 2: Place Valuation Rings and Classification of Valuations on `QfFuncField F`

Constructs for any field `F` of characteristic `0` (or with `(13 : F) ≠ 0`):
1. `placeVal v : Valuation (QfFuncField F) (WithZero (Multiplicative ℤ))` and its valuation
   subring `placeValRing v : ValuationSubring (QfFuncField F)`.
2. `exists_uniformizer_place v`, `IsDiscreteValuationRing (placeValRing v)`, and the exact
   residue-field degree `Module.finrank F (placeValRing v ⧸ maximalIdeal) = placeDeg v`.
3. Complete classification of discrete valuations on `QfFuncField F` trivial on `F`:
   `exists_unique_place_of_val`: every nontrivial `ℤ`-valuation on `(QfFuncField F)ˣ` trivial
   on `Fˣ` equals `e • ordAt v` for a unique `v : Place F` and unique `e : ℕ` with `0 < e`.
4. Exact uniqueness lemma `place_eq_of_ordAt_mul_eq` and `exists_func_ordAt_one_avoid`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-! ## Section 1: `placeVal`, `placeValRing`, DVR Structure, and Residue Field Degree -/

/-- Exact uniformizer at any place `v : Place F` (`ordAt v π = 1`). -/
theorem exists_uniformizer_place {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) : ∃ π : (QfFuncField F)ˣ, ordAt v π = 1 := by
  cases v with
  | inl w =>
    obtain ⟨π, hπ_ne, hπ_ord⟩ := exists_uniformizer_fin w
    exact ⟨Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
      (fun h0 => hπ_ne (affToFuncField_injective F (by rwa [map_zero]))), hπ_ord⟩
  | inr p =>
    have hY_ne : affYK F ≠ 0 := by
      intro h0
      have haff : affY F = 0 := affToFuncField_injective F (by rwa [map_zero])
      have hQ : qfPoly (1 : F) 1 1 = 0 := by unfold qfPoly; ring
      have h1 := congrArg (evAffPt (1 : F) 1 hQ) haff
      rw [evAffPt_affY, map_zero] at h1
      exact one_ne_zero h1
    refine ⟨(Units.mk0 (affYK F) hY_ne)⁻¹, ?_⟩
    rw [ordAt_inv]
    have hmap : infEmb F p (affYK F) = laurentTInv F := by
      change infEmb F p (affToFuncField F (AdjoinRoot.of (qfPolyY F) Polynomial.X)) = _
      rw [affToFuncField_of, infEmb_of, ratFuncToLaurent_algebraMap]
      simp [polyToLaurentInfty]
    change -((infEmb F p (affYK F)).order) = 1
    rw [hmap, laurentTInv, HahnSeries.order_single (a := (-1 : ℤ)) (r := (1 : F)) one_ne_zero]
    ring

/-- The normalized multiplicative valuation `v : QfFuncField F → WithZero (Multiplicative ℤ)`
at any place `v : Place F` (`placeVal v x = exp (-ordAt v x)` for `x ≠ 0`). -/
noncomputable def placeVal {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) :
    Valuation (QfFuncField F) (WithZero (Multiplicative ℤ)) where
  toFun x := if hx : x = 0 then 0 else WithZero.exp (-ordAt v (Units.mk0 x hx))
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ↓reduceDIte]
    have h1 : Units.mk0 (1 : QfFuncField F) one_ne_zero = 1 := by ext; rfl
    rw [h1, ordAt_one, neg_zero]
    rfl
  map_mul' x y := by
    by_cases hx : x = 0
    · subst hx; simp
    · by_cases hy : y = 0
      · subst hy; simp
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceDIte]
        have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by ext; rfl
        rw [hu, ordAt_mul, neg_add, WithZero.exp_add]
  map_add_le_max' x y := by
    by_cases hx : x = 0
    · subst hx; simp
    · by_cases hy : y = 0
      · subst hy; simp
      · by_cases hxy : x + y = 0
        · simp [hxy]
        · simp only [hx, hy, hxy, ↓reduceDIte]
          have hge := ordAt_add_ge v hx hy hxy
          rcases le_total (ordAt v (Units.mk0 x hx)) (ordAt v (Units.mk0 y hy)) with hle | hle
          · rw [min_eq_left hle] at hge
            refine le_max_of_le_left ?_
            rw [WithZero.exp_le_exp]; omega
          · rw [min_eq_right hle] at hge
            refine le_max_of_le_right ?_
            rw [WithZero.exp_le_exp]; omega

theorem placeVal_apply_ne_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) {x : QfFuncField F} (hx : x ≠ 0) :
    placeVal v x = WithZero.exp (-ordAt v (Units.mk0 x hx)) := by
  simp [placeVal, hx]

theorem placeVal_le_one_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) {x : QfFuncField F} (hx : x ≠ 0) :
    placeVal v x ≤ 1 ↔ 0 ≤ ordAt v (Units.mk0 x hx) := by
  rw [placeVal_apply_ne_zero v hx, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem placeVal_lt_one_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) {x : QfFuncField F} (hx : x ≠ 0) :
    placeVal v x < 1 ↔ 0 < ordAt v (Units.mk0 x hx) := by
  rw [placeVal_apply_ne_zero v hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem placeVal_eq_one_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) {x : QfFuncField F} (hx : x ≠ 0) :
    placeVal v x = 1 ↔ ordAt v (Units.mk0 x hx) = 0 := by
  rw [placeVal_apply_ne_zero v hx, ← WithZero.exp_zero, WithZero.exp_inj]
  omega

/-- Valuation subring `O_v ⊂ QfFuncField F` of a place `v : Place F`. -/
noncomputable def placeValRing {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) :
    ValuationSubring (QfFuncField F) :=
  (placeVal v).valuationSubring

theorem mem_placeValRing_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) {x : QfFuncField F} (hx : x ≠ 0) :
    x ∈ placeValRing v ↔ 0 ≤ ordAt v (Units.mk0 x hx) :=
  placeVal_le_one_iff v hx

theorem mem_placeValRing_algebraMap_base {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (c : F) : algebraMap F (QfFuncField F) c ∈ placeValRing v := by
  by_cases hc : c = 0
  · subst hc; rw [map_zero]; exact (placeValRing v).zero_mem
  · have hne : algebraMap F (QfFuncField F) c ≠ 0 := fun h0 =>
      hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
    rw [mem_placeValRing_iff v hne, ordAt_const v hc]

/-- `F`-algebra structure on `placeValRing v`. -/
noncomputable instance instAlgebraBasePlaceValRing {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) : Algebra F (placeValRing v) :=
  ((algebraMap F (QfFuncField F)).codRestrict (placeValRing v).toSubring
    (mem_placeValRing_algebraMap_base v)).toAlgebra

instance instScalarTowerBasePlaceValRing {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) : IsScalarTower F (placeValRing v) (QfFuncField F) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `placeValRing v` is a discrete valuation ring for every place `v : Place F`. -/
instance instIsDiscreteValuationRingPlaceValRing {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) : IsDiscreteValuationRing (placeValRing v) := by
  obtain ⟨π, hπ_ord⟩ := exists_uniformizer_place v
  have hπ_mem : π.val ∈ placeValRing v :=
    (mem_placeValRing_iff v π.ne_zero).mpr (by
      have hu : Units.mk0 π.val π.ne_zero = π := by ext; rfl
      rw [hu, hπ_ord]; omega)
  let πR : placeValRing v := ⟨π.val, hπ_mem⟩
  have hπR_ne : πR ≠ 0 := fun h0 => π.ne_zero (congrArg Subtype.val h0)
  have hisUnit_iff : ∀ x : placeValRing v, IsUnit x ↔
      ∃ hx : x.val ≠ 0, ordAt v (Units.mk0 x.val hx) = 0 := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have hx : (u : placeValRing v).val ≠ 0 := fun h0 =>
        u.ne_zero (Subtype.ext h0)
      have hxinv : ((↑u⁻¹ : placeValRing v) : QfFuncField F) ≠ 0 := fun h0 =>
        u⁻¹.ne_zero (Subtype.ext h0)
      have h1 : 0 ≤ ordAt v (Units.mk0 _ hx) := (mem_placeValRing_iff v hx).mp u.1.2
      have h2 : 0 ≤ ordAt v (Units.mk0 _ hxinv) := (mem_placeValRing_iff v hxinv).mp (↑u⁻¹ : placeValRing v).2
      have hmul : Units.mk0 _ hx * Units.mk0 _ hxinv = 1 := by
        ext; exact congrArg Subtype.val u.val_inv
      have hadd := ordAt_mul v (Units.mk0 _ hx) (Units.mk0 _ hxinv)
      rw [hmul, ordAt_one] at hadd
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, hord⟩
      have hinv_mem : x.val⁻¹ ∈ placeValRing v :=
        (mem_placeValRing_iff v (inv_ne_zero hx)).mpr (by
          have hu : Units.mk0 x.val⁻¹ (inv_ne_zero hx) = (Units.mk0 x.val hx)⁻¹ := by ext; rfl
          rw [hu, ordAt_inv, hord]; omega)
      refine isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹, hinv_mem⟩, Subtype.ext ?_⟩
      exact mul_inv_cancel₀ hx
  have hπR_irr : Irreducible πR := by
    refine ⟨?_, ?_⟩
    · rw [hisUnit_iff]
      rintro ⟨hx, hord⟩
      have hu : Units.mk0 π.val hx = π := by ext; rfl
      rw [hu, hπ_ord] at hord; omega
    · intro a b hab
      have ha0 : a.val ≠ 0 := fun h0 => by
        have h : π.val = a.val * b.val := congrArg Subtype.val hab
        rw [h0, zero_mul] at h; exact π.ne_zero h
      have hb0 : b.val ≠ 0 := fun h0 => by
        have h : π.val = a.val * b.val := congrArg Subtype.val hab
        rw [h0, mul_zero] at h; exact π.ne_zero h
      have ha_nn : 0 ≤ ordAt v (Units.mk0 a.val ha0) := (mem_placeValRing_iff v ha0).mp a.2
      have hb_nn : 0 ≤ ordAt v (Units.mk0 b.val hb0) := (mem_placeValRing_iff v hb0).mp b.2
      have hmul : Units.mk0 a.val ha0 * Units.mk0 b.val hb0 = π := by
        ext; exact (congrArg Subtype.val hab).symm
      have hadd : ordAt v (Units.mk0 a.val ha0) + ordAt v (Units.mk0 b.val hb0) = 1 := by
        rw [← ordAt_mul, hmul, hπ_ord]
      by_cases ha_eq : ordAt v (Units.mk0 a.val ha0) = 0
      · left; exact (hisUnit_iff a).mpr ⟨ha0, ha_eq⟩
      · right; exact (hisUnit_iff b).mpr ⟨hb0, by omega⟩
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨πR, hπR_irr, ?_⟩
  intro x hx
  have hx0 : x.val ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hx_nn : 0 ≤ ordAt v (Units.mk0 x.val hx0) := (mem_placeValRing_iff v hx0).mp x.2
  let n : ℕ := (ordAt v (Units.mk0 x.val hx0)).toNat
  have hn : (n : ℤ) = ordAt v (Units.mk0 x.val hx0) := Int.toNat_of_nonneg hx_nn
  let uK : QfFuncField F := x.val / π.val ^ n
  have huK0 : uK ≠ 0 := div_ne_zero hx0 (pow_ne_zero n π.ne_zero)
  have huK_ord : ordAt v (Units.mk0 uK huK0) = 0 := by
    have hu : Units.mk0 uK huK0 = Units.mk0 x.val hx0 / π ^ n := by ext; simp [uK]
    rw [hu, ordAt_div, ordAt_pow, hπ_ord, mul_one, hn, sub_self]
  have huR_mem : uK ∈ placeValRing v := (mem_placeValRing_iff v huK0).mpr (by omega)
  let uR : placeValRing v := ⟨uK, huR_mem⟩
  have huR_unit : IsUnit uR := (hisUnit_iff uR).mpr ⟨huK0, huK_ord⟩
  rcases huR_unit with ⟨u, hu⟩
  refine ⟨n, u, Subtype.ext ?_⟩
  change π.val ^ n * (u : placeValRing v).val = x.val
  rw [hu]
  exact mul_div_cancel₀ x.val (pow_ne_zero n π.ne_zero)

theorem mem_maximalIdeal_placeValRing_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (x : placeValRing v) :
    x ∈ IsLocalRing.maximalIdeal (placeValRing v) ↔
      x.val = 0 ∨ ∃ hx : x.val ≠ 0, 0 < ordAt v (Units.mk0 x.val hx) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  by_cases hx : x.val = 0
  · simp only [hx, true_or, iff_true]
    intro hu
    exact hu.ne_zero (Subtype.ext hx)
  · simp only [hx, false_or]
    have hx_nn : 0 ≤ ordAt v (Units.mk0 x.val hx) := (mem_placeValRing_iff v hx).mp x.2
    constructor
    · intro hnu
      refine ⟨hx, ?_⟩
      by_contra hle
      push Not at hle
      have h0 : ordAt v (Units.mk0 x.val hx) = 0 := by omega
      have hinv : x.val⁻¹ ∈ placeValRing v :=
        (mem_placeValRing_iff v (inv_ne_zero hx)).mpr (by
          have hu : Units.mk0 x.val⁻¹ (inv_ne_zero hx) = (Units.mk0 x.val hx)⁻¹ := by ext; rfl
          rw [hu, ordAt_inv, h0]; omega)
      exact hnu (isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩)
    · rintro ⟨_, hpos⟩ ⟨u, hu⟩
      have h1 : x.val * ((↑u⁻¹ : placeValRing v) : QfFuncField F) = 1 := by
        have := congrArg Subtype.val u.val_inv; rwa [hu] at this
      have hinv0 : ((↑u⁻¹ : placeValRing v) : QfFuncField F) ≠ 0 := fun h0 => one_ne_zero (by rw [← h1, h0, mul_zero])
      have hinv_nn : 0 ≤ ordAt v (Units.mk0 _ hinv0) := (mem_placeValRing_iff v hinv0).mp (↑u⁻¹ : placeValRing v).2
      have hmul : Units.mk0 x.val hx * Units.mk0 _ hinv0 = 1 := by ext; exact h1
      have hadd := ordAt_mul v (Units.mk0 x.val hx) (Units.mk0 _ hinv0)
      rw [hmul, ordAt_one] at hadd
      omega

/-- Exact multiplicity of the maximal ideal in a principal ideal of `placeValRing v` equals `ordAt v`. -/
theorem multiplicity_maximalIdeal_placeValRing {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (x : placeValRing v) (hx : x.val ≠ 0) :
    (multiplicity (IsLocalRing.maximalIdeal (placeValRing v))
      (Ideal.span ({x} : Set (placeValRing v))) : ℤ) =
      ordAt v (Units.mk0 x.val hx) := by
  obtain ⟨π, hπ_ord⟩ := exists_uniformizer_place v
  have hπ_mem : π.val ∈ placeValRing v :=
    (mem_placeValRing_iff v π.ne_zero).mpr (by
      have hu : Units.mk0 π.val π.ne_zero = π := by ext; rfl
      rw [hu, hπ_ord]; omega)
  let πR : placeValRing v := ⟨π.val, hπ_mem⟩
  have hmax : IsLocalRing.maximalIdeal (placeValRing v) = Ideal.span ({πR} : Set (placeValRing v)) := by
    apply le_antisymm
    · intro y hy
      by_cases hy0 : y.val = 0
      · have : y = 0 := Subtype.ext hy0; rw [this]; exact Ideal.zero_mem _
      · have hy_pos : 0 < ordAt v (Units.mk0 y.val hy0) := by
          rcases (mem_maximalIdeal_placeValRing_iff v y).mp hy with h0 | ⟨_, hp⟩
          · exact absurd h0 hy0
          · exact hp
        have hq0 : y.val / π.val ≠ 0 := div_ne_zero hy0 π.ne_zero
        have hq_mem : y.val / π.val ∈ placeValRing v :=
          (mem_placeValRing_iff v hq0).mpr (by
            have hu : Units.mk0 (y.val / π.val) hq0 = Units.mk0 y.val hy0 / π := by ext; simp
            rw [hu, ordAt_div, hπ_ord]; omega)
        rw [Ideal.mem_span_singleton]
        refine ⟨⟨y.val / π.val, hq_mem⟩, Subtype.ext ?_⟩
        exact (mul_div_cancel₀ y.val π.ne_zero).symm
    · rw [Ideal.span_singleton_le_iff_mem, mem_maximalIdeal_placeValRing_iff]
      right; refine ⟨π.ne_zero, ?_⟩
      have hu : Units.mk0 π.val π.ne_zero = π := by ext; rfl
      rw [hu, hπ_ord]; omega
  have hx_nn : 0 ≤ ordAt v (Units.mk0 x.val hx) := (mem_placeValRing_iff v hx).mp x.2
  let n : ℕ := (ordAt v (Units.mk0 x.val hx)).toNat
  have hn : (n : ℤ) = ordAt v (Units.mk0 x.val hx) := Int.toNat_of_nonneg hx_nn
  have hspan_eq : Ideal.span ({x} : Set (placeValRing v)) =
      (IsLocalRing.maximalIdeal (placeValRing v)) ^ n := by
    rw [hmax, Ideal.span_singleton_pow]
    have hu0 : x.val / π.val ^ n ≠ 0 := div_ne_zero hx (pow_ne_zero n π.ne_zero)
    have hu_ord : ordAt v (Units.mk0 (x.val / π.val ^ n) hu0) = 0 := by
      have hu : Units.mk0 (x.val / π.val ^ n) hu0 = Units.mk0 x.val hx / π ^ n := by ext; simp
      rw [hu, ordAt_div, ordAt_pow, hπ_ord, mul_one, hn, sub_self]
    have hu_mem : x.val / π.val ^ n ∈ placeValRing v := (mem_placeValRing_iff v hu0).mpr (by omega)
    have hu_inv_mem : (x.val / π.val ^ n)⁻¹ ∈ placeValRing v :=
      (mem_placeValRing_iff v (inv_ne_zero hu0)).mpr (by
        have hu : Units.mk0 (x.val / π.val ^ n)⁻¹ (inv_ne_zero hu0) =
            (Units.mk0 (x.val / π.val ^ n) hu0)⁻¹ := by ext; rfl
        rw [hu, ordAt_inv, hu_ord]; omega)
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨⟨x.val / π.val ^ n, hu_mem⟩, Subtype.ext (mul_div_cancel₀ x.val (pow_ne_zero n π.ne_zero)).symm⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨⟨(x.val / π.val ^ n)⁻¹, hu_inv_mem⟩, Subtype.ext ?_⟩
      change π.val ^ n = x.val * (x.val / π.val ^ n)⁻¹
      field_simp [hx, pow_ne_zero n π.ne_zero]
  have hmax_ne : IsLocalRing.maximalIdeal (placeValRing v) ≠ ⊥ :=
    IsDiscreteValuationRing.not_a_field (placeValRing v)
  have hprime : Prime (IsLocalRing.maximalIdeal (placeValRing v)) :=
    Ideal.prime_of_isPrime hmax_ne inferInstance
  have hfin : FiniteMultiplicity (IsLocalRing.maximalIdeal (placeValRing v))
      ((IsLocalRing.maximalIdeal (placeValRing v)) ^ n) :=
    FiniteMultiplicity.of_prime_left hprime (pow_ne_zero n hmax_ne)
  rw [hspan_eq, multiplicity_pow_self hmax_ne hprime.not_isUnit n, hn]

/-- Residue-field degree of `placeValRing v` over `F` equals `placeDeg v`. -/
theorem finrank_placeValRing_quot {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) :
    Module.finrank F (placeValRing v ⧸ IsLocalRing.maximalIdeal (placeValRing v)) = placeDeg v := by
  cases v with
  | inl w =>
    have hmem_aff : ∀ a : QfAffRing F, algebraMap (QfAffRing F) (QfFuncField F) a ∈ placeValRing (Place.fin w) := by
      intro a
      by_cases ha : a = 0
      · subst ha; rw [map_zero]; exact (placeValRing _).zero_mem
      · have hne : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
          fun h0 => ha (affToFuncField_injective F (by rwa [map_zero]))
        rw [mem_placeValRing_iff _ hne, ordAt_fin_algebraMap w ha]
        exact Nat.cast_nonneg _
    let inc : QfAffRing F →ₐ[F] placeValRing (Place.fin w) :=
      { toRingHom := (algebraMap (QfAffRing F) (QfFuncField F)).codRestrict
          (placeValRing (Place.fin w)).toSubring hmem_aff
        commutes' _ := Subtype.ext (IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F) _).symm }
    let φ : QfAffRing F →ₐ[F] (placeValRing (Place.fin w) ⧸ IsLocalRing.maximalIdeal (placeValRing (Place.fin w))) :=
      (Ideal.Quotient.mkₐ F (IsLocalRing.maximalIdeal (placeValRing (Place.fin w)))).comp inc
    have hker : ∀ a : QfAffRing F, a ∈ w.asIdeal → φ a = 0 := by
      intro a ha
      change Ideal.Quotient.mk _ (inc a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal_placeValRing_iff]
      by_cases ha0 : a = 0
      · left; simp [inc, ha0]
      · right
        have hne : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
          fun h0 => ha0 (affToFuncField_injective F (by rwa [map_zero]))
        refine ⟨hne, ?_⟩
        change 0 < ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a) hne)
        rw [ordAt_fin_algebraMap w ha0]
        have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
          FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp ha0)
        have h1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) := by
          rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]
          exact ha
        omega
    let liftMap : (QfAffRing F ⧸ w.asIdeal) →ₐ[F]
        (placeValRing (Place.fin w) ⧸ IsLocalRing.maximalIdeal (placeValRing (Place.fin w))) :=
      Ideal.Quotient.liftₐ w.asIdeal φ hker
    have hmax_w : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have hbij : Function.Bijective liftMap := by
      refine ⟨liftMap.injective, ?_⟩
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      -- Represent `x.val = a' / b'` with `b' ∉ w.asIdeal` via denominator ideal `I := {r | r * x.val ∈ QfAffRing F}`!
      let I : Ideal (QfAffRing F) :=
        { carrier := {r | ∃ a : QfAffRing F, algebraMap (QfAffRing F) (QfFuncField F) r * x.val =
            algebraMap (QfAffRing F) (QfFuncField F) a}
          zero_mem' := ⟨0, by simp⟩, add_mem' := by
            rintro r1 r2 ⟨a1, h1⟩ ⟨a2, h2⟩
            exact ⟨a1 + a2, by rw [map_add, add_mul, h1, h2, map_add]⟩
          smul_mem' := by
            rintro c r ⟨a, h⟩
            exact ⟨c * a, by change algebraMap _ _ (c * r) * x.val = _; rw [map_mul, mul_assoc, h, map_mul]⟩ }
      have hI_not_le : ¬ (I ≤ w.asIdeal) := by
        obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := QfAffRing F) x.val
        have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
        have hbI : b ∈ I := ⟨a, by
          rw [← hab]
          have hbK : algebraMap (QfAffRing F) (QfFuncField F) b ≠ 0 :=
            fun h0 => hb0 (affToFuncField_injective F (by rwa [map_zero]))
          exact mul_div_cancel₀ _ hbK⟩
        have hI_ne : I ≠ ⊥ := fun hbot => hb0 (by rw [hbot] at hbI; exact hbI)
        intro hle
        -- If `I ≤ w.asIdeal`, multiply `I` by `π_w⁻¹`? Use `w.asIdeal ∣ I` in Dedekind domain `QfAffRing F`:
        have hIdvd : w.asIdeal ∣ I := Ideal.dvd_iff_le.mpr hle
        have hI_ge : 1 ≤ multiplicity w.asIdeal I := by
          have hfin : FiniteMultiplicity w.asIdeal I := FiniteMultiplicity.of_prime_left w.prime hI_ne
          rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one]; exact hIdvd
        -- Pick `b_min ∈ I` with minimal `multiplicity w.asIdeal (span {b_min})`? Even easier:
        -- `I = w.asIdeal * J` for some ideal `J`, and `J * w.asIdeal ≤ I` means for any `r ∈ J`,
        -- `ord_w(r * x.val) ≥ ord_w(r) ≥ 0`? Wait: check EVERY `u` (`u ≠ w`): `ord_u(r * x.val) ≥ 0` too!
        -- In fact, `J := I * w.asIdeal⁻¹` (as fractional ideal) satisfies `J ≤ I`!
        -- Elementary 5-line proof using `Ideal.exists_mul_eq_span` / `w.asIdeal ∣ I`:
        rcases hIdvd with ⟨J, hIJ⟩
        have hJ_ne : J ≠ ⊥ := fun h0 => hI_ne (by rw [hIJ, h0, Ideal.mul_bot])
        have hJ_le_I : J ≤ I := by
          intro r hr
          by_cases hrx0 : algebraMap (QfAffRing F) (QfFuncField F) r * x.val = 0
          · exact ⟨0, by rw [hrx0, map_zero]⟩
          · have hr0 : r ≠ 0 := fun h0 => hrx0 (by rw [h0, map_zero, zero_mul])
            have hx0 : x.val ≠ 0 := fun h0 => hrx0 (by rw [h0, mul_zero])
            have hord_all : ∀ u : IsDedekindDomain.HeightOneSpectrum (QfAffRing F),
                0 ≤ ordAt (Place.fin u) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) r * x.val) hrx0) := by
              intro u
              by_cases huw : u = w
              · rw [huw]
                have hrK : algebraMap (QfAffRing F) (QfFuncField F) r ≠ 0 :=
                  fun h0 => hr0 (affToFuncField_injective F (by rwa [map_zero]))
                have hu : Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) r * x.val) hrx0 =
                    Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) r) hrK * Units.mk0 x.val hx0 := by ext; rfl
                rw [hu, ordAt_mul, ordAt_fin_algebraMap w hr0]
                have hx_nn : 0 ≤ ordAt (Place.fin w) (Units.mk0 x.val hx0) :=
                  (mem_placeValRing_iff (Place.fin w) hx0).mp x.2
                omega
              · -- Since `u ≠ w`, `w.asIdeal ⊈ u.asIdeal`, pick `s ∈ w.asIdeal \ u.asIdeal`!
                have hnotle : ¬ (w.asIdeal ≤ u.asIdeal) := fun h =>
                  huw (IsDedekindDomain.HeightOneSpectrum.ext (hmax_w.eq_of_le u.isPrime.ne_top h)).symm
                rw [IsConcreteLE.not_le_iff_exists] at hnotle
                rcases hnotle with ⟨s, hs_w, hs_nu⟩
                have hs0 : s ≠ 0 := fun h0 => hs_nu (by rw [h0]; exact Ideal.zero_mem _)
                have hrs_I : s * r ∈ I := by rw [hIJ]; exact Ideal.mul_mem_mul hs_w hr
                rcases hrs_I with ⟨c, hc⟩
                have hsK : algebraMap (QfAffRing F) (QfFuncField F) s ≠ 0 :=
                  fun h0 => hs0 (affToFuncField_injective F (by rwa [map_zero]))
                have hc0 : c ≠ 0 := fun h0 => by
                  rw [h0, map_zero, map_mul, mul_assoc] at hc
                  exact mul_ne_zero hsK hrx0 hc
                have hcK : algebraMap (QfAffRing F) (QfFuncField F) c ≠ 0 :=
                  fun h0 => hc0 (affToFuncField_injective F (by rwa [map_zero]))
                have hprod : Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) s) hsK *
                    Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) r * x.val) hrx0 =
                    Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) c) hcK := by
                  ext; change algebraMap _ _ s * (algebraMap _ _ r * x.val) = algebraMap _ _ c
                  rw [← mul_assoc, ← map_mul]; exact hc
                have hadd := ordAt_mul (Place.fin u)
                  (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) s) hsK)
                  (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) r * x.val) hrx0)
                rw [hprod, ordAt_fin_algebraMap u hs0, ordAt_fin_algebraMap u hc0] at hadd
                have hndvd : ¬ u.asIdeal ∣ Ideal.span ({s} : Set (QfAffRing F)) := by
                  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hs_nu
                rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, zero_add] at hadd
                omega
            -- `∀ u, ord_u(y) ≥ 0` implies `y ∈ QfAffRing F` (`IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one`)!
            have hval_le : ∀ u : IsDedekindDomain.HeightOneSpectrum (QfAffRing F),
                u.valuation (QfFuncField F) (algebraMap (QfAffRing F) (QfFuncField F) r * x.val) ≤ 1 := by
              intro u
              have hge := hord_all u
              have hne_val : u.valuation (QfFuncField F) (algebraMap (QfAffRing F) (QfFuncField F) r * x.val) ≠ 0 :=
                (Valuation.ne_zero_iff _).mpr hrx0
              rw [← WithZero.exp_log hne_val, ← WithZero.exp_zero, WithZero.exp_le_exp]
              change _ ≤ 0
              simp only [ordAt, Units.val_mk0] at hge
              omega
            obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
              (R := QfAffRing F) (K := QfFuncField F) _ hval_le
            exact ⟨a, ha.symm⟩
        have htop : w.asIdeal = ⊤ := by
          have h1 : w.asIdeal * J = ⊤ * J := by
            rw [← hIJ, Ideal.top_mul]
            exact le_antisymm (by rw [hIJ]; exact Ideal.mul_le_right) hJ_le_I
          exact mul_right_cancel₀ hJ_ne h1
        exact w.isPrime.ne_top htop
      rw [IsConcreteLE.not_le_iff_exists] at hI_not_le
      rcases hI_not_le with ⟨b, ⟨a, hab⟩, hb_nmem⟩
      have hb_ne : Ideal.Quotient.mk w.asIdeal b ≠ 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).not.mpr hb_nmem
      let qbar : QfAffRing F ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal a / Ideal.Quotient.mk w.asIdeal b
      refine ⟨qbar, ?_⟩
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective qbar
      rw [← hc]
      have hcb : Ideal.Quotient.mk w.asIdeal (c * b - a) = 0 := by
        rw [map_sub, map_mul, hc, div_mul_cancel₀ _ hb_ne, sub_self]
      have hcb_mem : c * b - a ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hcb
      change Ideal.Quotient.mk _ (inc c) = Ideal.Quotient.mk _ x
      rw [Ideal.Quotient.eq, mem_maximalIdeal_placeValRing_iff]
      by_cases hdiff0 : (inc c - x).val = 0
      · left; exact hdiff0
      · right; refine ⟨hdiff0, ?_⟩
        have hb0 : b ≠ 0 := fun h0 => hb_nmem (by rw [h0]; exact Ideal.zero_mem _)
        have hbK : algebraMap (QfAffRing F) (QfFuncField F) b ≠ 0 :=
          fun h0 => hb0 (affToFuncField_injective F (by rwa [map_zero]))
        have hmul_eq : algebraMap (QfAffRing F) (QfFuncField F) b * (inc c - x).val =
            algebraMap (QfAffRing F) (QfFuncField F) (c * b - a) := by
          change algebraMap _ _ b * (algebraMap _ _ c - x.val) = algebraMap _ _ (c * b - a)
          rw [mul_sub, ← map_mul, mul_comm b c, hab, map_sub]
        have hcb0 : c * b - a ≠ 0 := fun h0 =>
          mul_ne_zero hbK hdiff0 (by rw [hmul_eq, h0, map_zero])
        have hcbK : algebraMap (QfAffRing F) (QfFuncField F) (c * b - a) ≠ 0 :=
          fun h0 => hcb0 (affToFuncField_injective F (by rwa [map_zero]))
        have hprod : Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b) hbK *
            Units.mk0 (inc c - x).val hdiff0 =
            Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (c * b - a)) hcbK := by
          ext; exact hmul_eq
        have hadd := ordAt_mul (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b) hbK)
          (Units.mk0 (inc c - x).val hdiff0)
        rw [hprod, ordAt_fin_algebraMap w hb0, ordAt_fin_algebraMap w hcb0] at hadd
        have hndvd : ¬ w.asIdeal ∣ Ideal.span ({b} : Set (QfAffRing F)) := by
          rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hb_nmem
        rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, zero_add] at hadd
        have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({c * b - a} : Set (QfAffRing F))) :=
          FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hcb0)
        have hge1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({c * b - a} : Set (QfAffRing F))) := by
          rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]
          exact hcb_mem
        omega
    let e := AlgEquiv.ofBijective liftMap hbij
    exact e.toLinearEquiv.finrank_eq.symm
  | inr p =>
    -- Constant term of `infEmb F p x.val` gives an `F`-algebra surjection `placeValRing (Place.inf p) →ₐ[F] F`
    -- with kernel `maximalIdeal`!
    let ev0 : placeValRing (Place.inf p) →ₐ[F] F :=
      { toFun := fun x => (infEmb F p x.val).coeff 0
        map_one' := by simp
        map_mul' := fun x y => by
          change (infEmb F p (x.val * y.val)).coeff 0 =
            (infEmb F p x.val).coeff 0 * (infEmb F p y.val).coeff 0
          rw [map_mul]
          have hx_ge : ∀ j < (0 : ℤ), (infEmb F p x.val).coeff j = 0 := fun j hj => by
            by_cases hx0 : x.val = 0
            · simp [hx0]
            · have hnn : 0 ≤ (infEmb F p x.val).order := (mem_placeValRing_iff (Place.inf p) hx0).mp x.2
              exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj hnn)
          have hy_ge : ∀ j < (0 : ℤ), (infEmb F p y.val).coeff j = 0 := fun j hj => by
            by_cases hy0 : y.val = 0
            · simp [hy0]
            · have hnn : 0 ≤ (infEmb F p y.val).order := (mem_placeValRing_iff (Place.inf p) hy0).mp y.2
              exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj hnn)
          rw [HahnSeries.coeff_mul]
          rw [Finset.sum_eq_single (0, 0)]
          · intro ⟨a, b⟩ hab hne
            have hsum : a + b = 0 := (Finset.mem_antidiagonal.mp hab).2.2
            by_cases ha : a < 0
            · rw [hx_ge a ha, zero_mul]
            · have hb : b < 0 := by
                by_contra hnb
                have : a = 0 ∧ b = 0 := by omega
                exact hne (Prod.ext this.1 this.2)
              rw [hy_ge b hb, mul_zero]
          · intro hnot
            by_cases h0x : (infEmb F p x.val).coeff 0 = 0
            · simp [h0x]
            · by_cases h0y : (infEmb F p y.val).coeff 0 = 0
              · simp [h0y]
              · exact absurd (Finset.mem_antidiagonal.mpr ⟨h0x, h0y, add_zero 0⟩) hnot
        map_zero' := by simp
        map_add' := fun x y => by
          change (infEmb F p (x.val + y.val)).coeff 0 = _
          rw [map_add, HahnSeries.coeff_add]
        commutes' := fun c => by
          change (infEmb F p (algebraMap F (QfFuncField F) c)).coeff 0 = c
          have hmap : infEmb F p (algebraMap F (QfFuncField F) c) = HahnSeries.C c := by
            change infEmb F p (AdjoinRoot.of (qfPolyY_ratFunc F) (algebraMap F (RatFunc F) c)) = _
            rw [infEmb_of]
            change ratFuncToLaurent F (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c)) = _
            rw [ratFuncToLaurent_algebraMap]
            simp [polyToLaurentInfty]
          rw [hmap, HahnSeries.C_apply, HahnSeries.coeff_single_same] }
    have hker : ∀ x ∈ IsLocalRing.maximalIdeal (placeValRing (Place.inf p)), ev0 x = 0 := by
      intro x hx
      rcases (mem_maximalIdeal_placeValRing_iff (Place.inf p) x).mp hx with h0 | ⟨hx0, hpos⟩
      · simp [ev0, h0]
      · exact HahnSeries.coeff_eq_zero_of_lt_order hpos
    let liftMap : (placeValRing (Place.inf p) ⧸ IsLocalRing.maximalIdeal (placeValRing (Place.inf p))) →ₐ[F] F :=
      Ideal.Quotient.liftₐ _ ev0 hker
    let _ : Field (placeValRing (Place.inf p : Place F) ⧸
        IsLocalRing.maximalIdeal (placeValRing (Place.inf p : Place F))) :=
      Ideal.Quotient.field (IsLocalRing.maximalIdeal (placeValRing (Place.inf p : Place F)))
    have hbij : Function.Bijective liftMap := by
      refine ⟨liftMap.injective, fun c => ⟨Ideal.Quotient.mk _ (algebraMap F _ c), by
        change ev0 (algebraMap F _ c) = c; exact ev0.commutes c⟩⟩
    let e := AlgEquiv.ofBijective liftMap hbij
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]
    rfl


/-! ## Section 2: Infinite-Field Subspace Avoidance and Function Existence -/

/-- A vector space over an infinite field is not a finite union of proper subspaces. -/
private lemma exists_not_mem_finset_submodules {F : Type*} [Field F] [Infinite F]
    {M : Type*} [AddCommGroup M] [Module F M]
    (T : Finset (Submodule F M)) (hT : ∀ U ∈ T, U ≠ ⊤) :
    ∃ x : M, ∀ U ∈ T, x ∉ U := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert U S hU_nmem ih =>
    obtain ⟨y, hy⟩ := ih (fun V hV => hT V (Finset.mem_insert_of_mem hV))
    by_cases hyU : y ∉ U
    · refine ⟨y, fun V hV => ?_⟩
      rcases Finset.mem_insert.mp hV with rfl | hVS
      · exact hyU
      · exact hy V hVS
    · push Not at hyU
      have hU_top : U ≠ ⊤ := hT U (Finset.mem_insert_self U S)
      have hex_x : ∃ x : M, x ∉ U := by
        by_contra hall; push Not at hall
        exact hU_top (eq_top_iff.mpr fun z _ => hall z)
      rcases hex_x with ⟨x, hxU⟩
      -- For each `V ∈ S`, there is at most one `c : F` with `x + c • y ∈ V` (since `y ∉ V`)!
      have hfin_bad : ∀ V ∈ S, Set.Finite {c : F | x + c • y ∈ V} := by
        intro V hV
        refine Set.Subsingleton.finite ?_
        intro c1 hc1 c2 hc2
        by_contra hne
        have hdiff : (c1 - c2) • y ∈ V := by
          have : (c1 - c2) • y = (x + c1 • y) - (x + c2 • y) := by rw [sub_smul]; abel
          rw [this]; exact V.sub_mem hc1 hc2
        have hne0 : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
        have hyV : y ∈ V := by
          have : y = (c1 - c2)⁻¹ • ((c1 - c2) • y) := by rw [inv_smul_smul₀ hne0]
          rw [this]; exact V.smul_mem _ hdiff
        exact hy V hV hyV
      have hunion_fin : (⋃ V ∈ S, {c : F | x + c • y ∈ V}).Finite :=
        S.finite_toSet.biUnion hfin_bad
      have hex_c : ∃ c : F, c ∉ ⋃ V ∈ S, {c : F | x + c • y ∈ V} := by
        by_contra hall; push Not at hall
        have htop : (⋃ V ∈ S, {c : F | x + c • y ∈ V}) = Set.univ :=
          Set.eq_univ_iff_forall.mpr hall
        rw [htop] at hunion_fin
        exact Set.infinite_univ hunion_fin
      rcases hex_c with ⟨c, hc⟩
      refine ⟨x + c • y, fun V hV => ?_⟩
      rcases Finset.mem_insert.mp hV with rfl | hVS
      · intro hmem
        have hx_in : x ∈ V := by
          have : x = (x + c • y) - c • y := by abel
          rw [this]; exact V.sub_mem hmem (V.smul_mem c hyU)
        exact hxU hx_in
      · intro hmem
        exact hc (Set.mem_biUnion hVS hmem)

/-- Over any infinite field `F` with `(13 : F) ≠ 0`, given a place `v : Place F` and a finite set
`S` of other places (`v ∉ S`), there exists `g ∈ (QfFuncField F)ˣ` with `ordAt v g = 1` and
`∀ w ∈ S, ordAt w g = 0`. -/
theorem exists_func_ordAt_one_avoid {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] [Infinite F]
    (v : Place F) (S : Finset (Place F)) (hv : v ∉ S) :
    ∃ g : (QfFuncField F)ˣ, ordAt v g = 1 ∧ ∀ w ∈ S, ordAt w g = 0 := by
  classical
  let D : Div F := Finsupp.single v (1 : ℤ)
  have hD_nn : 0 ≤ D := fun u => by
    by_cases huv : u = v <;> simp [D, huv]
  have hdeg_single : ∀ u : Place F, degDiv (Finsupp.single u (1 : ℤ)) = (placeDeg u : ℤ) := fun u => by
    simp [degDiv, Finsupp.sum_single_index]
  have hdegD : degDiv D = (placeDeg v : ℤ) := hdeg_single v
  let d : ℕ := 2 * placeDeg v + ∑ w ∈ S, placeDeg w + 10
  have hd_D : (degDiv D).toNat + 7 ≤ 4 * d := by
    rw [hdegD]; dsimp [d]; omega
  -- Helper: pull `homSpace d E2` back into `Submodule F (homSpace d E1)` when `E1 ≤ E2`!
  have hstrict_sub : ∀ (E1 E2 : Div F), 0 ≤ E1 → E1 ≤ E2 →
      (degDiv E2).toNat + 7 ≤ 4 * d → degDiv E1 < degDiv E2 →
      (homSpace d E2).comap (homSpace d E1).subtype ≠ ⊤ := by
    intro E1 E2 hE1 h12 hd2 hlt htop
    have hle : homSpace d E1 ≤ homSpace d E2 := fun f hf => by
      have : (⟨f, hf⟩ : homSpace d E1) ∈ (homSpace d E2).comap (homSpace d E1).subtype := by
        rw [htop]; exact Submodule.mem_top
      exact this
    have hE2 : 0 ≤ E2 := le_trans hE1 h12
    have hnn1 := degDiv_nonneg_of_nonneg hE1
    have hnn2 := degDiv_nonneg_of_nonneg hE2
    have hdim1 := finrank_homSpace_eq d hE1 (by omega)
    have hdim2 := finrank_homSpace_eq d hE2 hd2
    have hmono := Submodule.finrank_mono hle
    omega
  -- 1. Find `f1 ∈ homSpace d D` with `divHom d f1 v = 1` and `∀ w ∈ S, divHom d f1 w = 0`.
  let T1 : Finset (Submodule F (homSpace d D)) :=
    insert ((homSpace d (2 • D)).comap (homSpace d D).subtype)
      (S.image fun w => (homSpace d (D + Finsupp.single w (1 : ℤ))).comap (homSpace d D).subtype)
  have hT1 : ∀ U ∈ T1, U ≠ ⊤ := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hmem
    · refine hstrict_sub D (2 • D) hD_nn (fun u => by
        by_cases huv : u = v <;> simp [D, huv]) ?_ ?_
      · rw [map_nsmul, hdegD]; simp only [nsmul_eq_mul]; dsimp [d]; omega
      · rw [map_nsmul, hdegD]; simp only [nsmul_eq_mul]; have := placeDeg_pos v; omega
    · rcases Finset.mem_image.mp hmem with ⟨w, hwS, rfl⟩
      have hw_le_sum : placeDeg w ≤ ∑ u ∈ S, placeDeg u :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hwS
      refine hstrict_sub D (D + Finsupp.single w (1 : ℤ)) hD_nn (fun u => by
        by_cases huw : u = w <;> simp [huw]) ?_ ?_
      · rw [map_add, hdegD, hdeg_single w]; dsimp [d]; omega
      · rw [map_add, hdegD, hdeg_single w]; have := placeDeg_pos w; omega
  obtain ⟨⟨f1, hf1_mem⟩, hf1_avoid⟩ := exists_not_mem_finset_submodules T1 hT1
  have hf1_ne : f1 ≠ 0 := by
    intro h0
    have hmem : (⟨f1, hf1_mem⟩ : homSpace d D) ∈ (homSpace d (2 • D)).comap (homSpace d D).subtype := by
      change f1 ∈ homSpace d (2 • D); rw [h0]; exact (homSpace d (2 • D)).zero_mem
    exact hf1_avoid _ (Finset.mem_insert_self _ _) hmem
  have hf1_v : divHom d f1 hf1_ne v = 1 := by
    have hge1 : 1 ≤ divHom d f1 hf1_ne v := by
      have := hf1_mem hf1_ne v; simpa [D] using this
    have hlt2 : ¬ (2 ≤ divHom d f1 hf1_ne v) := by
      intro hge2
      have hmem2 : f1 ∈ homSpace d (2 • D) := fun hf u => by
        by_cases huv : u = v
        · subst huv; simpa [D] using hge2
        · have h0 := divHom_nonneg d f1 hf u; simpa [D, huv] using h0
      exact hf1_avoid _ (Finset.mem_insert_self _ _) hmem2
    omega
  have hf1_S : ∀ w ∈ S, divHom d f1 hf1_ne w = 0 := by
    intro w hwS
    have hge0 : 0 ≤ divHom d f1 hf1_ne w := divHom_nonneg d f1 hf1_ne w
    have hlt1 : ¬ (1 ≤ divHom d f1 hf1_ne w) := by
      intro hge1
      have hwv : w ≠ v := fun h => hv (h ▸ hwS)
      have hmemw : f1 ∈ homSpace d (D + Finsupp.single w (1 : ℤ)) := fun hf u => by
        by_cases huv : u = v
        · rw [huv]; simp [D, hwv.symm]; exact (by omega : 1 ≤ divHom d f1 hf v)
        · by_cases huw : u = w
          · rw [huw]; simp [D, hwv]; exact hge1
          · have h0 := divHom_nonneg d f1 hf u; simp [D, huv, huw]; exact h0
      exact hf1_avoid _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwS)) hmemw
    omega
  -- 2. Find `f0 ∈ homSpace d 0` with `divHom d f0 v = 0` and `∀ w ∈ S, divHom d f0 w = 0`.
  let T0 : Finset (Submodule F (homSpace d 0)) :=
    (insert v S).image fun w => (homSpace d (Finsupp.single w (1 : ℤ))).comap (homSpace d 0).subtype
  have hT0 : ∀ U ∈ T0, U ≠ ⊤ := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨w, hw, rfl⟩
    have hw_bound : placeDeg w ≤ placeDeg v + ∑ u ∈ S, placeDeg u := by
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · omega
      · have hle : placeDeg w ≤ ∑ u ∈ S, placeDeg u :=
          Finset.single_le_sum (f := fun u => placeDeg u) (fun _ _ => Nat.zero_le _) hwS
        omega
    refine hstrict_sub 0 (Finsupp.single w (1 : ℤ)) le_rfl (fun u => by
      by_cases huw : u = w <;> simp [huw]) ?_ ?_
    · rw [hdeg_single w]; dsimp [d]; omega
    · rw [map_zero, hdeg_single w]; have := placeDeg_pos w; omega
  obtain ⟨⟨f0, hf0_mem⟩, hf0_avoid⟩ := exists_not_mem_finset_submodules T0 hT0
  have hf0_ne : f0 ≠ 0 := by
    intro h0
    have hmem : (⟨f0, hf0_mem⟩ : homSpace d 0) ∈ (homSpace d (Finsupp.single v (1 : ℤ))).comap (homSpace d 0).subtype := by
      change f0 ∈ homSpace d _; rw [h0]; exact (homSpace d _).zero_mem
    exact hf0_avoid _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self v S)) hmem
  have hf0_zero : ∀ w ∈ insert v S, divHom d f0 hf0_ne w = 0 := by
    intro w hw
    have hge0 : 0 ≤ divHom d f0 hf0_ne w := divHom_nonneg d f0 hf0_ne w
    have hlt1 : ¬ (1 ≤ divHom d f0 hf0_ne w) := by
      intro hge1
      have hmemw : f0 ∈ homSpace d (Finsupp.single w (1 : ℤ)) := fun hf u => by
        by_cases huw : u = w
        · subst huw; simpa using hge1
        · have h0 := divHom_nonneg d f0 hf u; simpa [huw] using h0
      exact hf0_avoid _ (Finset.mem_image_of_mem _ hw) hmemw
    omega
  -- 3. Take `g := toFuncFieldUnit d f1 / toFuncFieldUnit d f0`!
  refine ⟨toFuncFieldUnit d f1 hf1_ne / toFuncFieldUnit d f0 hf0_ne, ?_, ?_⟩
  · have hdiv := divHomRatio_val d f1 f0 hf1_ne hf0_ne
    have hv_eq := congrArg (fun D : Div F => D v) hdiv
    change ordAt v (toFuncFieldUnit d f1 hf1_ne / toFuncFieldUnit d f0 hf0_ne) =
      divHom d f1 hf1_ne v - divHom d f0 hf0_ne v at hv_eq
    rw [hv_eq, hf1_v, hf0_zero v (Finset.mem_insert_self v S), sub_zero]
  · intro w hwS
    have hdiv := divHomRatio_val d f1 f0 hf1_ne hf0_ne
    have hw_eq := congrArg (fun D : Div F => D w) hdiv
    change ordAt w (toFuncFieldUnit d f1 hf1_ne / toFuncFieldUnit d f0 hf0_ne) =
      divHom d f1 hf1_ne w - divHom d f0 hf0_ne w at hw_eq
    rw [hw_eq, hf1_S w hwS, hf0_zero w (Finset.mem_insert_of_mem hwS), sub_zero]

end Stage2
end BdmtvSplitCartan13

end MergedPart0

section MergedPart1

/-!
# Stage 3 (Shared-`y` Pair Bézout Simplicity & Analytic Identity Helpers)

Helper lemmas for the complex Abel addition law on `Q_f(ℂ)`:
1. 1-variable analytic identity theorem (`holo_eq_at_one_zero_of_deriv_zero_nhds`).
2. Shared-`y`-pair Bézout completeness and simplicity (`cubic_zeros_complete_and_simple_pair`).
3. Open-dense intersection helper (`isOpen_inter_dense_ball`), separation helper
   (`complex_abel_sep6`), and finite-avoidance ball picker (`complex_abel_pick_ne`).
-/

open Polynomial Set Filter Topology MeasureTheory
open scoped Classical Interval

namespace BdmtvSplitCartan13.Stage3

/-! ## 1. Helper: 1-Variable Analytic Identity & Shared-`y`-Pair Bézout Simplicity -/

/-- If `φ : ℂ → ℂ` is `DifferentiableOn ℂ` on `Metric.ball 0 2` and `deriv φ = 0` on a
neighborhood of `1`, then `φ 1 = φ 0`! -/
lemma holo_eq_at_one_zero_of_deriv_zero_nhds {φ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 2))
    (hderiv : ∀ᶠ z in 𝓝 (1 : ℂ), deriv φ z = 0) :
    φ 1 = φ 0 := by
  have han : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) 2) :=
    hdiff.analyticOnNhd Metric.isOpen_ball
  have han' : AnalyticOnNhd ℂ (deriv φ) (Metric.ball (0 : ℂ) 2) := han.deriv
  have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; norm_num
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) 2) := (convex_ball (0 : ℂ) 2).isPreconnected
  have hzero : Set.EqOn (deriv φ) 0 (Metric.ball (0 : ℂ) 2) :=
    han'.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre h1mem hderiv
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero hpre hdiff (fun z hz => hzero hz) h1mem h0mem

set_option maxHeartbeats 800000 in
/-- Shared-`y`-pair Bézout completeness & simplicity theorem:
handles the case where `Z : Fin (m + 2) → ℂ × ℂ` has TWO distinct points `Z 0 = (x_a, y*)`,
`Z 1 = (x_b, y*)` (`x_a ≠ x_b`) sharing the same `y`-coordinate `y*`, and the remaining `m`
points `Z (j + 2)` have pairwise distinct `y`-coordinates all `≠ y*`. -/
theorem cubic_zeros_complete_and_simple_pair (F : Fin 10 → ℂ) {m : ℕ}
    (Z : Fin (m + 2) → ℂ × ℂ)
    (hD_ne : cubicDetPoly F ≠ 0)
    (hdeg : (cubicDetPoly F).natDegree ≤ m + 2)
    (hQ : ∀ j, qfPoly (Z j).1 (Z j).2 1 = 0)
    (hF : ∀ j, evalV3 F (Z j).1 (Z j).2 1 = 0)
    (hSameY : (Z 0).2 = (Z 1).2)
    (hDiffX : (Z 0).1 ≠ (Z 1).1)
    (hRestNe : ∀ j : Fin m, (Z j.succ.succ).2 ≠ (Z 0).2)
    (hRestInj : Function.Injective (fun j : Fin m => (Z j.succ.succ).2))
    (hUnram : ∀ (j : Fin (m + 2)) (x : ℂ), qfPoly x (Z j).2 1 = 0 → qfDx x (Z j).2 1 ≠ 0) :
    (cubicDetPoly F).natDegree = m + 2 ∧
    (∀ x y : ℂ, qfPoly x y 1 = 0 → evalV3 F x y 1 = 0 → ∃ j, Z j = (x, y)) ∧
    (∀ j : Fin (m + 2), evalV3Dy F (Z j).1 (Z j).2 1 -
      evalV3Dx F (Z j).1 (Z j).2 1 * (qfDy (Z j).1 (Z j).2 1 / qfDx (Z j).1 (Z j).2 1) ≠ 0) := by
  set D := cubicDetPoly F
  set ystar := (Z 0).2
  set xa := (Z 0).1
  set xb := (Z 1).1
  -- Build local factorization D(y) = g0(y) * g1(y) * g2(y) near ANY unramified y₀!
  have hlocal_fac : ∀ (y₀ x₀ x₁ x₂ : ℂ),
      qfAtY y₀ = (Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁) *
        (Polynomial.X - Polynomial.C x₂) →
      (∀ x, qfPoly x y₀ 1 = 0 → qfDx x y₀ 1 ≠ 0) →
      ∃ (rb : ℝ) (f0 f1 f2 : ℂ → ℂ), 0 < rb ∧
        f0 y₀ = x₀ ∧ f1 y₀ = x₁ ∧ f2 y₀ = x₂ ∧
        ContDiffOn ℂ (⊤ : ℕ∞) f0 (Metric.ball y₀ rb) ∧
        ContDiffOn ℂ (⊤ : ℕ∞) f1 (Metric.ball y₀ rb) ∧
        ContDiffOn ℂ (⊤ : ℕ∞) f2 (Metric.ball y₀ rb) ∧
        (∀ y ∈ Metric.ball y₀ rb,
          HasDerivAt f0 (-(qfDy (f0 y) y 1) / qfDx (f0 y) y 1) y ∧
          HasDerivAt f1 (-(qfDy (f1 y) y 1) / qfDx (f1 y) y 1) y ∧
          HasDerivAt f2 (-(qfDy (f2 y) y 1) / qfDx (f2 y) y 1) y) ∧
        (fun y => D.eval y) =ᶠ[𝓝 y₀]
          (fun y => evalV3 F (f0 y) y 1 * evalV3 F (f1 y) y 1 * evalV3 F (f2 y) y 1) := by
    intro y₀ x₀ x₁ x₂ hfac hU
    have hQ0 : qfPoly x₀ y₀ 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQ1 : qfPoly x₁ y₀ 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQ2 : qfPoly x₂ y₀ 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hDx0 := hU x₀ hQ0; have hDx1 := hU x₁ hQ1; have hDx2 := hU x₂ hQ2
    have h01 : x₀ ≠ x₁ := fun h => hDx0 (by rw [← qfAtY_deriv_eval, hfac, h]; simp [Polynomial.derivative_mul, Polynomial.derivative_sub])
    have h02 : x₀ ≠ x₂ := fun h => hDx0 (by rw [← qfAtY_deriv_eval, hfac, h]; simp [Polynomial.derivative_mul, Polynomial.derivative_sub])
    have h12 : x₁ ≠ x₂ := fun h => hDx1 (by rw [← qfAtY_deriv_eval, hfac, h]; simp [Polynomial.derivative_mul, Polynomial.derivative_sub])
    have hG_sm : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly q.2 q.1 1) :=
      contDiff_qfPoly_comp contDiff_snd contDiff_fst contDiff_const
    obtain ⟨rb0, _, f0, hrb0, _, hf0_0, hf0_p, _, hf0_sm, hf0_d⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x₀ hG_sm hasFDerivAt_qf_z1_yx' hQ0 hDx0
    obtain ⟨rb1, _, f1, hrb1, _, hf1_0, hf1_p, _, hf1_sm, hf1_d⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x₁ hG_sm hasFDerivAt_qf_z1_yx' hQ1 hDx1
    obtain ⟨rb2, _, f2, hrb2, _, hf2_0, hf2_p, _, hf2_sm, hf2_d⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x₂ hG_sm hasFDerivAt_qf_z1_yx' hQ2 hDx2
    let rb := min (min rb0 rb1) rb2
    have hrb : 0 < rb := by dsimp [rb]; positivity
    have hf0_c : ContinuousAt f0 y₀ := hf0_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hrb0)
    have hf1_c : ContinuousAt f1 y₀ := hf1_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hrb1)
    have hf2_c : ContinuousAt f2 y₀ := hf2_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hrb2)
    have hne01 : { y | f0 y - f1 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf0_c.sub hf1_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf0_0, hf1_0]; exact h01)))
    have hne02 : { y | f0 y - f2 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf0_c.sub hf2_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf0_0, hf2_0]; exact h02)))
    have hne12 : { y | f1 y - f2 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf1_c.sub hf2_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf1_0, hf2_0]; exact h12)))
    refine ⟨rb, f0, f1, f2, hrb, hf0_0, hf1_0, hf2_0,
      hf0_sm.mono (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _))),
      hf1_sm.mono (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))),
      hf2_sm.mono (Metric.ball_subset_ball (min_le_right _ _)),
      fun y hy => ⟨hf0_d y (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hy),
        hf1_d y (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hy),
        hf2_d y (Metric.ball_subset_ball (min_le_right _ _) hy)⟩, ?_⟩
    filter_upwards [Metric.ball_mem_nhds y₀ hrb0, Metric.ball_mem_nhds y₀ hrb1,
      Metric.ball_mem_nhds y₀ hrb2, hne01, hne02, hne12] with y hy0 hy1 hy2 h01' h02' h12'
    have h01y : f0 y ≠ f1 y := sub_ne_zero.mp h01'
    have h02y : f0 y ≠ f2 y := sub_ne_zero.mp h02'
    have h12y : f1 y ≠ f2 y := sub_ne_zero.mp h12'
    have hcop : ∀ {a b : ℂ}, a ≠ b → IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
      intro a b hab
      refine ⟨Polynomial.C ((b - a)⁻¹), Polynomial.C (-(b - a)⁻¹), ?_⟩
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
            Polynomial.C (-(b - a)⁻¹) * (Polynomial.X - Polynomial.C b)
          = Polynomial.C ((b - a)⁻¹ * (b - a)) := by simp only [map_sub, map_mul, map_neg]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
    have hdvd : (Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
        (Polynomial.X - Polynomial.C (f2 y)) ∣ qfAtY y :=
      ((hcop h02y).mul_left (hcop h12y)).mul_dvd
        ((hcop h01y).mul_dvd
          (Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, qfAtY_eval]; exact (hf0_p y hy0).1))
          (Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, qfAtY_eval]; exact (hf1_p y hy1).1)))
        (Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, qfAtY_eval]; exact (hf2_p y hy2).1))
    obtain ⟨q, hq⟩ := hdvd
    have hmonP : ((Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
        (Polynomial.X - Polynomial.C (f2 y))).Monic :=
      ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul (Polynomial.monic_X_sub_C _)
    have hdegP : ((Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
        (Polynomial.X - Polynomial.C (f2 y))).natDegree = 3 := by
      rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).ne_zero
        (Polynomial.monic_X_sub_C _).ne_zero,
        Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero (Polynomial.monic_X_sub_C _).ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hq_ne : q ≠ 0 := fun h0 => (qfAtY_monic y).ne_zero (by rw [hq, h0, mul_zero])
    have hdeg_q : q.natDegree = 0 := by
      have hsum := Polynomial.natDegree_mul hmonP.ne_zero hq_ne
      rw [← hq, qfAtY_natDegree, hdegP] at hsum; omega
    have hlc_q : q.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hq
      rw [(qfAtY_monic y).leadingCoeff, Polynomial.leadingCoeff_mul, hmonP.leadingCoeff, one_mul] at this
      exact this.symm
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_q]
      have : q.coeff 0 = 1 := by rw [← hdeg_q]; exact hlc_q
      rw [this, map_one]
    have hfac' : qfAtY y = (Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
        (Polynomial.X - Polynomial.C (f2 y)) := by rw [hq, hq1, mul_one]
    have hval : ∀ x : ℂ, x ^ 3 + (-y ^ 2 - 3) * x ^ 2 + (y ^ 3 + 2 * y + 1) * x + (y ^ 2 - 3 * y + 1) =
        x ^ 3 + (-(f0 y + f1 y + f2 y)) * x ^ 2 +
          (f0 y * f1 y + f0 y * f2 y + f1 y * f2 y) * x + (-(f0 y * f1 y * f2 y)) := by
      intro x; have h1 := qfAtY_eval x y; rw [hfac'] at h1
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
      unfold qfPoly at h1; linear_combination -h1
    exact cubicDetPoly_eval_roots F y (f0 y) (f1 y) (f2 y) hfac'
      (by linear_combination -(hval 1 + hval (-1)) / 2 + hval 0)
      (by linear_combination -(hval 1 - hval (-1)) / 2)
      (by linear_combination -hval 0)
  have hF_deriv : ∀ (f : ℂ → ℂ) (y₀ f' : ℂ), HasDerivAt f f' y₀ →
      HasDerivAt (fun y => evalV3 F (f y) y 1)
        (evalV3Dy F (f y₀) y₀ 1 + evalV3Dx F (f y₀) y₀ 1 * f') y₀ := by
    intro f y₀ f' hf
    unfold evalV3 evalV3Dy evalV3Dx; simp only [one_pow, mul_one]
    have h1 := hasDerivAt_id y₀
    have hc := fun k : Fin 10 => hasDerivAt_const y₀ (F k)
    have hd := (((((((((hc 0).add ((hc 1).mul h1)).add ((hc 2).mul (h1.pow 2))).add
      ((hc 3).mul (h1.pow 3))).add ((hc 4).mul hf)).add (((hc 5).mul hf).mul h1)).add
      (((hc 6).mul hf).mul (h1.pow 2))).add ((hc 7).mul (hf.pow 2))).add
      (((hc 8).mul (hf.pow 2)).mul h1)).add ((hc 9).mul (hf.pow 3))
    exact hd.congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply, id_eq]; ring)
  -- Factor qfAtY ystar with xa, xb as first two roots and xc as third!
  obtain ⟨xc, hfac_star⟩ : ∃ xc : ℂ,
      qfAtY ystar = (Polynomial.X - Polynomial.C xa) * (Polynomial.X - Polynomial.C xb) *
        (Polynomial.X - Polynomial.C xc) := by
    obtain ⟨r₀, r₁, r₂, hfac0, _, _, _⟩ := qfAtY_exists_roots ystar
    have hmem : ∀ x, qfPoly x ystar 1 = 0 → x = r₀ ∨ x = r₁ ∨ x = r₂ := fun x hx => by
      have h0 : (qfAtY ystar).eval x = 0 := by rw [qfAtY_eval]; exact hx
      rw [hfac0] at h0; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      rcases mul_eq_zero.mp h0 with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0' | h1'
        · exact Or.inl (sub_eq_zero.mp h0')
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1'))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h2))
    have ha := hmem xa (hQ 0)
    have hb := hmem xb (hSameY ▸ hQ 1)
    rcases ha with rfl | rfl | rfl <;> rcases hb with h | h | h
    · exact absurd h.symm hDiffX
    · subst h; exact ⟨r₂, hfac0⟩
    · subst h; exact ⟨r₁, by rw [hfac0]; ring⟩
    · subst h; exact ⟨r₂, by rw [hfac0]; ring⟩
    · exact absurd h.symm hDiffX
    · subst h; exact ⟨r₀, by rw [hfac0]; ring⟩
    · subst h; exact ⟨r₁, by rw [hfac0]; ring⟩
    · subst h; exact ⟨r₀, by rw [hfac0]; ring⟩
    · exact absurd h.symm hDiffX
  obtain ⟨rbs, fa, fb, fc, hrbs, hfa0, hfb0, hfc0, hfa_sm, hfb_sm, hfc_sm, hf_d, hD_ev_star⟩ :=
    hlocal_fac ystar xa xb xc hfac_star (hUnram 0)
  -- At ystar: D(ystar) = 0 and D'(ystar) = 0, so 2 ≤ D.rootMultiplicity ystar!
  have hD_star0 : D.eval ystar = 0 := by
    have := hD_ev_star.eq_of_nhds
    rw [this, hfa0, hF 0, zero_mul, zero_mul]
  have hD_star_d0 : D.derivative.eval ystar = 0 := by
    have hd_prod := ((hF_deriv fa ystar _ (hf_d ystar (Metric.mem_ball_self hrbs)).1).mul
      (hF_deriv fb ystar _ (hf_d ystar (Metric.mem_ball_self hrbs)).2.1)).mul
      (hF_deriv fc ystar _ (hf_d ystar (Metric.mem_ball_self hrbs)).2.2)
    have huniq := ((D.hasDerivAt ystar).congr_of_eventuallyEq hD_ev_star.symm).unique hd_prod
    simp only [Pi.mul_apply] at huniq
    rw [hfa0, hfb0, hF 0, show evalV3 F xb ystar 1 = 0 from hSameY ▸ hF 1] at huniq
    linear_combination huniq
  have hmult_star_ge2 : 2 ≤ Multiset.count ystar D.roots := by
    rw [Polynomial.count_roots]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hD_star0
    have hq0 : q.eval ystar = 0 := by
      have hd := congrArg (fun P => P.derivative.eval ystar) hq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
      rw [hD_star_d0] at hd; exact hd.symm
    obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
    exact (Polynomial.le_rootMultiplicity_iff hD_ne).mpr ⟨q₂, by rw [hq, hq₂]; ring⟩
  -- For each j : Fin m, (Z j.succ.succ).2 is a root of D (multiplicity ≥ 1)
  have hD_root_rest : ∀ j : Fin m, D.eval (Z j.succ.succ).2 = 0 := by
    intro j
    obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots (Z j.succ.succ).2
    rw [cubicDetPoly_eval_roots F (Z j.succ.succ).2 r₀ r₁ r₂ hfac ha2 ha1 ha0]
    have h0 : (qfAtY (Z j.succ.succ).2).eval (Z j.succ.succ).1 = 0 := by rw [qfAtY_eval]; exact hQ j.succ.succ
    rw [hfac] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    rcases mul_eq_zero.mp h0 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0' | h1'
      · rw [← sub_eq_zero.mp h0', hF j.succ.succ, zero_mul, zero_mul]
      · rw [← sub_eq_zero.mp h1', hF j.succ.succ, mul_zero, zero_mul]
    · rw [← sub_eq_zero.mp h2, hF j.succ.succ, mul_zero]
  let Srest : Finset ℂ := Finset.univ.image (fun j : Fin m => (Z j.succ.succ).2)
  have hstar_notin : ystar ∉ Srest := by
    intro hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; exact hRestNe j hj
  let S : Finset ℂ := insert ystar Srest
  have hsum_le : ∑ y ∈ S, Multiset.count y D.roots ≤ D.roots.card := by
    have h1 : ∑ y ∈ S, Multiset.count y D.roots ≤ ∑ y ∈ D.roots.toFinset, Multiset.count y D.roots := by
      refine Finset.sum_le_sum_of_subset fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hyr
      · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr hD_star0)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyr
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr (hD_root_rest j))
    rwa [Multiset.toFinset_sum_count_eq] at h1
  have hsum_ge : m + 2 ≤ ∑ y ∈ S, Multiset.count y D.roots := by
    rw [Finset.sum_insert hstar_notin]
    have hrest_ge : m ≤ ∑ y ∈ Srest, Multiset.count y D.roots := by
      calc m = Srest.card := by rw [Finset.card_image_of_injective _ hRestInj, Finset.card_fin]
        _ = ∑ _y ∈ Srest, 1 := by simp
        _ ≤ ∑ y ∈ Srest, Multiset.count y D.roots := Finset.sum_le_sum fun y hy => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            exact Multiset.count_pos.mpr ((Polynomial.mem_roots hD_ne).mpr (hD_root_rest j))
    omega
  have hcard_le : D.roots.card ≤ m + 2 := le_trans (Polynomial.card_roots' D) hdeg
  have hdeg_eq : D.natDegree = m + 2 := by have := Polynomial.card_roots' D; omega
  have hS_eq : S = D.roots.toFinset := by
    have hsub : S ⊆ D.roots.toFinset := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hyr
      · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr hD_star0)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyr
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr (hD_root_rest j))
    by_contra hne
    have hss : S ⊂ D.roots.toFinset := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    obtain ⟨w, hw1, hw2⟩ := Finset.exists_of_ssubset hss
    have hlt : ∑ y ∈ S, Multiset.count y D.roots < ∑ y ∈ D.roots.toFinset, Multiset.count y D.roots := by
      have hpos : 0 < Multiset.count w D.roots := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hw1)
      have hsub2 : insert w S ⊆ D.roots.toFinset := Finset.insert_subset hw1 hsub
      have hle2 := Finset.sum_le_sum_of_subset (f := fun y => Multiset.count y D.roots) hsub2
      rw [Finset.sum_insert hw2] at hle2; omega
    rw [Multiset.toFinset_sum_count_eq] at hlt; omega
  have hcnt_star : Multiset.count ystar D.roots = 2 := by
    rw [Finset.sum_insert hstar_notin] at hsum_le
    have hrest_ge : m ≤ ∑ y ∈ Srest, Multiset.count y D.roots := by
      calc m = Srest.card := by rw [Finset.card_image_of_injective _ hRestInj, Finset.card_fin]
        _ = ∑ _y ∈ Srest, 1 := by simp
        _ ≤ ∑ y ∈ Srest, Multiset.count y D.roots := Finset.sum_le_sum fun y hy => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            exact Multiset.count_pos.mpr ((Polynomial.mem_roots hD_ne).mpr (hD_root_rest j))
    omega
  have hcnt_rest : ∀ j : Fin m, Multiset.count (Z j.succ.succ).2 D.roots = 1 := by
    intro j
    have hge1 : 1 ≤ Multiset.count (Z j.succ.succ).2 D.roots :=
      Multiset.count_pos.mpr ((Polynomial.mem_roots hD_ne).mpr (hD_root_rest j))
    by_contra hne
    have hge2 : 2 ≤ Multiset.count (Z j.succ.succ).2 D.roots := by omega
    have hmem : (Z j.succ.succ).2 ∈ Srest := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hrest_ge : m + 1 ≤ ∑ y ∈ Srest, Multiset.count y D.roots := by
      have hsplit := Finset.add_sum_erase Srest (fun y => Multiset.count y D.roots) hmem
      have herase : m - 1 ≤ ∑ y ∈ Srest.erase (Z j.succ.succ).2, Multiset.count y D.roots := by
        calc m - 1 = (Srest.erase (Z j.succ.succ).2).card := by
              rw [Finset.card_erase_of_mem hmem, Finset.card_image_of_injective _ hRestInj, Finset.card_fin]
          _ = ∑ _y ∈ Srest.erase (Z j.succ.succ).2, 1 := by simp
          _ ≤ ∑ y ∈ Srest.erase (Z j.succ.succ).2, Multiset.count y D.roots := Finset.sum_le_sum fun y hy => by
              obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
              exact Multiset.count_pos.mpr ((Polynomial.mem_roots hD_ne).mpr (hD_root_rest j'))
      have hm1 : 1 ≤ m := by
        have := Fin.isLt j; omega
      omega
    rw [Finset.sum_insert hstar_notin] at hsum_le; omega
  -- At ystar: count = 2 implies D''(ystar) ≠ 0, which gives g_a'(ystar) ≠ 0, g_b'(ystar) ≠ 0, AND F(xc, ystar, 1) ≠ 0!
  have hD_star_dd_ne : D.derivative.derivative.eval ystar ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hD_star0
    have hq0 : q.eval ystar = 0 := by
      have hd := congrArg (fun P => P.derivative.eval ystar) hq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
      rw [hD_star_d0] at hd; exact hd.symm
    obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
    have hD_fac2 : D = (Polynomial.X - Polynomial.C ystar) ^ 2 * q₂ := by rw [hq, hq₂]; ring
    have hq2_0 : q₂.eval ystar = 0 := by
      have hdd := congrArg (fun P => P.derivative.derivative.eval ystar) hD_fac2
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Polynomial.derivative_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by norm_num : 2 ≠ 0),
        zero_mul, add_zero, zero_add, Nat.cast_ofNat] at hdd
      rw [h0] at hdd
      have : (2 : ℂ) * q₂.eval ystar = 0 := by linear_combination -hdd
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    obtain ⟨q₃, hq₃⟩ := Polynomial.dvd_iff_isRoot.mpr hq2_0
    have h3 : 3 ≤ Multiset.count ystar D.roots := by
      rw [Polynomial.count_roots]
      exact (Polynomial.le_rootMultiplicity_iff hD_ne).mpr ⟨q₃, by rw [hD_fac2, hq₃]; ring⟩
    omega
  have hstar_simple : evalV3 F xc ystar 1 ≠ 0 ∧
      (evalV3Dy F xa ystar 1 - evalV3Dx F xa ystar 1 * (qfDy xa ystar 1 / qfDx xa ystar 1) ≠ 0) ∧
      (evalV3Dy F xb ystar 1 - evalV3Dx F xb ystar 1 * (qfDy xb ystar 1 / qfDx xb ystar 1) ≠ 0) := by
    let ga : ℂ → ℂ := fun y => evalV3 F (fa y) y 1
    let gb : ℂ → ℂ := fun y => evalV3 F (fb y) y 1
    let gc : ℂ → ℂ := fun y => evalV3 F (fc y) y 1
    have hga_sm : ContDiffOn ℂ (⊤ : ℕ∞) ga (Metric.ball ystar rbs) :=
      contDiffOn_evalV3_comp F hfa_sm contDiffOn_id contDiffOn_const
    have hgb_sm : ContDiffOn ℂ (⊤ : ℕ∞) gb (Metric.ball ystar rbs) :=
      contDiffOn_evalV3_comp F hfb_sm contDiffOn_id contDiffOn_const
    have hgc_sm : ContDiffOn ℂ (⊤ : ℕ∞) gc (Metric.ball ystar rbs) :=
      contDiffOn_evalV3_comp F hfc_sm contDiffOn_id contDiffOn_const
    have hderiv_ev : (fun y => D.derivative.eval y) =ᶠ[𝓝 ystar]
        (fun y => (deriv ga y * gb y + ga y * deriv gb y) * gc y + ga y * gb y * deriv gc y) := by
      filter_upwards [hD_ev_star.eventuallyEq_nhds, Metric.ball_mem_nhds ystar hrbs] with y hy hyb
      have ha' := ((hga_sm.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hyb)).hasDerivAt
      have hb' := ((hgb_sm.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hyb)).hasDerivAt
      have hc' := ((hgc_sm.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hyb)).hasDerivAt
      exact ((D.hasDerivAt y).congr_of_eventuallyEq hy.symm).unique ((ha'.mul hb').mul hc')
    have hga' : HasDerivAt ga (evalV3Dy F xa ystar 1 - evalV3Dx F xa ystar 1 * (qfDy xa ystar 1 / qfDx xa ystar 1)) ystar := by
      refine (hF_deriv fa ystar _ (hf_d ystar (Metric.mem_ball_self hrbs)).1).congr_deriv ?_; rw [hfa0]; ring
    have hgb' : HasDerivAt gb (evalV3Dy F xb ystar 1 - evalV3Dx F xb ystar 1 * (qfDy xb ystar 1 / qfDx xb ystar 1)) ystar := by
      refine (hF_deriv fb ystar _ (hf_d ystar (Metric.mem_ball_self hrbs)).2.1).congr_deriv ?_; rw [hfb0]; ring
    have hga_d_diff : DifferentiableAt ℂ (deriv ga) ystar :=
      (((contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ∞)) Metric.isOpen_ball).mp
        (hga_sm.of_le (by norm_cast))).2.2.differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds ystar hrbs)
    have hgb_d_diff : DifferentiableAt ℂ (deriv gb) ystar :=
      (((contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ∞)) Metric.isOpen_ball).mp
        (hgb_sm.of_le (by norm_cast))).2.2.differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds ystar hrbs)
    have hgc_d_diff : DifferentiableAt ℂ (deriv gc) ystar :=
      (((contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ∞)) Metric.isOpen_ball).mp
        (hgc_sm.of_le (by norm_cast))).2.2.differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds ystar hrbs)
    have hgc_diff : DifferentiableAt ℂ gc ystar :=
      (hgc_sm.differentiableOn (by simp)).differentiableAt (Metric.ball_mem_nhds ystar hrbs)
    have hd_rhs := (((hga_d_diff.hasDerivAt.mul hgb').add
      (hga'.mul hgb_d_diff.hasDerivAt)).mul hgc_diff.hasDerivAt).add
      ((hga'.mul hgb').mul hgc_d_diff.hasDerivAt)
    have hdd_eq := ((D.derivative.hasDerivAt ystar).congr_of_eventuallyEq hderiv_ev.symm).unique hd_rhs
    simp only [Pi.mul_apply, Pi.add_apply] at hdd_eq
    have hga0 : ga ystar = 0 := by dsimp [ga]; rw [hfa0]; exact hF 0
    have hgb0 : gb ystar = 0 := by dsimp [gb]; rw [hfb0]; exact hSameY ▸ hF 1
    rw [hga0, hgb0, hga'.deriv, hgb'.deriv] at hdd_eq
    have hdd_val : D.derivative.derivative.eval ystar =
        2 * (evalV3Dy F xa ystar 1 - evalV3Dx F xa ystar 1 * (qfDy xa ystar 1 / qfDx xa ystar 1)) *
          (evalV3Dy F xb ystar 1 - evalV3Dx F xb ystar 1 * (qfDy xb ystar 1 / qfDx xb ystar 1)) *
          evalV3 F xc ystar 1 := by
      dsimp [gc] at hdd_eq; rw [hfc0] at hdd_eq; linear_combination hdd_eq
    rw [hdd_val] at hD_star_dd_ne
    refine ⟨fun h => hD_star_dd_ne (by rw [h, mul_zero]),
      fun h => hD_star_dd_ne (by rw [h, mul_zero, zero_mul, zero_mul]),
      fun h => hD_star_dd_ne (by rw [h, mul_zero, zero_mul])⟩
  -- For each rest point j : Fin m, count = 1 implies D'(y_j) ≠ 0, hence unique x and simple zero!
  have hrest_simple : ∀ j : Fin m,
      (∀ x : ℂ, qfPoly x (Z j.succ.succ).2 1 = 0 → evalV3 F x (Z j.succ.succ).2 1 = 0 → x = (Z j.succ.succ).1) ∧
      (evalV3Dy F (Z j.succ.succ).1 (Z j.succ.succ).2 1 -
        evalV3Dx F (Z j.succ.succ).1 (Z j.succ.succ).2 1 *
          (qfDy (Z j.succ.succ).1 (Z j.succ.succ).2 1 / qfDx (Z j.succ.succ).1 (Z j.succ.succ).2 1) ≠ 0) := by
    intro j
    set x₀ := (Z j.succ.succ).1; set y₀ := (Z j.succ.succ).2
    have hD'_ne : D.derivative.eval y₀ ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hD_root_rest j)
      have hq0 : q.eval y₀ = 0 := by
        have hd := congrArg (fun P => P.derivative.eval y₀) hq
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          show y₀ - (Z j.succ.succ).2 = 0 from sub_self y₀, zero_mul, add_zero] at hd
        rw [h0] at hd; exact hd.symm
      obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
      have h2 : 2 ≤ Multiset.count y₀ D.roots := by
        rw [Polynomial.count_roots]
        exact (Polynomial.le_rootMultiplicity_iff hD_ne).mpr ⟨q₂, by rw [hq, hq₂]; ring⟩
      have h1 : Multiset.count y₀ D.roots = 1 := hcnt_rest j
      omega
    obtain ⟨r₀, r₁, r₂, hfac0, _, _, _⟩ := qfAtY_exists_roots y₀
    obtain ⟨x1, x2, hfac_y0⟩ : ∃ x1 x2 : ℂ,
        qfAtY y₀ = (Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x1) *
          (Polynomial.X - Polynomial.C x2) := by
      have h0 : (qfAtY y₀).eval x₀ = 0 := by rw [qfAtY_eval]; exact hQ j.succ.succ
      rw [hfac0] at h0; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      rcases mul_eq_zero.mp h0 with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0' | h1'
        · rw [sub_eq_zero.mp h0']; exact ⟨r₁, r₂, hfac0⟩
        · rw [sub_eq_zero.mp h1']; exact ⟨r₀, r₂, by rw [hfac0]; ring⟩
      · rw [sub_eq_zero.mp h2]; exact ⟨r₀, r₁, by rw [hfac0]; ring⟩
    obtain ⟨rb, f0, f1, f2, hrb, hf0_0, hf1_0, hf2_0, _, _, _, hf_d', hD_ev⟩ :=
      hlocal_fac y₀ x₀ x1 x2 hfac_y0 (hUnram j.succ.succ)
    have hd_prod := ((hF_deriv f0 y₀ _ (hf_d' y₀ (Metric.mem_ball_self hrb)).1).mul
      (hF_deriv f1 y₀ _ (hf_d' y₀ (Metric.mem_ball_self hrb)).2.1)).mul
      (hF_deriv f2 y₀ _ (hf_d' y₀ (Metric.mem_ball_self hrb)).2.2)
    have huniq := ((D.hasDerivAt y₀).congr_of_eventuallyEq hD_ev.symm).unique hd_prod
    simp only [Pi.mul_apply] at huniq
    rw [hf0_0, hf1_0, hf2_0, hF j.succ.succ] at huniq
    have hD'_eq : D.derivative.eval y₀ =
        (evalV3Dy F x₀ y₀ 1 - evalV3Dx F x₀ y₀ 1 * (qfDy x₀ y₀ 1 / qfDx x₀ y₀ 1)) *
          evalV3 F x1 y₀ 1 * evalV3 F x2 y₀ 1 := by linear_combination huniq
    rw [hD'_eq] at hD'_ne
    have hF1_ne : evalV3 F x1 y₀ 1 ≠ 0 := fun h => hD'_ne (by rw [h, mul_zero, zero_mul])
    have hF2_ne : evalV3 F x2 y₀ 1 ≠ 0 := fun h => hD'_ne (by rw [h, mul_zero])
    refine ⟨fun x hQx hFx => ?_, fun h => hD'_ne (by rw [h, zero_mul, zero_mul])⟩
    have h0 : (qfAtY y₀).eval x = 0 := by rw [qfAtY_eval]; exact hQx
    rw [hfac_y0] at h0; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    rcases mul_eq_zero.mp h0 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0' | h1'
      · exact sub_eq_zero.mp h0'
      · exact absurd (sub_eq_zero.mp h1' ▸ hFx) hF1_ne
    · exact absurd (sub_eq_zero.mp h2 ▸ hFx) hF2_ne
  refine ⟨hdeg_eq, ?_, ?_⟩
  · intro x y hQx hFx
    have hDy : D.eval y = 0 := by
      obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots y
      rw [cubicDetPoly_eval_roots F y r₀ r₁ r₂ hfac ha2 ha1 ha0]
      have h0 : (qfAtY y).eval x = 0 := by rw [qfAtY_eval]; exact hQx
      rw [hfac] at h0; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      rcases mul_eq_zero.mp h0 with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0' | h1'
        · rw [← sub_eq_zero.mp h0', hFx, zero_mul, zero_mul]
        · rw [← sub_eq_zero.mp h1', hFx, mul_zero, zero_mul]
      · rw [← sub_eq_zero.mp h2, hFx, mul_zero]
    have hyS : y ∈ S := by rw [hS_eq]; exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr hDy)
    rcases Finset.mem_insert.mp hyS with rfl | hyr
    · have h0 : (qfAtY ystar).eval x = 0 := by rw [qfAtY_eval]; exact hQx
      rw [hfac_star] at h0; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      rcases mul_eq_zero.mp h0 with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0' | h1'
        · exact ⟨0, Prod.ext (sub_eq_zero.mp h0').symm rfl⟩
        · exact ⟨1, Prod.ext (sub_eq_zero.mp h1').symm hSameY.symm⟩
      · exact absurd (sub_eq_zero.mp h2 ▸ hFx) hstar_simple.1
    · obtain ⟨j, _, hjy⟩ := Finset.mem_image.mp hyr
      exact ⟨j.succ.succ, Prod.ext ((hrest_simple j).1 x (hjy ▸ hQx) (hjy ▸ hFx)).symm hjy⟩
  · intro j
    refine Fin.cases hstar_simple.2.1 (Fin.cases ?_ (fun k => (hrest_simple k).2)) j
    change evalV3Dy F (Z 1).1 (Z 1).2 1 -
      evalV3Dx F (Z 1).1 (Z 1).2 1 * (qfDy (Z 1).1 (Z 1).2 1 / qfDx (Z 1).1 (Z 1).2 1) ≠ 0
    rw [← hSameY]; exact hstar_simple.2.2

lemma isOpen_inter_dense_ball {E : Type*} [PseudoMetricSpace E] {p : E} {r : ℝ}
    {U V : Set E} (hUo : IsOpen U) (_hVo : IsOpen V)
    (hUd : ∀ W : Set E, IsOpen W → (W ∩ Metric.ball p r).Nonempty → (W ∩ U ∩ Metric.ball p r).Nonempty)
    (hVd : ∀ W : Set E, IsOpen W → (W ∩ Metric.ball p r).Nonempty → (W ∩ V ∩ Metric.ball p r).Nonempty) :
    ∀ W : Set E, IsOpen W → (W ∩ Metric.ball p r).Nonempty → (W ∩ (U ∩ V) ∩ Metric.ball p r).Nonempty := by
  intro W hW hne
  have h1 := hUd W hW hne
  have h2 := hVd (W ∩ U) (hW.inter hUo) (by simpa [Set.inter_assoc] using h1)
  simpa [Set.inter_assoc] using h2


lemma complex_abel_sep6 : ∀ (yA yB yS0 yS1 yS2 : ℂ),
    ‖yA - 1‖ < 1 / 20 → ‖yB - 1‖ < 1 / 20 → ‖yS0 - (-1)‖ < 1 / 20 →
    ‖yS1 - (11 + sqrt37C) / 6‖ < 1 / 20 → ‖yS2 - (11 - sqrt37C) / 6‖ < 1 / 20 →
    (‖yA‖ < 5 ∧ ‖yB‖ < 5 ∧ ‖(0 : ℂ)‖ < 5 ∧ ‖(3 / 2 : ℂ)‖ < 5 ∧ ‖yS0‖ < 5 ∧ ‖yS1‖ < 5 ∧ ‖yS2‖ < 5) ∧
    (yA ≠ 0 ∧ yA ≠ 3 / 2 ∧ yA ≠ yS0 ∧ yA ≠ yS1 ∧ yA ≠ yS2 ∧
     yB ≠ 0 ∧ yB ≠ 3 / 2 ∧ yB ≠ yS0 ∧ yB ≠ yS1 ∧ yB ≠ yS2 ∧
     (0 : ℂ) ≠ 3 / 2 ∧ (0 : ℂ) ≠ yS0 ∧ (0 : ℂ) ≠ yS1 ∧ (0 : ℂ) ≠ yS2 ∧
     (3 / 2 : ℂ) ≠ yS0 ∧ (3 / 2 : ℂ) ≠ yS1 ∧ (3 / 2 : ℂ) ≠ yS2 ∧
     yS0 ≠ yS1 ∧ yS0 ≠ yS2 ∧ yS1 ≠ yS2) := by
  intro yA yB yS0 yS1 yS2 hA hB h0 h1 h2
  have hbd := sqrt37C_re_bounds
  have hre_dist : ∀ u c : ℂ, ‖u - c‖ < 1 / 20 → |u.re - c.re| < 1 / 20 := fun u c h => by
    have := Complex.abs_re_le_norm (u - c); simp only [Complex.sub_re] at this; linarith
  have hA_re := hre_dist yA 1 hA; have hB_re := hre_dist yB 1 hB; have h0_re := hre_dist yS0 (-1) h0
  have h1_re := hre_dist yS1 ((11 + sqrt37C) / 6) h1; have h2_re := hre_dist yS2 ((11 - sqrt37C) / 6) h2
  have hr1 : ((11 + sqrt37C) / 6).re = (11 + Real.sqrt 37) / 6 := by simp [sqrt37C]
  have hr2 : ((11 - sqrt37C) / 6).re = (11 - Real.sqrt 37) / 6 := by simp [sqrt37C]
  simp only [Complex.one_re, Complex.neg_re, hr1, hr2, abs_lt] at hA_re hB_re h0_re h1_re h2_re
  have hnorm_le : ∀ u c : ℂ, ‖u - c‖ < 1 / 20 → ‖c‖ < 4 → ‖u‖ < 5 := fun u c h hc => by
    have := norm_add_le (u - c) c; rw [sub_add_cancel] at this; linarith
  have hs37_n : ‖sqrt37C‖ < 6.1 := by
    dsimp [sqrt37C]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; linarith [hbd.2]
  have hc1_n : ‖(11 + sqrt37C) / 6‖ < 4 := by
    rw [norm_div, Complex.norm_ofNat]; have := norm_add_le (11 : ℂ) sqrt37C; rw [Complex.norm_ofNat] at this; linarith
  have hc2_n : ‖(11 - sqrt37C) / 6‖ < 4 := by
    rw [norm_div, Complex.norm_ofNat]; have := norm_sub_le (11 : ℂ) sqrt37C; rw [Complex.norm_ofNat] at this; linarith
  refine ⟨⟨hnorm_le yA 1 hA (by norm_num), hnorm_le yB 1 hB (by norm_num), by norm_num, by norm_num,
    hnorm_le yS0 (-1) h0 (by norm_num), hnorm_le yS1 _ h1 hc1_n, hnorm_le yS2 _ h2 hc2_n⟩, ?_⟩
  have hre_ne : ∀ u v : ℂ, u.re ≠ v.re → u ≠ v := fun u v h heq => h (congrArg Complex.re heq)
  refine ⟨hre_ne _ _ (by simp; linarith), hre_ne _ _ (by norm_num; linarith),
    hre_ne _ _ (by linarith), hre_ne _ _ (by linarith), hre_ne _ _ (by linarith),
    hre_ne _ _ (by simp; linarith), hre_ne _ _ (by norm_num; linarith),
    hre_ne _ _ (by linarith), hre_ne _ _ (by linarith), hre_ne _ _ (by linarith),
    by norm_num, hre_ne _ _ (by simp; linarith), hre_ne _ _ (by simp; linarith), hre_ne _ _ (by simp; linarith),
    hre_ne _ _ (by norm_num; linarith), hre_ne _ _ (by norm_num; linarith), hre_ne _ _ (by norm_num; linarith),
    hre_ne _ _ (by linarith), hre_ne _ _ (by linarith), hre_ne _ _ (by linarith)⟩

lemma complex_abel_pick_ne : ∀ (a : ℂ) (r : ℝ) (_ : 0 < r) (S : Finset ℂ), ∃ z ∈ Metric.ball a r, z ∉ S := by
  intro a r hr S
  by_contra hall; push Not at hall
  have hinf : (Metric.ball a r).Infinite := by
    refine Set.Infinite.mono (s := (fun n : ℕ => a + (((r / (2 * (n + 2) : ℝ)) : ℝ) : ℂ)) '' Set.univ) ?_ ?_
    · rintro _ ⟨n, _, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact div_lt_self hr (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
    · refine Set.infinite_univ.image fun m _ n _ hmn => ?_
      have hre := congrArg Complex.re (add_left_cancel hmn)
      simp only [Complex.ofReal_re] at hre
      have hden : (2 * ((m : ℝ) + 2)) = 2 * ((n : ℝ) + 2) := by
        have h1 := (div_eq_div_iff (by positivity) (by positivity)).mp hre; nlinarith
      exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  exact hinf (S.finite_toSet.subset hall)

end BdmtvSplitCartan13.Stage3

end MergedPart1
