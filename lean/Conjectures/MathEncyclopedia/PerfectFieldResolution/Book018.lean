import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Valuation.ValuationSubring
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book006
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book009
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book015
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book016
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book017

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.RingTheory.LogValuation.Residue
section
/-!
# Valuation rings and residue fields for log-valued fields

For `v : LogValuation K Γ` with `K` a field, we expose the mathlib valuation subring
as `v.ring` and its residue field as `v.Residue`. When working over
`k` with trivially valued image (`[v.Trivial k]`), these carry the
natural `k`-algebra structures.

`v.residue : K → v.Residue` is a convenient way to write the residue
without dependent proofs of integrality at every occurrence: use residues of
integral elements and give any others the value zero.
Use `v.residue_eq_iff`, `v.residue_ne_zero_iff`, `v.exists_residue`.

We include functoriality for ring and algebra maps. In particular when
`v : LogValuation K Γ`, `w : LogValuation L Γ`, and `h : ∀ x, w (algebraMap K L x) = v x`,
write

    letI := v.residueAlgebra w h

to install the residue field extension as a local instance. Use
`v.algebraMap_residue` as the rewrite rule describing the map. If both valuations
are trivial over `k` as above and we have `IsScalarTower k K L`, also write

    haveI := v.residueAlgebra_isScalarTower w h k

for compatibility of the three algebra structures. Here, as elsewhere,
keep distinct scalar types and avoid incompatible local choices (e.g., trying
to work with two different extensions `v.Residue → w.Residue`).
-/

section
noncomputable section

namespace OAI.RingTheory.LogValuation

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation K Γ)

/-- The valuation subring, with `x ∈ v.ring` iff `v x ≤ 0`. -/
def ring : ValuationSubring K :=
  { v.toValuation.valuationSubring with carrier := {x | v x ≤ 0} }

@[simp] theorem mem_ring {x : K} : x ∈ v.ring ↔ v x ≤ 0 := Iff.rfl

@[simp] theorem coe_le (x : v.ring) : v x ≤ 0 := x.2

theorem ring_eq_valuationSubring : v.ring = v.toValuation.valuationSubring := rfl

theorem mem_maximalIdeal_iff {x : v.ring} :
    x ∈ IsLocalRing.maximalIdeal v.ring ↔ v x < 0 :=
  Valuation.mem_maximalIdeal_iff K v.toValuation (a := x)

theorem isUnit_iff {x : v.ring} : IsUnit x ↔ v x = 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, v.mem_maximalIdeal_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm (v.coe_le _) h, fun h ↦ le_of_eq h.symm⟩

/-- The residue field of a log-valued field. -/
abbrev Residue := IsLocalRing.ResidueField v.ring

/-- Residue of an integral element; zero on nonintegral elements. -/
def residue (x : K) : v.Residue :=
  if h : v x ≤ 0 then IsLocalRing.residue _ ⟨x, h⟩ else 0

variable {x y : K}

theorem residue_of_le (h : v x ≤ 0) :
    v.residue x = IsLocalRing.residue v.ring ⟨x, h⟩ := dite_eq_left h

theorem residue_of_pos (h : 0 < v x) : v.residue x = 0 := dite_eq_right (not_le_of_gt h)

@[simp] theorem residue_coe (x : v.ring) :
    v.residue (x : K) = IsLocalRing.residue v.ring x :=
  v.residue_of_le x.2

theorem residue_eq_zero_iff_of_le (h : v x ≤ 0) :
    v.residue x = 0 ↔ v x < 0 := by
  rw [v.residue_of_le h, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]

theorem residue_of_lt (h : v x < 0) : v.residue x = 0 :=
  (v.residue_eq_zero_iff_of_le h.le).2 h

theorem residue_eq_zero_iff : v.residue x = 0 ↔ v x ≠ 0 := by
  rcases le_or_gt (v x) 0 with h | h
  · rw [v.residue_eq_zero_iff_of_le h, lt_iff_le_and_ne, and_iff_right h]
  · exact iff_of_true (v.residue_of_pos h) h.ne'

theorem residue_ne_zero_iff : v.residue x ≠ 0 ↔ v x = 0 :=
  v.residue_eq_zero_iff.not.trans not_not

@[simp] theorem residue_zero : v.residue 0 = 0 := by
  change v.residue (↑(0 : v.ring)) = 0
  rw [v.residue_coe, map_zero]

@[simp] theorem residue_one : v.residue 1 = 1 := by
  change v.residue (↑(1 : v.ring)) = 1
  rw [v.residue_coe, map_one]

theorem residue_add (hx : v x ≤ 0) (hy : v y ≤ 0) :
    v.residue (x + y) = v.residue x + v.residue y := by
  change v.residue (↑((⟨x, hx⟩ : v.ring) + ⟨y, hy⟩)) = _
  rw [v.residue_coe, map_add, v.residue_of_le hx, v.residue_of_le hy]

theorem residue_mul (hx : v x ≤ 0) (hy : v y ≤ 0) :
    v.residue (x * y) = v.residue x * v.residue y := by
  change v.residue (↑((⟨x, hx⟩ : v.ring) * ⟨y, hy⟩)) = _
  rw [v.residue_coe, map_mul, v.residue_of_le hx, v.residue_of_le hy]

@[simp] theorem residue_neg (x : K) :
    v.residue (-x) = -(v.residue x) := by
  rcases le_or_gt (v x) 0 with h | h
  · exact eq_neg_of_add_eq_zero_left (by rw [← v.residue_add (by rwa [v.map_neg]) h,
      neg_add_cancel, v.residue_zero])
  · rw [v.residue_of_pos h, neg_zero]
    exact v.residue_of_pos (by rwa [v.map_neg])

theorem residue_sub (hx : v x ≤ 0) (hy : v y ≤ 0) :
    v.residue (x - y) = v.residue x - v.residue y := by
  rw [sub_eq_add_neg, v.residue_add hx (by rwa [v.map_neg]), v.residue_neg, sub_eq_add_neg]

theorem residue_eq_iff (hx : v x ≤ 0) (hy : v y ≤ 0) :
    v.residue x = v.residue y ↔ v (x - y) < 0 := by
  rw [← sub_eq_zero, ← v.residue_sub hx hy, v.residue_eq_zero_iff_of_le (v.map_sub_le hx hy)]

theorem residue_mul_of_eq_zero_left (hx : v x = 0) :
    v.residue (x * y) = v.residue x * v.residue y := by
  rcases le_or_gt (v y) 0 with hy | hy
  · exact v.residue_mul hx.le hy
  · rw [v.residue_of_pos hy, mul_zero]
    exact v.residue_of_pos (by rwa [v.map_mul, hx, zero_add])

@[simp] theorem residue_inv (x : K) :
    v.residue x⁻¹ = (v.residue x)⁻¹ := by
  by_cases h : v x = 0
  · have hx : x ≠ 0 := fun e ↦ (v.residue_ne_zero_iff.mpr h) (e ▸ v.residue_zero)
    exact eq_inv_of_mul_eq_one_right (by rw [← v.residue_mul_of_eq_zero_left h,
      mul_inv_cancel₀ hx, v.residue_one])
  · have h' : v x⁻¹ ≠ 0 := mt v.toValuation.val_eq_one_iff.mpr h
    rw [v.residue_eq_zero_iff.mpr h, v.residue_eq_zero_iff.mpr h', inv_zero]

theorem residue_div (hy : v y = 0) :
    v.residue (x / y) = v.residue x / v.residue y := by
  have h : v y⁻¹ = 0 := v.toValuation.val_eq_one_iff.mp hy
  rw [div_eq_inv_mul, v.residue_mul_of_eq_zero_left h, v.residue_inv, div_eq_inv_mul]

@[simp] theorem residue_pow (x : K) (n : ℕ) :
    v.residue (x ^ n) = v.residue x ^ n := by
  rcases le_or_gt (v x) 0 with hx | hx
  · change v.residue (↑((⟨x, hx⟩ : v.ring) ^ n)) = _
    rw [v.residue_coe, map_pow, v.residue_of_le hx]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [v.residue_of_pos hx, zero_pow hn]
  exact v.residue_of_pos (by
    change 1 < v.toValuation _
    rw [map_pow]
    exact one_lt_pow₀ hx hn)

@[simp] theorem residue_zpow (x : K) (n : ℤ) :
    v.residue (x ^ n) = v.residue x ^ n := by
  cases n with
  | ofNat k => simp
  | negSucc k => rw [zpow_negSucc, zpow_negSucc, v.residue_inv, v.residue_pow]

variable {ι : Type*} {s : Finset ι} {f : ι → K}

theorem residue_sum (h : ∀ i ∈ s, v (f i) ≤ 0) :
    v.residue (∑ i ∈ s, f i) = ∑ i ∈ s, v.residue (f i) := by
  let g (i : s) : v.ring := ⟨_, h i i.2⟩
  rw [← s.sum_attach (fun i ↦ v.residue (f i)), ← s.sum_attach f]
  change v.residue (∑ i ∈ s.attach, ↑(g i)) = ∑ i ∈ s.attach, v.residue ↑(g i)
  simp only [← AddSubmonoidClass.coe_finsetSum, v.residue_coe, map_sum]

theorem residue_prod (h : ∀ i ∈ s, v (f i) ≤ 0) :
    v.residue (∏ i ∈ s, f i) = ∏ i ∈ s, v.residue (f i) := by
  let g (i : s) : v.ring := ⟨_, h i i.2⟩
  rw [← s.prod_attach (fun i ↦ v.residue (f i)), ← s.prod_attach f]
  change v.residue (∏ i ∈ s.attach, ↑(g i)) = ∏ i ∈ s.attach, v.residue ↑(g i)
  simp only [← SubmonoidClass.coe_finsetProd, v.residue_coe, map_prod]

theorem exists_residue (y : v.Residue) : ∃ x : K, v x ≤ 0 ∧ v.residue x = y := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := v.ring) y
  exact ⟨x, x.2, v.residue_coe _⟩

theorem exists_residue_ne {y : v.Residue} (hy : y ≠ 0) :
    ∃ x : K, v x = 0 ∧ v.residue x = y := by
  obtain ⟨x, _, rfl⟩ := v.exists_residue y
  exact ⟨x, v.residue_ne_zero_iff.mp hy, rfl⟩

theorem residue_surjective : Function.Surjective v.residue := by
  intro y
  obtain ⟨x, _, e⟩ := v.exists_residue y
  exact ⟨x, e⟩

section Algebra

variable (k : Type*) [Field k] [Algebra k K] [v.Trivial k]

/-- The valuation ring viewed as a `k`-subalgebra. -/
def ringSubalgebra : Subalgebra k K :=
  { v.ring.toSubring with algebraMap_mem' := v.trivial_le }

/-- `k`-algebra structure on the valuation ring when `v` is trivial on `k`.
This also gives a `k`-algebra structure on `v.Residue`. -/
instance : Algebra k v.ring :=
  inferInstanceAs (Algebra k (v.ringSubalgebra k))

instance : IsScalarTower k v.ring K := by
  apply IsScalarTower.of_algebraMap_eq
  intro
  rfl

@[simp] theorem coe_algebraMap (x : k) :
    (algebraMap k v.ring x : K) = algebraMap k K x := rfl

@[simp] theorem residue_algebraMap (x : k) :
    v.residue (algebraMap k K x) = algebraMap k v.Residue x :=
  v.residue_coe (algebraMap k v.ring x)

variable {k}

@[simp] theorem coe_smul (c : k) (x : v.ring) :
    (↑(c • x) : K) = c • (x : K) := rfl

theorem residue_smul (c : k) (x : K) :
    v.residue (c • x) = c • v.residue x := by
  rcases eq_or_ne c 0 with rfl | h
  · simp
  · rw [Algebra.smul_def, Algebra.smul_def,
      v.residue_mul_of_eq_zero_left (v.trivial h), v.residue_algebraMap]

variable (k) (k' : Type*) [Field k'] [Algebra k' K] [v.Trivial k'] [Algebra k k']
  [IsScalarTower k k' K]

instance : IsScalarTower k k' v.ring := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  apply Subtype.ext
  simp only [coe_algebraMap]
  exact IsScalarTower.algebraMap_apply k k' K x

end Algebra

@[simp] theorem residue_natCast (n : ℕ) : v.residue n = n := by
  change v.residue (↑(n : v.ring)) = _
  rw [v.residue_coe, map_natCast]

@[simp] theorem residue_intCast (n : ℤ) : v.residue n = n := by
  change v.residue (↑(n : v.ring)) = _
  rw [v.residue_coe, map_intCast]

@[simp] theorem residue_ofNat (n : ℕ) [n.AtLeastTwo] :
    v.residue ofNat(n) = ofNat(n) := v.residue_natCast n

instance (p : ℕ) [CharP K p] : CharP v.ring p := by
  constructor
  intro n
  exact (Subtype.val_injective.eq_iff.symm).trans (CharP.cast_eq_zero_iff K p n)

instance (p : ℕ) [CharP K p] [hp : Fact p.Prime] : CharP v.Residue p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).2
  rw [← v.residue_natCast, CharP.cast_eq_zero, v.residue_zero]

end OAI.RingTheory.LogValuation

namespace OAI.RingTheory.LogValuation

variable {A K Γ : Type*} [CommRing A] [Field K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation K Γ)

/-! ## Universal property -/

/-- The map from the residue field induced by a ring homomorphism from the valuation
ring sending every element of strictly negative value to zero. -/
def residueLift (f : v.ring →+* A) (hf : ∀ x : v.ring, v x < 0 → f x = 0) : v.Residue →+* A :=
  Ideal.Quotient.lift _ f (fun x hx ↦ hf x (v.mem_maximalIdeal_iff.mp hx))

@[simp] theorem residueLift_residue_of_mem (f : v.ring →+* A) (hf) (x : v.ring) :
    v.residueLift f hf (IsLocalRing.residue v.ring x) = f x := rfl

theorem residueLift_residue (f : v.ring →+* A) (hf) {x : K} (hx : v x ≤ 0) :
    v.residueLift f hf (v.residue x) = f ⟨x, hx⟩ := by
  rw [v.residue_of_le hx, v.residueLift_residue_of_mem]

/-! ## Reduction along an integral homomorphism -/

section

/-- Compose a ring homomorphism taking integral values with the residue map. -/
def residueHom (f : A →+* K) (hf : ∀ x, v (f x) ≤ 0) : A →+* v.Residue :=
  (IsLocalRing.residue v.ring).comp (f.codRestrict _ hf)

theorem residueHom_apply (f : A →+* K) (hf) (x : A) :
    v.residueHom f hf x = v.residue (f x) :=
  (v.residue_of_le (hf x)).symm

variable {k : Type*} [Field k] [Algebra k A] [Algebra k K] [v.Trivial k]

/-- Compose an algebra homomorphism taking integral values with the residue map. -/
def residueAlgHom (f : A →ₐ[k] K) (hf : ∀ x, v (f x) ≤ 0) : A →ₐ[k] v.Residue :=
  { v.residueHom f.toRingHom hf with
    commutes' := fun c ↦ (v.residueHom_apply _ _ _).trans (by
      change v.residue (f _) = _
      rw [f.commutes, v.residue_algebraMap]) }

theorem residueAlgHom_apply (f : A →ₐ[k] K) (hf) (x : A) :
    v.residueAlgHom f hf x = v.residue (f x) :=
  v.residueHom_apply _ _ _

end

/-! ## The map on residues -/

variable {L : Type*} [Field L]

section Heterogeneous

variable {Δ : Type*} [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  (w : LogValuation L Δ) (f : K →+* L) (hf : ∀ x, w (f x) ≤ 0 ↔ v x ≤ 0)
include hf

private theorem lt_map_iff (x : K) : w (f x) < 0 ↔ v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hL : w (f x) < 0 ↔ 0 < w ((f x)⁻¹) :=
    w.toValuation.val_lt_one_iff ((map_ne_zero f).mpr hx)
  have hK : v x < 0 ↔ 0 < v x⁻¹ := v.toValuation.val_lt_one_iff hx
  rw [hL, hK, ← map_inv₀, ← not_le, hf, not_le]

/-- Induced map of residue fields (version for different value groups). -/
def residueMapOfIntegralIff : v.Residue →+* w.Residue :=
  v.residueLift (w.residueHom (f.comp (algebraMap v.ring K)) (fun x ↦ (hf _).mpr x.2)) (by
    intro x hx
    rw [w.residueHom_apply]
    exact w.residue_of_lt ((lt_map_iff v w f hf _).mpr hx))

theorem residueMapOfIntegralIff_residue (x : K) : v.residueMapOfIntegralIff w f hf (v.residue x) = w.residue (f x) := by
  rcases le_or_gt (v x) 0 with h | h
  · rw [residueMapOfIntegralIff, v.residueLift_residue _ _ h, w.residueHom_apply]; rfl
  · rw [v.residue_of_pos h, map_zero, w.residue_of_pos (not_le.mp ((hf x).not.mpr (not_le.mpr h)))]

end Heterogeneous

variable (w : LogValuation L Γ)

section

variable (f : K →+* L) (hf : ∀ x, w (f x) = v x)
include hf

/-- Induced map of residue fields. -/
def residueMap : v.Residue →+* w.Residue :=
  v.residueMapOfIntegralIff w f (fun x ↦ by rw [hf])

theorem residueMap_residue (x : K) : v.residueMap w f hf (v.residue x) = w.residue (f x) :=
  v.residueMapOfIntegralIff_residue _ _ _ x

theorem residueMap_comp {M : Type*} [Field M] (u : LogValuation M Γ)
    (g : L →+* M) (hg : ∀ y, u (g y) = w y) :
    (w.residueMap u g hg).comp (v.residueMap w f hf) =
      v.residueMap u (g.comp f) (fun x ↦ (hg _).trans (hf x)) := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := v.residue_surjective x
  rw [RingHom.comp_apply, v.residueMap_residue, w.residueMap_residue, v.residueMap_residue, RingHom.comp_apply]

theorem surjective_residueMap_of_surjective (h : Function.Surjective f) :
    Function.Surjective (v.residueMap w f hf) := by
  intro y
  obtain ⟨y, rfl⟩ := w.residue_surjective y
  obtain ⟨x, rfl⟩ := h y
  exact ⟨v.residue x, v.residueMap_residue w f hf x⟩

theorem surjective_residueMap_iff :
    Function.Surjective (v.residueMap w f hf) ↔
      ∀ y : L, w y ≤ 0 → ∃ x, w (f x - y) < 0 := by
  constructor
  · intro h y hy
    obtain ⟨x, hx⟩ := h (w.residue y)
    obtain ⟨x, hxv, rfl⟩ := v.exists_residue x
    rw [v.residueMap_residue, w.residue_eq_iff (by rwa [hf]) hy] at hx
    exact ⟨x, hx⟩
  · intro h y
    obtain ⟨y, hy, rfl⟩ := w.exists_residue y
    obtain ⟨x, hx⟩ := h y hy
    refine ⟨v.residue x, ?_⟩
    rw [v.residueMap_residue, w.residue_eq_iff _ hy]
    · exact hx
    · exact sub_add_cancel (f x) y ▸ w.map_add_le hx.le hy

end

theorem residueMap_id :
    v.residueMap v (RingHom.id K) (fun _ ↦ rfl) = RingHom.id v.Residue := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := v.residue_surjective x
  exact v.residueMap_residue _ _ _ x

section

variable {k : Type*} [Field k] [Algebra k K] [Algebra k L] [v.Trivial k] [w.Trivial k]

/-- Induced map of residue fields as a `k`-algebra homomorphism. -/
def residueAlgMap (f : K →ₐ[k] L) (hf : ∀ x, w (f x) = v x) :
    v.Residue →ₐ[k] w.Residue :=
  { v.residueMap w f.toRingHom hf with
    commutes' := by
      intro c
      change v.residueMap w f.toRingHom hf (algebraMap _ _ c) = _
      rw [← v.residue_algebraMap, v.residueMap_residue]
      change w.residue (f _) = _
      rw [f.commutes, w.residue_algebraMap] }

theorem residueAlgMap_residue (f : K →ₐ[k] L) (hf) (x : K) :
    v.residueAlgMap w f hf (v.residue x) = w.residue (f x) :=
  v.residueMap_residue w f.toRingHom hf x

end

section

variable [Algebra K L] (h : ∀ x, w (algebraMap K L x) = v x)
include h

/-- Use as `letI := v.residueAlgebra w h`. Not a global instance. -/
abbrev residueAlgebra : Algebra v.Residue w.Residue :=
  (v.residueMap w (algebraMap K L) h).toAlgebra

theorem algebraMap_residue (x : K) :
    letI := v.residueAlgebra w h
    algebraMap v.Residue w.Residue (v.residue x) = w.residue (algebraMap K L x) :=
  v.residueMap_residue w (algebraMap K L) h x

theorem residueAlgebra_algebraMap :
    letI := v.residueAlgebra w h
    algebraMap v.Residue w.Residue = v.residueMap w (algebraMap K L) h :=
  rfl

theorem residueAlgebra_isScalarTower (k : Type*) [Field k] [Algebra k K] [Algebra k L]
    [IsScalarTower k K L] [v.Trivial k] [w.Trivial k] :
    letI := v.residueAlgebra w h
    IsScalarTower k v.Residue w.Residue := by
  let := v.residueAlgebra w h
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [← v.residue_algebraMap, v.algebraMap_residue, ← w.residue_algebraMap,
      IsScalarTower.algebraMap_apply k K L c]

theorem residueAlgebra_isScalarTower_residue {M : Type*} [Field M]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (u : LogValuation M Γ) (h' : ∀ y, u (algebraMap L M y) = w y)
    (h'' : ∀ x, u (algebraMap K M x) = v x) :
    letI := v.residueAlgebra w h
    letI := w.residueAlgebra u h'
    letI := v.residueAlgebra u h''
    IsScalarTower v.Residue w.Residue u.Residue := by
  let := v.residueAlgebra w h
  let := w.residueAlgebra u h'
  let := v.residueAlgebra u h''
  apply IsScalarTower.of_algebraMap_eq
  intro x
  obtain ⟨x, rfl⟩ := v.residue_surjective x
  rw [v.algebraMap_residue, v.algebraMap_residue, w.algebraMap_residue,
      IsScalarTower.algebraMap_apply K L M x]

end

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Residue


-- >>> OAI.RingTheory.LogValuation.GradedResidue
section
/-!
# Associated graded ring as algebra over residue field

For a log-valued field, the residue field identifies with the degree-zero part.
We therefore equip `v.AssociatedGraded` with the `v.Residue`-algebra instance.
It is compatible with the instances over trivially valued ground fields.
(Don't also use `Algebra v.Residue K` with `v.Trivial v.Residue`;
that could cause instance conflicts.)
-/

noncomputable section

namespace OAI.RingTheory.LogValuation

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : LogValuation K Γ)

private def lift : v.ring →+* v.AssociatedGraded where
  toFun x := v.initialForm 0 x
  map_zero' := v.initialForm_zero 0
  map_one' := v.initialForm_one
  map_add' x y := v.initialForm_add x.2 y.2
  map_mul' x y := by rw [← v.initialForm_mul x.2 y.2, add_zero]; rfl


instance : Algebra v.Residue v.AssociatedGraded :=
  (v.residueLift v.lift (fun _ hx ↦ v.initialForm_eq_zero_of_lt hx)).toAlgebra

theorem algebraMap_graded_residue_of_mem (x : v.ring) :
    algebraMap v.Residue v.AssociatedGraded (IsLocalRing.residue v.ring x) = v.initialForm 0 x :=
  v.residueLift_residue_of_mem _ _ x

theorem algebraMap_graded_residue (x : K) :
    algebraMap v.Residue v.AssociatedGraded (v.residue x) = v.initialForm 0 x := by
  rcases le_or_gt (v x) 0 with hx | hx
  · rw [v.residue_of_le hx]
    exact v.algebraMap_graded_residue_of_mem ⟨x, hx⟩
  · rw [v.residue_of_pos hx, map_zero, v.initialForm_eq_zero.mpr hx.ne']

instance : v.grading.DegreeZeroScalars v.Residue where
  hasDegree c := by
    obtain ⟨x, rfl⟩ := v.residue_surjective c
    rw [v.algebraMap_graded_residue]
    exact v.hasDegree_initialForm ..

instance (k : Type*) [Field k] [Algebra k K] [v.Trivial k] :
    IsScalarTower k v.Residue v.AssociatedGraded := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [← v.residue_algebraMap, v.algebraMap_graded_residue, v.initialForm_algebraMap]

theorem hasDegree_zero_iff {a : v.AssociatedGraded} :
    v.grading.HasDegree 0 a ↔ ∃ c, algebraMap v.Residue v.AssociatedGraded c = a := by
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := v.exists_initialForm h
    exact ⟨v.residue x, v.algebraMap_graded_residue x⟩
  · rintro ⟨c, rfl⟩; exact v.grading.hasDegree_algebraMap c

theorem proj_zero_principalSymbol (x : K) :
    v.grading.proj 0 (v.principalSymbol x) = algebraMap v.Residue v.AssociatedGraded (v.residue x) := by
  rw [v.algebraMap_graded_residue]
  by_cases h : v.value x = 0
  · rw [← h, (v.hasDegree_principalSymbol x).proj_eq, v.initialForm_value]
  · rw [(v.hasDegree_principalSymbol x).proj_eq_zero h]
    exact (v.initialForm_eq_zero.mpr fun hx ↦ h (v.value_eq hx)).symm

variable {x y : K} {d : Γ}

theorem residue_smul_principalSymbol (hx : v x = 0) (y : K) :
    v.residue x • v.principalSymbol y = v.principalSymbol (x * y) := by
  rw [Algebra.smul_def, v.algebraMap_graded_residue, v.initialForm_eq_principalSymbol hx, map_mul]

theorem residue_div_smul_principalSymbol (x : K) (hy : y ≠ 0) :
    v.residue (x / y) • v.principalSymbol y = v.grading.proj (v.value y) (v.principalSymbol x) := by
  rw [Algebra.smul_def, ← v.proj_zero_principalSymbol, ← (v.hasDegree_principalSymbol y).proj_mul_right,
    ← map_mul, div_mul_cancel₀ _ hy, zero_add]

theorem graded_proportional {a b : v.AssociatedGraded} (ha : v.grading.HasDegree d a)
    (hb : v.grading.HasDegree d b) (hb' : b ≠ 0) :
    ∃ c : v.Residue, c • b = a := by
  obtain ⟨x, rfl⟩ := v.exists_principalSymbol ha.isHomogeneous
  obtain ⟨y, hy, rfl⟩ := v.exists_principalSymbol_of_ne_zero hb hb'
  have hy' : y ≠ 0 := by simpa using hb'
  exact ⟨v.residue (x / y), by rw [v.residue_div_smul_principalSymbol x hy', v.value_eq hy, ha.proj_eq]⟩

variable {L : Type*} [Field L] (w : LogValuation L Γ)

theorem gradedMap_algebraMap_residue (f : K →+* L) (hf : ∀ x, w (f x) = v x) (c : v.Residue) :
    v.gradedMap w f (fun x ↦ (hf x).le) (algebraMap v.Residue v.AssociatedGraded c) =
      algebraMap w.Residue w.AssociatedGraded (v.residueMap w f hf c) := by
  obtain ⟨x, rfl⟩ := v.residue_surjective c
  rw [v.algebraMap_graded_residue, v.residueMap_residue, w.algebraMap_graded_residue]
  exact v.gradedMap_initialForm_of_eq _ _ _ (hf x) _

theorem gradedAlgebra_algebraMap_residue [Algebra K L] (h : ∀ x, w (algebraMap K L x) = v x)
    (c : v.Residue) :
    letI := v.gradedAlgebra w h
    letI := v.residueAlgebra w h
    algebraMap v.AssociatedGraded w.AssociatedGraded (algebraMap v.Residue v.AssociatedGraded c) =
      algebraMap w.Residue w.AssociatedGraded (algebraMap v.Residue w.Residue c) :=
  v.gradedMap_algebraMap_residue w (algebraMap K L) h c

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.GradedResidue


-- >>> OAI.RingTheory.LogValuation.AbhyankarResidue
section
/-!
# Residue transcendence degree

The decomposition
`rationalRank` + residue transcendence degree = associated graded transcendence degree.
Also, for Abhyankar valuations on function fields, finite generation
of the residue extension and of the graded algebra over the residue field.
-/

section

open Function Set

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {K Γ ι : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation K Γ) {x : ι → K}

private lemma proportional {d} {a b : v.AssociatedGraded} (ha : v.grading.HasDegree d a)
    (hb : v.grading.HasDegree d b) (hn : b ≠ 0) : ∃ c : v.Residue, a = c • b :=
  (v.graded_proportional ha hb hn).imp fun _ => Eq.symm

lemma linearIndependent_residue_iff :
    LinearIndependent v.Residue (v.principalSymbol ∘ x) ↔ (∀ i, x i ≠ 0) ∧ Injective (v.value ∘ x) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h.ne_zero i, v.grading.injective_of_linearIndependent
      v.proportional (fun i => v.hasDegree_principalSymbol _) h⟩
  · rintro ⟨hne, hinj⟩
    exact v.grading.linearIndependent_of_injective _ (fun i => v.hasDegree_principalSymbol _)
      (fun i => by simpa using hne i) hinj

lemma algebraicIndependent_residue_iff :
    AlgebraicIndependent v.Residue (v.principalSymbol ∘ x) ↔ LinearIndependent ℤ (v.value ∘ x) := by
  constructor
  · intro h
    rw [← linearIndependent_nat_iff]
    exact v.grading.linearIndependent_nat_of_algebraicIndependent v.proportional
      (fun i => v.hasDegree_principalSymbol _) h
  · intro h
    apply v.grading.algebraicIndependent _ (fun i => v.hasDegree_principalSymbol _) _ h
    intro i hi
    exact h.ne_zero i (by simp [value, v.principalSymbol_eq_zero.mp hi])

lemma enatTrdeg_residue_graded : enatTrdeg v.Residue v.AssociatedGraded = v.rationalRank := by
  apply le_antisymm _ (v.rationalRank_le_enatTrdeg_graded_base _)
  obtain ⟨s, hs⟩ := v.exists_isTranscendenceBasis_principalSymbol v.Residue
  exact (enatTrdeg_eq_card hs).le.trans (v.card_le_rationalRank (v.algebraicIndependent_residue_iff.mp hs.1))

section

variable (k : Type*) [Field k] [Algebra k K] [v.Trivial k]

lemma rationalRank_add_enatTrdeg_residue :
    v.rationalRank + enatTrdeg k v.Residue = enatTrdeg k v.AssociatedGraded := by
  rw [add_comm, ← v.enatTrdeg_residue_graded, enatTrdeg_add_eq]

lemma rationalRank_add_enatTrdeg_residue_le : v.rationalRank + enatTrdeg k v.Residue ≤ enatTrdeg k K := by
  rw [v.rationalRank_add_enatTrdeg_residue]
  exact v.enatTrdeg_graded_le k

lemma isAbhyankar_iff_rationalRank_add :
    v.IsAbhyankar k ↔ v.rationalRank + enatTrdeg k v.Residue = enatTrdeg k K := by
  rw [v.rationalRank_add_enatTrdeg_residue]
  rfl

lemma enatTrdeg_residue_le : enatTrdeg k v.Residue ≤ enatTrdeg k K :=
  le_add_self.trans (v.rationalRank_add_enatTrdeg_residue_le k)

variable {k}

lemma enatTrdeg_residue_lt (h : ¬ v.Trivial K) (hfin : enatTrdeg k K < ⊤) :
    enatTrdeg k v.Residue < enatTrdeg k K :=
  (ENat.lt_add_left ((v.enatTrdeg_residue_le k).trans_lt hfin).ne
    (pos_iff_ne_zero.mpr (v.trivial_iff_rationalRank_zero.not.mp h))).trans_le
      (v.rationalRank_add_enatTrdeg_residue_le k)

lemma algebraicIndependent_principalSymbol_sum {τ : Type*} {y : τ → K}
    (hx : LinearIndependent ℤ (v.value ∘ x)) (hy : AlgebraicIndependent k (v.residue ∘ y)) :
    AlgebraicIndependent k (v.principalSymbol ∘ Sum.elim x y) := by
  have e : v.principalSymbol ∘ Sum.elim x y =
      Sum.elim (v.principalSymbol ∘ x) (algebraMap v.Residue v.AssociatedGraded ∘ v.residue ∘ y) := by
    funext i
    cases i with
    | inl => rfl
    | inr j =>
      change v.principalSymbol (y j) = algebraMap v.Residue v.AssociatedGraded (v.residue (y j))
      rw [v.algebraMap_graded_residue, v.initialForm_eq_principalSymbol (v.residue_ne_zero_iff.mp (hy.ne_zero j))]
  rw [e]
  exact hy.sumElim_comp (v.algebraicIndependent_residue_iff.mpr hx)

end

/-- Generation by symbols whose values span the value group (also including
symbols of inverses). -/
lemma eq_top_of_span_value (T : Subalgebra v.Residue v.AssociatedGraded)
    (hm : ∀ i, v.principalSymbol (x i) ∈ T)
    (hi : ∀ i, v.principalSymbol ((x i)⁻¹) ∈ T)
    (h : Submodule.span ℤ (range (v.value ∘ x)) = v.valueGroup) : T = ⊤ := by
  have key (d) (hd : d ∈ v.valueGroup) :
      ∃ a : K, a ≠ 0 ∧ v.value a = d ∧ v.principalSymbol a ∈ T ∧ v.principalSymbol (a⁻¹) ∈ T := by
    have one : ∃ a, a ≠ 0 ∧ v.value a = 0 ∧ v.principalSymbol a ∈ T ∧ v.principalSymbol (a⁻¹) ∈ T :=
      ⟨1, by simp⟩
    change d ∈ v.valueGroup.toAddSubgroup at hd
    rw [← h, Submodule.span_int_eq_addSubgroupClosure] at hd
    induction hd using AddSubgroup.closure_induction with
    | mem _ hd =>
      obtain ⟨i, rfl⟩ := hd
      by_cases hn : x i = 0
      · simpa [hn] using one
      · exact ⟨_, hn, rfl, hm i, hi i⟩
    | zero => exact one
    | add d e _ _ hd he =>
      obtain ⟨a, ha, rfl, ha₁, ha₂⟩ := hd
      obtain ⟨b, hb, rfl, hb₁, hb₂⟩ := he
      refine ⟨_, mul_ne_zero ha hb, v.value_mul ha hb, ?_, ?_⟩
      · rw [map_mul]; exact mul_mem ha₁ hb₁
      · rw [mul_inv, map_mul]; exact mul_mem ha₂ hb₂
    | neg d _ hd =>
      obtain ⟨a, ha, rfl, ha₁, ha₂⟩ := hd
      exact ⟨_, inv_ne_zero ha, v.value_inv a, ha₂, by rwa [inv_inv]⟩
  apply top_unique
  rw [← v.adjoin_range_principalSymbol, Algebra.adjoin_le_iff]
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, ha, e, hma, _⟩ := key _ (v.value_mem_valueGroup y)
  obtain ⟨c, hc⟩ := v.graded_proportional (v.hasDegree_principalSymbol y)
    (e ▸ v.hasDegree_principalSymbol a) (by simpa)
  exact hc ▸ T.smul_mem hma c

lemma adjoin_principalSymbol (h : Submodule.span ℤ (range (v.value ∘ x)) = v.valueGroup) :
    Algebra.adjoin v.Residue (range (v.principalSymbol ∘ x) ∪
      range (fun i => v.principalSymbol ((x i)⁻¹))) = ⊤ :=
  v.eq_top_of_span_value _
    (fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
    (fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) h

lemma span_value_of_basis (b : Module.Basis ι ℤ v.valueGroup)
    (h : ∀ i, v (x i) = ↑(b i : Γ)) :
    Submodule.span ℤ (range (v.value ∘ x)) = v.valueGroup := by
  have e : v.value ∘ x = v.valueGroup.subtype ∘ b :=
    funext fun i => v.value_eq (h i)
  rw [e, range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top, Submodule.range_subtype]

lemma finiteType_residue_graded (h : v.valueGroup.FG) :
    Algebra.FiniteType v.Residue v.AssociatedGraded := by
  obtain ⟨_n, b, _x, _, hx⟩ := v.exists_basis_valueGroup_apply h
  constructor
  exact Subalgebra.fg_def.mpr ⟨_, (finite_range _).union (finite_range _),
    v.adjoin_principalSymbol (v.span_value_of_basis b hx)⟩

variable {k : Type*} [Field k] [Algebra k K] [v.Trivial k]

lemma essFiniteType_residue_of_essFiniteType (h : Algebra.EssFiniteType k (FractionRing v.AssociatedGraded)) :
    Algebra.EssFiniteType k v.Residue :=
  essFiniteType_of_field_embedding
    ((IsScalarTower.toAlgHom k v.AssociatedGraded (FractionRing v.AssociatedGraded)).comp
    (IsScalarTower.toAlgHom k v.Residue v.AssociatedGraded))

lemma essFiniteType_graded_of_essFiniteType (h : Algebra.EssFiniteType k (FractionRing v.AssociatedGraded)) :
    Algebra.EssFiniteType k v.AssociatedGraded :=
  have := v.essFiniteType_residue_of_essFiniteType h
  have := v.finiteType_residue_graded (v.fg_valueGroup_of_essFiniteType h)
  .comp k v.Residue v.AssociatedGraded

namespace IsAbhyankar

variable {v} (hv : v.IsAbhyankar k)
include hv

lemma rationalRank_add_enatTrdeg_residue : v.rationalRank + enatTrdeg k v.Residue = enatTrdeg k K :=
  (v.isAbhyankar_iff_rationalRank_add k).mp hv

variable [Algebra.EssFiniteType k K]

lemma essFiniteType_residue : Algebra.EssFiniteType k v.Residue :=
  v.essFiniteType_residue_of_essFiniteType hv.essFiniteType_fractionRing_graded

lemma essFiniteType_graded : Algebra.EssFiniteType k v.AssociatedGraded :=
  v.essFiniteType_graded_of_essFiniteType hv.essFiniteType_fractionRing_graded

end IsAbhyankar

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.AbhyankarResidue


-- >>> OAI.RingTheory.LogValuation.Subalgebra
section
/-!
# Comparing valuations on a coordinate ring

We represent faithful valuations of a coordinate ring `A` by their extensions
to the whole function field `K`. Between such extensions the pointwise order
reduces to equality. We use instead `v.LeOn A w`, the pointwise order on `A`.

For example, to prove `v (x * y) ≤ w (x * y)` from a comparison `h`, one may
write `exact h (A.mul_mem hx hy)`. For `v.value` rather than `v`, use
`exact h.value_le ...`.
-/

open OAI.RingTheory

section

namespace OAI.RingTheory.LogValuation

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Compare valuations pointwise on a subalgebra. -/
def LeOn (v : LogValuation K Γ) (A : Subalgebra k K) (w : LogValuation K Γ) : Prop :=
  ∀ ⦃x⦄, x ∈ A → v x ≤ w x

variable {A B : Subalgebra k K} {u v w : LogValuation K Γ} {x y : K}

theorem leOn_iff_comap_le :
    v.LeOn A w ↔ v.comap (algebraMap A K) ≤ w.comap (algebraMap A K) :=
  ⟨fun h x => h x.property, fun h x hx => h ⟨x, hx⟩⟩

theorem leOn_iff_value_le :
    v.LeOn A w ↔ ∀ ⦃x⦄, x ∈ A → v.value x ≤ w.value x := by
  unfold LeOn
  apply forall_congr' fun x => forall_congr' fun _ => ?_
  by_cases hx : x = 0
  · simp [hx]
  rw [v.eq_value hx, w.eq_value hx, WithBot.coe_le_coe]

namespace LeOn

theorem value_le (h : v.LeOn A w) (hx : x ∈ A) : v.value x ≤ w.value x :=
  leOn_iff_value_le.mp h hx

theorem of_value_le (h : ∀ ⦃x⦄, x ∈ A → v.value x ≤ w.value x) : v.LeOn A w :=
  leOn_iff_value_le.mpr h

theorem refl : v.LeOn A v :=
  fun _ _ => le_rfl

theorem mono (h : v.LeOn A w) (hs : B ≤ A) : v.LeOn B w :=
  fun _ hx => h (hs hx)

theorem trans (h : u.LeOn A v) (h' : v.LeOn A w) : u.LeOn A w :=
  fun _ hx => (h hx).trans (h' hx)

theorem sandwich (h : u.LeOn A v) (h' : v.LeOn A w) (hx : x ∈ A)
    (heq : u x = w x) :
    u x = v x ∧ v x = w x :=
  ⟨(h hx).antisymm ((h' hx).trans_eq heq.symm),
    (h' hx).antisymm (heq.symm.le.trans (h hx))⟩

theorem antisymm [IsFractionRing A K] (h : v.LeOn A w) (h' : w.LeOn A v) : v = w := by
  apply LogValuation.ext; intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
  have hb' : (b : K) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero hb
  change v ((a : K) / b) = w ((a : K) / b)
  rw [v.map_div _ hb', w.map_div _ hb', (h a.property).antisymm (h' a.property),
    (h.value_le b.property).antisymm (h'.value_le b.property)]

section functorial
variable {Δ : Type*} [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
variable {k' K' : Type*} [Field k'] [Field K'] [Algebra k' K'] {A' : Subalgebra k' K'}

theorem map (h : v.LeOn A w) (f : Γ →+o Δ) : (v.map f).LeOn A (w.map f) :=
  fun _ hx => (OrderHomClass.monotone f).withBot_map (h hx)

theorem comap (h : v.LeOn A w) (f : K' →+* K) (hf : ∀ ⦃x⦄, x ∈ A' → f x ∈ A) :
    (v.comap f).LeOn A' (w.comap f) :=
  fun _ hx => h (hf hx)

end functorial

/-! ## Elements of exact weight -/

theorem le_of_mul_mem (h : v.LeOn A w) (hxy : x * y ∈ A)
    (hy : v y = w y) (hy0 : y ≠ 0) :
    v x ≤ w x := by
  have hle := h hxy
  rw [v.map_mul, w.map_mul, hy] at hle
  exact WithBot.le_of_add_le_add_right (w.ne_bot hy0) hle

theorem eq_of_mul (h : v.LeOn A w) (hx : x ∈ A) (hy : y ∈ A) (hy0 : y ≠ 0)
    (heq : v (x * y) = w (x * y)) :
    v x = w x := by
  refine (h hx).antisymm ?_
  rw [v.map_mul, w.map_mul] at heq
  have : w x + v y ≤ v x + v y := (add_le_add le_rfl (h hy)).trans_eq heq.symm
  exact WithBot.le_of_add_le_add_right (v.ne_bot hy0) this

theorem prod_eq_iff (h : v.LeOn A w) {ι : Type*} {s : Finset ι} {f : ι → K}
    (hf : ∀ i ∈ s, f i ∈ A) (hne : ∀ i ∈ s, f i ≠ 0) :
    v (∏ i ∈ s, f i) = w (∏ i ∈ s, f i) ↔ ∀ i ∈ s, v (f i) = w (f i) := by
  constructor
  · intro heq i hi
    classical
    rw [← Finset.mul_prod_erase _ _ hi] at heq
    exact h.eq_of_mul (hf i hi) (A.prod_mem fun j hj => hf j (Finset.mem_of_mem_erase hj))
      (Finset.prod_ne_zero_iff.mpr fun j hj => hne j (Finset.mem_of_mem_erase hj)) heq
  · intro hall
    rw [v.map_prod, w.map_prod]
    exact Finset.sum_congr rfl hall

theorem eq_of_inv_mem (h : v.LeOn A w) (hx : x ∈ A) (hx' : x⁻¹ ∈ A) : v x = w x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  apply h.eq_of_mul hx hx' (inv_ne_zero hx0)
  simp [hx0]

protected theorem algebraMap (h : v.LeOn A w) (a : k) :
    v (algebraMap k K a) = w (algebraMap k K a) := by
  apply h.eq_of_inv_mem (A.algebraMap_mem a)
  rw [← map_inv₀]
  exact A.algebraMap_mem _

theorem trivial_iff (h : v.LeOn A w) : v.Trivial k ↔ w.Trivial k :=
  ⟨fun _ => ⟨fun a ha => (h.algebraMap a).symm.trans (v.trivial ha)⟩,
   fun _ => ⟨fun a ha => (h.algebraMap a).trans (w.trivial ha)⟩⟩

theorem trivial (h : v.LeOn A w) (hv : v.Trivial k) : w.Trivial k :=
  h.trivial_iff.mp hv

end LeOn

theorem ext_of_frac (A : Subalgebra k K) [IsFractionRing A K]
    (h : ∀ ⦃x⦄, x ∈ A → v x = w x) :
    v = w :=
  LeOn.antisymm (A := A) (fun _ hx => (h hx).le) fun _ hx => (h hx).ge

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Subalgebra


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Cutoff
section
/-!
# Conditions on individual letters

In the orbit argument we use two hypotheses per letter. First, it should
have polynomial action on enough elements so the resulting trajectory
series are algebraic in the trajectory parameters. Second, it is used
only up to a certain cost: we require a cutoff certificate. This is like
a one-variable degree bound; the first finitely many terms of an expansion
suffice to compute Gauss value, even allowing linear combinations with
scalars from any valued field extension.

See `FormalMotion.IsAlgebraic`, `FormalMotion.HasCutoff`.
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

variable {k K Γ X : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {A : Subalgebra k K}

/-- K is algebraic over elements with polynomial action. -/
def IsAlgebraic (σ : FormalMotion A) : Prop :=
  Algebra.IsAlgebraic (Algebra.adjoin k {x : K | ∃ N, ∀ j > N, σ.taylor j x = 0}) K

/-- Cutoff certificate, valid at all valuations above a given valuation and agreeing
on a set of marks. Uniform cutoff in families. -/
def HasCutoff (σ : FormalMotion A) (s : Set X) (m : X → LogValuation K Γ) (c : X → Γ) (L : Set K) :
    Prop :=
  ∀ {n : ℕ} (f : Fin n → K), (∀ i, f i ∈ A) → ∃ N : ℕ, ∀ x ∈ s, ∀ v : LogValuation K Γ,
    (m x).LeOn A v → Set.EqOn (m x) v L → ∀ j > N, ∃ b : Fin (N + 1) → K,
      (∀ r, v (b r) + ↑(j • c x) ≤ ↑(r.val • c x)) ∧
      ∀ i, σ.taylor j (f i) = ∑ r, b r * σ.taylor r.val (f i)

variable {σ : FormalMotion A}

lemma isAlgebraic_of_adjoin {ι : Type*} (y : ι → K)
    (h : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) K)
    (hy : ∀ i, ∃ N, ∀ j > N, σ.taylor j (y i) = 0) : σ.IsAlgebraic := by
  let S := Algebra.adjoin k {x : K | ∃ N, ∀ j > N, σ.taylor j x = 0}
  have hle : Algebra.adjoin k (Set.range y) ≤ S :=
    Algebra.adjoin_mono (Set.range_subset_iff.mpr hy)
  exact ⟨fun x => (h.isAlgebraic x).tower_top_of_subalgebra_le hle⟩

variable {s : Set X} {m m' : X → LogValuation K Γ} {c c' : X → Γ} {L L' : Set K}

lemma HasCutoff.pullback {Y : Type*} {t : Set Y} {g : Y → X}
    (h : σ.HasCutoff s m c L) (hg : Set.MapsTo g t s) :
    σ.HasCutoff t (fun y => m (g y)) (fun y => c (g y)) L :=
  fun f hf => (h f hf).imp fun _ hN _ hy => hN _ (hg hy)

lemma HasCutoff.mono (h : σ.HasCutoff s m c L)
    (hm : ∀ x ∈ s, (m x).LeOn A (m' x)) (heq : ∀ x ∈ s, Set.EqOn (m x) (m' x) L)
    (hc : ∀ x ∈ s, c' x ≤ c x) (hL : L ⊆ L') : σ.HasCutoff s m' c' L' := by
  intro n f hf
  obtain ⟨N, hN⟩ := h f hf
  refine ⟨N, fun x hx v hv hev j hj => ?_⟩
  obtain ⟨b, hb, hf'⟩ := hN x hx v ((hm x hx).trans hv) ((heq x hx).trans (hev.mono hL)) j hj
  refine ⟨b, fun r => ?_, hf'⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r.val ≤ j by omega)
  specialize hb r
  have cancel (t : WithBot Γ) (w : Γ) : t + ↑w ≤ ↑w ↔ t ≤ 0 := by
    rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := w)) (x := t) (y := 0), zero_add]
  rw [add_comm r.val, add_smul, WithBot.coe_add, ← add_assoc, cancel] at hb ⊢
  exact le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
    (nsmul_le_nsmul_right (hc x hx) _))) hb

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Cutoff


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Orbit
section
/-!
# Orbit valuations

`IsOrbitMaximum s m c x b` says a value `b` is the **attained** max of all word terms on `x` at
costs `c`. We also work with upper bounds `OrbitBound`, `StrictOrbitBound` in the absence of
attainment.

`IsOrbit s m c μ` says a logarithmic valuation `μ` on `K` agrees with this maximum
on `A`. If `K` is the fraction field, this makes `μ` the least contracting upper bound
of `m` on `A`. The valuation `orbit s m c` does the job if the maxima exist: see
`isOrbit_orbit`. For existence, the key point is multiplicativity, via finite windows
hitting the terms of interest.
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

variable {k K ι Γ : Type*} [Field k] [Field K] [Algebra k K]
variable {A : Subalgebra k K}
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section

variable (s : ι → FormalMotion A) (m : LogValuation K Γ) (c : ι → Γ)

/-- Every word term is at most b. -/
def OrbitBound (x : K) (b : WithBot Γ) : Prop :=
  ∀ w : Word ι, w.weightedValue s m c x ≤ b

/-- Every word term is strictly less than b. -/
def StrictOrbitBound (x : K) (b : WithBot Γ) : Prop :=
  ∀ w : Word ι, w.weightedValue s m c x < b

/-- The maximum word term is b (attained). -/
structure IsOrbitMaximum (x : K) (b : WithBot Γ) : Prop where
  le : OrbitBound s m c x b
  exists_eq : ∃ w : Word ι, w.weightedValue s m c x = b

/-- μ agrees with the attained maximum on A. -/
def IsOrbit (μ : LogValuation K Γ) : Prop :=
  ∀ ⦃x⦄, x ∈ A → IsOrbitMaximum s m c x (μ x)

/-- Choice of orbit valuation if it exists; `m` otherwise. -/
noncomputable def orbit : LogValuation K Γ := by
  classical
  exact if h : ∃ μ, IsOrbit s m c μ then h.choose else m

end

variable {s : ι → FormalMotion A} {m g μ ν : LogValuation K Γ} {c : ι → Γ}
variable {x y : K} {a b : WithBot Γ}

/-! ## Pointwise bounds and attainment -/

theorem OrbitBound.mono (h : OrbitBound s m c x a) (hab : a ≤ b) : OrbitBound s m c x b :=
  fun w => (h w).trans hab

theorem OrbitBound.lt (h : OrbitBound s m c x a) (hab : a < b) : StrictOrbitBound s m c x b :=
  fun w => (h w).trans_lt hab

theorem StrictOrbitBound.le (h : StrictOrbitBound s m c x a) : OrbitBound s m c x a :=
  fun w => (h w).le

theorem IsOrbitMaximum.le_iff (h : IsOrbitMaximum s m c x a) :
    a ≤ b ↔ OrbitBound s m c x b := by
  obtain ⟨w, hw⟩ := h.exists_eq
  exact ⟨h.le.mono, fun hu => hw.ge.trans (hu w)⟩

theorem IsOrbitMaximum.lt_iff (h : IsOrbitMaximum s m c x a) :
    a < b ↔ StrictOrbitBound s m c x b := by
  obtain ⟨w, hw⟩ := h.exists_eq
  exact ⟨h.le.lt, fun hu => hw.ge.trans_lt (hu w)⟩

theorem IsOrbitMaximum.unique (h : IsOrbitMaximum s m c x a) (h' : IsOrbitMaximum s m c x b) :
    a = b :=
  (h.le_iff.mpr h'.le).antisymm (h'.le_iff.mpr h.le)

theorem OrbitBound.lt_or_eq (h : OrbitBound s m c x a) :
    StrictOrbitBound s m c x a ∨ IsOrbitMaximum s m c x a := by
  refine or_iff_not_imp_left.mpr fun hlt => ⟨h, ?_⟩
  obtain ⟨w, hw⟩ := not_forall.mp hlt
  exact ⟨w, (h w).antisymm (not_lt.mp hw)⟩

theorem IsOrbitMaximum.not_lt (h : IsOrbitMaximum s m c x a) : ¬ StrictOrbitBound s m c x a :=
  fun hl => lt_irrefl _ (h.lt_iff.mpr hl)

theorem OrbitBound.val_le (h : OrbitBound s m c x a) : m x ≤ a := by
  simpa only [Word.weightedValue_nil] using h Word.nil

theorem OrbitBound.eq_self (h : OrbitBound s m c x (m x)) :
    IsOrbitMaximum s m c x (m x) :=
  ⟨h, .intro Word.nil (Word.weightedValue_nil ..)⟩

theorem OrbitBound.zero : OrbitBound s m c 0 a :=
  fun w => by simp

theorem IsOrbitMaximum.zero : IsOrbitMaximum s m c 0 ⊥ := by
  simpa only [LogValuation.map_zero] using
    (OrbitBound.zero.eq_self : IsOrbitMaximum s m c 0 (m 0))

theorem OrbitBound.ne_bot (h : OrbitBound s m c x a) (hx : x ≠ 0) : a ≠ ⊥ :=
  ne_bot_of_le_ne_bot (m.ne_bot hx) h.val_le

theorem StrictOrbitBound.ne_bot (h : StrictOrbitBound s m c x a) : a ≠ ⊥ :=
  ((bot_le (a := Word.nil.weightedValue s m c x)).trans_lt (h Word.nil)).ne'

theorem IsOrbitMaximum.eq_bot_iff (h : IsOrbitMaximum s m c x a) : a = ⊥ ↔ x = 0 :=
  ⟨not_imp_not.mp h.le.ne_bot, by rintro rfl; exact h.unique .zero⟩

protected theorem IsOrbitMaximum.algebraMap (r : k) :
    IsOrbitMaximum s m c (algebraMap k K r) (m (algebraMap k K r)) := by
  apply OrbitBound.eq_self
  intro w
  by_cases hw : w = Word.nil
  · simp [hw]
  simp [Word.weightedValue, w.taylor_algebraMap s hw r]

theorem IsOrbitMaximum.one : IsOrbitMaximum s m c 1 0 := by
  simpa only [map_one, LogValuation.map_one] using IsOrbitMaximum.algebraMap (s := s) (m := m) (c := c) 1

theorem OrbitBound.add (hx : OrbitBound s m c x a) (hy : OrbitBound s m c y a) :
    OrbitBound s m c (x + y) a :=
  fun w => (w.weightedValue_add ..).trans (max_le (hx w) (hy w))

theorem OrbitBound.add_max (hx : OrbitBound s m c x a) (hy : OrbitBound s m c y b) :
    OrbitBound s m c (x + y) (max a b) :=
  (hx.mono (le_max_left a b)).add (hy.mono (le_max_right a b))

theorem OrbitBound.taylor (h : OrbitBound s m c x a) (v : Word ι) :
    OrbitBound s m c (v.taylor s x) (a + ↑(-v.cost c)) :=
  fun w => by
    calc
      _ = (w ++ v).weightedValue s m c x + ↑(-v.cost c) := by
        simp [Word.weightedValue_append, add_assoc, ← WithBot.coe_add]
      _ ≤ _ := add_le_add (h (w ++ v)) le_rfl

theorem StrictOrbitBound.taylor (h : StrictOrbitBound s m c x a) (v : Word ι) :
    StrictOrbitBound s m c (v.taylor s x) (a + ↑(-v.cost c)) :=
  fun w => by
    calc
      _ = (w ++ v).weightedValue s m c x + ↑(-v.cost c) := by
        simp [Word.weightedValue_append, add_assoc, ← WithBot.coe_add]
      _ < _ := WithBot.add_lt_add_right WithBot.coe_ne_bot (h (w ++ v))

/-! ## Multiplicativity

The key is a strict test at finite caps a and b. Assume x, y bounded above at
their caps. Then x*y passes (has all terms strictly low at a+b) iff x or y
passes. We check this in finite windows (prescribed list of letters; allow
all orders), inductively: when adding a letter, take least orders witnessing
failures, and test the product at their sum as in Gauss's lemma.

This gives both halves of multiplicativity at once. To bound product terms
we allow the first cap to be replaced by anything strictly larger, getting
a strict test that passes. For attainment at a+b we use failures at the caps
themselves.
-/

section

/-- StrictlyContracts test inside a window L. We write the window backwards, the first
letter of L being applied first. -/
private noncomputable def low (s : ι → FormalMotion A) (m : LogValuation K Γ) (c : ι → Γ) :
    List ι → Γ → AddSubgroup K
  | [], r => {
    carrier := {x | m x < ↑r}
  , add_mem' := fun {x y} hx hy => (m.map_add x y).trans_lt (max_lt hx hy)
    neg_mem' := fun {x} hx => show m (-x) < ↑r by rw [m.map_neg]; exact hx
    zero_mem' := show m 0 < ↑r by simp
  }
  | i :: L, r => ⨅ j : ℕ, (low s m c L (r - j • c i)).comap ((s i).taylor j)

variable {r t : Γ} {L : List ι} {i : ι}

private theorem low_cons :
    x ∈ low s m c (i :: L) r ↔ ∀ j, (s i).taylor j x ∈ low s m c L (r - j • c i) := by
  rw [low]
  exact AddSubgroup.mem_iInf

private theorem low_tail : low s m c (i :: L) ≤ low s m c L := by
  intro r x h
  simpa using low_cons.mp h 0

private theorem low_base (h : x ∈ low s m c L r) : m x < ↑r := by
  induction L with
  | nil => rw [low] at h; exact h
  | cons i L ih => exact ih (low_tail r h)

private theorem StrictOrbitBound.mem_low (h : StrictOrbitBound s m c x ↑r) : x ∈ low s m c L r := by
  induction L generalizing x r with
  | nil =>
    rw [low]
    show m x < ↑r
    simpa using h Word.nil
  | cons i L ih =>
    refine low_cons.mpr fun j => ih ?_
    simpa [sub_eq_add_neg] using h.taylor (Word.single i j)

-- Conversely a failure can be seen in some window. Moreover the test
-- there can be made stronger than any prescribed one.
private theorem not_low (h : ¬ StrictOrbitBound s m c x ↑r) (L : List ι) :
    ∃ M, low s m c M ≤ low s m c L ∧ x ∉ low s m c M r := by
  obtain ⟨w, hw⟩ := not_forall.mp h
  clear h
  induction w using Word.recPost generalizing x r with
  | nil =>
    rw [Word.weightedValue_nil] at hw
    exact ⟨L, le_rfl, fun hl => hw (low_base hl)⟩
  | post w i j _ ih =>
    have hf : ¬ w.weightedValue s m c ((s i).taylor j x) < ↑(r - j • c i) := by
      rwa [← WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := j • c i)),
        ← WithBot.coe_add, sub_add_cancel, ← Word.weightedValue_post]
    obtain ⟨M, hm, hx⟩ := ih hf
    exact ⟨i :: M, low_tail.trans hm, fun hl => hx (low_cons.mp hl j)⟩

private theorem low_mul_iff (hx : OrbitBound s m c x ↑r) (hy : OrbitBound s m c y ↑t) :
    x * y ∈ low s m c L (r + t) ↔ x ∈ low s m c L r ∨ y ∈ low s m c L t := by
  induction L generalizing x y r t with
  | nil =>
    simp only [low]
    change m (x * y) < ↑(r + t) ↔ m x < ↑r ∨ m y < ↑t
    rw [m.map_mul, WithBot.coe_add]
    constructor
    · contrapose!
      exact fun h => add_le_add h.1 h.2
    · rintro (h | h)
      · exact (add_le_add le_rfl hy.val_le).trans_lt
          (WithBot.add_lt_add_right WithBot.coe_ne_bot h)
      · exact (add_le_add hx.val_le le_rfl).trans_lt
          (WithBot.add_lt_add_left WithBot.coe_ne_bot h)
  | cons i L ih =>
    let P j := (s i).taylor j x ∈ low s m c L (r - j • c i)
    let Q k := (s i).taylor k y ∈ low s m c L (t - k • c i)
    let f (p : ℕ × ℕ) := (s i).taylor p.1 x * (s i).taylor p.2 y
    let S (n : ℕ) := low s m c L (r + t - n • c i)
    have pair {j k n : ℕ} (h : j + k = n) : f (j, k) ∈ S n ↔ P j ∨ Q k := by
      unfold S
      rw [← h, add_smul, add_sub_add_comm]
      apply ih
      · simpa [sub_eq_add_neg] using hx.taylor (Word.single i j)
      · simpa [sub_eq_add_neg] using hy.taylor (Word.single i k)
    simp only [low_cons, FormalMotion.taylor_mul]
    change (∀ n, ∑ p ∈ Finset.antidiagonal n, f p ∈ S n) ↔ (∀ j, P j) ∨ (∀ k, Q k)
    constructor
    · intro h
      -- If both tests fail, look at least witnesses.
      by_contra! hfail
      obtain ⟨j, hj, hjmin⟩ := wellFounded_lt.has_min {j | ¬ P j} hfail.1
      obtain ⟨k, hk, hkmin⟩ := wellFounded_lt.has_min {k | ¬ Q k} hfail.2
      -- Only (j, k) can give a non-low summand.
      classical
      specialize h (j + k)
      rw [← Finset.add_sum_erase _ _ (show (j, k) ∈ Finset.antidiagonal (j + k) by simp)]
        at h
      apply (show f (j, k) ∉ S (j + k) from
        (pair rfl).not.mpr (not_or.mpr ⟨hj, hk⟩))
      refine ((S _).add_mem_cancel_right ?_).mp h
      apply sum_mem
      rintro ⟨a, b⟩ hab
      simp only [Finset.mem_erase, Finset.mem_antidiagonal, Ne, Prod.mk.injEq] at hab
      apply (pair hab.2).mpr
      rcases show a < j ∨ b < k by omega with ha | hb
      · exact .inl (by_contradiction fun hn => hjmin a hn ha)
      · exact .inr (by_contradiction fun hn => hkmin b hn hb)
    · intro h n
      apply sum_mem
      rintro ⟨a, b⟩ hab
      exact (pair (Finset.mem_antidiagonal.mp hab)).mpr (h.imp (· a) (· b))

end

theorem StrictOrbitBound.mul_iff (hx : OrbitBound s m c x a) (hy : OrbitBound s m c y b)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    StrictOrbitBound s m c (x * y) (a + b) ↔ StrictOrbitBound s m c x a ∨ StrictOrbitBound s m c y b := by
  obtain ⟨r, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
  obtain ⟨t, rfl⟩ := WithBot.ne_bot_iff_exists.mp hb
  rw [← WithBot.coe_add]
  constructor
  · intro h
    by_contra! hf
    obtain ⟨L, -, hl⟩ := not_low hf.1 []
    obtain ⟨M, hml, hm⟩ := not_low hf.2 L
    exact ((low_mul_iff hx hy).mp h.mem_low).elim (fun hx' => hl (hml r hx')) hm
  · intro h
    by_contra hf
    obtain ⟨L, -, hl⟩ := not_low hf []
    exact hl ((low_mul_iff hx hy).mpr (h.imp (·.mem_low) (·.mem_low)))

theorem StrictOrbitBound.mul_le (hx : StrictOrbitBound s m c x a) (hy : OrbitBound s m c y b)
    (hb : b ≠ ⊥) :
    StrictOrbitBound s m c (x * y) (a + b) :=
  (mul_iff hx.le hy hx.ne_bot hb).mpr (.inl hx)

theorem OrbitBound.mul (hx : OrbitBound s m c x a) (hy : OrbitBound s m c y b) :
    OrbitBound s m c (x * y) (a + b) := by
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact .zero
  obtain ⟨t, rfl⟩ := WithBot.ne_bot_iff_exists.mp (hy.ne_bot hy0)
  intro w
  by_contra! hw
  let a' := w.weightedValue s m c (x * y) + ↑(-t)
  have he : a' + ↑t = w.weightedValue s m c (x * y) := by
    simp [a', add_assoc, ← WithBot.coe_add]
  have ha : a < a' :=
    (WithBot.add_lt_add_iff_right WithBot.coe_ne_bot).mp (hw.trans_eq he.symm)
  exact ((hx.lt ha).mul_le hy WithBot.coe_ne_bot w).ne' he

theorem IsOrbitMaximum.mul (hx : IsOrbitMaximum s m c x a) (hy : IsOrbitMaximum s m c y b) :
    IsOrbitMaximum s m c (x * y) (a + b) :=
  (hx.le.mul hy.le).lt_or_eq.resolve_left fun hl =>
    ((StrictOrbitBound.mul_iff hx.le hy.le
      (WithBot.add_ne_bot.mp hl.ne_bot).1 (WithBot.add_ne_bot.mp hl.ne_bot).2).mp hl).elim
      hx.not_lt hy.not_lt

/-! ## Orbit as a valuation -/

theorem isOrbit_orbit_of_exists (h : ∃ μ, IsOrbit s m c μ) :
    IsOrbit s m c (orbit s m c) := by
  unfold orbit
  rw [dite_eq_left h]
  exact h.choose_spec

theorem isOrbit_orbit [IsFractionRing A K]
    (h : ∀ x ∈ A, ∃ b, IsOrbitMaximum s m c x b) :
    IsOrbit s m c (orbit s m c) := by
  choose v hv using show ∀ x : A, ∃ b, IsOrbitMaximum s m c x b from fun x => h x x.property
  let w : LogValuation A Γ :=
    { toFun := v
      map_zero' := (hv 0).unique .zero
      map_one' := (hv 1).unique .one
      map_mul' := fun x y => (hv _).unique ((hv x).mul (hv y))
      map_add' := fun x y => (hv _).le_iff.mpr ((hv x).le.add_max (hv y).le) }
  have : w.Faithful := ⟨fun {x} => (hv x).eq_bot_iff.trans (by simp)⟩
  apply isOrbit_orbit_of_exists
  refine ⟨w.extendFraction K, fun x hx => ?_⟩
  have he : w.extendFraction K x = v ⟨x, hx⟩ :=
    w.extendFraction_algebraMap K ⟨x, hx⟩
  rw [he]
  exact hv ⟨x, hx⟩

namespace IsOrbit

theorem unique [IsFractionRing A K] (h : IsOrbit s m c μ) (h' : IsOrbit s m c ν) : μ = ν :=
  LogValuation.ext_of_frac A fun _ hx => (h hx).unique (h' hx)

theorem orbit_eq [IsFractionRing A K] (h : IsOrbit s m c μ) :
    orbit s m c = μ :=
  (isOrbit_orbit_of_exists ⟨μ, h⟩).unique h

theorem leOn (h : IsOrbit s m c μ) : m.LeOn A μ :=
  fun _ hx => (h hx).le.val_le

theorem trivial (h : IsOrbit s m c μ) (hm : m.Trivial k) : μ.Trivial k :=
  h.leOn.trivial hm

theorem contracts_on (h : IsOrbit s m c μ) (w : Word ι) (hx : x ∈ A) :
    w.weightedValue s μ c x ≤ μ x := by
  obtain ⟨u, hu⟩ := (h (w.taylor_mem s hx)).exists_eq
  have hle := (h hx).le (u ++ w)
  rw [Word.weightedValue_append, hu] at hle
  exact hle

theorem contracts [IsFractionRing A K] (h : IsOrbit s m c μ) (i : ι) :
    (s i).Contracts μ (c i) := by
  apply FormalMotion.contracts_of_frac
  intro j x hx
  simpa only [Word.weightedValue_single] using h.contracts_on (Word.single i j) hx

end IsOrbit

theorem isOrbitMaximum_self (hg : ∀ i, (s i).Contracts g (c i)) (x : K) :
    IsOrbitMaximum s g c x (g x) :=
  OrbitBound.eq_self (fun w => w.weightedValue_le_of_contracts hg x)

theorem isOrbit_self (hg : ∀ i, (s i).Contracts g (c i)) : IsOrbit s g c g :=
  fun x _ => isOrbitMaximum_self hg x

theorem Word.weightedValue_mono_valuation (w : Word ι) (s : ι → FormalMotion A) (c : ι → Γ)
    (hle : m.LeOn A g) (hx : x ∈ A) :
    w.weightedValue s m c x ≤ w.weightedValue s g c x := add_le_add (hle (w.taylor_mem s hx)) le_rfl

theorem OrbitBound.of_leOn (h : OrbitBound s g c x a) (hle : m.LeOn A g) (hx : x ∈ A) :
    OrbitBound s m c x a :=
  fun w => (w.weightedValue_mono_valuation s c hle hx).trans (h w)

theorem orbitBound_of_contracts (hle : m.LeOn A g) (hg : ∀ i, (s i).Contracts g (c i))
    (hx : x ∈ A) : OrbitBound s m c x (g x) :=
  (isOrbitMaximum_self hg x).le.of_leOn hle hx

theorem IsOrbit.least (h : IsOrbit s m c μ) (hle : m.LeOn A g)
    (hg : ∀ i, (s i).Contracts g (c i)) : μ.LeOn A g :=
  fun _ hx => (h hx).le_iff.mpr (orbitBound_of_contracts hle hg hx)

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Orbit


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Window
section
/-!
# Uniform attainment on a fixed window

Induct on the list of letter slots. On the right tensor factor the
valuation for a shorter window dominates the input valuation via the
empty word. Testing marks through the degrees attaining the maxima
forces the two valuations to agree on them.

Now the cutoff for the next motion bounds its high-order coefficients
in terms of finitely many lower ones. Apply it to the right factors
of a tensor decomposition. The Gauss formula defines the valuation
for the extended window, and bounds on the finitely many lower
coefficients give a uniform bound on the degree attaining its value.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

open FormalMotion

open TensorProduct

universe u v

namespace Window

variable {k K ι X : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {σ : ι → FormalMotion A} {i : ι} {s : Set X} {m : X → LogValuation K Γ} {c : X → ι → Γ} {L : Set K}
  {W : List ι} {m₀ : LogValuation K Γ} {c₀ : ι → Γ}
  {ν₀ : LogValuation (RelativeTensor A) Γ} {B : RelativeTensor A → ℕ}

variable (σ W m₀ c₀ ν₀ B) in
/-- A window valuation with specified bounds for attainment. -/
structure HasBoundedAttainment : Prop where
  weightedValue_le (t) {w} : FitsWindow W w → weightedValue σ m₀ c₀ w t ≤ ν₀ t
  attains (t) : ∃ w, FitsWindow W w ∧ w.degree ≤ B t ∧ weightedValue σ m₀ c₀ w t = ν₀ t

lemma HasBoundedAttainment.isWindowMaximum (h : HasBoundedAttainment σ W m₀ c₀ ν₀ B) :
    IsWindowMaximum σ m₀ c₀ W ν₀ :=
  ⟨h.weightedValue_le, fun t => by
    obtain ⟨w, hw, -, heq⟩ := h.attains t
    exact ⟨w, hw, heq⟩⟩

lemma hasBoundedAttainment_nil :
    HasBoundedAttainment σ [] m₀ c₀ (m₀.comap (augmentation A).toRingHom) (fun _ => 0) := by
  have heq (t) : weightedValue σ m₀ c₀ .nil t = m₀.comap (augmentation A).toRingHom t := by
    simp [weightedValue, coeff_nil]
  exact ⟨fun t _ hw => by cases hw; exact (heq t).le,
    fun t => ⟨.nil, .nil, by simp, heq t⟩⟩

/-! ## The right factor -/

/-- On the right factor, the valuation extends to one on `K` which dominates
`m₀` on `A` and agrees with it on `L`. -/
def Compatible (L : Set K) (m₀ : LogValuation K Γ) (ν₀ : LogValuation (RelativeTensor A) Γ) :
    Prop :=
  ∃ v : LogValuation K Γ, m₀.LeOn A v ∧ Set.EqOn m₀ v L ∧
    ∀ a : A, ν₀ (1 ⊗ₜ[k] a) = v a

lemma HasBoundedAttainment.compatible [IsFractionRing A K] (h : HasBoundedAttainment σ W m₀ c₀ ν₀ B)
    (hL : L ⊆ (A : Set K)) {D : ℕ}
    (hD : ∀ a : A, (a : K) ∈ L → B (1 ⊗ₜ[k] a) ≤ D)
    (hp : RespectsMarks σ m₀ c₀ L D) : Compatible L m₀ ν₀ := by
  let vA : LogValuation A Γ := ν₀.comap Algebra.TensorProduct.includeRight.toRingHom
  have hle : m₀.comap (algebraMap A K) ≤ vA := by
    intro a
    have ha := h.weightedValue_le (1 ⊗ₜ[k] a) (fitsWindow_nil W)
    rw [weightedValue_tmul, Word.weightedValue_nil] at ha
    exact ha
  have := m₀.faithful_comap (algebraMap A K) Subtype.val_injective
  have := LogValuation.faithful_of_le hle
  let v := vA.extendFraction K
  have hm : m₀.LeOn A v :=
    LogValuation.leOn_iff_comap_le.mpr (by rwa [LogValuation.comap_extendFraction])
  have hv (a : A) : ν₀ (1 ⊗ₜ[k] a) = v a :=
    (vA.extendFraction_algebraMap K a).symm
  refine ⟨v, hm, ?_, hv⟩
  intro f hf
  let a : A := ⟨f, hL hf⟩
  refine (hm a.property).antisymm ?_
  obtain ⟨w, -, hw, heq⟩ := h.attains (1 ⊗ₜ[k] a)
  rw [← hv, ← heq, weightedValue_tmul]
  exact hp _ hf w (hw.trans (hD _ hf))

/-! ## A new letter -/

/-- Term value in the new slot, using the shorter window to value its coefficient. -/
noncomputable def slotValue (σ : ι → FormalMotion A) (i : ι) (c : Γ)
    (ν : LogValuation (RelativeTensor A) Γ) (t : RelativeTensor A) (j : ℕ) : WithBot Γ :=
  ν (taylorRight σ (.single i j) t) + ↑(j • c)

lemma sum_le_some {R : Type*} [CommRing R] (v : LogValuation R Γ) {I : Type*} {s : Finset I}
    (hs : s.Nonempty) (f : I → R) : ∃ i ∈ s, v (∑ j ∈ s, f j) ≤ v (f i) := by
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun j => v (f j)) hs
  exact ⟨i, hi, v.map_sum_le h⟩

lemma denominators [IsFractionRing A K] {I : Type*} [Finite I] (b : I → K) :
    ∃ d : A, (d : K) ≠ 0 ∧ ∃ e : I → A, ∀ i, (e i : K) = d * b i := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) b
  change ∀ i, ∃ a : A, (a : K) = ((d : A) : K) * b i at hd
  choose e he using hd
  refine ⟨d, ?_, e, he⟩
  exact_mod_cast nonZeroDivisors.ne_zero d.property

lemma taylorRight_relation {t : RelativeTensor A} {n N j : ℕ} {a : Fin n → K} {f : Fin n → A}
    (ht : t = ∑ l, a l ⊗ₜ[k] f l) (d : A) (e : Fin N → A)
    (h : ∀ l, d * ((σ i).taylor j (f l)) = ∑ r, (e r : K) * (σ i).taylor r.val (f l)) :
    (1 ⊗ₜ[k] d) * taylorRight σ (.single i j) t =
      ∑ r, (1 ⊗ₜ[k] e r) * taylorRight σ (.single i r.val) t := by
  simp only [ht, map_sum, taylorRight_tmul_single, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← tmul_sum]
  congr 1
  apply Subtype.ext
  simpa using h l

/-- High terms are dominated by low terms, from a common coefficient relation
on the second factors appearing in the tensor. -/
lemma slotValue_le_of_cutoff [IsFractionRing A K] {t : RelativeTensor A} {n N j : ℕ} {a : Fin n → K}
    {f : Fin n → A}
    (ht : t = ∑ l, a l ⊗ₜ[k] f l) {v : LogValuation K Γ} (hv : ∀ g : A, ν₀ (1 ⊗ₜ[k] g) = v g)
    {c : Γ} {b : Fin (N + 1) → K} (hb : ∀ r, v (b r) + ↑(j • c) ≤ ↑(r.val • c))
    (h : ∀ l, (σ i).taylor j (f l) = ∑ r, b r * (σ i).taylor r.val (f l)) :
    ∃ r : Fin (N + 1), slotValue σ i c ν₀ t j ≤ slotValue σ i c ν₀ t r := by
  obtain ⟨d, hd, e, he⟩ := denominators (A := A) b
  obtain ⟨r, -, hr⟩ := sum_le_some ν₀ Finset.univ_nonempty
    (fun r => (1 ⊗ₜ[k] e r) * taylorRight σ (.single i r.val) t)
  rw [← taylorRight_relation (j := j) ht d e, ν₀.map_mul, ν₀.map_mul, hv, hv, he, v.map_mul, add_assoc, WithBot.add_le_add_iff_left (v.ne_bot hd)] at hr
  · refine ⟨r, (add_le_add hr le_rfl).trans ?_⟩
    rw [add_comm (v (b r)), add_assoc]
    exact add_le_add le_rfl (hb r)
  · intro l
    rw [h]
    simp only [he, Finset.mul_sum, mul_assoc]

/-- The letter certificate gives a uniform bound for attainment of the
one-variable Gauss value. -/
lemma exists_max_slotValue [IsFractionRing A K]
    (hcert : (σ i).HasCutoff s m (fun x => c x i) L) (t : RelativeTensor A) :
    ∃ N : ℕ, ∀ x ∈ s, ∀ ν : LogValuation (RelativeTensor A) Γ, Compatible L (m x) ν →
      ∃ r ≤ N, ∀ j, slotValue σ i (c x i) ν t j ≤ slotValue σ i (c x i) ν t r := by
  obtain ⟨n, a, f, ht⟩ := exists_sum_tmul_eq t
  obtain ⟨N, hN⟩ := hcert (fun l => f l) (fun l => (f l).property)
  refine ⟨N, ?_⟩
  rintro x hx ν ⟨v, hle, heq, hv⟩
  obtain ⟨r, hr⟩ := Finite.exists_max (fun j : Fin (N + 1) => slotValue σ i (c x i) ν t j)
  refine ⟨r, Nat.lt_succ_iff.mp r.isLt, fun j => ?_⟩
  rcases le_or_gt j N with hj | hj
  · exact hr ⟨j, Nat.lt_succ_iff.mpr hj⟩
  obtain ⟨b, hb, h⟩ := hN x hx v hle heq j hj
  obtain ⟨j', hj'⟩ := slotValue_le_of_cutoff ht hv hb h
  exact hj'.trans (hr j')

/-! ## One-variable Gauss formula -/

lemma gauss_mul {c : Γ} {F : RelativeTensor A → WithBot Γ}
    (hle : ∀ t j, slotValue σ i c ν₀ t j ≤ F t)
    (hatt : ∀ t, ∃ j, slotValue σ i c ν₀ t j = F t) (a b) :
    F (a * b) = F a + F b := by
  let g (p : ℕ × ℕ) := taylorRight σ (.single i p.1) a * taylorRight σ (.single i p.2) b
  have split (j r : ℕ) : ν₀ (g (j, r)) + ↑((j + r) • c) =
      slotValue σ i c ν₀ a j + slotValue σ i c ν₀ b r := by
    unfold g slotValue
    rw [ν₀.map_mul, add_smul, WithBot.coe_add]
    exact add_add_add_comm ..
  have conv (n : ℕ) : slotValue σ i c ν₀ (a * b) n =
      ν₀ (∑ p ∈ Finset.antidiagonal n, g p) + ↑(n • c) := by
    rw [slotValue, taylorRight_single_mul]
  refine le_antisymm ?_ ?_
  · obtain ⟨n, hn⟩ := hatt (a * b)
    have hne : (Finset.antidiagonal n).Nonempty := ⟨(n, 0), by simp⟩
    obtain ⟨⟨j, r⟩, hjr, h⟩ := sum_le_some ν₀ hne g
    obtain rfl : j + r = n := Finset.mem_antidiagonal.mp hjr
    rw [← hn, conv]
    exact (add_le_add h le_rfl).trans ((split j r).le.trans (add_le_add (hle ..) (hle ..)))
  · by_cases hbot : F a + F b = ⊥
    · rw [hbot]
      exact bot_le
    obtain ⟨ha, hb⟩ := WithBot.add_ne_bot.mp hbot
    -- Look at the sum of the two least maximizing indices.
    have lead (t) : ∃ j, slotValue σ i c ν₀ t j = F t ∧
        ∀ r < j, slotValue σ i c ν₀ t r < F t := by
      obtain ⟨j, hj, hmin⟩ :=
        wellFounded_lt.has_min {j | slotValue σ i c ν₀ t j = F t} (hatt t)
      exact ⟨j, hj, fun r hr => lt_of_le_of_ne (hle t r) (fun h => hmin r h hr)⟩
    obtain ⟨j, ej, hj⟩ := lead a
    obtain ⟨r, er, hr⟩ := lead b
    refine le_trans ?_ (hle _ (j + r))
    rw [conv, ν₀.map_sum_eq_of_lt (j := (j, r)) (by simp), split, ej, er]
    rintro ⟨u, v⟩ huv hne
    have e : u + v = j + r := Finset.mem_antidiagonal.mp huv
    apply (WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := (u + v) • c))).mp
    rw [split, e, split, ej, er]
    rcases show u < j ∨ v < r from by simp at hne; omega with hu | hv
    · exact lt_of_le_of_lt (add_le_add le_rfl (hle ..)) (WithBot.add_lt_add_right hb (hj u hu))
    · exact lt_of_le_of_lt (add_le_add (hle ..) le_rfl) (WithBot.add_lt_add_left ha (hr v hv))

lemma gauss {c : Γ} {r : RelativeTensor A → ℕ}
    (h : ∀ t j, slotValue σ i c ν₀ t j ≤ slotValue σ i c ν₀ t (r t)) :
    ∃ ν : LogValuation (RelativeTensor A) Γ, ∀ t, ν t = slotValue σ i c ν₀ t (r t) := by
  let F (t) := slotValue σ i c ν₀ t (r t)
  have mul : ∀ a b, F (a * b) = F a + F b :=
    gauss_mul h (fun t => ⟨r t, rfl⟩)
  refine ⟨{
    toFun := F
    map_zero' := by simp [F, slotValue]
    map_mul' := mul
    map_one' := ?_
    map_add' := fun a b => ?_
  }, fun _ => rfl⟩
  · have h1 : F 1 ≠ ⊥ := by
      refine ne_bot_of_le_ne_bot ?_ (h 1 0)
      simp [slotValue, taylorRight_nil]
    apply (WithBot.add_left_inj h1).mp
    rw [← mul, one_mul, add_zero]
  · refine le_trans ?_ (max_le_max (h a (r (a + b))) (h b (r (a + b))))
    simp only [F, slotValue, map_add, max_add_add_right]
    exact add_le_add (ν₀.map_add ..) le_rfl

/-! ## Window induction -/

lemma HasBoundedAttainment.cons (h : HasBoundedAttainment σ W m₀ c₀ ν₀ B)
    {r B' : RelativeTensor A → ℕ}
    (hr : ∀ t j, slotValue σ i (c₀ i) ν₀ t j ≤ slotValue σ i (c₀ i) ν₀ t (r t))
    (hB : ∀ t, B (taylorRight σ (.single i (r t)) t) + r t ≤ B' t) :
    ∃ ν, HasBoundedAttainment σ (i :: W) m₀ c₀ ν B' := by
  obtain ⟨ν, hν⟩ := gauss hr
  refine ⟨ν, ?_, ?_⟩
  · intro t _ hw
    cases hw with
    | post hv _ j =>
      rw [weightedValue_post, hν]
      exact le_trans (add_le_add (h.weightedValue_le _ hv) le_rfl) (hr t j)
  · intro t
    obtain ⟨v, hv, hd, he⟩ := h.attains (taylorRight σ (.single i (r t)) t)
    refine ⟨_, hv.post i (r t), ?_, ?_⟩
    · rw [Word.degree_post]
      exact (add_le_add hd le_rfl).trans (hB t)
    · rw [weightedValue_post, he, hν, slotValue]

lemma bounds [IsFractionRing A K] (hf : L.Finite) (hL : L ⊆ (A : Set K))
    (hc : ∀ i, (σ i).HasCutoff s m (fun x => c x i) L) (W : List ι) :
    ∃ D B, ∀ x ∈ s, RespectsMarks σ (m x) (c x) L D →
      ∃ ν, HasBoundedAttainment σ W (m x) (c x) ν B := by
  induction W with
  | nil => exact ⟨0, fun _ => 0, fun _ _ _ => ⟨_, hasBoundedAttainment_nil⟩⟩
  | cons i W ih =>
    obtain ⟨D, B, h⟩ := ih
    -- Extend the tests as far as needed for compatibility on marked values.
    obtain ⟨d, hd⟩ := ((hf.preimage Subtype.val_injective.injOn).image
      (fun a : A => B (1 ⊗ₜ[k] a))).bddAbove
    -- Uniform bound for the index in the new slot.
    choose N hN using exists_max_slotValue (hc i)
    let cost (t) (r) := B (taylorRight σ (.single i r) t) + r
    refine ⟨max D d, (fun t => (Finset.range (N t + 1)).sup (cost t)), fun x hx hp => ?_⟩
    obtain ⟨ν, hν⟩ := h x hx (hp.mono le_rfl (le_max_left ..))
    have hcompat := hν.compatible hL (fun a ha =>
      le_max_of_le_right (hd ⟨a, ha, rfl⟩)) hp
    choose r hr hmax using (fun t => hN t x hx ν hcompat)
    exact hν.cons hmax (fun t => Finset.le_sup (f := cost t)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hr t))))

end Window

/-- For each window, one degree of testing on the marks suffices for its maxima
to define a valuation. The attaining degree for each tensor is uniform in `x`. -/
theorem exists_window_maximum {k K ι X : Type u} [Field k] [Field K] [Algebra k K]
    {A : Subalgebra k K} [IsFractionRing A K]
    {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (s : Set X) (σ : ι → FormalMotion A) (m : X → LogValuation K Γ)
    (c : X → ι → Γ) (L : Set K) (hf : L.Finite) (hL : L ⊆ (A : Set K))
    (hc : ∀ i, (σ i).HasCutoff s m (fun x => c x i) L) (W : List ι) :
    ∃ (D : ℕ) (ν : X → LogValuation (RelativeTensor A) Γ),
      (∀ x ∈ s, RespectsMarks σ (m x) (c x) L D → IsWindowMaximum σ (m x) (c x) W (ν x)) ∧
      ∀ t, ∃ B : ℕ, ∀ x ∈ s, RespectsMarks σ (m x) (c x) L D →
        ∃ w, FitsWindow W w ∧ w.degree ≤ B ∧ weightedValue σ (m x) (c x) w t = ν x t := by
  obtain ⟨D, B, h⟩ := Window.bounds hf hL hc W
  have hall (x) : ∃ ν, x ∈ s → RespectsMarks σ (m x) (c x) L D →
      Window.HasBoundedAttainment σ W (m x) (c x) ν B := by
    by_cases hx : x ∈ s ∧ RespectsMarks σ (m x) (c x) L D
    · exact (h x hx.1 hx.2).imp fun _ hv _ _ => hv
    exact ⟨(m x).comap (augmentation A).toRingHom, fun h1 h2 => (hx ⟨h1, h2⟩).elim⟩
  choose ν hν using hall
  exact ⟨D, ν, fun x hx hp => (hν x hx hp).isWindowMaximum,
    fun t => ⟨B t, fun x hx hp => (hν x hx hp).attains t⟩⟩

end OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Window


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.WindowRealization
section
/-!
# Realizing a window by algebraic power series

For each letter slot we adjoin one variable. Algebraicity of the motion ensures
that the resulting series is algebraic over the polynomial ring in that variable.
Thus the length of the window bounds the transcendence degree of the algebra
through which we detect all word coefficients.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

open FormalMotion

noncomputable section
universe u

open PowerSeries
open scoped Polynomial
open TensorProduct

variable {k K ι R : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  [CommRing R] [IsDomain R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]

/-- Polynomial subring. -/
private def polynomials (R : Type u) [CommRing R] : Subalgebra R R⟦X⟧ :=
  (Polynomial.coeToPowerSeries.algHom R).range

/-- Ring of algebraic series. -/
private def algebraic (R : Type u) [CommRing R] [IsDomain R] :
    Subalgebra (polynomials R) R⟦X⟧ :=
  Subalgebra.algebraicClosure _ _

set_option synthInstance.maxHeartbeats 100000 in
private lemma trdeg_algebraic :
    Algebra.trdeg K (algebraic R) ≤ Algebra.trdeg K R + 1 := by
  haveI : FaithfulSMul (polynomials R) (algebraic R) :=
    { eq_of_smul_eq_smul := fun {a b} h => by
        have := congrArg Subtype.val (h (1 : algebraic R))
        simp only [Algebra.smul_def, mul_one] at this
        exact Subtype.ext this }
  have : Algebra.IsAlgebraic (polynomials R) (algebraic R) := by
    unfold algebraic
    infer_instance
  rw [← trdeg_add_eq K (polynomials R), trdeg_eq_zero (R := ↥(polynomials R)), add_zero]
  refine le_trans (b := Algebra.trdeg K R[X]) ?_ ?_
  · exact trdeg_le_of_surjective
      ((Polynomial.coeToPowerSeries.algHom (R := R) R).rangeRestrict.restrictScalars K)
      (AlgHom.rangeRestrict_surjective _)
  · rw [← trdeg_add_eq K R, Polynomial.trdeg_of_isDomain]

/-- Evaluate the new letter with coefficients interpreted by the old realization `ρ`. -/
private def step (ρ : K →ₐ[k] R) (s : FormalMotion A) : K →ₐ[k] R⟦X⟧ :=
  (mapAlgHom ρ).comp s.series

omit [Algebra K R] [IsScalarTower k K R] in
private lemma step_mem (ρ : K →ₐ[k] R) (s : FormalMotion A) (hs : s.IsAlgebraic) (x : K) :
    step ρ s x ∈ algebraic R := by
  let B := Algebra.adjoin k {x : K | ∃ N, ∀ j > N, s.taylor j x = 0}
  let P := (polynomials R).restrictScalars k
  -- The letter sends generators, hence all of B, into the polynomial ring.
  have maps : B ≤ P.comap (step ρ s) := by
    apply Algebra.adjoin_le_iff.mpr
    rintro y ⟨N, hN⟩
    refine ⟨trunc (N+1) (step ρ s y), ?_⟩
    ext n
    simp [coeff_trunc]
    intro hn
    simp [step, mapAlgHom_apply, ← FormalMotion.taylor_apply, hN n (by omega)]
  -- Algebraicity persists by injectivity on B.
  let f : B →ₐ[k] polynomials R :=
    ((step ρ s).comp B.val).codRestrict P fun y => maps y.property
  have hx : IsAlgebraic B x := hs.isAlgebraic x
  exact hx.ringHom_of_comp_eq f (step ρ s)
    (fun _ _ h => Subtype.ext ((step ρ s).injective (congrArg P.val h))) rfl

private def nextRealization (ρ : K →ₐ[k] R) (s : FormalMotion A) (hs : s.IsAlgebraic) :
    K →ₐ[k] algebraic R :=
  (step ρ s).codRestrict ((algebraic R).restrictScalars k) (step_mem ρ s hs)

variable (A) in
/-- Evaluate a tensor by interpreting the right factor according to `ρ`. -/
private def evalTensor (ρ : K →ₐ[k] R) : RelativeTensor A →ₐ[K] R :=
  Algebra.TensorProduct.lift (Algebra.ofId K R) (ρ.comp A.val) (fun _ _ => .all _ _)

omit [IsDomain R] in
private lemma evalTensor_tmul (ρ : K →ₐ[k] R) (a : K) (b : A) :
    evalTensor A ρ (a ⊗ₜ[k] b) = algebraMap K R a * ρ b := by
  rw [evalTensor, Algebra.TensorProduct.lift_tmul]
  rfl

private lemma evalTensor_coeff (ρ : K →ₐ[k] R) (σ : ι → FormalMotion A) (i : ι)
    (h : (σ i).IsAlgebraic) (j : ℕ) (t : RelativeTensor A) :
    PowerSeries.coeff j (evalTensor A (R := algebraic R) (nextRealization ρ (σ i) h) t).val =
      evalTensor A ρ (taylorRight σ (.single i j) t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha, hb]
  | tmul a b =>
    rw [taylorRight_tmul_single, evalTensor_tmul, evalTensor_tmul]
    have hc : (algebraMap K (algebraic R) a).val = C (algebraMap K R a) :=
      (IsScalarTower.algebraMap_apply K (algebraic R) R⟦X⟧ a).symm.trans
        PowerSeries.algebraMap_apply
    change PowerSeries.coeff j ((algebraMap K (algebraic R) a).val * step ρ (σ i) b) =
      algebraMap K R a * ρ ((σ i).taylor j b)
    rw [hc]
    simp [step, mapAlgHom_apply, FormalMotion.taylor_apply]

private lemma realize (σ : ι → FormalMotion A) (hp : ∀ i, (σ i).IsAlgebraic) (W : List ι) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra k R) (_ : Algebra K R) (_ : IsScalarTower k K R) (ρ : K →ₐ[k] R),
      Algebra.trdeg K R ≤ W.length ∧
        ∀ t, evalTensor A ρ t = 0 → ∀ w, FitsWindow W w → coeff σ w t = 0 := by
  induction W with
  | nil =>
    refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      AlgHom.id k K, by simp [trdeg_eq_zero], ?_⟩
    intro t ht w hw
    cases hw
    rw [coeff_nil]
    exact ht
  | cons i W ih =>
    obtain ⟨S, _, _, _, _, _, ρ, htd, h⟩ := ih
    refine ⟨algebraic S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      nextRealization ρ (σ i) (hp _), ?_, ?_⟩
    · rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact trdeg_algebraic.trans (add_le_add htd le_rfl)
    · intro t ht w hw
      cases hw with
      | post hw i j =>
        rw [Word.post, coeff_append]
        apply h _ _ _ hw
        rw [← evalTensor_coeff ρ σ i (hp _), ht]
        exact map_zero _

/-- All coefficients in `W` vanish on the kernel of a homomorphism to a
`K`-algebra of transcendence degree at most `W.length`. -/
theorem exists_window_realization (σ : ι → FormalMotion A)
    (hp : ∀ i, (σ i).IsAlgebraic) (W : List ι) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra K R) (ψ : RelativeTensor A →ₐ[K] R),
      Algebra.trdeg K R ≤ W.length ∧ (∀ t, ψ t = 0 → ∀ w, FitsWindow W w → coeff σ w t = 0) := by
  obtain ⟨R, _, _, _, _, _, ρ, htd, h⟩ := realize σ hp W
  exact ⟨R, _, _, evalTensor A ρ, htd, h⟩

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.WindowRealization

-- >>> OAI.RingTheory.LogValuation.ToricBasis
section
/-!
# Laurent monomials representing values

A `ToricBasis` is a tuple whose values form an integral basis of the value group.
Each nonzero element `x` determines a Laurent monomial in the tuple with the same
value. Dividing `x` by this monomial gives a unit of the valuation ring.
-/

section

noncomputable section

namespace OAI.RingTheory.LogValuation

variable {K Γ ι : Type*} [Field K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Fintype ι]

/-- A tuple realizing a basis of the value group. -/
structure ToricBasis (m : LogValuation K Γ) (t : ι → K) : Prop where
  ne_zero (i : ι) : t i ≠ 0
  represents (x : K) :
    ∃! a : ι → ℤ, (∑ i, a i • m.value (t i)) = m.value x

namespace ToricBasis

variable {m : LogValuation K Γ} {t : ι → K} (T : ToricBasis m t)
variable {x y : K}

/-- Integer coordinates of the value. -/
def exponent (x : K) : ι → ℤ := (T.represents x).exists.choose

theorem exponent_spec (x : K) : (∑ i, T.exponent x i • m.value (t i)) = m.value x :=
  (T.represents x).exists.choose_spec

theorem exponent_eq {a : ι → ℤ} (h : (∑ i, a i • m.value (t i)) = m.value x) :
    T.exponent x = a :=
  (T.represents x).unique (T.exponent_spec x) h

theorem exponent_congr (h : m x = m y) : T.exponent x = T.exponent y :=
  T.exponent_eq ((T.exponent_spec y).trans (LogValuation.value_eq_of_eq h.symm))

theorem exponent_zero : T.exponent 0 = 0 := T.exponent_eq (by simp)
theorem exponent_one : T.exponent 1 = 0 := T.exponent_eq (by simp)

theorem exponent_mul (hx : x ≠ 0) (hy : y ≠ 0) : T.exponent (x * y) = T.exponent x + T.exponent y :=
  T.exponent_eq (by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib,
    T.exponent_spec, m.value_mul hx hy])

theorem exponent_pow (x : K) (n : ℕ) : T.exponent (x ^ n) = n • T.exponent x := by
  apply T.exponent_eq
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, T.exponent_spec, m.value_pow]

private theorem value_prod_zpow (m : LogValuation K Γ) (ht : ∀ i, t i ≠ 0) (a : ι → ℤ) :
    m.value (∏ i, t i ^ a i) = ∑ i, a i • m.value (t i) := by
  rw [m.value_prod (fun i _ => zpow_ne_zero _ (ht i))]
  simp only [m.value_zpow]

theorem exponent_monomial (a : ι → ℕ) :
    T.exponent (∏ i, t i ^ a i) = fun i => (a i : ℤ) := by
  apply T.exponent_eq
  simpa only [zpow_natCast] using (value_prod_zpow m T.ne_zero fun i => a i).symm

/-- `monomial x` is a Laurent monomial of the same value as `x` (and `1` if `x=0`). -/
def monomial (x : K) : K := ∏ i, t i ^ T.exponent x i

theorem monomial_ne_zero (x : K) : T.monomial x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (T.ne_zero i)

theorem monomial_zero : T.monomial 0 = 1 := by simp [monomial, T.exponent_zero]
theorem monomial_one : T.monomial 1 = 1 := by simp [monomial, T.exponent_one]

theorem monomial_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    T.monomial (x * y) = T.monomial x * T.monomial y := by
  unfold monomial
  rw [T.exponent_mul hx hy, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (T.ne_zero i) _ _

theorem monomial_congr (h : m x = m y) : T.monomial x = T.monomial y := by
  unfold monomial
  rw [T.exponent_congr h]

theorem value_monomial (x : K) : m.value (T.monomial x) = m.value x :=
  (value_prod_zpow m T.ne_zero _).trans (T.exponent_spec x)

theorem val_monomial (hx : x ≠ 0) : m (T.monomial x) = m x := by
  rw [m.eq_value (T.monomial_ne_zero x), m.eq_value hx, T.value_monomial]

theorem monomial_monomial (x : K) : T.monomial (T.monomial x) = T.monomial x := by
  by_cases hx : x = 0
  · rw [hx, T.monomial_zero, T.monomial_one]
  exact T.monomial_congr (T.val_monomial hx)

theorem monomial_of_val (hx : m x = 0) : T.monomial x = 1 :=
  (T.monomial_congr (hx.trans m.map_one.symm)).trans T.monomial_one

theorem val_div_monomial (hx : x ≠ 0) : m (x / T.monomial x) = 0 := by
  rw [m.eq_value (div_ne_zero hx (T.monomial_ne_zero x)),
    m.value_div hx (T.monomial_ne_zero x), T.value_monomial, sub_self, WithBot.coe_zero]

variable {k : Type*} [Field k] [Algebra k K] {B : Subalgebra k K}

private theorem zpow_mem' {x : K} (hx : x ∈ B) (hx' : x⁻¹ ∈ B) (n : ℤ) : x ^ n ∈ B := by
  cases n with
  | ofNat n =>
    simpa using B.pow_mem hx n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact B.pow_mem hx' _

theorem monomial_mem (ht : ∀ i, t i ∈ B) (ht' : ∀ i, (t i)⁻¹ ∈ B) (x : K) :
    T.monomial x ∈ B :=
  B.prod_mem fun i _ => zpow_mem' (ht i) (ht' i) _

theorem inv_monomial_mem (ht : ∀ i, t i ∈ B) (ht' : ∀ i, (t i)⁻¹ ∈ B) (x : K) :
    (T.monomial x)⁻¹ ∈ B := by
  rw [monomial, ← Finset.prod_inv_distrib]
  refine B.prod_mem fun i _ => ?_
  rw [← zpow_neg]
  exact zpow_mem' (ht i) (ht' i) _

/-- Any realization of an integral basis is a toric basis. -/
theorem of_basis {G : Submodule ℤ Γ} (b : Module.Basis ι ℤ G)
    (hG : ∀ x, m.value x ∈ G) (hb : ∀ i, m (t i) = ↑(b i : Γ)) : ToricBasis m t where
  ne_zero i := m.ne_bot_iff.mp (by rw [hb]; exact WithBot.coe_ne_bot)
  represents x := by
    let g : G := ⟨m.value x, hG x⟩
    have h (a : ι → ℤ) : (∑ i, a i • m.value (t i)) = G.subtype (b.equivFun.symm a) := by
      simp only [b.equivFun_symm_apply, map_sum, map_zsmul, m.value_eq (hb _),
        Submodule.subtype_apply]
    refine ⟨b.equivFun g, ?_, fun a ha => ?_⟩
    · dsimp only
      rw [h, LinearEquiv.symm_apply_apply]
      rfl
    · apply b.equivFun.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact Subtype.ext ((h a).symm.trans ha)

end ToricBasis

end OAI.RingTheory.LogValuation

end
end
-- <<< OAI.RingTheory.LogValuation.ToricBasis


-- >>> OAI.RingTheory.LogValuation.Trivial
section
/-!
# Trivial valuation

`LogValuation.trivialValuation A Γ` for a domain `A`, and criterion for a valuation on
a field to be trivial.
-/

section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A k Γ : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Trivial

open WithZero

variable [IsDomain A]

variable (A Γ) in
/-- The trivial valuation; zero on nonzero elements. -/
def trivialValuation : LogValuation A Γ := by
  classical
  exact ofValuation 1

instance : (trivialValuation A Γ).Faithful where
  eq_bot_iff' := by
    classical
    exact Valuation.one_apply_eq_zero_iff (Γ₀ := Γᵐ⁰)

theorem trivialValuation_apply_of_ne_zero {x : A} (hx : x ≠ 0) : trivialValuation A Γ x = 0 := by
  classical
  exact (Valuation.one_apply_eq_one_iff (Γ₀ := Γᵐ⁰)).mpr hx

@[simp] theorem trivialValuation_value (x : A) : (trivialValuation A Γ).value x = 0 := by
  by_cases hx : x = 0
  · rw [hx, value_zero]
  exact value_eq _ (trivialValuation_apply_of_ne_zero hx)

@[simp] theorem trivialValuation_nonpos (x : A) : trivialValuation A Γ x ≤ 0 := by
  simpa using (trivialValuation A Γ).le_value x

instance [Algebra k A] : (trivialValuation A Γ).Trivial k where
  eq_zero' _ hc := trivialValuation_apply_of_ne_zero ((map_ne_zero _).mpr hc)

theorem eq_trivialValuation_iff (v : LogValuation A Γ) :
    v = trivialValuation A Γ ↔ ∀ x, x ≠ 0 → v x = 0 := by
  refine ⟨by rintro rfl _ hx; exact trivialValuation_apply_of_ne_zero hx, fun h => ?_⟩
  apply LogValuation.ext; intro x
  by_cases hx : x = 0
  · simp [hx]
  rw [h x hx, trivialValuation_apply_of_ne_zero hx]

theorem eq_trivialValuation_iff_value (v : LogValuation A Γ) [v.Faithful] :
    v = trivialValuation A Γ ↔ ∀ x, v.value x = 0 := by
  constructor
  · intro h
    simp [h]
  exact fun h => v.eq_trivialValuation_iff.mpr fun _ hx => by rw [v.eq_value hx, h, WithBot.coe_zero]

end Trivial

theorem trivial_iff_comap_eq_trivialValuation [Algebra k A] (v : LogValuation A Γ) :
    v.Trivial k ↔ v.comap (algebraMap k A) = trivialValuation k Γ := by
  rw [eq_trivialValuation_iff]
  exact ⟨fun _ _ hc => v.trivial hc, fun h => ⟨h⟩⟩

theorem eq_trivialValuation_iff_nonpos (v : LogValuation k Γ) :
    v = trivialValuation k Γ ↔ ∀ x, v x ≤ 0 := by
  refine ⟨by rintro rfl; exact trivialValuation_nonpos, fun h => v.eq_trivialValuation_iff.mpr fun x hx => ?_⟩
  refine (h _).antisymm ?_
  simpa [← v.map_mul, hx] using add_le_add (h (x⁻¹)) (le_refl (v x))

theorem trivial_iff_nonpos [Algebra k A] (v : LogValuation A Γ) :
    v.Trivial k ↔ ∀ c, v (algebraMap k A c) ≤ 0 :=
  v.trivial_iff_comap_eq_trivialValuation.trans (eq_trivialValuation_iff_nonpos _)

end

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Trivial

-- >>> OAI.RingTheory.PowerSeries.Determinant
section
/-!
# Power series coefficients of determinants

By multilinearity one can split the coefficient index along either the rows
or the columns. Combining the two expansions computes the determinant of a
matrix of series from a column decomposition known only up to a fixed order.
-/

section
open Finset PowerSeries

namespace OAI.RingTheory.PowerSeries

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Multilinearity, coefficient by columns. -/
lemma coeff_det_cols (M : Matrix ι ι R⟦X⟧) (n : ℕ) :
    coeff n M.det = ∑ b ∈ finsuppAntidiag univ n,
      (Matrix.of fun i j => coeff (b j) (M i j)).det := by
  simp only [Matrix.det_apply, Matrix.of_apply, map_sum, Units.smul_def, map_zsmul,
    coeff_prod, smul_sum]
  rw [sum_comm]

lemma coeff_det_rows (M : Matrix ι ι R⟦X⟧) (n : ℕ) :
    coeff n M.det = ∑ b ∈ finsuppAntidiag univ n,
      (Matrix.of fun i j => coeff (b i) (M i j)).det := by
  rw [← Matrix.det_transpose M, coeff_det_cols]
  exact sum_congr rfl fun b _ => Matrix.det_transpose _

lemma coeff_det_congr {M N : Matrix ι ι R⟦X⟧} {n : ℕ}
    (h : ∀ i j t, t ≤ n → coeff t (M i j) = coeff t (N i j)) :
    coeff n M.det = coeff n N.det := by
  rw [coeff_det_rows, coeff_det_rows]
  refine sum_congr rfl fun b hb => congrArg Matrix.det (Matrix.ext fun i j => h i j _ ?_)
  rw [← (mem_finsuppAntidiag.mp hb).1]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma det_split_cols {α : Type*} [Fintype α] (P : α → ι → ι → R) :
    (Matrix.of fun i j => ∑ a, P a i j).det =
      ∑ a : ι → α, (Matrix.of fun i j => P (a j) i j).det := by
  rw [← Matrix.det_transpose]
  let g (j : ι) (a : α) (i : ι) := P a i j
  calc
    _ = (Matrix.of fun j => ∑ a, g j a).det := by
      congr 1
      ext j i
      simp [g]
    _ = ∑ a : ι → α, (Matrix.of fun j => g j (a j)).det :=
      Matrix.detRowAlternating.toMultilinearMap.map_sum g
    _ = _ := sum_congr rfl fun a _ => Matrix.det_transpose _

/-- A two-stage determinant coefficient calculation: first split each
column as `∑ a, X^a * P a` up to the requested order; then take the
coefficients in rows of `P a`. -/
lemma coeff_det_split {M : Matrix ι ι R⟦X⟧} {n : ℕ}
    (P : Fin (n + 1) → ι → ι → R⟦X⟧)
    (h : ∀ i j t, t ≤ n → coeff t (M i j) = coeff t (∑ a, X ^ a.val * P a i j)) :
    coeff n M.det =
      ∑ a : ι → Fin (n + 1) with (∑ j, (a j : ℕ)) ≤ n,
        ∑ b ∈ finsuppAntidiag univ (n - ∑ j, (a j : ℕ)),
          (Matrix.of fun i j => coeff (b i) (P (a j) i j)).det := by
  rw [coeff_det_congr (N := Matrix.of fun i j => ∑ a, X ^ a.val * P a i j) h,
    det_split_cols (fun a i j => X ^ a.val * P a i j), map_sum, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have e := Matrix.det_mul_row (fun j => X ^ (a j).val) (Matrix.of fun i j => P (a j) i j)
  simp only [Matrix.of_apply] at e
  rw [e, prod_pow_eq_pow_sum, coeff_X_pow_mul', coeff_det_rows]
  simp only [Matrix.of_apply]

end OAI.RingTheory.PowerSeries
end
-- <<< OAI.RingTheory.PowerSeries.Determinant

-- >>> OAI.RingTheory.PowerSeries.Frobenius
section
/-!
# Coefficients of Frobenius powers

The coefficient of degree `j` in a `p ^ n`-th power vanishes unless
`p ^ n ∣ j`. In divisible degrees it is the corresponding power
of the coefficient of degree `j / p ^ n`.
-/

section
open PowerSeries

namespace OAI.RingTheory.PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]

lemma coeff_char_pow_iterate (n j : ℕ) (f : PowerSeries R) :
    coeff j (f ^ p ^ n) = if p ^ n ∣ j then (coeff (j / p ^ n) f) ^ p ^ n else 0 := by
  have hp := expChar_ne_zero R p
  have e : map (iterateFrobenius R p n) (expand (p ^ n) (pow_ne_zero n hp) f) = f ^ p ^ n :=
    MvPowerSeries.map_iterateFrobenius_expand p hp f n
  rw [← e, coeff_map, coeff_expand]
  split
  · rw [iterateFrobenius_def]
  · rw [map_zero]

lemma coeff_char_pow_iterate_mul (n j : ℕ) (f : PowerSeries R) :
    coeff (p ^ n * j) (f ^ p ^ n) = (coeff j f) ^ p ^ n := by
  rw [coeff_char_pow_iterate, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left j (pow_pos (expChar_pos R p) n)]

lemma coeff_char_pow (j : ℕ) (f : PowerSeries R) :
    coeff j (f ^ p) = if p ∣ j then (coeff (j / p) f) ^ p else 0 := by
  simpa only [pow_one] using coeff_char_pow_iterate p 1 j f

lemma coeff_char_pow_mul (j : ℕ) (f : PowerSeries R) :
    coeff (p * j) (f ^ p) = (coeff j f) ^ p := by
  simpa only [pow_one] using coeff_char_pow_iterate_mul p 1 j f

end OAI.RingTheory.PowerSeries
end
-- <<< OAI.RingTheory.PowerSeries.Frobenius

-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Taylor
section
/-!
# Taylor coefficients of formal motions

The linear coefficient of a formal motion is a derivation. In characteristic `p`
the coefficient of order `j` on a `p^n`-th power vanishes unless `p^n` divides `j`.
In that case it is the `p^n`-th power of the coefficient of order `j / p^n`.
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable (σ : FormalMotion A)

/-- Linear term of the letter. -/
noncomputable def deriv : AbsoluteDerivation (RingHom.id K) where
  toFun := σ.taylor 1
  map_add' := map_add _
  leibniz' x y := by
    rw [taylor_mul, Finset.Nat.sum_antidiagonal_succ (n := 0)]
    simp

lemma deriv_apply (x : K) : σ.deriv x = σ.taylor 1 x := rfl

lemma deriv_mem {x : K} (hx : x ∈ A) : σ.deriv x ∈ A := σ.taylor_mem 1 hx

@[simp] lemma deriv_algebraMap (a : k) : σ.deriv (algebraMap k K a) = 0 := by
  simp [deriv_apply, taylor_algebraMap]

variable {σ} {ι : Type*} {x : ι → K} {i : ι} {d : K}

lemma IsShift.deriv_move (h : σ.IsShift x i d) : σ.deriv (x i) = d := h.taylor_one_move

lemma IsShift.deriv_fix (h : σ.IsShift x i d) {j : ι} (hj : j ≠ i) : σ.deriv (x j) = 0 :=
  h.taylor_fix hj Nat.zero_lt_one

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {m : LogValuation K Γ} {c : Γ}

lemma Contracts.deriv_le (h : σ.Contracts m c) (y : K) :
    m (σ.deriv y) + ↑c ≤ m y := by
  simpa [deriv_apply] using h 1 y

lemma StrictlyContracts.deriv_lt (h : σ.StrictlyContracts m c) {y : K} (hy : y ≠ 0) :
    m (σ.deriv y) + ↑c < m y := by
  simpa [deriv_apply] using h 1 Nat.zero_lt_one y hy

end

/-!
## Taylor coefficients of Frobenius powers
-/

section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable (σ : FormalMotion A) (p : ℕ) [ExpChar K p]

lemma taylor_char_pow_iterate (n j : ℕ) (x : K) :
    σ.taylor j (x ^ p ^ n) = if p ^ n ∣ j then (σ.taylor (j / p ^ n) x) ^ p ^ n else 0 := by
  rw [taylor_apply, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow_iterate, taylor_apply]

lemma taylor_char_pow_iterate_mul (n j : ℕ) (x : K) :
    σ.taylor (p ^ n * j) (x ^ p ^ n) = (σ.taylor j x) ^ p ^ n := by
  rw [taylor_apply, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow_iterate_mul, taylor_apply]

lemma taylor_char_pow (j : ℕ) (x : K) :
    σ.taylor j (x ^ p) = if p ∣ j then (σ.taylor (j / p) x) ^ p else 0 := by
  rw [taylor_apply, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow, taylor_apply]

lemma taylor_char_pow_mul (j : ℕ) (x : K) :
    σ.taylor (p * j) (x ^ p) = (σ.taylor j x) ^ p := by
  rw [taylor_apply, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow_mul, taylor_apply]

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Taylor


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Weight
section
/-!
# Single-letter coefficient estimates

`FormalMotion.weight_le_of_coeff` lets us bound the weight at exponent `j` in terms
of weights of Cartier components at exponents ≤ `j / p` and weights of
`p`-monomials.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
noncomputable section

variable {ι : Type*} {p : ℕ}

/-- Inductively propagate estimates on coordinates to a monomial in them.
`d` stands for the total degree. -/
lemma monomial_induction {M : Type*} [CommMonoid M] [Fintype ι]
    (P : ℕ → M → Prop) (x : ι → M)
    (one : P 0 1) (coord : ∀ i, P 1 (x i))
    (mul : ∀ {d d' : ℕ} {a b : M}, P d a → P d' b → P (d + d') (a * b))
    (e : ι → Fin p) :
    ∃ d ≤ Fintype.card ι * (p - 1), P d (pMonomial x e) := by
  classical
  refine ⟨∑ i, (e i).val, ?_, ?_⟩
  · exact Finset.sum_le_card_nsmul _ _ _ fun i _ =>
      Nat.le_pred_of_lt (e i).isLt
  · rw [pMonomial_eq]
    generalize (Finset.univ : Finset ι) = s
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi]
        refine mul ?_ ih
        generalize (e i).val = n
        induction n with
        | zero => simpa using one
        | succ n ih => rw [pow_succ]; exact mul ih (coord i)

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {A : Subalgebra k K} (σ : FormalMotion A) (m : LogValuation K Γ) (c : Γ)

/-- Gauss weight of the term of order `j` at log-radius `c`. -/
def weight (j : ℕ) (f : K) : WithBot Γ :=
  m (σ.taylor j f) + ↑(j • c)

@[simp] lemma weight_zero (j : ℕ) : σ.weight m c j 0 = ⊥ := by
  simp [weight]

@[simp] lemma weight_zero_apply (f : K) : σ.weight m c 0 f = m f := by
  simp [weight]

lemma weight_one (j : ℕ) : σ.weight m c j 1 = if j = 0 then 0 else ⊥ := by
  by_cases h : j = 0 <;> simp [h, weight]

lemma weight_algebraMap_le [m.Trivial k] (j : ℕ) (a : k) :
    σ.weight m c j (algebraMap k K a) ≤ 0 := by
  by_cases h : j = 0
  · rw [h, weight_zero_apply]
    exact m.trivial_le a
  simp [weight, taylor_algebraMap, h]

lemma weight_smul_le [m.Trivial k] (j : ℕ) (a : k) (f : K) :
    σ.weight m c j (a • f) ≤ σ.weight m c j f := by
  rw [weight, weight, map_smul]
  exact add_le_add (m.map_smul_le _ _) le_rfl

variable {j : ℕ} {f g : K} {b : WithBot Γ}

private lemma add_offset_le {x y : K} {a : WithBot Γ}
    (hx : m x + a ≤ b) (hy : m y + a ≤ b) :
    m (x + y) + a ≤ b := by
  refine (add_le_add (m.map_add x y) le_rfl).trans ?_
  rw [← max_add_add_right]
  exact max_le hx hy

lemma weight_add_le (hf : σ.weight m c j f ≤ b) (hg : σ.weight m c j g ≤ b) :
    σ.weight m c j (f + g) ≤ b := by
  rw [weight, map_add]
  exact add_offset_le m hf hg

lemma weight_span_le [m.Trivial k] {s : Set K}
    (h : ∀ x ∈ s, σ.weight m c j x ≤ b) (hf : f ∈ Submodule.span k s) :
    σ.weight m c j f ≤ b := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add _ _ _ _ hx hy => exact σ.weight_add_le m c hx hy
  | smul r x _ hx => exact (σ.weight_smul_le m c j r x).trans hx

lemma weight_mono {b c : Γ} (h : b ≤ c) (j : ℕ) (f : K) :
    σ.weight m b j f ≤ σ.weight m c j f := add_le_add le_rfl (WithBot.coe_le_coe.mpr (nsmul_le_nsmul_right h j))

private lemma sum_offset_le {s : Finset ι} {x : ι → K} {a : WithBot Γ}
    (h : ∀ i ∈ s, m (x i) + a ≤ b) :
    m (∑ i ∈ s, x i) + a ≤ b :=
  Finset.sum_induction _ (fun z ↦ m z + a ≤ b)
    (fun _ _ ↦ add_offset_le m) (by simp) h

lemma weight_sum_le {s : Finset ι} {x : ι → K}
    (h : ∀ i ∈ s, σ.weight m c j (x i) ≤ b) :
    σ.weight m c j (∑ i ∈ s, x i) ≤ b := by
  rw [weight, map_sum]
  exact sum_offset_le m h

lemma weight_mul_le
    (h : ∀ r s, r + s = j → σ.weight m c r f + σ.weight m c s g ≤ b) :
    σ.weight m c j (f * g) ≤ b := by
  rw [weight, taylor_mul]
  apply sum_offset_le
  rintro ⟨r, s⟩ hrs
  obtain rfl : r + s = j := Finset.mem_antidiagonal.mp hrs
  rw [m.map_mul, add_smul, WithBot.coe_add, add_add_add_comm]
  exact h r s rfl

variable [ExpChar K p]

lemma weight_char_pow_mul (r : ℕ) (f : K) :
    σ.weight m c (p * r) (f ^ p) = p • σ.weight m c r f := by
  rw [weight, weight, taylor_char_pow_mul, m.map_pow,
    mul_smul, WithBot.coe_nsmul (r • c), smul_add]

lemma weight_le_of_coeff [Finite ι] {x : ι → K} (hx : IsPBasis p x)
    (h : ∀ e r s, p * r + s = j →
      p • σ.weight m c r (hx.coeff f e) + σ.weight m c s (pMonomial x e) ≤ b) :
    σ.weight m c j f ≤ b := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [← hx.pSum_coeff f, pSum_eq]
  refine σ.weight_sum_le m c fun e _ ↦ σ.weight_mul_le m c fun i s hi ↦ ?_
  by_cases hp : p ∣ i
  · obtain ⟨r, rfl⟩ := hp
    rw [weight_char_pow_mul]
    exact h e r s hi
  rw [weight, taylor_char_pow, ite_eq_right hp, m.map_zero, WithBot.bot_add, WithBot.bot_add]
  exact bot_le

end
end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Weight


-- >>> OAI.RingTheory.PowerSeries.Jet
section
/-!
# Finite jets of multivariate power series

The ring `Jet σ A n` retains the coefficients of total degree at most `n`.
Cutting from order `n + 1` to order `n` has square-zero kernel. A compatible
family of jets determines a unique formal series, and compatible homomorphisms
to the jet rings lift to a homomorphism to the formal series ring.
-/

noncomputable section

namespace OAI.RingTheory.PowerSeries

open MvPowerSeries

variable (σ A : Type*) [CommRing A]

/-- Ideal cutting out the n-jet ring (quotient remembering degrees ≤ n). -/
def jetIdeal (n : ℕ) : Ideal (MvPowerSeries σ A) := {
  carrier := { f | ↑(n + 1 : ℕ) ≤ f.order }
  zero_mem' := by simp
, add_mem' hf hg := (le_min hf hg).trans min_order_le_add
  smul_mem' _ _ hf := hf.trans (le_add_self.trans le_order_mul)
}

/-- Series through degree n. -/
abbrev Jet (n : ℕ) := MvPowerSeries σ A ⧸ jetIdeal σ A n

variable {σ A} {n m : ℕ}

theorem mem_jetIdeal_iff {f : MvPowerSeries σ A} :
    f ∈ jetIdeal σ A n ↔ ↑(n + 1 : ℕ) ≤ f.order := Iff.rfl

/-- Quotient map. -/
def jet (n : ℕ) : MvPowerSeries σ A →+* Jet σ A n := Ideal.Quotient.mk _

theorem jet_surjective (n : ℕ) :
    Function.Surjective (jet (σ := σ) (A := A) n) :=
  Ideal.Quotient.mk_surjective

theorem jet_eq_iff {f g : MvPowerSeries σ A} :
    jet n f = jet n g ↔ ∀ d, d.degree ≤ n → coeff d f = coeff d g := by
  rw [jet, Ideal.Quotient.eq, mem_jetIdeal_iff]
  constructor
  · intro h d hd
    have hd' : (d.degree : ℕ∞) < ↑(n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hd
    exact sub_eq_zero.mp (by rw [← map_sub]; exact coeff_of_lt_order (hd'.trans_le h))
  · intro h
    refine nat_le_order ?_
    intro d hd
    rw [map_sub, h d (Nat.le_of_lt_succ hd), sub_self]

theorem jet_eq_zero_iff {f : MvPowerSeries σ A} :
    jet n f = 0 ↔ f ∈ jetIdeal σ A n :=
  Ideal.Quotient.eq_zero_iff_mem

theorem jet_zero_eq_iff {f g : MvPowerSeries σ A} :
    jet 0 f = jet 0 g ↔ constantCoeff f = constantCoeff g := by
  simp [jet_eq_iff, Finsupp.degree_eq_zero_iff]

theorem jetIdeal_anti (h : m ≤ n) : jetIdeal σ A n ≤ jetIdeal σ A m := by
  intro f hf
  rw [mem_jetIdeal_iff] at *
  exact le_trans (by exact_mod_cast Nat.succ_le_succ h) hf

/-- Transition map between jet rings. -/
def jetCut (h : m ≤ n) : Jet σ A n →+* Jet σ A m :=
  Ideal.Quotient.factor (jetIdeal_anti h)

theorem jetCut_jet (h : m ≤ n) (f : MvPowerSeries σ A) :
    jetCut h (jet n f) = jet m f :=
  Ideal.Quotient.factor_mk _ _

theorem jetCut_surjective (h : m ≤ n) :
    Function.Surjective (jetCut (σ := σ) (A := A) h) := by
  intro x
  obtain ⟨f, rfl⟩ := jet_surjective m x
  exact ⟨_, jetCut_jet h f⟩

theorem jetCut_self (x : Jet σ A n) : jetCut le_rfl x = x := by
  obtain ⟨f, rfl⟩ := jet_surjective n x
  exact jetCut_jet ..

theorem jetCut_trans {i : ℕ} (h : i ≤ m) (h' : m ≤ n) (x : Jet σ A n) :
    jetCut h (jetCut h' x) = jetCut (h.trans h') x := by
  obtain ⟨f, rfl⟩ := jet_surjective n x
  rw [jetCut_jet, jetCut_jet, jetCut_jet]

/-- Square-zero kernel between consecutive jet rings. -/
theorem jetCut_succ_mul {x y : Jet σ A (n + 1)}
    (hx : jetCut (Nat.le_succ n) x = 0) (hy : jetCut (Nat.le_succ n) y = 0) :
    x * y = 0 := by
  obtain ⟨f, rfl⟩ := jet_surjective _ x
  obtain ⟨g, rfl⟩ := jet_surjective _ y
  rw [jetCut_jet, jet_eq_zero_iff, mem_jetIdeal_iff] at hx hy
  rw [← map_mul, jet_eq_zero_iff, mem_jetIdeal_iff]
  refine le_trans ?_ ((add_le_add hx hy).trans le_order_mul)
  exact_mod_cast show n + 1 + 1 ≤ (n + 1) + (n + 1) by omega

theorem jetCut_succ_pow {p : ℕ} (hp : 2 ≤ p) (x : Jet σ A (n + 1))
    (hx : jetCut (Nat.le_succ n) x = 0) :
    x ^ p = 0 :=
  pow_eq_zero_of_le hp (by rw [pow_two]; exact jetCut_succ_mul hx hx)

theorem jet_ext {f g : MvPowerSeries σ A} (h : ∀ n, jet n f = jet n g) :
    f = g :=
  MvPowerSeries.ext fun d ↦ jet_eq_iff.mp (h d.degree) d le_rfl

/-- Completeness: compatible jets come from a series. -/
theorem exists_jet (x : ∀ n, Jet σ A n)
    (hx : ∀ n, jetCut (Nat.le_succ n) (x (n + 1)) = x n) :
    ∃ f, ∀ n, jet n f = x n := by
  have hx' (i j : ℕ) (h : i ≤ j) : jetCut h (x j) = x i := by
    induction j, h using Nat.le_induction with
    | base => exact jetCut_self _
    | succ j hij ih =>
      rw [← jetCut_trans hij (Nat.le_succ j), hx, ih]
  choose g hg using fun n ↦ jet_surjective n (x n)
  let f : MvPowerSeries σ A := fun d ↦ coeff d (g d.degree)
  refine ⟨f, ?_⟩
  intro n
  rw [← hg n, jet_eq_iff]
  intro d hd
  have e := (hx' _ _ hd).symm
  rw [← hg d.degree, ← hg n, jetCut_jet] at e
  exact jet_eq_iff.mp e d le_rfl

/-- A compatible family of ring maps into jet rings
assembles to one into formal series. -/
theorem exists_jet_ringHom {R : Type*} [CommRing R] (x : ∀ n, R →+* Jet σ A n)
    (hx : ∀ n, (jetCut (Nat.le_succ n)).comp (x (n + 1)) = x n) :
    ∃ f : R →+* MvPowerSeries σ A, ∀ n a, jet n (f a) = x n a := by
  choose f hf using fun a ↦ exists_jet (fun n ↦ x n a)
    (fun n ↦ DFunLike.congr_fun (hx n) a)
  refine ⟨{ toFun := f, map_zero' := ?_, map_add' := ?_,
            map_one' := ?_, map_mul' := ?_ }, fun n a ↦ hf a n⟩
  all_goals first | apply jet_ext | intro a b; apply jet_ext
  all_goals intro n; simp [hf]

end OAI.RingTheory.PowerSeries
end
-- <<< OAI.RingTheory.PowerSeries.Jet

