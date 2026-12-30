import Conjectures.Liuxiv.FunctionFieldWeilProjection
import Conjectures.Liuxiv.UnitAtAlmostAllPlaces
import Conjectures.Liuxiv.PlaceResidueFrobenius
import Conjectures.Liuxiv.GeometricInertiaControl
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Absolute inertia at the closed places of a function field

Liu v2, Set-up 2.1(1),(6), pp. 7 and 9, Proposition 2.5, p. 15.
All valuation extensions above a place are treated at once.
The Frobenius assertions concern any lift of the stated residue action.
-/

noncomputable section

namespace Liuxiv.AbsoluteInertia
open FunctionFieldWeilProjection IsLocalRing Filter
open scoped Topology

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  (v : GlobalFunctionFieldPlace k F)

abbrev Above (v : GlobalFunctionFieldPlace k F) :=
  {A : ValuationSubring (SeparableClosure F) //
    ∀ x : F, algebraMap F (SeparableClosure F) x ∈ A ↔ x ∈ v.valSubring}

theorem exists_above : Nonempty (Above v) := by
  let f : v.valSubring →+* SeparableClosure F :=
    (algebraMap F (SeparableClosure F)).comp (algebraMap v.valSubring F)
  obtain ⟨A, hA, hlocal⟩ := exists_factor_valuationRing f
  refine ⟨A, fun x => ⟨?_, fun hx => hA ⟨x, hx⟩⟩⟩
  intro hi
  rcases v.valSubring.mem_or_inv_mem x with hx | hx
  · exact hx
  by_cases hz : x = 0
  · simp [hz]
  have hu : IsUnit (⟨x⁻¹, hx⟩ : v.valSubring) := by
    apply IsUnit.of_map (f.codRestrict A.toSubring hA)
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, ?_⟩
    apply Subtype.ext
    change algebraMap F (SeparableClosure F) x⁻¹ * algebraMap F (SeparableClosure F) x = 1
    rw [← map_mul, inv_mul_cancel₀ hz, map_one]
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have hxy : x⁻¹ * y.val = 1 := congrArg Subtype.val hy
  have he := inv_eq_of_mul_eq_one_right hxy
  rw [inv_inv] at he
  exact he.symm ▸ y.property

def inertia (A : ValuationSubring (SeparableClosure F)) : Subgroup (Absolute F) :=
  (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype

theorem fixed_of_inverse_mem (A : ValuationSubring (SeparableClosure F))
    (g : Absolute F) (hg : g ∈ inertia A)
    (x : SeparableClosure F) (hx : x ∈ A) (hi : (g x - x)⁻¹ ∈ A) : g x = x := by
  obtain ⟨s, hs, rfl⟩ := hg
  let y : A := ⟨x, hx⟩
  have hres : residue A (s • y) = residue A y := by
    rw [ResidueField.residue_smul]
    exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hs) (residue A y)
  by_contra h
  have hu : IsUnit (s • y - y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, ?_⟩
    apply Subtype.ext
    exact mul_inv_cancel₀ (sub_ne_zero.mpr h)
  have ht := hu.map (residue A)
  rw [map_sub, hres, sub_self] at ht
  exact not_isUnit_zero ht

open Polynomial
theorem integral_root (A : ValuationSubring (SeparableClosure F))
    (x : SeparableClosure F) (f : Polynomial (SeparableClosure F))
    (hm : f.Monic) (hz : f.eval x = 0) (hc : ∀ n, f.coeff n ∈ A) : x ∈ A := by
  obtain ⟨q, hq⟩ := (lifts_iff_coeff_lifts (f := algebraMap A (SeparableClosure F)) f).mpr
    (fun n => ⟨⟨_, hc n⟩, rfl⟩)
  change q.map (algebraMap A (SeparableClosure F)) = f at hq
  have hi : IsIntegral A x := by
    refine ⟨q, monic_of_injective (IsFractionRing.injective A _) (hq.symm ▸ hm), ?_⟩
    rw [← eval_map, hq, hz]
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact a.property

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
include h

theorem eventually_mem (x : SeparableClosure F) :
    ∀ᶠ v : GlobalFunctionFieldPlace k F in cofinite, ∀ A : Above v, x ∈ A.val := by
  let f := minpoly F x
  have hf : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hcoeff : ∀ᶠ v : GlobalFunctionFieldPlace k F in cofinite,
      ∀ n ∈ (f.support : Set ℕ), f.coeff n ∈ v.valSubring := by
    apply (eventually_all_finite (Finset.finite_toSet _)).mpr
    exact fun n hn => finite_not_mem_valSubring h _ (mem_support_iff.mp hn)
  filter_upwards [hcoeff] with w hw A
  refine integral_root A.val x _ (hf.map (algebraMap F (SeparableClosure F))) ?_ ?_
  · rw [eval_map]
    exact minpoly.aeval F x
  · intro n
    rw [coeff_map, A.property]
    by_cases hn : n ∈ f.support
    · exact hw n hn
    · rw [notMem_support_iff.mp hn]
      exact w.valSubring.zero_mem

theorem eventually_fixed (x : SeparableClosure F) :
    ∀ᶠ v : GlobalFunctionFieldPlace k F in cofinite,
      ∀ A : Above v, ∀ g ∈ inertia A.val, g x = x := by
  classical
  -- A finite set of inverse differences separates all distinct conjugates.
  let S := ((minpoly F x).aroots (SeparableClosure F)).toFinset
  have hi : ∀ᶠ v : GlobalFunctionFieldPlace k F in cofinite,
      ∀ y ∈ (S : Set (SeparableClosure F)), ∀ A : Above v, (y - x)⁻¹ ∈ A.val :=
    (eventually_all_finite S.finite_toSet).mpr (fun y _ => eventually_mem h _)
  filter_upwards [eventually_mem h x, hi] with w hw hin A g hg
  refine fixed_of_inverse_mem A.val g hg x (hw A) (hin (g x) ?_ A)
  apply Multiset.mem_toFinset.mpr
  rw [mem_aroots, aeval_algHom_apply, minpoly.aeval, map_zero]
  exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), rfl⟩

theorem eventually_fixes_field (E : IntermediateField F (SeparableClosure F))
    [FiniteDimensional F E] :
    ∀ᶠ v : GlobalFunctionFieldPlace k F in cofinite,
      ∀ A : Above v, inertia A.val ≤ E.fixingSubgroup := by
  let b := Module.finBasis F E
  have hb := eventually_all.mpr (fun i => eventually_fixed h (b i).val)
  filter_upwards [hb] with w hw A g hg
  have he : g.toAlgHom.toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap :=
    b.ext (fun i => hw i A g hg)
  exact (IntermediateField.mem_fixingSubgroup_iff E g).mpr
    (fun y hy => DFunLike.congr_fun he ⟨y, hy⟩)

theorem finite_ramification (N : OpenSubgroup (Absolute F)) :
    {v : GlobalFunctionFieldPlace k F | ∃ A : Above v, ¬ inertia A.val ≤ N.toSubgroup}.Finite := by
  obtain ⟨E, hE, hN⟩ := (krullTopology_mem_nhds_one_iff F (SeparableClosure F) N).mp
    (N.isOpen.mem_nhds N.one_mem)
  apply (eventually_fixes_field h E).subset
  rintro w ⟨A, hA⟩ hw
  exact hA ((hw A).trans hN)

theorem geometric_finite (K : Subgroup (Absolute F))
    (N : OpenSubgroup K) :
    {v : GlobalFunctionFieldPlace k F | ∃ A : Above v,
      ¬ (inertia A.val).comap K.subtype ≤ N.toSubgroup}.Finite := by
  have : T2Space (Absolute F) := TotallySeparatedSpace.t2Space
  have : CompactSpace (Absolute F) := inferInstance
  have : TotallyDisconnectedSpace (Absolute F) := inferInstance
  have : WeaklyLocallyCompactSpace (Absolute F) := ⟨fun _ => ⟨Set.univ, isCompact_univ, univ_mem⟩⟩
  have : ZeroDimensionalSpace (Absolute F) :=
    instZeroDimensionalSpaceOfT2SpaceOfTotallyDisconnectedSpaceOfWeaklyLocallyCompactSpace
  obtain ⟨U, hU⟩ := GeometricInertiaControl.exists_ambient_normal K N N.isOpen N.one_mem
  apply (finite_ramification h U.toOpenSubgroup).subset
  rintro w ⟨A, hA⟩
  exact ⟨A, fun hle => hA (fun g hg => hU g (hle hg))⟩

omit h

omit [Algebra (RatFunc k) F] in
theorem constant_mem (A : Above v) (x : SeparableClosure F) (hx : IsAlgebraic k x) :
    x ∈ A.val := by
  refine integral_root A.val x _ ((minpoly.monic hx.isIntegral).map
    (algebraMap k (SeparableClosure F))) ?_ ?_
  · rw [eval_map]
    exact minpoly.aeval k x
  intro n
  rw [coeff_map, IsScalarTower.algebraMap_apply k F (SeparableClosure F), A.property]
  by_cases h0 : (minpoly k x).coeff n = 0
  · simp [h0]
  exact v.valSubring.mem_of_valuation_le_one _
    (Valuation.IsTrivialOn.eq_one (v := v.valSubring.valuation) _ h0).le

omit [Algebra (RatFunc k) F] in
theorem inertia_geometric [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : Above v) :
    inertia A.val ≤ (projection k F p).ker := by
  intro g hg
  apply (kernel_iff k F p g).mpr
  intro y hy
  have hgy : IsAlgebraic k (g y) := hy.algHom (g.restrictScalars k).toAlgHom
  exact fixed_of_inverse_mem A.val g hg y (constant_mem v A y hy)
    (constant_mem v A _ (hgy.sub hy).inv)

open WeilGroupDegree

def IsGeometricFrob (A : Above v) (g : A.val.decompositionSubgroup F) : Prop :=
  ∀ z : ResidueField A.val, g⁻¹ • z = z ^ Nat.card v.residueField

omit [Algebra (RatFunc k) F] in
theorem frob_coset (A : Above v) (g s : A.val.decompositionSubgroup F)
    (hg : IsGeometricFrob v A g) (hs : IsGeometricFrob v A s) :
    g.val * s.val⁻¹ ∈ inertia A.val := by
  refine ⟨g * s⁻¹, ?_, rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply RingEquiv.ext
  intro z
  change (g * s⁻¹) • z = z
  rw [mul_smul, hs, ← hg, smul_inv_smul]

include h in
theorem frob_degree [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : Above v)
    (g : A.val.decompositionSubgroup F) (hg : IsGeometricFrob v A g) :
    ∃ w : weilSubgroup (projection k F p), w.val = g.val ∧
      degInt (projection k F p) w = (v.degree : ℤ) := by
  have hp : projection k F p g.val = Multiplicative.ofAdd (v.degree : ProfiniteInt) := by
    apply (projection_eq_iff k F p g.val v.degree).mpr
    intro y hy
    let u : A.val := ⟨y, constant_mem v A y hy⟩
    let a := (g⁻¹ • u) - u ^ Nat.card v.residueField
    have ha : IsAlgebraic k (a.val) :=
      (hy.algHom ((g.val⁻¹).restrictScalars k).toAlgHom).sub (hy.pow _)
    have hz : IsLocalRing.residue A.val a = 0 := by
      unfold a
      rw [map_sub, ResidueField.residue_smul, hg, map_pow, sub_self]
    have hz' : a.val = 0 := by
      by_contra hn
      have hu : IsUnit a := isUnit_iff_exists_inv.mpr
        ⟨⟨_, constant_mem v A _ ha.inv⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩
      exact (hu.map (IsLocalRing.residue A.val)).ne_zero hz
    rw [← v.residueField_card h]
    exact sub_eq_zero.mp hz'
  have hdeg : (↑(v.degree : ℤ) : ProfiniteInt) = (projection k F p g.val).toAdd := by simp [hp]
  exact ⟨⟨g.val, _, hdeg.symm⟩, rfl, degInt_unique _ _ hdeg⟩

omit [Algebra (RatFunc k) F] in
theorem unramified_value [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : Above v)
    {Z : Type*} [Group Z] (ρ : weilSubgroup (projection k F p) →* Z)
    (hu : ∀ w, w.val ∈ inertia A.val → ρ w = 1)
    (g s : A.val.decompositionSubgroup F) (hg : IsGeometricFrob v A g)
    (hs : IsGeometricFrob v A s)
    (w w' : weilSubgroup (projection k F p)) (hw : w.val = g.val) (hw' : w'.val = s.val) :
    ρ w = ρ w' := by
  have h : (w * w'⁻¹).val ∈ inertia A.val := by
    change w.val * w'.val⁻¹ ∈ inertia A.val
    rw [hw, hw']
    exact frob_coset v A g s hg hs
  simpa only [map_mul, map_inv, mul_inv_eq_one] using hu _ h

end Liuxiv.AbsoluteInertia
end
