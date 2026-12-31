import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-!
# The local absolute value from Haar measure

For a nonarchimedean local field, the distributive character is determined by
the size of its residue field and the canonical ordered value-group isomorphism.
-/

noncomputable section

open MeasureTheory Measure ValuativeRel IsNonarchimedeanLocalField
open scoped Pointwise NNReal ENNReal WithZero

namespace LFInfra.RepAuto.BlockLocal

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem smul_integers (x : Kˣ) :
    x • (𝒪[K] : Set K) = {y : K | valuation K y ≤ valuation K x} := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change valuation K ((↑x⁻¹ : K) * y) ≤ 1 ↔ _
  have hx : 0 < valuation K x := by
    simpa only [pos_iff_ne_zero, ne_eq, map_eq_zero] using x.ne_zero
  rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, inv_mul_le_iff₀ hx, mul_one]
  rfl

/-- Each residue class has the same measure, by translation invariance. -/
theorem measure_integers [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [μ.IsAddHaarMeasure] :
    μ (𝒪[K] : Set K) = Nat.card 𝓀[K] * μ {y : K | valuation K y < 1} := by
  classical
  let := Fintype.ofFinite 𝓀[K]
  choose r hr using (IsLocalRing.residue_surjective (R := 𝒪[K]))
  let S (a : 𝓀[K]) := (r a : K) +ᵥ {y : K | valuation K y < 1}
  have hm (a : 𝓀[K]) (y : K) :
      y ∈ S a ↔ ∃ t : 𝒪[K], (t : K) = y ∧ IsLocalRing.residue 𝒪[K] t = a := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      change valuation K u < 1 at hu
      let z : 𝒪[K] := ⟨u, hu.le⟩
      have hz : IsLocalRing.residue 𝒪[K] z = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff K _).2 hu)
      exact ⟨r a + z, rfl, by rw [map_add, hr, hz, add_zero]⟩
    · rintro ⟨t, rfl, ht⟩
      have h : t - r a ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ht, hr, sub_self]
      refine ⟨((t - r a : 𝒪[K]) : K), (Valuation.mem_maximalIdeal_iff K _).1 h, ?_⟩
      exact add_sub_cancel _ _
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨t, rfl, ht⟩ := (hm a y).mp hy
    obtain ⟨z, hz, hz'⟩ := (hm b _).mp hy'
    have hzt : z = t := Subtype.ext hz
    exact hab (ht.symm.trans ((congrArg _ hzt.symm).trans hz'))
  have he : (𝒪[K] : Set K) = ⋃ a, S a := by
    ext y
    simp only [Set.mem_iUnion, hm]
    constructor
    · exact fun h => ⟨_, ⟨y, h⟩, rfl, rfl⟩
    · rintro ⟨_, t, rfl, _⟩
      exact t.property
  have hop : IsOpen {y : K | valuation K y < 1} := by
    simp_rw [← (valuation K).restrict_lt_one_iff]
    exact Valuation.isOpen_ball _
  rw [he, measure_iUnion hd (fun a => (hop.vadd (r a : K)).measurableSet), tsum_fintype]
  simp [S, measure_vadd, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- The value-group description of the uniformizer always has a witness. -/
theorem exists_uniformizer (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ π : Kˣ, valueGroupWithZeroIsoInt K (valuation K π) = WithZero.exp (-1 : ℤ) := by
  let e := valueGroupWithZeroIsoInt K
  obtain ⟨p, hp⟩ := (e.surjective.comp (valuation_surjective (K := K))) (WithZero.exp (-1 : ℤ))
  change e (valuation K p) = WithZero.exp (-1 : ℤ) at hp
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
    exact WithZero.exp_ne_zero hp.symm
  exact ⟨Units.mk0 p hp0, hp⟩

/-- A uniformizer takes the integer lattice onto its maximal ideal. -/
theorem uniformizer_ball (π : Kˣ)
    (hπ : valueGroupWithZeroIsoInt K (valuation K π) = WithZero.exp (-1 : ℤ)) :
    π • (𝒪[K] : Set K) = {y : K | valuation K y < 1} := by
    rw [smul_integers]
    ext y
    let e := valueGroupWithZeroIsoInt K
    change valuation K y ≤ valuation K π ↔ valuation K y < 1
    rw [← e.toOrderIso.le_iff_le, ← e.toOrderIso.lt_iff_lt,
      show e.toOrderIso (valuation K π) = _ from hπ, show e.toOrderIso 1 = 1 from map_one e]
    by_cases hy : e.toOrderIso (valuation K y) = 0
    · rw [hy]
      simp
    rw [← WithZero.log_le_iff_le_exp hy, ← WithZero.exp_zero (M := ℤ),
      ← WithZero.log_lt_iff_lt_exp hy]
    omega

/-- Uniformizer scaling, in the direction of the image of a set. -/
theorem haar_uniformizer (π : Kˣ)
    (hπ : valueGroupWithZeroIsoInt K (valuation K π) = WithZero.exp (-1 : ℤ)) :
    distribHaarChar K π = (Nat.card 𝓀[K] : ℝ≥0)⁻¹ := by
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ := addHaar (G := K)
  have ho : IsOpen (𝒪[K] : Set K) := (valuation K).isOpen_valuationSubring
  have hc : IsCompact (𝒪[K] : Set K) := IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have h := measure_integers μ
  rw [← uniformizer_ball π hπ, ← distribHaarChar_mul, ← mul_assoc] at h
  apply eq_inv_of_mul_eq_one_right
  apply ENNReal.coe_injective
  rw [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_one]
  apply (ENNReal.mul_left_inj (ho.measure_pos μ ⟨0, zero_mem _⟩).ne' hc.measure_ne_top).mp
  rw [one_mul]
  exact h.symm

/-- The normalized local absolute value on nonzero elements. -/
theorem haar_val (x : Kˣ) :
    distribHaarChar K x = (Nat.card 𝓀[K] : ℝ≥0) ^
      (valueGroupWithZeroIsoInt K (valuation K x)).log := by
  let e := valueGroupWithZeroIsoInt K
  obtain ⟨π, hp⟩ := exists_uniformizer K
  let k := (e (valuation K x)).log
  have hs : π ^ (-k) • (𝒪[K] : Set K) = x • (𝒪[K] : Set K) := by
    rw [smul_integers, smul_integers]
    have hv : valuation K ((π ^ (-k) : Kˣ) : K) = valuation K x := by
      apply e.injective
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀,
        show e.toMulEquiv (valuation K π) = _ from hp,
        ← WithZero.exp_zsmul, zsmul_eq_mul, mul_neg_one, Int.cast_id, neg_neg]
      exact WithZero.exp_log (by simp)
    rw [hv]
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  have ho : IsOpen (𝒪[K] : Set K) := (valuation K).isOpen_valuationSubring
  have hc : IsCompact (𝒪[K] : Set K) := IsNonarchimedeanLocalField.isCompact_closedBall K 1
  refine distribHaarChar_eq_of_measure_smul_eq_mul
    (ho.measure_pos addHaar ⟨0, zero_mem _⟩).ne' hc.measure_ne_top ?_
  rw [← hs, ← distribHaarChar_mul, map_zpow, haar_uniformizer π hp, inv_zpow, zpow_neg, inv_inv]

end LFInfra.RepAuto.BlockLocal
