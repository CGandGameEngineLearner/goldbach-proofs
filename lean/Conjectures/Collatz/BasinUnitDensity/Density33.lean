import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Conjectures.Collatz.BasinUnitDensity.Density32

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricExplicitCoreProduct
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

theorem rootCoreStripConstant_le_explicit : ndRootCoreStripConstant ≤ (2 : ℝ) ^ (457 : ℕ) := by
  rw [show (457 : ℕ) = 200 * 2 + 57 by decide, pow_add, pow_mul]
  norm_num [ndRootCoreStripConstant, Nat.factorial]

set_option maxRecDepth 8192 in
theorem rootCore_cap_ratio_le_199_div_200 : (1 / 2 : ℝ) ^ (1 / 100 : ℝ) ≤ 199 / 200 := by
  have he : ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ 100 = (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  by_contra hn
  have hh := pow_lt_pow_left₀ (lt_of_not_ge hn) (by norm_num : (0 : ℝ) ≤ 199 / 200)
    (by decide : 100 ≠ 0)
  rw [he] at hh
  norm_num at hh

theorem rootCoreStripConstant_div_floor_le_explicit {b : ℕ} (hb : 2 ^ 80 ≤ b) :
    ndRootCoreStripConstant / (b : ℝ) ^ 6 ≤ 1 / (2 : ℝ) ^ 23 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2 ^ 80) hb)
  have hbpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 ^ 80)
    (show (2 : ℝ) ^ 80 ≤ b by exact_mod_cast hb) 6
  have hs := rootCoreStripConstant_le_explicit
  apply (div_le_iff₀ (pow_pos hb0 _)).mpr
  norm_num only [← pow_mul, Nat.reduceMul] at hbpow
  rw [show (457 : ℕ) = 200 * 2 + 57 by decide, pow_add, pow_mul] at hs
  norm_num at hs
  norm_num at hbpow ⊢
  linarith

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem core_probability_deficit_le_explicit
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (hb : 2 ^ 80 ≤ U.floor)
    (cap : ℕ → ℕ) (hcap : ∀ n, 16 + n / 100 ≤ cap n) (n : ℕ) :
    1 - ndRootCoreStripBoundedCrossingProbability (U.forwardIterate cap n).floor
      (ndRootCoreWidth (U.forwardIterate cap n).floor) (cap n) ≤
      (1 / (2 : ℝ) ^ 23 + 1 / (2 : ℝ) ^ 16) * (199 / 200 : ℝ) ^ n := by
  have hb32 : 32 ^ 5 ≤ U.floor := (by norm_num : (32 : ℕ) ^ 5 ≤ 2 ^ 80).trans hb
  let b := (U.forwardIterate cap n).floor
  have hm := U.forward_core_width_guard hb32 cap n
  have he := one_sub_exp_sub_tail_le_rootCoreStripBoundedCrossingProbability
    (K := cap n) (U.forwardIterate cap n).floor_twoHundred hm.1 hm.2
  have hs := rootCore_strip_failure_le_inverse_sixth (b := b)
    (by have h := (U.forwardIterate cap n).floor_twoHundred; omega)
  have hi : 1 / (b : ℝ) ^ 6 ≤ (1 / (U.floor : ℝ) ^ 6) * ((200 / 201 : ℝ) ^ 6) ^ n := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
      (U.core_inverse_floor_le_geometric cap n) 6
    simpa only [div_pow, one_pow, mul_pow, ← pow_mul, Nat.mul_comm] using hh
  have hstrip := mul_le_mul_of_nonneg_left hi
    (by unfold ndRootCoreStripConstant; positivity : 0 ≤ ndRootCoreStripConstant)
  change _ ≤ ndRootCoreStripConstant / (b : ℝ) ^ 6 at hs
  simp only [← mul_assoc, mul_one_div] at hstrip
  have hcoef := rootCoreStripConstant_div_floor_le_explicit hb
  have hratio := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (200 / 201 : ℝ) ^ 6)
    (by norm_num : (200 / 201 : ℝ) ^ 6 ≤ 199 / 200) n
  have hstripFinal := mul_le_mul hcoef hratio (by positivity)
    (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 23)
  have hct := rootCore_cap_failure_le_geometric cap 16 hcap n
  have hcr := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 100 : ℝ))
    rootCore_cap_ratio_le_199_div_200 n
  have hcapFinal := mul_le_mul_of_nonneg_left hcr (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 16)
  have h16 : (1 / 2 : ℝ) ^ (16 : ℕ) = 1 / (2 : ℝ) ^ (16 : ℕ) := by norm_num
  rw [h16] at hct hcapFinal
  dsimp only [b] at hs hstrip
  nlinarith only [he, hs, hstrip, hstripFinal, hct, hcapFinal]

private theorem finite_product_ge_one_sub_deficit (f : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) (n : ℕ) :
    1 - (∑ j ∈ Finset.range n, (1 - f j)) ≤ ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (∏ j ∈ Finset.range n, f j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => h0 j) (fun j _ => h1 j)
    have hh := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (h1 n))
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith

theorem coreProbabilityProduct_ge_255_div_256
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (hb : 2 ^ 80 ≤ U.floor)
    (cap : ℕ → ℕ) (hcap : ∀ n, 16 + n / 100 ≤ cap n) (n : ℕ) :
    (255 / 256 : ℝ) ≤ ndRootCoreProbabilityProduct U.floor cap ndRootCoreWidth n := by
  let f (j : ℕ) := ndRootCoreStripBoundedCrossingProbability
    (U.forwardIterate cap j).floor (ndRootCoreWidth (U.forwardIterate cap j).floor) (cap j)
  have hb32 : 32 ^ 5 ≤ U.floor := (by norm_num : (32 : ℕ) ^ 5 ≤ 2 ^ 80).trans hb
  have h0 (j : ℕ) : 0 ≤ f j := (rootCoreStripBoundedCrossingProbability_pos
    (by have h := (U.forwardIterate cap j).floor_twoHundred; omega)
    (by have h := (U.forward_core_width_guard hb32 cap j).1; omega)).le
  have h1 (j : ℕ) : f j ≤ 1 := by
    have hh := Tao.taoGatedRejectedMass_nonneg (Tao.geom2PNatListPMF
      (ndGeom2ShiftedWideSymmetricHorizon (U.forwardIterate cap j).floor))
      (fun full => ∃ i : ndRootCoreSelectedWords (U.forwardIterate cap j).floor
        (ndRootCoreWidth (U.forwardIterate cap j).floor) (cap j), full.take i.val.length = i.val)
      (Tao.taoSection7OffsetZMod (ndGeom2ShiftedWideSymmetricHorizon (U.forwardIterate cap j).floor))
    rw [rootCore_rejectedMass_eq_one_sub_probability _ _ _ _ le_rfl] at hh
    dsimp [f]
    linarith
  obtain ⟨hgeo, hgeob⟩ := polynomialGeometric_moment_le 0
    (r := (199 / 200 : ℝ)) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul] at hgeo hgeob
  norm_num at hgeob
  have hgeofin : (∑ j ∈ Finset.range n, (199 / 200 : ℝ) ^ j) ≤ 200 :=
    (hgeo.sum_le_tsum (Finset.range n) (fun j _ => by positivity)).trans hgeob
  have hsum : (∑ j ∈ Finset.range n, (1 - f j)) ≤ (1 / 256 : ℝ) := by
    calc
      _ ≤ (1 / (2 : ℝ) ^ 23 + 1 / (2 : ℝ) ^ 16) *
          (∑ j ∈ Finset.range n, (199 / 200 : ℝ) ^ j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _ => U.core_probability_deficit_le_explicit hb cap hcap j)
      _ ≤ (1 / (2 : ℝ) ^ 23 + 1 / (2 : ℝ) ^ 16) * 200 :=
        mul_le_mul_of_nonneg_left hgeofin (by positivity)
      _ ≤ _ := by norm_num
  have hp := finite_product_ge_one_sub_deficit f h0 h1 n
  rw [U.rootCoreProbabilityProduct_eq_prod_forward]
  change (255 / 256 : ℝ) ≤ ∏ j ∈ Finset.range n, f j
  linarith

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricExplicitVariationTail
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

theorem rootCore_mixing_ratio_le_explicit :
    ndRootCoreGrowth * (200 / 201 : ℝ) ^ 6 ≤ 9999 / 10000 := by
  norm_num [ndRootCoreGrowth]

set_option maxRecDepth 8192 in
theorem rootCore_cap_ratio_le_explicit :
    ndRootCoreGrowth * (1 / 2 : ℝ) ^ (1 / 100 : ℝ) ≤ 9999 / 10000 := by
  have he : ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ 100 = (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hp : (ndRootCoreGrowth * (1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ 100 ≤
      (9999 / 10000 : ℝ) ^ 100 := by
    rw [mul_pow, he]
    norm_num [ndRootCoreGrowth]
  by_contra hn
  have hh := pow_lt_pow_left₀ (lt_of_not_ge hn) (by norm_num : (0 : ℝ) ≤ 9999 / 10000)
    (by decide : 100 ≠ 0)
  linarith

def ndExplicitCoreVariationCoefficient (b L K0 : ℕ) (C : ℝ) : ℝ :=
  ((4 * (b : ℝ) + 1) * (L + 5) * ((2 : ℝ) ^ (b + 1) + (16 : ℝ) ^ b)) *
    (2 / 3 : ℝ) * (((2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (b : ℝ) ^ 6) +
      (1 / 2 : ℝ) ^ K0)

theorem rootCoreVariationMajorant_le_explicit (b L K0 n : ℕ) (hb : 1 ≤ b)
    {C : ℝ} (hC : 0 ≤ C) :
    ndRootCoreVariationMajorant b L K0 C n ≤
      ndExplicitCoreVariationCoefficient b L K0 C * ((n + 1 : ℕ) : ℝ) ^ 3 *
        (9999 / 10000 : ℝ) ^ n := by
  have hbpow : (b : ℝ) ^ (3 / 5 : ℝ) ≤ b :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast hb) (by norm_num)
  have hm := pow_le_pow_left₀ (by norm_num [ndRootCoreGrowth] :
    0 ≤ ndRootCoreGrowth * (200 / 201 : ℝ) ^ 6) rootCore_mixing_ratio_le_explicit n
  have hc := pow_le_pow_left₀ (by unfold ndRootCoreGrowth; positivity :
    0 ≤ ndRootCoreGrowth * (1 / 2 : ℝ) ^ (1 / 100 : ℝ)) rootCore_cap_ratio_le_explicit n
  have hmix : 0 ≤ (2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (b : ℝ) ^ 6 := by
    unfold ndRootCoreStripConstant; positivity
  unfold ndRootCoreVariationMajorant ndExplicitCoreVariationCoefficient
  calc
    _ ≤ ((4 * (b : ℝ) + 1) * (L + 5) * ((2 : ℝ) ^ (b + 1) + (16 : ℝ) ^ b)) *
        (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 *
        (((2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (b : ℝ) ^ 6) *
          (9999 / 10000 : ℝ) ^ n + (1 / 2 : ℝ) ^ K0 * (9999 / 10000 : ℝ) ^ n) := by
      gcongr
      unfold ndRootCoreGrowth
      positivity
    _ = _ := by ring

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitVariationBudgets
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

def explicitCoreEnvelope (b C : ℕ) : ℕ :=
  2 ^ 467 * b * 16 ^ b * (C + 1)

private theorem envelope_cast (b C : ℕ) :
    (explicitCoreEnvelope b C : ℝ) = (2 : ℝ) ^ 467 * b * 16 ^ b * (C + 1) := by
  delta explicitCoreEnvelope
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]


set_option maxRecDepth 8192 in
theorem explicitCoreVariationCoefficient_le_envelope
    {b : ℕ} (hb : 1 ≤ b) (C K : ℕ) {c : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C) :
    ndExplicitCoreVariationCoefficient b 17 K c ≤ (explicitCoreEnvelope b C : ℝ) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpow : (1 : ℝ) ≤ (b : ℝ) ^ 6 := one_le_pow₀ hbR
  have htwo : (2 : ℝ) ^ (b + 1) ≤ (16 : ℝ) ^ b := by
    calc
      _ ≤ (2 : ℝ) ^ (4 * b) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  have hcap : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hS := rootCoreStripConstant_le_explicit
  have hnum : 0 ≤ 2 * c * 8 ^ 6 + ndRootCoreStripConstant := by
    unfold ndRootCoreStripConstant
    positivity
  have hdiv : (2 * c * 8 ^ 6 + ndRootCoreStripConstant) / (b : ℝ) ^ 6 ≤
      2 * c * 8 ^ 6 + ndRootCoreStripConstant := div_le_self hnum hpow
  have hbracket : ((2 * c * 8 ^ 6 + ndRootCoreStripConstant) / (b : ℝ) ^ 6) +
      (1 / 2 : ℝ) ^ K ≤ (2 : ℝ) ^ 459 * (C + 1) := by
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have hbig : (2 : ℝ) ^ 19 ≤ 2 ^ 457 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hmul := mul_le_mul_of_nonneg_right hbig hC0
    rw [show (459 : ℕ) = 2 + 457 from rfl, pow_add]
    generalize (2 : ℝ) ^ 457 = v at hS hbig hmul ⊢
    linarith only [hC0, hcC, hbig, hmul, hS, hcap, hdiv]
  have hfac : ((4 * (b : ℝ) + 1) * (17 + 5) *
      ((2 : ℝ) ^ (b + 1) + 16 ^ b)) * (2 / 3 : ℝ) ≤
        220 * (b : ℝ) * 16 ^ b := by
    have ht : 0 ≤ (16 : ℝ) ^ b := by positivity
    calc
      _ ≤ (5 * (b : ℝ) * 22 * (2 * 16 ^ b)) * 1 := by
        gcongr <;> linarith
      _ = _ := by ring
  rw [envelope_cast]
  unfold ndExplicitCoreVariationCoefficient
  calc
    _ ≤ (220 * (b : ℝ) * 16 ^ b) * ((2 : ℝ) ^ 459 * (C + 1)) := by
      apply mul_le_mul hfac hbracket
      · positivity
      · positivity
    _ ≤ _ := by
      have hcoef : (220 : ℝ) * 2 ^ 459 ≤ 2 ^ 467 := by
        rw [show (467 : ℕ) = 8 + 459 from rfl, pow_add]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have h := mul_le_mul_of_nonneg_right hcoef
        (show 0 ≤ (b : ℝ) * 16 ^ b * (C + 1) by positivity)
      convert h using 1 <;> ac_rfl

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitFrozenCoreSeed
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

def explicitSeedFloor (b : ℕ) : ℕ → ℕ
  | 0 => b
  | n + 1 => explicitSeedFloor b n + explicitSeedFloor b n / 100

theorem explicitSeedFloor_bounds (b n : ℕ) :
    b ≤ explicitSeedFloor b n ∧ explicitSeedFloor b n ≤ b * 2 ^ n := by
  induction n with
  | zero => simp [explicitSeedFloor]
  | succ n ih =>
    have hd := Nat.div_le_self (explicitSeedFloor b n) 100
    simp only [explicitSeedFloor, pow_succ]
    constructor
    · omega
    · nlinarith [ih.2]

theorem NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.explicit_forward_floor
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) :
    (U.forwardIterate cap n).floor = explicitSeedFloor U.floor n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [U.forwardIterate_succ_eq_next cap n]
    change (U.forwardIterate cap n).floor + (U.forwardIterate cap n).floor / 100 = _
    rw [ih]
    rfl

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitRetainedGeometricTail
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

theorem polynomialGeometric_tail_le_retained (d N : ℕ) {r s : ℝ}
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hs1 : s < 1) (hrs : r ≤ s ^ 2) :
    (∑' j : ℕ, ((N + j + 1 : ℕ) : ℝ) ^ d * r ^ (N + j)) ≤
      (d.factorial : ℝ) * (1 / (1 - s)) ^ (d + 1) * s ^ N := by
  have hr1 : r < 1 := hrs.trans_lt (by nlinarith)
  have hsr := (polynomialGeometric_moment_le d hr0 hr1).1
  obtain ⟨hss, hmoment⟩ := polynomialGeometric_moment_le d hs0 hs1
  have htr : Summable (fun j : ℕ => ((N + j + 1 : ℕ) : ℝ) ^ d * r ^ (N + j)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr hsr
  have hts : Summable (fun j : ℕ => ((N + j + 1 : ℕ) : ℝ) ^ d * s ^ (N + j)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr hss
  have hfull : (∑' j : ℕ, ((N + j + 1 : ℕ) : ℝ) ^ d * s ^ (N + j)) ≤
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ d * s ^ j := by
    have he := hss.sum_add_tsum_nat_add N
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ d * s ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    simpa only [Nat.add_comm N] using (show
      (∑' j : ℕ, ((j + N + 1 : ℕ) : ℝ) ^ d * s ^ (j + N)) ≤ _ by linarith)
  have hterm (j : ℕ) :
      ((N + j + 1 : ℕ) : ℝ) ^ d * r ^ (N + j) ≤
        s ^ N * (((N + j + 1 : ℕ) : ℝ) ^ d * s ^ (N + j)) := by
    have hpow : r ^ (N + j) ≤ s ^ (N + j) * s ^ (N + j) := by
      calc
        _ ≤ (s * s) ^ (N + j) :=
          pow_le_pow_left₀ hr0 (by simpa only [pow_two] using hrs) _
        _ = _ := mul_pow _ _ _
    have hdecay : s ^ (N + j) ≤ s ^ N := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hs0 _) (pow_le_one₀ hs0 hs1.le)
    have h := hpow.trans (mul_le_mul_of_nonneg_right hdecay (pow_nonneg hs0 _))
    have hh := mul_le_mul_of_nonneg_left h
      (show 0 ≤ ((N + j + 1 : ℕ) : ℝ) ^ d by positivity)
    convert hh using 1; ring
  calc
    _ ≤ ∑' j : ℕ, s ^ N * (((N + j + 1 : ℕ) : ℝ) ^ d * s ^ (N + j)) :=
      htr.tsum_le_tsum hterm (hts.mul_left _)
    _ = s ^ N * (∑' j : ℕ, ((N + j + 1 : ℕ) : ℝ) ^ d * s ^ (N + j)) :=
      tsum_mul_left
    _ ≤ s ^ N * ((d.factorial : ℝ) / (1 - s) ^ (d + 1)) :=
      mul_le_mul_of_nonneg_left (hfull.trans hmoment) (pow_nonneg hs0 _)
    _ = _ := by simp only [div_pow]; ring

theorem polynomialGeometric_tail_le_slow_ratio (d N : ℕ) :
    (∑' j : ℕ, ((N + j + 1 : ℕ) : ℝ) ^ d * (9999 / 10000 : ℝ) ^ (N + j)) ≤
      (d.factorial : ℝ) * 20000 ^ (d + 1) * (19999 / 20000 : ℝ) ^ N := by
  have h := polynomialGeometric_tail_le_retained d N
    (r := (9999 / 10000 : ℝ)) (s := (19999 / 20000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1; norm_num

theorem polynomialGeometric_term_le_slow_ratio (d N : ℕ) :
    ((N + 1 : ℕ) : ℝ) ^ d * (9999 / 10000 : ℝ) ^ N ≤
      (d.factorial : ℝ) * 20000 ^ (d + 1) * (19999 / 20000 : ℝ) ^ N := by
  have hs := (polynomialGeometric_moment_le d (r := (9999 / 10000 : ℝ))
    (by norm_num) (by norm_num)).1
  have ht : Summable (fun j : ℕ => ((N + j + 1 : ℕ) : ℝ) ^ d *
      (9999 / 10000 : ℝ) ^ (N + j)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr hs
  apply le_trans (b := ∑' j : ℕ, ((N + j + 1 : ℕ) : ℝ) ^ d *
    (9999 / 10000 : ℝ) ^ (N + j)) _ (polynomialGeometric_tail_le_slow_ratio d N)
  simpa only [Nat.add_zero] using ht.le_tsum 0 (fun j _ => by positivity)

theorem slowRatio_block_le_half : (19999 / 20000 : ℝ) ^ 20000 ≤ 1 / 2 := by
  have hB : (2 : ℝ) ≤ (20001 / 20000 : ℝ) ^ 20000 := by
    calc
      _ = 1 + (20000 : ℝ) * (1 / 20000 : ℝ) := by norm_num
      _ ≤ (1 + (1 / 20000 : ℝ)) ^ 20000 := one_add_mul_le_pow (by norm_num) _
      _ = _ := by congr 1; norm_num
  calc
    _ ≤ (20000 / 20001 : ℝ) ^ 20000 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = 1 / ((20001 / 20000 : ℝ) ^ 20000) := by
      rw [← one_div_pow]
      congr 1
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB

theorem slowRatio_pow_le_dyadic (t n : ℕ) (hn : 20000 * t ≤ n) :
    (19999 / 20000 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ t := by
  have he : n = 20000 * t + (n - 20000 * t) := by omega
  calc
    _ = (19999 / 20000 : ℝ) ^ (20000 * t) *
        (19999 / 20000 : ℝ) ^ (n - 20000 * t) := by rw [← pow_add, ← he]
    _ ≤ (19999 / 20000 : ℝ) ^ (20000 * t) :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    _ = ((19999 / 20000 : ℝ) ^ 20000) ^ t := pow_mul _ _ _
    _ ≤ (1 / 2 : ℝ) ^ t := pow_le_pow_left₀ (by positivity) slowRatio_block_le_half t
    _ = _ := one_div_pow _ _

theorem coefficient_mul_slowRatio_le (F k n : ℕ)
    (hn : 20000 * (Nat.clog 2 F + k) ≤ n) :
    (F : ℝ) * (19999 / 20000 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ k := by
  have hF : (F : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 F := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) F
  calc
    _ ≤ (F : ℝ) * (1 / (2 : ℝ) ^ (Nat.clog 2 F + k)) :=
      mul_le_mul_of_nonneg_left (slowRatio_pow_le_dyadic _ n hn) (Nat.cast_nonneg F)
    _ ≤ (2 : ℝ) ^ Nat.clog 2 F * (1 / (2 : ℝ) ^ (Nat.clog 2 F + k)) :=
      mul_le_mul_of_nonneg_right hF (by positivity)
    _ = _ := by rw [pow_add]; field_simp

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitLogarithmicVariationBudgets
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

def explicitLogarithmicSeedGeneration (b C : ℕ) : ℕ :=
  20000 * (Nat.clog 2 (explicitCoreEnvelope b C) + 64)

def explicitLogarithmicTerminalStart (b C e : ℕ) : ℕ :=
  20000 * (Nat.clog 2 ((e + 21) * explicitCoreEnvelope b C) + 96)

private theorem majorant_le_envelope {b : ℕ} (hb : 1 ≤ b) (C K n : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C) :
    ndRootCoreVariationMajorant b 17 K c n ≤
      (explicitCoreEnvelope b C : ℝ) *
        (((n + 1 : ℕ) : ℝ) ^ 3 * (9999 / 10000 : ℝ) ^ n) := by
  have hA := explicitCoreVariationCoefficient_le_envelope hb C K hc hcC
  calc
    _ ≤ ndExplicitCoreVariationCoefficient b 17 K c * ((n + 1 : ℕ) : ℝ) ^ 3 *
        (9999 / 10000 : ℝ) ^ n := rootCoreVariationMajorant_le_explicit b 17 K n hb hc
    _ = ndExplicitCoreVariationCoefficient b 17 K c *
        (((n + 1 : ℕ) : ℝ) ^ 3 * (9999 / 10000 : ℝ) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)

theorem explicitCoreVariationTail_logarithmic_budget
    {b : ℕ} (hb : 1 ≤ b) (C K : ℕ) {c : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C)
    {N : ℕ} (hN : explicitLogarithmicSeedGeneration b C ≤ N) :
    ndRootCoreVariationTail b 17 K c N ≤ (1 / 16 : ℝ) := by
  have hs : Summable (fun j : ℕ => ndRootCoreVariationMajorant b 17 K c (N + j)) := by
    simpa only [Nat.add_comm N] using
      (summable_nat_add_iff N).mpr (summable_rootCoreVariationMajorant b 17 K c)
  have hp := (polynomialGeometric_moment_le 3 (r := (9999 / 10000 : ℝ))
    (by norm_num) (by norm_num)).1
  have ht : Summable (fun j : ℕ => ((N + j + 1 : ℕ) : ℝ) ^ 3 *
      (9999 / 10000 : ℝ) ^ (N + j)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr hp
  have htail : (∑' j : ℕ, ((N + j + 1 : ℕ) : ℝ) ^ 3 *
      (9999 / 10000 : ℝ) ^ (N + j)) ≤
      6 * 20000 ^ 4 * (19999 / 20000 : ℝ) ^ N := by
    convert polynomialGeometric_tail_le_slow_ratio 3 N using 1; norm_num
  have hF := coefficient_mul_slowRatio_le (explicitCoreEnvelope b C) 64 N (by
    simpa only [explicitLogarithmicSeedGeneration] using hN)
  unfold ndRootCoreVariationTail
  calc
    _ ≤ ∑' j : ℕ, (explicitCoreEnvelope b C : ℝ) *
        (((N + j + 1 : ℕ) : ℝ) ^ 3 * (9999 / 10000 : ℝ) ^ (N + j)) :=
      hs.tsum_le_tsum (fun j => majorant_le_envelope hb C K (N + j) hc hcC) (ht.mul_left _)
    _ = (explicitCoreEnvelope b C : ℝ) *
        (∑' j : ℕ, ((N + j + 1 : ℕ) : ℝ) ^ 3 * (9999 / 10000 : ℝ) ^ (N + j)) :=
      tsum_mul_left
    _ ≤ (explicitCoreEnvelope b C : ℝ) * (6 * 20000 ^ 4 * (19999 / 20000 : ℝ) ^ N) :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    _ = (6 * 20000 ^ 4) * ((explicitCoreEnvelope b C : ℝ) * (19999 / 20000 : ℝ) ^ N) := by ring
    _ ≤ (6 * 20000 ^ 4) * (1 / (2 : ℝ) ^ 64) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ ≤ _ := by norm_num

theorem explicitTerminalVariation_logarithmic_budget
    {b : ℕ} (hb : 1 ≤ b) (C e K : ℕ) {c : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C)
    {n : ℕ} (hn : explicitLogarithmicTerminalStart b C e ≤ n) :
    ndRootTerminalVariationMajorant b e 17 K c n ≤ (1 / 8 : ℝ) := by
  let H := (e + 21) * explicitCoreEnvelope b C
  have hp : ((n + 1 : ℕ) : ℝ) ^ 5 * (9999 / 10000 : ℝ) ^ n ≤
      120 * 20000 ^ 6 * (19999 / 20000 : ℝ) ^ n := by
    convert polynomialGeometric_term_le_slow_ratio 5 n using 1; norm_num
  have hH := coefficient_mul_slowRatio_le H 96 n (by
    simpa only [explicitLogarithmicTerminalStart, H] using hn)
  unfold ndRootTerminalVariationMajorant
  calc
    _ ≤ ((e + 17 + 4 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 *
        ((explicitCoreEnvelope b C : ℝ) *
          (((n + 1 : ℕ) : ℝ) ^ 3 * (9999 / 10000 : ℝ) ^ n)) :=
      mul_le_mul_of_nonneg_left (majorant_le_envelope hb C K n hc hcC) (by positivity)
    _ = (H : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 5 * (9999 / 10000 : ℝ) ^ n) := by
      dsimp [H]
      push_cast
      ring
    _ ≤ (H : ℝ) * (120 * 20000 ^ 6 * (19999 / 20000 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = (120 * 20000 ^ 6) * ((H : ℝ) * (19999 / 20000 : ℝ) ^ n) := by ring
    _ ≤ (120 * 20000 ^ 6) * (1 / (2 : ℝ) ^ 96) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ _ := by norm_num

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitLogarithmicFrozenSeed
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

def explicitLogarithmicGoodMarkedStart (b C N : ℕ) : ℕ :=
  N + explicitLogarithmicTerminalStart b C 0

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitLogarithmicConductorRoom
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

def explicitLogarithmicRoomStart (m : ℕ) : ℕ :=
  200 * (Nat.clog 2 m - 78)

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem explicit_forward_floor_doubling
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (j n : ℕ) (hn : 200 * j ≤ n) :
    U.floor * 2 ^ j ≤ (U.forwardIterate cap n).floor := by
  have htwo : (2 : ℝ) ≤ (201 / 200 : ℝ) ^ 200 := by
    calc
      _ = 1 + (200 : ℝ) * (1 / 200 : ℝ) := by norm_num
      _ ≤ (1 + (1 / 200 : ℝ)) ^ 200 := one_add_mul_le_pow (by norm_num) 200
      _ = _ := by congr 1; norm_num
  have hp : (2 : ℝ) ^ j ≤ (201 / 200 : ℝ) ^ n := by
    calc
      _ ≤ ((201 / 200 : ℝ) ^ 200) ^ j := pow_le_pow_left₀ (by norm_num) htwo j
      _ = (201 / 200 : ℝ) ^ (200 * j) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  have h := (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg U.floor)).trans
    (U.core_forward_floor_geometric_lower cap n)
  exact_mod_cast h

theorem explicitConductor_logarithmic_quarter_room
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (a m n : ℕ) (ha : 2 ^ a ≤ U.floor)
    (hn : 200 * (Nat.clog 2 m + 2 - a) ≤ n) :
    m ≤ (U.forwardIterate cap n).floor / 4 ∧
      (U.forwardIterate cap n).floor / 4 ≤ (U.forwardIterate cap n).floor := by
  let j := Nat.clog 2 m + 2 - a
  have hj : Nat.clog 2 m + 2 ≤ a + j := by dsimp [j]; omega
  have hfloor := U.explicit_forward_floor_doubling cap j n hn
  have hfour : 4 * m ≤ (U.forwardIterate cap n).floor := by
    calc
      _ ≤ 4 * 2 ^ Nat.clog 2 m := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) m)
      _ = 2 ^ (Nat.clog 2 m + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (a + j) := Nat.pow_le_pow_right (by decide) hj
      _ = 2 ^ a * 2 ^ j := pow_add _ _ _
      _ ≤ U.floor * 2 ^ j := Nat.mul_le_mul_right _ ha
      _ ≤ _ := hfloor
  exact ⟨by omega, Nat.div_le_self _ _⟩

theorem explicitConductor_logarithmic_quarter_room_eighty
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (m n : ℕ) (hb : 2 ^ 80 ≤ U.floor)
    (hn : explicitLogarithmicRoomStart m ≤ n) :
    m ≤ (U.forwardIterate cap n).floor / 4 ∧
      (U.forwardIterate cap n).floor / 4 ≤ (U.forwardIterate cap n).floor := by
  apply U.explicitConductor_logarithmic_quarter_room cap 80 m n hb
  unfold explicitLogarithmicRoomStart at hn
  have he : Nat.clog 2 m + 2 - 80 = Nat.clog 2 m - 78 := by omega
  rwa [he]

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.SyracuseWholeHistoryOrdinaryClock
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

theorem syracuse_iterate_le_twoPow_mul (n M : ℕ) (hM : Odd M) :
    (Tao.syracuse^[n]) M ≤ 2 ^ n * M := by
  have hstep (x : ℕ) (hx : Odd x) : Tao.syracuse x ≤ 2 * x := by
    have hp : 2 ≤ 2 ^ Tao.syracuseExponent x := by
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ))
        (Tao.syracuseExponent_pos_of_odd hx)
    have hmul := Nat.mul_le_mul_right (Tao.syracuse x) hp
    rw [Tao.two_pow_syracuseExponent_mul_syracuse] at hmul
    have hpos := Odd.pos hx
    omega
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, pow_succ]
      calc
        _ ≤ 2 ^ n * Tao.syracuse M := ih _ (Tao.syracuse_odd M)
        _ ≤ 2 ^ n * (2 * M) := Nat.mul_le_mul_left _ (hstep M hM)
        _ = _ := by ring

theorem history_floor_of_terminal_bound
    (R n M : ℕ) (hM : Odd M)
    (hterminal : R * 2 ^ n ≤ (Tao.syracuse^[n]) M) :
    ∀ j ≤ n, R ≤ (Tao.syracuse^[j]) M := by
  intro j hj
  have htail := syracuse_iterate_le_twoPow_mul (n - j) ((Tao.syracuse^[j]) M)
    (Tao.syracuse_iterate_odd j M hM)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj] at htail
  have hpow := Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ)) (Nat.sub_le n j)
  have h := hterminal.trans (htail.trans
    (Nat.mul_le_mul_right ((Tao.syracuse^[j]) M) hpow))
  rw [Nat.mul_comm R] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

theorem twoPow_valuationWeight_mul_terminal_le_of_history_floor
    (R : ℕ) (hR : 0 < R) (n M : ℕ) (hM : Odd M)
    (hfloor : ∀ j < n, R ≤ (Tao.syracuse^[j]) M) :
    (2 : ℝ) ^ Tao.taoTupleWeight (Tao.syracuseValuationPNatList n M hM) *
        ((Tao.syracuse^[n]) M : ℝ) ≤
      (3 + 1 / (R : ℝ)) ^ n * (M : ℝ) := by
  induction n generalizing M with
  | zero => simp [Tao.syracuseValuationPNatList, Tao.taoTupleWeight]
  | succ n ih =>
      let a := Tao.syracuseExponent M
      let W := Tao.taoTupleWeight
        (Tao.syracuseValuationPNatList n (Tao.syracuse M) (Tao.syracuse_odd M))
      let r : ℝ := 3 + 1 / (R : ℝ)
      have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have htail := ih (Tao.syracuse M) (Tao.syracuse_odd M)
        (fun j hj => by
          simpa only [Function.iterate_succ_apply] using hfloor (j + 1) (by omega))
      have hRM : (R : ℝ) ≤ M := by exact_mod_cast hfloor 0 (by omega)
      have hdiv : 1 ≤ (M : ℝ) / R := (le_div_iff₀ hRreal).2 (by simpa using hRM)
      have hstep : 3 * (M : ℝ) + 1 ≤ r * M := by
        dsimp [r]
        rw [div_eq_mul_inv] at hdiv ⊢
        nlinarith only [hdiv]
      have hid : (2 : ℝ) ^ a * (Tao.syracuse M : ℝ) = 3 * (M : ℝ) + 1 := by
        exact_mod_cast Tao.two_pow_syracuseExponent_mul_syracuse M
      simp only [Tao.syracuseValuationPNatList, Tao.taoTupleWeight,
        Function.iterate_succ_apply]
      change (2 : ℝ) ^ (a + W) * ((Tao.syracuse^[n]) (Tao.syracuse M) : ℝ) ≤
        r ^ (n + 1) * M
      calc
        _ = (2 : ℝ) ^ a * ((2 : ℝ) ^ W *
            ((Tao.syracuse^[n]) (Tao.syracuse M) : ℝ)) := by rw [pow_add]; ring
        _ ≤ (2 : ℝ) ^ a * (r ^ n * (Tao.syracuse M : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
        _ = r ^ n * (3 * (M : ℝ) + 1) := by rw [← hid]; ring
        _ ≤ r ^ n * (r * M) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hr n)
        _ = _ := by rw [pow_succ]; ring

theorem rawTime_mul_logTwo_le_of_history_floor
    (R : ℕ) (hR : 0 < R) (n M : ℕ) (hM : Odd M)
    (hfloor : ∀ j < n, R ≤ (Tao.syracuse^[j]) M) :
    ((n + Tao.taoTupleWeight (Tao.syracuseValuationPNatList n M hM) : ℕ) : ℝ) *
        Real.log 2 ≤
      (n : ℝ) * (Real.log 2 + Real.log (3 + 1 / (R : ℝ))) +
        Real.log (M : ℝ) - Real.log ((Tao.syracuse^[n]) M : ℝ) := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hr : 0 < (3 + 1 / (R : ℝ)) := by positivity
  have hMreal : (0 : ℝ) < M := by exact_mod_cast Odd.pos hM
  have hend : (0 : ℝ) < (Tao.syracuse^[n]) M := by
    exact_mod_cast Odd.pos (Tao.syracuse_iterate_odd n M hM)
  have hlog := Real.log_le_log (mul_pos (pow_pos (by norm_num) _) hend)
    (twoPow_valuationWeight_mul_terminal_le_of_history_floor R hR n M hM hfloor)
  rw [Real.log_mul (pow_ne_zero _ (by norm_num)) hend.ne',
    Real.log_mul (pow_ne_zero _ hr.ne') hMreal.ne', Real.log_pow, Real.log_pow] at hlog
  push_cast
  nlinarith only [hlog]

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricWholeHistoryOrdinaryClock
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

theorem rootSidePhysicalBlock_history_floor_4096
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hodd : ∀ i, Odd (root i)) (hb : ∀ i, 9 ≤ base i)
    (hlower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift K) :
    ∀ j ≤ ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z,
      4096 ≤ (Tao.syracuse^[j]) (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
  let b := base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
  let d := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z
  have hd' := ndGeom2ShiftedWideSymmetricSelectedDepth_le_two_mul_add_one
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_depth_mem z)
  have hd : d ≤ 2 * (b + 1) := by dsimp [d, b]; omega
  have hb9 : 9 ≤ b := hb _
  have hpow : 4096 * 2 ^ d ≤ 16 ^ b := by
    calc
      _ = 2 ^ (12 + d) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ (4 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  apply history_floor_of_terminal_bound 4096 d _
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd hodd hb hlower z)
  rw [ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_iterate hodd hb hlower z]
  exact hpow.trans (hlower _)

theorem NDGeom2RootSideSyracusePath.history_floor_appendRootSideIncidence
    {Label : Type*} {root base shift : Label → ℕ} {K source : ℕ}
    (hodd : ∀ i, Odd (root i)) (hb : ∀ i, 9 ≤ base i)
    (hlower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift K)
    (p : NDGeom2RootSideSyracusePath source
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z))
    (hp : ∀ j ≤ p.depth, 4096 ≤ (Tao.syracuse^[j]) source) :
    ∀ j ≤ (p.appendRootSideIncidence hodd hb hlower z).depth,
      4096 ≤ (Tao.syracuse^[j]) source := by
  intro j hj
  change j ≤ p.depth + ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z at hj
  by_cases hsmall : j ≤ p.depth
  · exact hp j hsmall
  · have h := rootSidePhysicalBlock_history_floor_4096 hodd hb hlower z
      (j - p.depth) (by omega)
    have heq := congrArg (fun a : ℕ => (Tao.syracuse^[j - p.depth]) a) p.terminal_eq

    rw [← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega : p.depth ≤ j)] at heq
    exact h.trans_eq heq.symm

theorem rootSidePhysicalBlock_log_source_growth
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hodd : ∀ i, Odd (root i)) (hb : ∀ i, 9 ≤ base i)
    (hlower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift K) :
    let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z;
    Real.log (root i : ℝ) + (base i : ℝ) * Real.log (4 / 3 : ℝ) +
        ((shift i : ℝ) - ndGeom2ShiftedWideSymmetricShiftRadius (base i)) * Real.log 2 -
          Real.log 4 ≤
      Real.log (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) := by
  intro i
  let b := base i
  let a := shift i
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  let x := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  have hM : (0 : ℝ) < root i := by exact_mod_cast Odd.pos (hodd i)
  have hx : (0 : ℝ) < x := by
    exact_mod_cast Odd.pos
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd hodd hb hlower z)
  have hs : (2 : ℝ) ^ a * 4 ^ b * root i ≤ 4 * 2 ^ r * 3 ^ b * x := by
    exact_mod_cast (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_shell
      hodd hb hlower z).1
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ a * 4 ^ b * root i) hs
  have hleft : Real.log ((2 : ℝ) ^ a * 4 ^ b * root i) =
      a * Real.log 2 + b * Real.log 4 + Real.log (root i : ℝ) := by
    rw [Real.log_mul (by positivity) hM.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have hright : Real.log (4 * (2 : ℝ) ^ r * 3 ^ b * x) =
      Real.log 4 + r * Real.log 2 + b * Real.log 3 + Real.log (x : ℝ) := by
    rw [Real.log_mul (by positivity) hx.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
  rw [hleft, hright] at hlog
  rw [Real.log_div (by norm_num) (by norm_num)]
  change Real.log (root i : ℝ) + (b : ℝ) * (Real.log 4 - Real.log 3) +
    ((a : ℝ) - r) * Real.log 2 - Real.log 4 ≤ Real.log (x : ℝ)
  nlinarith only [hlog]

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

def fullClockFloorSum (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) : ℕ → ℕ
  | 0 => U.floor
  | n + 1 => U.floor + (U.next (cap 0)).fullClockFloorSum (ndGeom2RootSideCapTail cap) n

theorem fullClockFloorSum_ge_count_mul_floor
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) :
    (n + 1) * U.floor ≤ U.fullClockFloorSum cap n := by
  induction n generalizing U cap with
  | zero => simp [fullClockFloorSum]
  | succ n ih =>
      have h := ih (U.next (cap 0)) (ndGeom2RootSideCapTail cap)
      have hfloor : U.floor ≤ (U.next (cap 0)).floor := by
        change U.floor ≤ U.floor + U.floor / 100; omega
      have hm := Nat.mul_le_mul_left (n + 1) hfloor
      simp only [fullClockFloorSum]
      nlinarith only [h, hm]

theorem hundred_mul_forwardFloor_le_initial_add_fullClockFloorSum
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) :
    100 * (U.forwardIterate cap n).floor ≤
      100 * U.floor + U.fullClockFloorSum cap n := by
  induction n generalizing U cap with
  | zero => simp [forwardIterate, fullClockFloorSum]
  | succ n ih =>
      have h := ih (U.next (cap 0)) (ndGeom2RootSideCapTail cap)
      have hd := Nat.div_mul_le_self U.floor 100
      change 100 * _ ≤ 100 * (U.floor + U.floor / 100) + _ at h
      simp only [forwardIterate, fullClockFloorSum]
      omega

theorem fullTerminalPath_log_source_growth
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    Real.log (U.state.root (fullTerminalAncestor z) : ℝ) +
        (U.fullClockFloorSum cap n : ℝ) * Real.log (4 / 3 : ℝ) -
        (ndGeom2ShiftedWideSymmetricShiftRadius (U.forwardIterate cap n).floor : ℝ) *
          Real.log 2 - ((n + 1 : ℕ) : ℝ) * Real.log 4 ≤
      Real.log (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) := by
  induction n generalizing U cap with
  | zero =>
      have hroot : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
        (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)
      have h := rootSidePhysicalBlock_log_source_growth U.state.root_odd
        (fun _ => by have hf := U.floor_twoHundred; omega) hroot z
      dsimp only at h
      have ha : 0 ≤ (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) : ℝ) *
          Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
      convert (sub_le_self _ ha).trans h using 1
      simp only [fullClockFloorSum, forwardIterate, Nat.zero_add, Nat.cast_one,
        one_mul, fullTerminalAncestor, forwardAncestor]
      ring
      rfl
  | succ n ih =>
      have ht := ih (U.next (cap 0)) (ndGeom2RootSideCapTail cap) shift z
      let first := U.forwardFirstIncidence cap n
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
      have hroot : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
        (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)
      have he := rootSidePhysicalBlock_log_source_growth U.state.root_odd
        (fun _ => by have hf := U.floor_twoHundred; omega) hroot
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical first)
      change Real.log (U.state.root (fullTerminalAncestor z) : ℝ) +
        (U.floor : ℝ) * Real.log (4 / 3 : ℝ) +
        ((ndGeom2ShiftedWideSymmetricShiftRadius U.floor : ℝ) -
          ndGeom2ShiftedWideSymmetricShiftRadius U.floor) * Real.log 2 - Real.log 4 ≤
        Real.log ((U.next (cap 0)).state.root (fullTerminalAncestor z) : ℝ) at he
      simp only [sub_self, zero_mul, add_zero] at he
      simp only [fullClockFloorSum, forwardIterate, Nat.cast_add, Nat.cast_one] at ht ⊢
      linarith only [ht, he]

theorem fullTerminalPath_log_source_ge_floorSum
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (hb : 32 ^ 5 ≤ U.floor) (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    (64 / 225 + 1 / 1000 : ℝ) * U.fullClockFloorSum cap n ≤
      Real.log (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) := by
  let B := U.fullClockFloorSum cap n
  let b := U.floor
  let last := (U.forwardIterate cap n).floor
  let r := ndGeom2ShiftedWideSymmetricShiftRadius last
  let M := U.state.root (fullTerminalAncestor z)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl2u : Real.log 2 ≤ (7 / 10 : ℝ) := Real.log_two_lt_d9.le.trans (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl43 : (296 / 1029 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    have h := Real.sum_range_le_log_div (x := (1 / 7 : ℝ)) (by norm_num) (by norm_num) 2
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  have hseed : 4 * (b : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) := by
    have hroot : (16 : ℝ) ^ b ≤ M := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base
        (fullTerminalAncestor z))).trans (U.state.rootLower (fullTerminalAncestor z))
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 16 ^ b) hroot
    rw [Real.log_pow, hl16] at h
    nlinarith only [h]
  have hrad : (10 : ℝ) * r ≤ 3 * (last : ℝ) + 5 := by
    exact_mod_cast ten_mul_ndGeom2ShiftedWideSymmetricShiftRadius_le_three_mul_add_five
      (U.forwardIterate cap n).floor_twoHundred
  have hlast : (100 : ℝ) * last ≤ 100 * (b : ℝ) + B := by
    exact_mod_cast U.hundred_mul_forwardFloor_le_initial_add_fullClockFloorSum cap n
  have hr : (r : ℝ) ≤ (3 / 10 : ℝ) * b + (3 / 1000 : ℝ) * B + 1 / 2 := by
    linarith only [hrad, hlast]
  have hrlog := mul_le_mul_of_nonneg_right hr hl2
  have hb200 : (200 : ℝ) ≤ b := by exact_mod_cast U.floor_twoHundred
  have hseedSlack : 0 ≤ ((37 / 10 : ℝ) * b - 1 / 2) * Real.log 2 :=
    mul_nonneg (by linarith only [hb200]) hl2
  have hg := U.fullTerminalPath_log_source_growth cap n shift K z
  have hbase : (32 ^ 5 : ℕ) * (n + 1) ≤ B :=
    (Nat.mul_le_mul_right (n + 1) hb).trans (by
      simpa only [Nat.mul_comm] using U.fullClockFloorSum_ge_count_mul_floor cap n)
  have hcount : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ) / 32 ^ 5 := by
    have h : (32 ^ 5 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast hbase
    linarith only [h]
  have hcountLog := mul_le_mul_of_nonneg_right hcount hl2
  have hupperLog := mul_le_mul_of_nonneg_left hl2u (show (0 : ℝ) ≤ B by positivity)
  have hlowerLog := mul_le_mul_of_nonneg_left hl43 (show (0 : ℝ) ≤ B by positivity)
  rw [hl4] at hg
  change Real.log (M : ℝ) + (B : ℝ) * Real.log (4 / 3 : ℝ) -
    (r : ℝ) * Real.log 2 - ((n + 1 : ℕ) : ℝ) * (2 * Real.log 2) ≤ _ at hg
  nlinarith only [hg, hseed, hrlog, hseedSlack, hcountLog, hupperLog, hlowerLog,
    show (0 : ℝ) ≤ B by positivity]

theorem fullTerminalPath_history_floor_4096
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    ∀ j ≤ (U.fullTerminalPath cap n shift K z).depth,
      4096 ≤ (Tao.syracuse^[j]) (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
  induction n generalizing U cap with
  | zero =>
      have hroot : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
        (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)
      have hb : ∀ _ : U.state.Label, 9 ≤ U.floor := fun _ => by
        have h := U.floor_twoHundred; omega
      intro j hj
      change j ≤ 0 + ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z at hj
      rw [Nat.zero_add] at hj
      exact rootSidePhysicalBlock_history_floor_4096 U.state.root_odd hb hroot z j hj
  | succ n ih =>
      have hroot : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
        (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)
      have hb : ∀ _ : U.state.Label, 9 ≤ U.floor := fun _ => by
        have h := U.floor_twoHundred; omega
      let first := U.forwardFirstIncidence cap n
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
      let p := (U.next (cap 0)).fullTerminalPath (ndGeom2RootSideCapTail cap) n shift K z
      exact p.history_floor_appendRootSideIncidence U.state.root_odd hb hroot
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical first)
        (ih (U.next (cap 0)) (ndGeom2RootSideCapTail cap) shift z)

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricCoreOrdinaryElevenClock
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem fullClockFloorSum_eq_coreBaseSum_add_terminalFloor
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) :
    U.fullClockFloorSum cap n = U.coreBaseSum cap n + (U.forwardIterate cap n).floor := by
  induction n generalizing U cap with
  | zero => simp [fullClockFloorSum, coreBaseSum, forwardIterate]
  | succ n ih => simp only [fullClockFloorSum, coreBaseSum, forwardIterate, ih, Nat.add_assoc]

theorem fullTerminalPath_depth_eq_forward_length_add_terminal_depth
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    (U.fullTerminalPath cap n shift K z).depth =
      (U.forwardWord cap n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)).length +
        ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z := by
  rw [← (U.fullTerminalPath cap n shift K z).word_length,
    U.fullTerminalPath_word_eq_reverse, List.length_reverse]
  simp only [fullTerminalWord, List.length_append,
    ndGeom2PredictableRootSideBoundedOvershootIncidence_word_length]

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricTerminalDepthShiftOrdinaryClock
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

theorem balancedTotal_mul_logTwo_lower (j : ℕ) :
    (j : ℝ) * Real.log 3 ≤ (ndBalancedTotal j : ℝ) * Real.log 2 := by
  have hp : (3 : ℝ) ^ j ≤ (2 : ℝ) ^ ndBalancedTotal j := by
    exact_mod_cast three_pow_le_two_pow_ndBalancedTotal j
  simpa only [Real.log_pow] using Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ j) hp

theorem balancedTotal_mul_logTwo_upper (j : ℕ) :
    (ndBalancedTotal j : ℝ) * Real.log 2 ≤ (j : ℝ) * Real.log 3 + Real.log 2 := by
  have hp : (2 : ℝ) ^ ndBalancedTotal j ≤ 2 * (3 : ℝ) ^ j := by
    exact_mod_cast two_pow_ndBalancedTotal_le_two_mul_three_pow j
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ ndBalancedTotal j) hp
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
  linarith only [h]

theorem terminalDepthShiftGood_two_mul_depth_le_total_add_eighth
    {b a s : ℕ} {word : List ℕ+} (hlen : word.length = s)
    (hfirst : ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s word)
    (hgood : ndTerminalDepthShiftGood b a s) :
    2 * s ≤ Tao.taoTupleWeight word + b / 8 := by
  have hh := hfirst.2.1.2
  unfold ndGeom2ShiftedWideSymmetricHit at hh
  rw [← hlen, List.take_length] at hh
  rw [hlen] at hh
  unfold ndTerminalDepthShiftGood at hgood
  omega

theorem core_band_valuation_mul_logTwo_lower
    {S D W A n : ℕ}
    (hband : 2 * S + ndBalancedTotal D ≤ A + ndBalancedTotal S + 2 * n)
    (hdepth : D ≤ S + W) :
    2 * (D : ℝ) * Real.log 2 - Real.log (4 / 3 : ℝ) * W -
        (2 * (n : ℝ) + 1) * Real.log 2 ≤ (A : ℝ) * Real.log 2 := by
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hg : 0 ≤ Real.log (4 / 3 : ℝ) := Real.log_nonneg (by norm_num)
  have hb : 2 * (S : ℝ) + ndBalancedTotal D ≤ A + ndBalancedTotal S + 2 * (n : ℝ) := by
    exact_mod_cast hband
  have hd : (D : ℝ) ≤ (S : ℝ) + W := by exact_mod_cast hdepth
  have hbL := mul_le_mul_of_nonneg_right hb hL
  have hdg := mul_le_mul_of_nonneg_right hd hg
  have hlog : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    norm_num
  rw [hlog] at hdg ⊢
  nlinarith only [hbL, hdg, balancedTotal_mul_logTwo_lower D, balancedTotal_mul_logTwo_upper S]

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem fullTerminalPath_valuationWeight_eq_central_add_terminal
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    Tao.taoTupleWeight (Tao.syracuseValuationPNatList
      (U.fullTerminalPath cap n shift K z).depth
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
      (U.fullTerminalPath cap n shift K z).sourceOdd) =
      Tao.taoTupleWeight (U.forwardWord cap n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)) +
        Tao.taoTupleWeight (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z) := by
  rw [(U.fullTerminalPath cap n shift K z).valuation_eq,
    U.fullTerminalPath_word_eq_reverse, Tao.taoTupleWeight_reverse]
  exact Tao.taoTupleWeight_append _ _

theorem fullGoodCoreTerminalPath_valuation_mul_logTwo_lower
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K)
    (hc : U.forwardCore cap ndRootCoreWidth n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
    (hg : ndTerminalDepthShiftGood (U.forwardIterate cap n).floor
      (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)) :
    let p := U.fullTerminalPath cap n shift K z;
    2 * (p.depth : ℝ) * Real.log 2 -
      Real.log (4 / 3 : ℝ) * U.coreWidthSum cap ndRootCoreWidth n -
      (2 * (n : ℝ) + 1) * Real.log 2 -
      ((U.forwardIterate cap n).floor : ℝ) / 8 * Real.log 2 ≤
        (Tao.taoTupleWeight (Tao.syracuseValuationPNatList p.depth
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) p.sourceOdd) : ℝ) * Real.log 2 := by
  have hcentral := core_band_valuation_mul_logTwo_lower (U.forwardWord_total_band cap n _).1
    (U.forwardCore_depth_band cap ndRootCoreWidth n _ hc).2
  have hterminal := terminalDepthShiftGood_two_mul_depth_le_total_add_eighth
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_word_length z)
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_firstCrossing z) hg
  have ht : 2 * (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z : ℝ) ≤
      (Tao.taoTupleWeight (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z) : ℝ) +
        ((U.forwardIterate cap n).floor : ℝ) / 8 := by
    have hdiv : 8 * ((U.forwardIterate cap n).floor / 8) ≤ (U.forwardIterate cap n).floor :=
      Nat.mul_div_le _ _
    have ht' : 2 * (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z : ℝ) ≤
        (Tao.taoTupleWeight (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z) : ℝ) +
          (((U.forwardIterate cap n).floor / 8 : ℕ) : ℝ) := by exact_mod_cast hterminal
    have hd : 8 * (((U.forwardIterate cap n).floor / 8 : ℕ) : ℝ) ≤
        ((U.forwardIterate cap n).floor : ℝ) := by exact_mod_cast hdiv
    linarith only [ht', hd]
  have htL := mul_le_mul_of_nonneg_right ht (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  dsimp only
  rw [U.fullTerminalPath_valuationWeight_eq_central_add_terminal,
    U.fullTerminalPath_depth_eq_forward_length_add_terminal_depth]
  push_cast
  nlinarith only [hcentral, htL]

theorem fullGoodCoreTerminalPath_depth_add_one_le_log_source_of_width_budget
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (hb : 32 ^ 5 ≤ U.floor) (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K)
    (hc : U.forwardCore cap ndRootCoreWidth n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
    (hgood : ndTerminalDepthShiftGood (U.forwardIterate cap n).floor
      (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z))
    {r kappa : ℝ} (hr : 0 ≤ r)
    (hwidth : (U.coreWidthSum cap ndRootCoreWidth n : ℝ) ≤
      r * U.fullClockFloorSum cap n)
    (hcoefficient : r * Real.log (4 / 3 : ℝ) + 219 / 250000 ≤
      (kappa * (2 * Real.log 2 - Real.log (12289 / 4096 : ℝ)) - 1) * (2569 / 9000)) :
    (((U.fullTerminalPath cap n shift K z).depth + 1 : ℕ) : ℝ) ≤
      kappa * Real.log (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) := by
  let p := U.fullTerminalPath cap n shift K z
  let x := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  let M := U.state.root (fullTerminalAncestor z)
  let B : ℝ := U.fullClockFloorSum cap n
  let b : ℝ := (U.forwardIterate cap n).floor
  let b0 : ℝ := U.floor
  let W : ℝ := U.coreWidthSum cap ndRootCoreWidth n
  let L := Real.log 2
  let g := Real.log (4 / 3 : ℝ)
  let h := Real.log (12289 / 4096 : ℝ)
  let gamma := 2 * L - h
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hLu : L ≤ (7 / 10 : ℝ) := Real.log_two_lt_d9.le.trans (by norm_num)
  have hg0 : (296 / 1029 : ℝ) ≤ g := by
    have ht := Real.sum_range_le_log_div (x := (1 / 7 : ℝ)) (by norm_num) (by norm_num) 2
    norm_num [Finset.sum_range_succ] at ht
    linarith only [ht]
  have hg : 0 ≤ g := by linarith only [hg0]
  have hlogg : g = 2 * L - Real.log 3 := by
    dsimp [g, L]
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    norm_num
  have hsmall : h ≤ Real.log 3 + 1 / 12288 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12289 / 12288)
    dsimp [h]
    rw [show (12289 / 4096 : ℝ) = 3 * (12289 / 12288) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith only [ht]
  have hgamlo : g - 1 / 12288 ≤ gamma := by dsimp [gamma]; linarith only [hlogg, hsmall]
  have hgam : 0 < gamma := by linarith only [hgamlo, hg0]
  have hgamL : gamma ≤ L := by
    have hh : L ≤ h := Real.log_le_log (by norm_num) (by norm_num)
    dsimp [gamma]
    linarith only [hh]
  have hval := U.fullGoodCoreTerminalPath_valuation_mul_logTwo_lower cap n shift K z hc hgood
  have htime := rawTime_mul_logTwo_le_of_history_floor 4096 (by norm_num) p.depth x p.sourceOdd
    (fun j hj => U.fullTerminalPath_history_floor_4096 cap n shift K z j hj.le)
  rw [p.terminal_eq] at htime
  have htime' : ((p.depth : ℝ) +
      (Tao.taoTupleWeight (Tao.syracuseValuationPNatList p.depth x p.sourceOdd) : ℝ)) * L ≤
      (p.depth : ℝ) * (L + h) + Real.log (x : ℝ) - Real.log (M : ℝ) := by
    convert htime using 1 <;> norm_num [L, h, M]
  change 2 * (p.depth : ℝ) * L - g * W - (2 * (n : ℝ) + 1) * L - b / 8 * L ≤
    (Tao.taoTupleWeight (Tao.syracuseValuationPNatList p.depth x p.sourceOdd) : ℝ) * L at hval
  have hgap : gamma * ((p.depth : ℝ) + 1) ≤
      Real.log (x : ℝ) - Real.log (M : ℝ) + g * W + (2 * (n : ℝ) + 1) * L + b / 8 * L + gamma := by
    dsimp only [gamma]
    nlinarith only [htime', hval]
  have hseed : 4 * b0 * L ≤ Real.log (M : ℝ) := by
    have hr : (16 : ℝ) ^ U.floor ≤ M := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num)
        (U.floor_le_base (fullTerminalAncestor z))).trans (U.state.rootLower (fullTerminalAncestor z))
    have ht := Real.log_le_log (by positivity : (0 : ℝ) < 16 ^ U.floor) hr
    rw [Real.log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    dsimp [b0, L]
    nlinarith only [ht]
  have hb0 : (1 : ℝ) ≤ b0 := by
    dsimp only [b0]
    exact_mod_cast (by have := U.floor_twoHundred; omega : 1 ≤ U.floor)
  have hseedPay : b0 / 8 * L + gamma ≤ Real.log (M : ℝ) := by
    have hbL := mul_le_mul_of_nonneg_right hb0 hL
    nlinarith only [hseed, hgamL, hbL, hL]
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hw : W ≤ r * B := hwidth
  have hwg := mul_le_mul_of_nonneg_right hw hg
  have hbLast : 100 * b ≤ 100 * b0 + B := by
    dsimp only [b, b0, B]
    exact_mod_cast U.hundred_mul_forwardFloor_le_initial_add_fullClockFloorSum cap n
  have hbLastL := mul_le_mul_of_nonneg_right hbLast hL
  have hcount : (32 : ℝ) ^ 5 * ((n : ℝ) + 1) ≤ B := by
    dsimp only [B]
    exact_mod_cast (Nat.mul_le_mul_right (n + 1) hb).trans
      (by simpa only [Nat.mul_comm] using U.fullClockFloorSum_ge_count_mul_floor cap n)
  have hround : (2 * (n : ℝ) + 1) * L ≤ B / 1000000 := by
    have ht := mul_le_mul_of_nonneg_left hLu (show 0 ≤ 2 * ((n : ℝ) + 1) by positivity)
    norm_num only [show (32 : ℝ) ^ 5 = 33554432 by norm_num] at hcount
    nlinarith only [hcount, ht, hL, Nat.cast_nonneg (α := ℝ) n]
  have hLuB := mul_le_mul_of_nonneg_right hLu hB
  have hbudget : gamma * ((p.depth : ℝ) + 1) ≤
      Real.log (x : ℝ) + (r * g + 219 / 250000) * B := by
    nlinarith only [hgap, hseedPay, hwg, hbLastL, hround, hLuB]
  have hcoef : r * g + 219 / 250000 ≤ (kappa * gamma - 1) * (2569 / 9000) := hcoefficient
  have hcoef0 : 0 ≤ kappa * gamma - 1 := by
    have hrg := mul_nonneg hr hg
    linarith only [hcoef, hrg]
  have hcoefB := mul_le_mul_of_nonneg_right hcoef hB
  have hlog := U.fullTerminalPath_log_source_ge_floorSum hb cap n shift K z
  have hlog' : (2569 / 9000 : ℝ) * B ≤ Real.log (x : ℝ) := by
    convert hlog using 1; norm_num [B, x]
  have hlogC := mul_le_mul_of_nonneg_left hlog' hcoef0
  have hfinal : gamma * ((p.depth : ℝ) + 1) ≤ gamma * (kappa * Real.log (x : ℝ)) := by
    nlinarith only [hbudget, hcoefB, hlogC]
  change ((p.depth + 1 : ℕ) : ℝ) ≤ _
  push_cast
  nlinarith only [hgam, hfinal]

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricOrdinaryTen46Clock
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

theorem rootCoreWidth_mul_le_of_fifth_power {b H q : ℕ}
    (hH : 1 ≤ H) (hb : H ^ 5 ≤ b) (hq : 2 * q ≤ H ^ 2) :
    q * ndRootCoreWidth b ≤ b := by
  have hb1 : 1 ≤ b := (one_le_pow₀ hH).trans hb
  have hbH : (H : ℝ) ^ 5 ≤ b := by exact_mod_cast hb
  have h2 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (H : ℝ) ^ 5)
    hbH (by norm_num : (0 : ℝ) ≤ 2 / 5)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg H)] at h2
  norm_num at h2
  have hprod : (b : ℝ) ^ (3 / 5 : ℝ) * (b : ℝ) ^ (2 / 5 : ℝ) = b := by
    rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < b))]
    norm_num
  have hp := Real.rpow_nonneg (Nat.cast_nonneg b) (3 / 5 : ℝ)
  have hw := rootCoreWidth_upper hb1
  have hqR : (2 : ℝ) * q ≤ (H : ℝ) ^ 2 := by exact_mod_cast hq
  have hm := mul_le_mul_of_nonneg_left (hqR.trans h2) hp
  have hwq := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) q)
  exact_mod_cast (show (q : ℝ) * ndRootCoreWidth b ≤ b by
    nlinarith only [hm, hwq, hprod])

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem coreWidthSum_mul_le_of_fifth_power
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    {H q : ℕ} (hH : 1 ≤ H) (hb : H ^ 5 ≤ U.floor) (hq : 2 * q ≤ H ^ 2)
    (cap : ℕ → ℕ) (n : ℕ) :
    q * U.coreWidthSum cap ndRootCoreWidth n ≤ U.coreBaseSum cap n := by
  induction n generalizing U cap with
  | zero => simp [coreWidthSum, coreBaseSum]
  | succ n ih =>
      have hb' : H ^ 5 ≤ (U.next (cap 0)).floor := by
        change H ^ 5 ≤ U.floor + U.floor / 100; omega
      have ht := ih (U.next (cap 0)) hb' (ndGeom2RootSideCapTail cap)
      have hf := rootCoreWidth_mul_le_of_fifth_power hH hb hq
      simpa only [coreWidthSum, coreBaseSum, Nat.mul_add] using Nat.add_le_add hf ht

theorem fullGoodCoreTerminalPath_depth_add_one_le_ten46_budget
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (hb : 512 ^ 5 ≤ U.floor) (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K)
    (hc : U.forwardCore cap ndRootCoreWidth n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
    (hg : ndTerminalDepthShiftGood (U.forwardIterate cap n).floor
      (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)) :
    (((U.fullTerminalPath cap n shift K z).depth + 1 : ℕ) : ℝ) ≤
      (34881 / 10000 : ℝ) * Real.log (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) := by
  have hb32 : 32 ^ 5 ≤ U.floor := (by norm_num : (32 : ℕ) ^ 5 ≤ 512 ^ 5).trans hb
  apply U.fullGoodCoreTerminalPath_depth_add_one_le_log_source_of_width_budget
    hb32 cap n shift K z hc hg (r := 1 / 100000) (by norm_num)
  · have hw := U.coreWidthSum_mul_le_of_fifth_power (by norm_num : 1 ≤ 512) hb
      (by norm_num : 2 * 100000 ≤ 512 ^ 2) cap n
    have hs := U.fullClockFloorSum_eq_coreBaseSum_add_terminalFloor cap n
    have ht : 100000 * U.coreWidthSum cap ndRootCoreWidth n ≤ U.fullClockFloorSum cap n := by omega
    have htR : (100000 : ℝ) * U.coreWidthSum cap ndRootCoreWidth n ≤ U.fullClockFloorSum cap n := by
      exact_mod_cast ht
    linarith only [htR]
  · have hg0 : (296 / 1029 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
      have ht := Real.sum_range_le_log_div (x := (1 / 7 : ℝ)) (by norm_num) (by norm_num) 2
      norm_num [Finset.sum_range_succ] at ht
      linarith only [ht]
    have hlogg : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]
      norm_num
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12289 / 12288)
    have hs : Real.log (12289 / 4096 : ℝ) ≤ Real.log 3 + 1 / 12288 := by
      rw [show (12289 / 4096 : ℝ) = 3 * (12289 / 12288) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      linarith only [ht]
    nlinarith only [hg0, hlogg, hs]

set_option maxRecDepth 8192 in
theorem terminalDepthShift_ten46_coefficient :
    (34881 / 10000 : ℝ) * (Real.log 2 + Real.log (12289 / 4096 : ℝ)) + 1 ≤
      (523 / 50 : ℝ) * Real.log 2 := by
  have hp : (3 : ℝ) ^ 200 < (2 : ℝ) ^ 317 := by
    rw [show (317 : ℕ) = 200 + 117 by rfl, pow_add]
    norm_num
  have h3 := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ 200) hp
  rw [Real.log_pow, Real.log_pow] at h3
  norm_num only [Nat.cast_ofNat] at h3
  have hsmall := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12289 / 12288)
  have hinc : Real.log (12289 / 4096 : ℝ) ≤ Real.log 3 + 1 / 12288 := by
    rw [show (12289 / 4096 : ℝ) = 3 * (12289 / 12288) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith only [hsmall]
  nlinarith only [h3, hinc, Real.log_two_gt_d9]

theorem fullGoodCoreTerminal_source_mem_rawCollatzLogTimeOneSet_ten46
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (hb : 512 ^ 5 ≤ U.floor)
    (hseed : ∀ i, Tao.syracuse (U.state.root i) = 1)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K)
    (hc : U.forwardCore cap ndRootCoreWidth n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
    (hg : ndTerminalDepthShiftGood (U.forwardIterate cap n).floor
      (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z ∈
      rawCollatzLogTimeOneSet (523 / 50 : ℝ) := by
  let x := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  let p := U.fullTerminalPath cap n shift K z
  let d := p.depth + 1
  have hhit : (Tao.syracuse^[d]) x = 1 := by
    change (Tao.syracuse^[p.depth + 1]) x = 1
    rw [Function.iterate_succ_apply', p.terminal_eq, hseed]
  have htime := rawTime_mul_logTwo_le_of_history_floor 4096 (by norm_num) d x p.sourceOdd
    (fun j hj => U.fullTerminalPath_history_floor_4096 cap n shift K z j (by
      dsimp [d, p] at hj; omega))
  rw [hhit, Nat.cast_one, Real.log_one, sub_zero] at htime
  have htime' : ((d + Tao.taoTupleWeight (Tao.syracuseValuationPNatList d x p.sourceOdd) : ℕ) : ℝ) *
      Real.log 2 ≤ (d : ℝ) * (Real.log 2 + Real.log (12289 / 4096 : ℝ)) + Real.log (x : ℝ) := by
    convert htime using 1
    norm_num
  have hd := U.fullGoodCoreTerminalPath_depth_add_one_le_ten46_budget hb cap n shift K z hc hg
  have hA : 0 ≤ Real.log 2 + Real.log (12289 / 4096 : ℝ) := add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have hdm := mul_le_mul_of_nonneg_right hd hA
  have hxlog : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast Odd.pos p.sourceOdd)
  have hcm := mul_le_mul_of_nonneg_right terminalDepthShift_ten46_coefficient hxlog
  refine ⟨Odd.pos p.sourceOdd,
    d + Tao.taoTupleWeight (Tao.syracuseValuationPNatList d x p.sourceOdd), ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
    nlinarith only [htime', hdm, hcm]
  · rw [Tao.collatz_iterate_syracuseValuationTime]
    exact hhit

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricExplicitCutoffCount
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem publicCount_from_explicit_start_and_clock
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (hseed : ∀ i, Tao.syracuse (U.state.root i) = 1)
    (cap : ℕ → ℕ) {e L : ℕ} (he : U.rootSpan e)
    (hcap : ∀ n, cap n ≤ L * (n + 1))
    {Cclock eta : ℝ} (hCclock : 250 ≤ Cclock)
    (htarget : ∀ i, U.state.root i ∈ oddSyracuseLogTimeOneSet Cclock)
    (hP : 0 < U.parentSourcePotential)
    {Ctime : ℝ}
    (hclock : ∀ (n : ℕ)
      (shift : (U.forwardIterate cap n).state.Label → ℕ)
      (z : U.FullTerminalAt cap n shift 1),
      U.forwardCore cap ndRootCoreWidth n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) →
      ndTerminalDepthShiftGood (U.forwardIterate cap n).floor
        (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z) →
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z ∈ rawCollatzLogTimeOneSet Ctime)
    (N H : ℕ) (hN : 1000000000 * (e + L + 3) ≤ N)
    (hH : ∀ i : (U.iterate cap N).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.iterate cap N).floor
        ((U.iterate cap N).state.root i) ≤ H)
    (hmass : ∀ n, N ≤ n →
      let V := U.forwardIterate cap n;
      ∀ (X : ℝ) (hX : 0 < X)
        (hi : ∀ i : V.state.Label,
          ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
          X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
        eta ≤ U.fullGoodCoreTerminalMass cap ndRootCoreWidth n (V.fullTerminalShift X hX hi) 1) :
    ∀ Y : ℕ, 32 * (H + 1) ≤ Y →
      eta / (32 * U.parentSourcePotential) * Y ≤
        (Terras.natCount (rawCollatzLogTimeOneSet Ctime) Y : ℝ) := by
  classical
  intro Y hY
  have hYlarge : 32 * ((H : ℝ) + 1) ≤ Y := by exact_mod_cast hY
  let X := (Y : ℝ) / 32
  have hX : 0 < X := by dsimp [X]; have := Nat.cast_nonneg (α := ℝ) H; linarith
  have hHX : (H : ℝ) < X := by dsimp [X]; linarith
  obtain ⟨n, hn, hi⟩ := U.exists_unstopped_generation_all_intervals_contain he cap hcap
    N hN X (fun i => (hH i).trans_lt hHX)
  have hif : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) := by
    rw [U.forwardIterate_eq_iterate cap n]
    exact hi
  let shift := (U.forwardIterate cap n).fullTerminalShift X hX hif
  let := (U.forwardIterate cap n).state.labelFintype
  let sources := U.fullGoodCoreTerminalSources cap ndRootCoreWidth n shift 1
  have hm : eta ≤ U.fullGoodCoreTerminalMass cap ndRootCoreWidth n shift 1 :=
    hmass n hn X hX hif
  have hc := U.fullTerminal_capOne_public_count cap n hCclock htarget X hX hif
  have hsub := U.fullGoodCoreTerminalSources_subset_fullTerminalSources cap ndRootCoreWidth n shift 1
  have hrange : sources ⊆ Finset.range Y := by
    intro source hs
    have h := (hc.1 source (hsub hs)).2.2
    have hlt : (source : ℝ) < Y := by dsimp [X] at h; linarith
    exact Finset.mem_range.mpr (by exact_mod_cast hlt)
  have htargetS : (↑sources : Set ℕ) ⊆ rawCollatzLogTimeOneSet Ctime := by
    intro source hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
    exact hclock n shift z (Finset.mem_filter.mp hz).2.1 (Finset.mem_filter.mp hz).2.2
  have hcard : sources.card ≤ Terras.natCount (rawCollatzLogTimeOneSet Ctime) Y :=
    finset_card_le_natCount_of_subset_range hrange htargetS
  have hseedNeOne : ∀ i, U.state.root i ≠ 1 := by
    intro i
    have hf := U.floor_twoHundred
    have hl := (Nat.pow_le_pow_right (by norm_num : 1 ≤ 16)
      (show 1 ≤ U.state.base i by have := U.floor_le_base i; omega)).trans (U.state.rootLower i)
    norm_num at hl
    omega
  have hseedHitsOne : ∀ i, ∃ t : ℕ, (Tao.syracuse^[t]) (U.state.root i) = 1 := by
    intro i
    exact ⟨1, by simpa using hseed i⟩
  have hcharge := U.fullGoodCoreTerminal_mass_mul_lower_le_frozenPotential_mul_card
    cap ndRootCoreWidth n shift 1 hseedNeOne hseedHitsOne X hX
    (fun z => (hc.1 _ (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)).2.1)
  have hcount : X * U.fullGoodCoreTerminalMass cap ndRootCoreWidth n shift 1 ≤
      U.parentSourcePotential * (Terras.natCount (rawCollatzLogTimeOneSet Ctime) Y : ℝ) :=
    hcharge.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hP.le)
  have htotal := (mul_le_mul_of_nonneg_left hm hX.le).trans hcount
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * U.parentSourcePotential)).2
  dsimp [X] at htotal
  nlinarith only [htotal]

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitAccumulatedFloorHeight
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem explicit_iterate_floor (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) : (U.iterate cap n).floor = explicitSeedFloor U.floor n := by
  rw [← U.forwardIterate_eq_iterate cap n, U.explicit_forward_floor]

theorem publicCount_ten46_from_potential_and_height
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (hb : 512 ^ 5 ≤ U.floor)
    (hseed : ∀ i, Tao.syracuse (U.state.root i) = 1)
    (cap : ℕ → ℕ) {e L : ℕ} (he : U.rootSpan e)
    (hcap : ∀ n, cap n ≤ L * (n + 1))
    {Cclock eta Pbar : ℝ} (hCclock : 250 ≤ Cclock)
    (htarget : ∀ i, U.state.root i ∈ oddSyracuseLogTimeOneSet Cclock)
    (hP : 0 < U.parentSourcePotential) (heta : 0 ≤ eta)
    (hPbar : U.parentSourcePotential ≤ Pbar)
    (N H : ℕ) (hN : 1000000000 * (e + L + 3) ≤ N)
    (hH : ∀ i : (U.iterate cap N).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.iterate cap N).floor
        ((U.iterate cap N).state.root i) ≤ H)
    (hmass : ∀ n, N ≤ n →
      let V := U.forwardIterate cap n;
      ∀ (X : ℝ) (hX : 0 < X)
        (hi : ∀ i : V.state.Label,
          ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
          X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
        eta ≤ U.fullGoodCoreTerminalMass cap ndRootCoreWidth n (V.fullTerminalShift X hX hi) 1) :
    ∀ Y : ℕ, 32 * (H + 1) ≤ Y →
      eta / (32 * Pbar) * Y ≤
        (Terras.natCount (rawCollatzLogTimeOneSet (523 / 50 : ℝ)) Y : ℝ) := by
  intro Y hY
  have hcount := U.publicCount_from_explicit_start_and_clock hseed cap he hcap
    hCclock htarget hP (fun n shift z hc hg =>
      U.fullGoodCoreTerminal_source_mem_rawCollatzLogTimeOneSet_ten46 hb hseed cap n shift 1 z hc hg)
    N H hN hH hmass Y hY
  apply le_trans _ hcount
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg Y)
  exact div_le_div_of_nonneg_left heta (by positivity : (0 : ℝ) < 32 * U.parentSourcePotential)
    (mul_le_mul_of_nonneg_left hPbar (by norm_num))

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitReferenceHeightCensus
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem forwardGoodDepthShiftUnitMass_le_two_conductor_of_height
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K m k : ℕ) (hmk : m ≤ k)
    (hseedNeOne : ∀ i, U.state.root i ≠ 1)
    (hseedHitsOne : ∀ i, ∃ t : ℕ, (Tao.syracuse^[t]) (U.state.root i) = 1)
    (X : ℝ) (hX : 0 < X) (hQ : ((3 ^ k : ℕ) : ℝ) ≤ X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i))
    (hsource : ∀ z : (U.forwardIterate cap n).FullTerminalIncidence X hX hi,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X)
    (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hL1 : ndTernaryUniformMean k (fun y => |ndSyracuseUnitReferenceDensity k y -
      ndSyracuseUnitReferenceDensity m (Tao.taoZModThreeProjection hmk y)|) ≤ epsilon)
    (p : ℕ) (hp : 0 < p)
    (hheight : ∀ y, ndSyracuseUnitReferenceDensity m y ≤ (2/3:ℝ)*(p:ℝ)) :
    U.forwardCoreTerminalGoodDepthShiftUnitMass cap width n K k X hX hi ≤
      (8 / 9 : ℝ) * (p : ℝ) * U.fullGoodCoreTerminalMass cap width n
        ((U.forwardIterate cap n).fullTerminalShift X hX hi) 1 +
        44 * U.parentSourcePotential * epsilon := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  apply (U.forwardGoodDepthShiftUnitMass_le_full_cap_one_fan cap width n K k X hX hi).trans
  have h := U.fullTerminal_subweight_fan_two_conductor_bound_of_height cap n (V.fullTerminalShift X hX hi)
    1 (K / 2 + 1) hseedNeOne hseedHitsOne
    (U.fullGoodCoreTerminalWeight cap width n (V.fullTerminalShift X hX hi) 1)
    (U.fullGoodCoreTerminalWeight_nonneg cap width n (V.fullTerminalShift X hX hi) 1)
    (U.fullGoodCoreTerminalWeight_le_original cap width n (V.fullTerminalShift X hX hi) 1)
    m k hmk X hX hQ hsource epsilon he hL1 ((2/3:ℝ)*(p:ℝ)) (by positivity) hheight
  convert h using 1; unfold fullGoodCoreTerminalMass; ring

theorem fullGoodCoreTerminalMass_ge_of_square_budget_and_height
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K m k : ℕ)
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ (U.forwardIterate cap n).floor)
    {Cclock Cmix a : ℝ} (hCclock : 250 ≤ Cclock)
    (htarget : ∀ i, U.state.root i ∈ oddSyracuseLogTimeOneSet Cclock)
    (hCmix : 0 ≤ Cmix) (hmix : ndExplicitQuadraticMixingAt Cmix m)
    (ha : 0 < a) (hsquare : 88 * U.parentSourcePotential * Cmix ≤ a * (m : ℝ) ^ 2)
    (p : ℕ) (hp : 0 < p)
    (hheight : ∀ y, ndSyracuseUnitReferenceDensity m y ≤ (2/3:ℝ)*(p:ℝ))
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i))
    (hmark : a ≤ U.forwardCoreTerminalGoodDepthShiftUnitMass cap width n K k X hX hi) :
    9 * a / (16 * (p : ℝ)) ≤ U.fullGoodCoreTerminalMass cap width n
      ((U.forwardIterate cap n).fullTerminalShift X hX hi) 1 := by
  let V := U.forwardIterate cap n
  have hOrig := (ha.trans_le hmark).trans_le
    (U.forwardGoodDepthShiftUnitMass_le_original cap width n K k X hX hi)
  have hQ := U.terminal_conductor_room_of_pos_mark cap width n K k hk X hX hi hOrig
  have ht : ∀ i, V.state.root i ∈ oddSyracuseLogTimeOneSet Cclock := by
    dsimp [V]
    rw [U.forwardIterate_eq_iterate cap n]
    exact U.iterate_root_mem_same_target cap hCclock htarget n
  have hn : ∀ i, U.state.root i ≠ 1 := by
    intro i
    have hl := (Nat.pow_le_pow_right (by norm_num : 1 ≤ 16)
      (show 1 ≤ U.state.base i by have := U.floor_le_base i; have := U.floor_twoHundred; omega)).trans
      (U.state.rootLower i)
    norm_num at hl
    omega
  have hh : ∀ i, ∃ t : ℕ, (Tao.syracuse^[t]) (U.state.root i) = 1 := by
    intro i
    obtain ⟨_, _, t, _, ht⟩ := htarget i
    exact ⟨t, ht⟩
  have hbound := U.forwardGoodDepthShiftUnitMass_le_two_conductor_of_height cap width n K m k hmk
    hn hh X hX hQ.le hi
    (fun z => (V.fullTerminal_source_mem_target_and_window X hX hi hCclock ht z).2)
    (Cmix / (m : ℝ) ^ 2) (div_nonneg hCmix (by positivity)) (hmix k hmk) p hp hheight
  have herror := explicitConductor_error_le_half hm hsquare
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (p : ℝ))).2
  nlinarith only [hmark, hbound, herror]

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitSeedToCount
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

theorem explicit_count_ten46_from_supplied_margin_and_reference_height
    {b : ℕ} (hb : 2 ^ 80 ≤ b) (M Nmark : ℕ) (a : ℝ) (ha : 0 < a)
    (hsupplied : ∃ (r : ℕ) (hr : Odd r) (hl : 16 ^ b ≤ r),
      r < M ∧ r ∈ oddSyracuseLogTimeOneSet 250 ∧ Tao.syracuse r = 1 ∧
      IsUnit (r : ZMod (3 ^ 1)) ∧
      ∀ n ≥ Nmark,
        let U := ndRootCoreSingletonState b r
          ((by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb) hr hl;
        let V := U.forwardIterate (fun j => 16 + j / 100) n;
        ∀ (X : ℝ) (hX : 0 < X)
          (hi : ∀ i : V.state.Label,
            ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
            X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
          a ≤ U.forwardCoreTerminalGoodDepthShiftUnitMass
            (fun j => 16 + j / 100) ndRootCoreWidth n (16 + n / 100) (V.floor / 4) X hX hi)
    {m : ℕ} (hm : 1 ≤ m)
    (Cbudget : ℝ) (hCbudget : 0 ≤ Cbudget)
    (hquadratic : ndExplicitQuadraticMixingAt Cbudget m)
    (hbudget : 88 * (M : ℝ) * Cbudget ≤ a * (m : ℝ) ^ 2)
    (p : ℕ) (hp : 0 < p)
    (href : ∀ y, ndSyracuseUnitReferenceDensity m y ≤ (2/3:ℝ)*(p:ℝ))
    (J : ℕ) (hJ : 20 * 10 ^ 9 ≤ J)
    (hstart : Nmark ≤ J)
    (hroom : ∀ U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState,
      U.floor = b → ∀ n, J ≤ n →
        m ≤ (U.forwardIterate (fun j => 16 + j / 100) n).floor / 4)
    (H : ℕ)
    (hheight : ∀ U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState,
      U.floor = b → (∀ i, U.state.root i ≤ M) →
      ∀ i : (U.iterate (fun j => 16 + j / 100) J).state.Label,
        ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
          (U.iterate (fun j => 16 + j / 100) J).floor
          ((U.iterate (fun j => 16 + j / 100) J).state.root i) ≤ H) :
    ∀ Y : ℕ,
      32 * (H + 1) ≤ Y →
      (9 * a / (512 * (M : ℝ) * (p : ℝ))) * Y ≤
        (Terras.natCount (rawCollatzLogTimeOneSet (523 / 50 : ℝ)) Y : ℝ) := by
  obtain ⟨r, hr, hl, hbound, ht, hhit, _hunit, hgood⟩ := hsupplied
  have hb200 : 200 ≤ b := (by norm_num : (200 : ℕ) ≤ 2 ^ 80).trans hb
  let U := ndRootCoreSingletonState b r hb200 hr hl
  let cap := fun j : ℕ => 16 + j / 100
  have he : U.rootSpan 0 := by intro i j; change r ≤ 2 ^ 0 * r; simp
  have hcap : ∀ j, cap j ≤ 17 * (j + 1) := by
    intro j
    have hj := Nat.div_le_self j 100
    dsimp [cap]
    omega
  have htarget : ∀ i, U.state.root i ∈ oddSyracuseLogTimeOneSet 250 := fun _ => ht
  have hseed : ∀ i, Tao.syracuse (U.state.root i) = 1 := fun _ => hhit
  have hP : U.parentSourcePotential = (r : ℝ) := by
    change ndGeom2PredictableRootSideParentSourcePotential (Finset.univ : Finset Unit)
      (fun _ => (1 : ℝ)) (fun _ => r) = _
    simp [ndGeom2PredictableRootSideParentSourcePotential]
  have hPpos : 0 < U.parentSourcePotential := by rw [hP]; exact_mod_cast hr.pos
  have hPbar : U.parentSourcePotential ≤ (M : ℝ) := by
    rw [hP]
    exact_mod_cast hbound.le
  have hsq : 88 * U.parentSourcePotential * Cbudget ≤ a * (m : ℝ) ^ 2 := by
    have hp := mul_le_mul_of_nonneg_right hPbar hCbudget
    linarith only [hbudget, hp]
  have hcount := U.publicCount_ten46_from_potential_and_height
    ((by norm_num : (512 : ℕ) ^ 5 ≤ 2 ^ 80).trans hb) hseed cap he hcap
    (by norm_num : (250 : ℝ) ≤ 250) htarget hPpos
    (show 0 ≤ 9 * a / (16 * (p : ℝ)) by positivity)
    hPbar J H (by norm_num at hJ ⊢; exact hJ) (hheight U rfl (fun _ => hbound.le))
    (fun n hn X hX hi =>
      U.fullGoodCoreTerminalMass_ge_of_square_budget_and_height cap ndRootCoreWidth n (cap n) m
        ((U.forwardIterate cap n).floor / 4) hm (hroom U rfl n hn)
        (Nat.div_le_self _ _) (by norm_num : (250 : ℝ) ≤ 250) htarget hCbudget
        hquadratic ha
        hsq p hp href X hX hi (hgood n (hstart.trans hn) X hX hi))
  intro Y hY
  have h := hcount Y hY
  convert h using 1; ring

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitPositiveDensityPair
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

def explicitDensityFloor : ℕ := 2 ^ 80

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitSixthRootSeedToCount
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

theorem explicitLogarithmicRoomStart_mono : Monotone explicitLogarithmicRoomStart := by
  intro m k hmk
  unfold explicitLogarithmicRoomStart
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.clog_mono_right 2 hmk) 78)

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitExactSeedConductor
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

def explicitExactSeedConductor (b N : ℕ) : ℕ :=
  ndRootCoreBackwardConductor b (explicitSeedFloor b N / 4) N

end

end Erdos1135.ND.PositiveDensity
end
