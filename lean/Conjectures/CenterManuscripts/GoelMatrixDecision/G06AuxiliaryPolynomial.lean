import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.G05AuxiliaryParameters

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/AuxiliaryPolynomial.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open MvPolynomial Real WittJet JetCount
open Fintype (card)
open ENNReal (ofReal)

theorem tsum_geometricProb_mul_exp_le_exp {t τ δ : ℝ} (ht : 0 < t) (hτ : t ≤ τ)
    (hδ : -(1 / 16) ≤ δ) : ∑' n, geometricProb t n * ofReal (exp (-(δ * t * n))) ≤
      ofReal (exp (16 / 15 * δ ^ 2 - δ + |δ| * τ)) := by

  have inv_le : (1 + δ)⁻¹ ≤ exp (16 / 15 * δ ^ 2 - δ) := by
    grw [← add_one_le_exp, inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hδ)]
  have rounding_le : max (δ * t) 0 ≤ |δ| * τ := by bound [le_abs_self δ]
  calc _ ≤ ofReal ((1 + δ)⁻¹ * exp (max (δ * t) 0)) := by
        grw [tsum_geometricProb_mul_exp_le ht (by nlinarith), ← one_add_mul,
          div_mul_cancel_right₀ ht.ne']
    _ ≤ _ := by grw [exp_add, inv_le, rounding_le]

namespace Subspace

variable {p : ℕ} {K ι : Type} [Field K] {m : ℕ}

variable [Fact p.Prime] [Fintype ι]

theorem expectedCard_far_from_mean_le {X D s : ℝ} (hX : 8 ≤ X) (hD : 15 * (m + 1) * p ^ m ≤ D)
    (hs : |s| = 1) (i : ι) :
    expectedCard (coordWeight p (m + 1) (1 : ι → ℕ)) ((m + 1) / (X * D))
      {a | D < s * (multidegree p a i - X * D)} ≤ ofReal (exp (-((m + 1) / (5 * X ^ 2)))) := by

  classical
  have p_pos := (Fact.out : p.Prime).pos
  have D_pos : 0 < D := hD.trans_lt' (by positivity)
  let β := (m + 1) / (X * D)
  let w (v : WittIndex ι (m + 1)) := p ^ (v.2 : ℕ) * β
  let τ := 1 / (15 * X)
  have w_le (v) : w v ≤ τ := by
    unfold w β τ
    grw [pow_le_pow_right₀ (mod_cast p_pos) v.2.is_le, ← hD]
    exact le_of_eq (by field)
  set T := {a : WittIndex ι (m + 1) →₀ ℕ | D < s * (multidegree p a i - X * D)}
  let δ := -s / (2 * X)
  let c (v : WittIndex ι (m + 1)) := if v.1 = i then δ else 0
  have abs_eq : |δ| = 1 / (2 * X) := by simp [δ, abs_div, hs, show 0 ≤ X by positivity]
  have le_c (v) : -(1 / 16) ≤ c v := by
    unfold c
    split_ifs
    · exact neg_le_of_abs_le (by grw [abs_eq, ← hX]; norm_num)
    · norm_num
  have mean_le (v) := tsum_geometricProb_mul_exp_le_exp (by positivity) (w_le v) (le_c v)

  have sum_le (a) (far : a ∈ T) : ∑ v, c v * w v * a v ≤ (m + 1) * δ - β / (2 * X) * D :=
    calc _ = δ * β * multidegree p a i := by
          simp [multidegree_apply, Fintype.sum_sigma, c, w, Finset.mul_sum, mul_comm,
            mul_left_comm, mul_assoc]
      _ = (m + 1) * δ - β / (2 * X) * (s * (multidegree p a i - X * D)) := by
          simp only [δ, β]
          field
      _ ≤ _ := by grw [← far.out]
  have sum_eq : ∑ v, (16 / 15 * c v ^ 2 - c v + |c v| * τ) =
      (m + 1) * (16 / 15 * δ ^ 2 - δ + |δ| * τ) := by
    rw [Fintype.sum_sigma, Finset.sum_comm]
    simp [c, mul_sub, mul_add, apply_ite abs, Finset.sum_add_distrib]
  calc _ = ∑' a : T, ∏ v, geometricProb (w v) (a.1 v) := by
        simp [expectedCard, gibbsProb, coordWeight, p_pos.ne', w, β]
    _ ≤ ofReal (exp ((m + 1) * δ - β / (2 * X) * D + (m + 1) * (16 / 15 * δ ^ 2 - δ + |δ| * τ))) :=
        sum_eq ▸ tsum_prod_le_exp mean_le sum_le
    _ = _ := by
        simp only [β, τ, ← sq_abs δ, abs_eq]
        congr 2
        field

variable {q X : ℕ} (par : AuxiliaryParameters (card ι) q X)

variable (p) in

def AuxiliaryParameters.IsBalanced (Q : JetRing K ι (par.lastCoord + 1)) : Prop :=
  ∀ α ∈ Q.support, ∀ i, (multidegree p α i : ℝ) ∈ Set.Icc
    ((1 - 2 / (X + 1)) * (par.degreeUnit * p ^ par.lastCoord) : ℝ)
    (par.degreeUnit * p ^ par.lastCoord)

theorem AuxiliaryParameters.exists_isBalanced {φ : Type} [Fintype φ] (hq : card φ ≤ q + 1)
    (A : φ → Matrix ι ι (WittVector p K)) :
    ∃ Q : JetRing K ι (par.lastCoord + 1), Q ≠ 0 ∧
      ∀ f, par.IsBalanced p (frameExpansion 0 (A f) Q) := by

  have p_pos := (Fact.out : p.Prime).pos
  have B_pos := par.degreeUnit_pos
  have hX := par.eight_le
  set B := par.degreeUnit
  set m := par.lastCoord
  let z : ℝ := (m + 1) / (5 * X ^ 2)
  let D : ℝ := B / (X + 1) * p ^ m
  let β := (m + 1) / (X * D)
  let ω := coordWeight p (m + 1) (1 : ι → ℕ)

  have le_D : 15 * (m + 1) * p ^ m ≤ D := by
    unfold D
    grw [← par.le_div]
    gcongr
    norm_num
  have side (i : ι) (s) (hs : |s| = 1) : CostLE ω β (fun Q : JetRing K _ _ ↦
      ∀ a ∈ Q.support, s * (multidegree p a i - X * D) ≤ D) (ofReal (exp (-z))) :=
    (costLE_notMem _).mono (by simp) (expectedCard_far_from_mean_le (mod_cast hX) le_D hs i)
  have tail (i : ι) : CostLE ω β (fun Q : JetRing K _ _ ↦
      ∀ a ∈ Q.support, |(multidegree p a i : ℝ) - X * D| ≤ D) (2 * ofReal (exp (-z))) :=
    ((side i 1 abs_one).and (side i (-1) (by simp))).mono (by grind) (two_mul _).ge

  have cost : CostLE ω β (fun Q ↦ ∀ f i, ∀ a ∈ (frameExpansion 0 (A f) Q).support,
      |(multidegree p a i : ℝ) - X * D| ≤ D) (∑' _ : φ, ∑' _ : ι, 2 * ofReal (exp (-z))) :=
    .allIndices fun f ↦ (CostLE.allIndices tail).comp (Φ := (frameExpansion 0 (A f)).toLinearMap)
      fun _ _ ↦ frameExpansion_mem_totalWeightLE

  have total : expectedCard ω β .univ = 1 := by
    have ne_zero (v) : ω v ≠ 0 := by simp [ω, coordWeight, p_pos.ne']
    rw [← tsum_gibbsProb ne_zero (β := β) (by positivity), ← Finsupp.equivFunOnFinite.tsum_eq,
      ← tsum_univ]
    rfl
  have lt : ∑' _ : φ, ∑' _ : ι, 2 * ofReal (exp (-z)) < 1 :=
    calc _ = ofReal (2 * (card φ * card ι) * exp (-z)) := by
          simp [ENNReal.ofReal_mul, mul_assoc, mul_left_comm]
      _ < 1 := by
          grw [ENNReal.ofReal_lt_one, exp_neg, mul_inv_lt_iff₀ (exp_pos _), one_mul, hq]
          simpa using par.lt_exp
  obtain ⟨Q, -, ne_zero, near⟩ :=
    cost.exists_ne_zero_of_lt_expectedCard (by positivity) (lt.trans_eq total.symm)
  refine ⟨Q, ne_zero, fun f a ha i ↦ ?_⟩

  have lower : (1 - 2 / (X + 1)) * (B * p ^ m) = X * D - D := by field
  have upper : B * p ^ m = X * D + D := by field
  rw [lower, upper]
  exact Set.mem_Icc_iff_abs_le.1 ((abs_sub_comm ..).trans_le (near f i a ha))

end Subspace
