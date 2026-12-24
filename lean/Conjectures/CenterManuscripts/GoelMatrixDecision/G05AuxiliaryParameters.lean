import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/AuxiliaryParameters.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open WittJet

namespace Subspace

abbrev widthBound (N f : ℕ) : ℕ := 5 * (f + 1) * N ^ 2

def heightThreshold (N q X f : ℕ) : ℕ :=
  2 ^ (2 ^ 48 * widthBound N f * X ^ 4 * (max ((q + 1) * N) X).size ^ 3)

theorem heightThreshold_mono {N M q r X f : ℕ} (le : N ≤ M) (hq : q ≤ r) :
    heightThreshold N q X f ≤ heightThreshold M r X f := by
  unfold heightThreshold widthBound
  grw [Nat.size_le_size (max_le_max_right X (by grw [le, hq])), le]

structure AuxiliaryParameters (N q X : ℕ) where

  lastCoord : ℕ
  eight_le : 8 ≤ X

  lt_exp : 2 * ((q + 1) * N) < Real.exp ((lastCoord + 1) / (5 * X ^ 2))

namespace AuxiliaryParameters

variable {N q X : ℕ} (par : AuxiliaryParameters N q X)

def degreeUnit : ℕ := 64 * ((X + 1) * (q + 1) * (N + 1) * (par.lastCoord + 1))

def clearingExponent : ℕ := (par.degreeUnit + par.lastCoord) * par.degreeUnit

def chartSize : ℕ := par.degreeUnit ^ (par.lastCoord + 4)

abbrev chartDegree : ℕ := par.chartSize ^ 2

theorem degreeUnit_pos : 0 < par.degreeUnit := by lia [degreeUnit]

theorem le_div : 64 * (par.lastCoord + 1) ≤ (par.degreeUnit / (X + 1) : ℝ) := by
  rw [le_div_iff₀' (by positivity)]
  exact mod_cast by lia [degreeUnit]

theorem pow_le_chartSize {i : ℕ} (hi : i ≤ 3) : par.degreeUnit ^ i ≤ par.chartSize :=
  Nat.pow_le_pow_right par.degreeUnit_pos (by omega)

theorem degreeUnit_le_chartSize : par.degreeUnit ≤ par.chartSize :=
  Nat.le_self_pow (by omega) _

theorem exists_chartSize_pow_le (two_le : 2 ≤ N) (eight_le : 8 ≤ X) (q f : ℕ) :
    ∃ par : AuxiliaryParameters N q X,
      par.chartSize ^ (2 ^ 40 * widthBound N f * (par.lastCoord + 1)) ≤
        heightThreshold N q X f := by

  unfold heightThreshold
  set z := (max ((q + 1) * N) X).size
  obtain ⟨lt_two_pow, X_lt⟩ : (q + 1) * N < 2 ^ z ∧ X < 2 ^ z := max_lt_iff.1 (Nat.lt_size_self _)
  have three_le : 3 ≤ z := (Nat.pow_le_pow_iff_right one_lt_two).1 (eight_le.trans X_lt.le)
  obtain ⟨m, hm⟩ : ∃ m, 5 * X ^ 2 * z = m + 1 := Nat.exists_eq_add_one.2 (by positivity)
  let par : AuxiliaryParameters N q X :=
    { lastCoord := m, eight_le

      lt_exp := calc
        (2 * ((q + 1) * N) : ℝ) < 2 ^ (z + 1) := mod_cast by lia
        _ ≤ Real.exp z := Real.le_exp_of_log_le <| by
            grw [Real.log_pow, Real.log_two_lt_d9, Nat.cast_succ]
            linarith [show (3 : ℝ) ≤ z from mod_cast three_le]
        _ = Real.exp ((m + 1) / (5 * X ^ 2)) :=
            congrArg _ (eq_div_of_mul_eq (by positivity) (mod_cast by lia)) }

  have B_le : par.degreeUnit ≤ (2 ^ z) ^ 9 := by
    have z_lt := z.lt_two_pow_self
    set Z := 2 ^ z
    calc par.degreeUnit = 8 * 8 * 5 * z * (q + 1) * (N + 1) * X * X * (X + 1) := by
          rw [degreeUnit, ← hm]
          ring
      _ ≤ Z * Z * Z * Z * Z * Z * Z * Z * Z := by gcongr <;> nlinarith
      _ = Z ^ 9 := by ring

  have le_depth : 9 * (m + 4) ≤ 10 * (m + 1) := by nlinarith [Nat.pow_le_pow_left eight_le 2]
  have Y_le : par.chartSize ≤ 2 ^ (z * (10 * (m + 1))) := by
    grw [chartSize, B_le, ← pow_mul, ← pow_mul, ← le_depth]
  refine ⟨par, ?_⟩
  set a := widthBound N f
  calc _ ≤ 2 ^ (z * (10 * (m + 1)) * (2 ^ 40 * a * (m + 1))) := by grw [Y_le, ← pow_mul]
    _ = 2 ^ (250 * 2 ^ 40 * a * X ^ 4 * z ^ 3) := by
        rw [← hm]
        exact congrArg _ (by ring)
    _ ≤ 2 ^ (2 ^ 48 * a * X ^ 4 * z ^ 3) := by grw [show 250 * 2 ^ 40 ≤ 2 ^ 48 by norm_num]

theorem eliminationDegree_add_mul_le :
    2 * (eliminationDegree (par.lastCoord + 1) (N * par.degreeUnit + 1) + 1) +
      N * par.degreeUnit * (1 + (N + 1) * ((par.lastCoord + 1) * (2 * N + 1))) ≤
        par.chartDegree := by

  set κ := eliminationDegree (par.lastCoord + 1) (N * par.degreeUnit + 1)
  set m := par.lastCoord
  set B := par.degreeUnit
  have lt_κ : N * B < κ := le_eliminationDegree m.succ_pos _
  have le_B : 64 * ((N + 1) * (m + 1)) ≤ B := by lia [degreeUnit]
  have base_le : (m + 1) * (N * B + 1) + 2 ≤ B ^ 2 := by lia [Nat.mul_le_mul_right B le_B]
  have κ_le : κ ≤ (B ^ 2) ^ (m + 3) := Nat.pow_le_pow_left base_le _
  set r := 1 + (N + 1) * ((m + 1) * (2 * N + 1))
  have r_le : 4 + r ≤ B ^ 2 := by lia [Nat.pow_le_pow_left le_B 2]
  calc 2 * (κ + 1) + N * B * r ≤ κ * (4 + r) := by
        grw [lt_κ]
        lia
    _ ≤ (B ^ 2) ^ (m + 3) * B ^ 2 := by grw [κ_le, r_le]
    _ = (B ^ (m + 4)) ^ 2 := by ring

theorem mul_clearingExponent_le : N * par.clearingExponent ≤ par.chartSize :=
  let B := par.degreeUnit
  calc N * ((B + par.lastCoord) * B) ≤ N * ((B + B) * B) := by
        gcongr
        lia [degreeUnit]
    _ = 2 * N * B ^ 2 := by ring
    _ ≤ B * B ^ 2 := Nat.mul_le_mul_right _ (by lia [degreeUnit])
    _ ≤ par.chartSize := (pow_succ' ..).ge.trans (par.pow_le_chartSize le_rfl)

noncomputable def lightCutoff (L γ J : ℝ) : ℝ :=
  let B : ℝ := par.degreeUnit
  let δ : ℝ := 1 / (X + 1)
  B * (L - γ) + γ + 2 * δ * N * B * J

theorem add_lightCutoff_le {V L γ J : ℝ} (hJ : 0 ≤ J) (V_le : V ≤ 2 * J) (γ_le : γ ≤ 2 * J)
    (volume : (2 * N + 1 / 8) * J ≤ (X + 1) * (γ - V - L)) :
    (par.degreeUnit + par.lastCoord) * V + par.lightCutoff L γ J ≤ -4 * J := by

  let m := par.lastCoord
  let D : ℝ := par.degreeUnit / (X + 1)
  have le_D : 64 * (m + 1) ≤ D := par.le_div
  calc _ = D * (2 * N * J - (X + 1) * (γ - V - L)) + m * V + γ := by
        unfold D lightCutoff
        field
    _ ≤ D * (2 * N * J - (2 * N + 1 / 8) * J) + m * (2 * J) + 2 * J := by gcongr
    _ = (2 * m + 2 - D / 8) * J := by ring
    _ ≤ -4 * J := by nlinarith only [le_D, hJ, m.cast_nonneg (α := ℝ)]

end AuxiliaryParameters

theorem mul_le_heightThreshold {N X : ℕ} (two_le : 2 ≤ N) (eight_le : 8 ≤ X) (q f : ℕ) :
    q * X * (64 * (N + q)) ≤ heightThreshold N q X f := by
  obtain ⟨par, le⟩ := AuxiliaryParameters.exists_chartSize_pow_le two_le eight_le q f

  let B := 64 * ((X + 1) * (q + 1) * (N + 1) * (par.lastCoord + 1))
  calc _ ≤ B * B := Nat.mul_le_mul (by lia) (by lia)
    _ = par.degreeUnit ^ 2 := (sq B).symm
    _ ≤ par.chartSize := par.pow_le_chartSize (by omega)
    _ ≤ par.chartSize ^ _ := Nat.le_self_pow (by positivity) _
    _ ≤ _ := le

end Subspace
