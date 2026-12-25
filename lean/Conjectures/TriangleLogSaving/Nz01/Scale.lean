import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Based on NF01 by rainbowxxx, CGandGameEngineLearner/goldbach-proofs.
Modified for NZ01. The even exponent construction balances every residue. -/

noncomputable section
namespace Nz01Proof
open Finset Filter MeasureTheory Set
open scoped Classical

lemma quota_bound {X L D E F : ℝ} {A : ℕ} (hL : 1 ≤ L) (hD : 0 < D)
    (hD4 : D ^ 4 ≤ L)
    (hX : (10 : ℝ)^11 * L ^ 12 ≤ Real.sqrt X)
    (_hE : 0 < E) (hF : 0 < F) (hFE : F ≤ 2 * D * E)
    (hF7 : F ≤ L ^ 7) (hA : E / D ^ 3 ≤ A) :
    let u := ⌊X / (10^11 * L * F)⌋₊
    ((200000 * (2 * u) : ℕ) : ℝ) ≤ 1 / 32000 * X / (L * F) ∧
    (1 : ℝ) / 10^12 * (X / L^2) ≤ 5 * ((u * A : ℕ) : ℝ) := by
  intro u
  have lp : 0 < L := by linarith only [hL]
  have hs : 2 ≤ Real.sqrt X := by linarith only [hX, one_le_pow₀ hL (n := 12)]
  have xp : 0 < X := Real.sqrt_pos.mp (by linarith only [hs])
  have hLF : 10^11 * L * F ≤ Real.sqrt X := calc
    _ ≤ 10^11 * L * L^7 := by gcongr
    _ = 10^11 * L^8 := by ring
    _ ≤ 10^11 * L^12 := by gcongr; norm_num
    _ ≤ Real.sqrt X := hX
  have hge : 2 ≤ X / (10^11 * L * F) := by
    rw [le_div_iff₀ (by positivity)]
    calc 2 * (10^11 * L * F) ≤ Real.sqrt X * Real.sqrt X := by gcongr
         _ = X := Real.mul_self_sqrt xp.le
  have hfl : (u : ℝ) ≤ X / (10^11 * L * F) := Nat.floor_le (by positivity)
  have hfu : X / (10^11 * L * F) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · push_cast
    have heq : X / (10^11 * L * F) = 1 / 10^11 * (X / (L * F)) := by ring
    rw [heq] at hfl
    rw [mul_div_assoc]
    linarith only [hfl, Nat.cast_nonneg (α := ℝ) u]
  · have h0 : X / (10^11 * L * F) ≤ 2 * (u : ℝ) := by linarith only [hfu, hge]
    have h1 : X ≤ 2 * (u : ℝ) * (10^11 * L * F) := (div_le_iff₀ (by positivity)).mp h0
    have h2 : E ≤ A * D ^ 3 := (div_le_iff₀ (by positivity)).mp hA
    have h3 : F ≤ 2 * (A : ℝ) * L := calc
      F ≤ 2 * D * E := hFE
      _ ≤ 2 * D * (A * D ^ 3) := by gcongr
      _ = 2 * (A : ℝ) * D ^ 4 := by ring
      _ ≤ 2 * (A : ℝ) * L := by gcongr
    have h4 : X ≤ 2 * (u : ℝ) * (10^11 * L * (2 * A * L)) :=
      h1.trans (by gcongr)
    rw [Nat.cast_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [h4, xp]

lemma two_pow_even_mod_three (j : ℕ) : 2 ^ (2 * j) % 3 = 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    norm_num

lemma different {p X : ℕ} (hp : 2 < p) : X % p ≠ (X + 2) % p := by
  intro e
  have hdvd := (Nat.modEq_iff_dvd' (show X ≤ X + 2 by omega)).mp e
  have h : p ∣ 2 := by simpa using hdvd
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) h)

end Nz01Proof
