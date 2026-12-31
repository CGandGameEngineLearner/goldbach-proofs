import Conjectures.Bsd.ShaFinitenessNumberField.Part009
-- SPDX-License-Identifier: Apache-2.0

-- Rows
section
/- SPDX-License-Identifier: Apache-2.0
Adapted for the verified standard scale and grid from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/ShaAV/SF/Arch/Params.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
namespace OAI.NumberTheory.RFS.Arch
set_option maxRecDepth 8192 in
private lemma upDy_facts {x : ℝ} (h : 1 ≤ x) :
    x ≤ Conjectures.Bsd.ShaAvArenaV2.upDy x ∧ (Conjectures.Bsd.ShaAvArenaV2.upDy x : ℝ) ≤ 2 * x := by
  simpa [Conjectures.Bsd.ShaAvArenaV2.upDy, max_eq_right h] using (Conjectures.Bsd.ShaAvArenaV2.upDySpec x).2.2

variable (u : ParamV)

def fogV := 1 / u.L ^ (1/10 : ℝ)

def widthV (s : ℝ) := s * u.L^2000

def blurV := 1 / u.P ^ (44 * A)

def rowsV : ℕ := Conjectures.Bsd.ShaAvArenaV2.upDy (u.P ^ (45 * A))

set_option maxRecDepth 8192 in
lemma rows_boundsV :
    u.P ^ (45 * A) ≤ rowsV u ∧ (rowsV u : ℝ) ≤ 2 * u.P ^ (45 * A) := by
  exact upDy_facts (one_le_pow₀ u.P0)

set_option maxRecDepth 8192 in
lemma rows_dyadicV : ∃ k : ℕ, rowsV u = 2^k := (Conjectures.Bsd.ShaAvArenaV2.upDySpec _).2.1

set_option maxRecDepth 8192 in
instance : NeZero (rowsV u) := ⟨by
  obtain ⟨k,hk⟩ := rows_dyadicV u
  rw [hk]
  positivity⟩

def cellsV : ℕ := Conjectures.Bsd.ShaAvArenaV2.upDy (rowsV u * u.L ^ 70)

set_option maxRecDepth 8192 in
lemma cells_boundsV :
    rowsV u * u.L ^ 70 ≤ cellsV u ∧ (cellsV u : ℝ) ≤ 2 * (rowsV u * u.L ^ 70) := by
  exact upDy_facts (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast NeZero.one_le (n := rowsV u)) (one_le_pow₀ u.L0))

set_option maxRecDepth 8192 in
lemma rows_leV : rowsV u ≤ cellsV u := by
  apply (Nat.cast_le (α := ℝ)).mp
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ u.L0)).trans (cells_boundsV u).1

set_option maxRecDepth 8192 in
instance : NeZero (cellsV u) := ⟨(lt_of_lt_of_le (NeZero.pos (rowsV u)) (rows_leV u)).ne'⟩

def seedGridV : ℕ := Conjectures.Bsd.ShaAvArenaV2.upDy (u.R * u.L ^ 5000)

set_option maxRecDepth 8192 in
lemma seedGrid_boundsV :
    u.R * u.L ^ 5000 ≤ seedGridV u ∧ (seedGridV u : ℝ) ≤ 2 * (u.R * u.L ^ 5000) := by
  exact upDy_facts (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast u.R_bounds.2.2) (one_le_pow₀ u.L0))

set_option maxRecDepth 8192 in
lemma seedGrid_dyadicV : ∃ k : ℕ, seedGridV u = 2^k := (Conjectures.Bsd.ShaAvArenaV2.upDySpec _).2.1

set_option maxRecDepth 8192 in
instance : NeZero (seedGridV u) := ⟨by
  obtain ⟨k,hk⟩ := seedGrid_dyadicV u
  rw [hk]
  positivity⟩

set_option maxRecDepth 8192 in
private lemma dyadic_dvd {m n : ℕ} (hm : ∃ k : ℕ, m = 2^k) (hn : ∃ k : ℕ, n = 2^k)
    (h : m ≤ n) : m ∣ n := by
  obtain ⟨_,rfl⟩ := hm; obtain ⟨_,rfl⟩ := hn
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h)

set_option maxRecDepth 8192 in
lemma seedGrid_dvdV : seedGridV u ∣ u.D :=
  dyadic_dvd (seedGrid_dyadicV u) ⟨_,u.D_dyadic⟩ (by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [u.D_real]
    refine (seedGrid_boundsV u).2.trans ?_
    have hr : (u.R : ℝ) ≤ u.P := le_trans (b := u.X)
      (by change (u.R : ℝ) ≤ u.r; exact_mod_cast u.R_bounds.2.1) u.XP
    calc
      2 * ((u.R:ℝ) * u.L ^ 5000) ≤ 2 * (u.P * u.P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hr (u.LpowP (by norm_num))
          (pow_nonneg u.L_pos.le _) u.P_pos.le) (by norm_num)
      _ ≤ u.P ^ B := by rw [← pow_two]; exact u.coefP (by decide) (by norm_num))

set_option maxRecDepth 8192 in
lemma dvd_seedGridV : u.R ∣ seedGridV u :=
  dyadic_dvd ⟨_,u.R_eq⟩ (seedGrid_dyadicV u) (by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ u.L0)).trans (seedGrid_boundsV u).1)

set_option maxRecDepth 8192 in
lemma bins_dvdV : u.R ∣ u.D := (dvd_seedGridV u).trans (seedGrid_dvdV u)

def seedScaleV (s : ℝ) := s / u.L ^ 1003

def seedErrV := 1 / u.L ^ (1/3 : ℝ)

def seedBitsV : ℕ := u.stride * u.t

set_option maxRecDepth 8192 in
lemma seedBits_specV : u.D ≤ 2 ^ seedBitsV u := u.D_dyadic.le

def torFluxV := 1 / u.L ^ 30

def torRadiusV (b : ℝ) := 1 / ((u.R:ℝ) * b * u.L ^ 400)

def fluxV := 1 / u.P ^ (160 * A)

def radiusV := 1 / u.P ^ (2000 * A)

def LocFitsV (w : ℝ) (d : ℕ) (a R : ℝ) : Prop :=
  d < u.D ∧ 0 ≤ w ∧ u.L ^ 2000 / d ≤ R ∧
    10*w ≤ a * u.L ^ 3500


end OAI.NumberTheory.RFS.Arch
end
end
