import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part009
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

def fogVBc := 1 / u.L ^ (1/10 : ℝ)

def widthVBc (s : ℝ) := s * u.L^2000

def blurVBc := 1 / u.P ^ (44 * A)

def rowsVBc : ℕ := Conjectures.Bsd.ShaAvArenaV2.upDy (u.P ^ (45 * A))

set_option maxRecDepth 8192 in
lemma rows_boundsVBc :
    u.P ^ (45 * A) ≤ rowsVBc u ∧ (rowsVBc u : ℝ) ≤ 2 * u.P ^ (45 * A) := by
  exact upDy_facts (one_le_pow₀ u.P0Bc)

set_option maxRecDepth 8192 in
lemma rows_dyadicVBc : ∃ k : ℕ, rowsVBc u = 2^k := (Conjectures.Bsd.ShaAvArenaV2.upDySpec _).2.1

set_option maxRecDepth 8192 in
instance avBc016Line39 : NeZero (rowsVBc u) := ⟨by
  obtain ⟨k,hk⟩ := rows_dyadicVBc u
  rw [hk]
  positivity⟩

def cellsVBc : ℕ := Conjectures.Bsd.ShaAvArenaV2.upDy (rowsVBc u * u.L ^ 70)

set_option maxRecDepth 8192 in
lemma cells_boundsVBc :
    rowsVBc u * u.L ^ 70 ≤ cellsVBc u ∧ (cellsVBc u : ℝ) ≤ 2 * (rowsVBc u * u.L ^ 70) := by
  exact upDy_facts (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast NeZero.one_le (n := rowsVBc u)) (one_le_pow₀ u.L0Bc))

set_option maxRecDepth 8192 in
lemma rows_leVBc : rowsVBc u ≤ cellsVBc u := by
  apply (Nat.cast_le (α := ℝ)).mp
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ u.L0Bc)).trans (cells_boundsVBc u).1

set_option maxRecDepth 8192 in
instance avBc016Line58 : NeZero (cellsVBc u) := ⟨(lt_of_lt_of_le (NeZero.pos (rowsVBc u)) (rows_leVBc u)).ne'⟩

def seedGridVBc : ℕ := Conjectures.Bsd.ShaAvArenaV2.upDy (u.RBc * u.L ^ 5000)

set_option maxRecDepth 8192 in
lemma seedGrid_boundsVBc :
    u.RBc * u.L ^ 5000 ≤ seedGridVBc u ∧ (seedGridVBc u : ℝ) ≤ 2 * (u.RBc * u.L ^ 5000) := by
  exact upDy_facts (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast u.R_boundsBc.2.2) (one_le_pow₀ u.L0Bc))

set_option maxRecDepth 8192 in
lemma seedGrid_dyadicVBc : ∃ k : ℕ, seedGridVBc u = 2^k := (Conjectures.Bsd.ShaAvArenaV2.upDySpec _).2.1

set_option maxRecDepth 8192 in
instance avBc016Line72 : NeZero (seedGridVBc u) := ⟨by
  obtain ⟨k,hk⟩ := seedGrid_dyadicVBc u
  rw [hk]
  positivity⟩

set_option maxRecDepth 8192 in
private lemma dyadic_dvd {m n : ℕ} (hm : ∃ k : ℕ, m = 2^k) (hn : ∃ k : ℕ, n = 2^k)
    (h : m ≤ n) : m ∣ n := by
  obtain ⟨_,rfl⟩ := hm; obtain ⟨_,rfl⟩ := hn
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h)

set_option maxRecDepth 8192 in
lemma seedGrid_dvdVBc : seedGridVBc u ∣ u.D :=
  dyadic_dvd (seedGrid_dyadicVBc u) ⟨_,u.D_dyadicBc⟩ (by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [u.D_realBc]
    refine (seedGrid_boundsVBc u).2.trans ?_
    have hr : (u.RBc : ℝ) ≤ u.P := le_trans (b := u.X)
      (by change (u.RBc : ℝ) ≤ u.r; exact_mod_cast u.R_boundsBc.2.1) u.XPBc
    calc
      2 * ((u.RBc:ℝ) * u.L ^ 5000) ≤ 2 * (u.P * u.P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hr (u.LpowPBc (by norm_num))
          (pow_nonneg u.L_posBc.le _) u.P_posBc.le) (by norm_num)
      _ ≤ u.P ^ B := by rw [← pow_two]; exact u.coefPBc (by decide) (by norm_num))

set_option maxRecDepth 8192 in
lemma dvd_seedGridVBc : u.RBc ∣ seedGridVBc u :=
  dyadic_dvd ⟨_,u.R_eqBc⟩ (seedGrid_dyadicVBc u) (by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ u.L0Bc)).trans (seedGrid_boundsVBc u).1)

set_option maxRecDepth 8192 in
lemma bins_dvdVBc : u.RBc ∣ u.D := (dvd_seedGridVBc u).trans (seedGrid_dvdVBc u)

def seedScaleVBc (s : ℝ) := s / u.L ^ 1003

def seedErrVBc := 1 / u.L ^ (1/3 : ℝ)

def seedBitsVBc : ℕ := u.strideBc * u.t

set_option maxRecDepth 8192 in
lemma seedBits_specVBc : u.D ≤ 2 ^ seedBitsVBc u := u.D_dyadicBc.le

def torFluxVBc := 1 / u.L ^ 30

def torRadiusVBc (b : ℝ) := 1 / ((u.RBc:ℝ) * b * u.L ^ 400)

def fluxVBc := 1 / u.P ^ (160 * A)

def radiusVBc := 1 / u.P ^ (2000 * A)

def LocFitsVBc (w : ℝ) (d : ℕ) (a R : ℝ) : Prop :=
  d < u.D ∧ 0 ≤ w ∧ u.L ^ 2000 / d ≤ R ∧
    10*w ≤ a * u.L ^ 3500


end OAI.NumberTheory.RFS.Arch
end
end
