import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic
import Conjectures.Collatz.BasinUnitDensity.Density08

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Renewal.Lemma77PascalGaussian
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

def lemma77FairBinomialMass (N k : ℕ) : ℝ :=
  (Nat.choose N k : ℝ) * (1 / 2 : ℝ) ^ N

def lemma77CentralFairBinomialMass (m : ℕ) : ℝ :=
  lemma77FairBinomialMass (2 * m) m

theorem lemma77FairBinomialMass_nonneg (N k : ℕ) :
    0 ≤ lemma77FairBinomialMass N k := by
  unfold lemma77FairBinomialMass
  positivity

theorem lemma77FairBinomialMass_succ_right (N k : ℕ) :
    lemma77FairBinomialMass N (k + 1) =
      ((N - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) *
        lemma77FairBinomialMass N k := by
  have h := congrArg (fun x : ℕ => (x : ℝ))
    (Nat.choose_succ_right_eq N k)
  push_cast at h
  simp only [lemma77FairBinomialMass]
  field_simp
  simpa [Nat.cast_add, mul_comm] using h

theorem lemma77CentralFairBinomialMass_nonneg (m : ℕ) :
    0 ≤ lemma77CentralFairBinomialMass m := by
  exact lemma77FairBinomialMass_nonneg _ _

theorem lemma77CentralFairBinomialMass_succ (m : ℕ) :
    lemma77CentralFairBinomialMass (m + 1) =
      ((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ) *
        lemma77CentralFairBinomialMass m := by
  have h := congrArg (fun x : ℕ => (x : ℝ))
    (Nat.succ_mul_centralBinom_succ m)
  push_cast at h
  simp only [Nat.centralBinom] at h
  have htwo : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [htwo] at h
  unfold lemma77CentralFairBinomialMass lemma77FairBinomialMass
  push_cast
  rw [htwo, pow_add]
  norm_num
  field_simp
  nlinarith

theorem lemma77CentralFairBinomialMass_square_bound (m : ℕ) :
    (((2 * m + 1 : ℕ) : ℝ) *
      lemma77CentralFairBinomialMass m ^ 2) ≤ 1 := by
  induction m with
  | zero =>
      norm_num [lemma77CentralFairBinomialMass, lemma77FairBinomialMass]
  | succ m ih =>
      rw [show m + 1 = m + 1 by rfl,
        lemma77CentralFairBinomialMass_succ]
      push_cast
      have hden : 0 < (2 : ℝ) * m + 2 := by positivity
      have hden_sq : 0 < ((2 : ℝ) * m + 2) ^ 2 := sq_pos_of_pos hden
      have hfrac :
          ((2 : ℝ) * m + 3) *
              (((2 : ℝ) * m + 1) / ((2 : ℝ) * m + 2)) ^ 2 ≤
            (2 : ℝ) * m + 1 := by
        rw [div_pow, ← mul_div_assoc]
        apply (div_le_iff₀ hden_sq).2
        nlinarith
      calc
        ((2 : ℝ) * (m + 1) + 1) *
              ((((2 : ℝ) * m + 1) / ((2 : ℝ) * m + 2)) *
                lemma77CentralFairBinomialMass m) ^ 2 =
            (((2 : ℝ) * m + 3) *
              (((2 : ℝ) * m + 1) / ((2 : ℝ) * m + 2)) ^ 2) *
                lemma77CentralFairBinomialMass m ^ 2 := by ring
        _ ≤ ((2 : ℝ) * m + 1) *
              lemma77CentralFairBinomialMass m ^ 2 := by
          gcongr
        _ ≤ 1 := by simpa using ih

theorem lemma77CentralFairBinomialMass_le_rpow (m : ℕ) :
    lemma77CentralFairBinomialMass m ≤
      (((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let A : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  have hsqrtpos : 0 < Real.sqrt A := Real.sqrt_pos.2 hApos
  have hsq :
      (lemma77CentralFairBinomialMass m * Real.sqrt A) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hApos.le]
    simpa [A, mul_comm] using
      lemma77CentralFairBinomialMass_square_bound m
  have hprod_nonneg :
      0 ≤ lemma77CentralFairBinomialMass m * Real.sqrt A :=
    mul_nonneg (lemma77CentralFairBinomialMass_nonneg m)
      (Real.sqrt_nonneg A)
  have hprod :
      lemma77CentralFairBinomialMass m * Real.sqrt A ≤ 1 := by
    nlinarith
  have hdiv :
      lemma77CentralFairBinomialMass m ≤ 1 / Real.sqrt A :=
    (le_div_iff₀ hsqrtpos).2 (by simpa [mul_comm] using hprod)
  rw [Real.rpow_neg hApos.le, ← Real.sqrt_eq_rpow]
  simpa [A, one_div] using hdiv

theorem lemma77FairBinomialMass_even_le_central (m k : ℕ) :
    lemma77FairBinomialMass (2 * m) k ≤
      lemma77CentralFairBinomialMass m := by
  simp only [lemma77CentralFairBinomialMass, lemma77FairBinomialMass]
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast Nat.choose_le_centralBinom k m
  · positivity

theorem lemma77FairBinomialMass_odd_mode (m : ℕ) :
    lemma77FairBinomialMass (2 * m + 1) (m + 1) =
      lemma77CentralFairBinomialMass (m + 1) := by
  have hchoose :
      Nat.choose (2 * m + 2) (m + 1) =
        2 * Nat.choose (2 * m + 1) (m + 1) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega,
      Nat.choose_succ_succ']
    rw [← Nat.choose_symm_half m]
    omega
  have h := congrArg (fun x : ℕ => (x : ℝ)) hchoose
  push_cast at h
  have htwo : 2 * (m + 1) = 2 * m + 2 := by omega
  have hpow :
      (1 / 2 : ℝ) ^ (2 * m + 2) =
        (1 / 2 : ℝ) ^ (2 * m + 1) * (1 / 2 : ℝ) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
  simp only [lemma77CentralFairBinomialMass, lemma77FairBinomialMass]
  rw [htwo, hpow, h]
  ring

theorem lemma77FairBinomialMass_odd_le_central (m k : ℕ) :
    lemma77FairBinomialMass (2 * m + 1) k ≤
      lemma77CentralFairBinomialMass (m + 1) := by
  calc
    lemma77FairBinomialMass (2 * m + 1) k ≤
        lemma77FairBinomialMass (2 * m + 1) m := by
      simp only [lemma77FairBinomialMass]
      apply mul_le_mul_of_nonneg_right
      · have h := Nat.choose_le_middle k (2 * m + 1)
        have hhalf : (2 * m + 1) / 2 = m := by omega
        simpa [hhalf] using h
      · positivity
    _ = lemma77FairBinomialMass (2 * m + 1) (m + 1) := by
      simp only [lemma77FairBinomialMass]
      rw [Nat.choose_symm_half]
    _ = lemma77CentralFairBinomialMass (m + 1) :=
      lemma77FairBinomialMass_odd_mode m

theorem lemma77FairBinomialMass_le_rpow (N k : ℕ) :
    lemma77FairBinomialMass N k ≤
      (((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rcases Nat.even_or_odd' N with ⟨m, hN | hN⟩
  · subst N
    exact (lemma77FairBinomialMass_even_le_central m k).trans
      (lemma77CentralFairBinomialMass_le_rpow m)
  · subst N
    calc
      lemma77FairBinomialMass (2 * m + 1) k ≤
          lemma77CentralFairBinomialMass (m + 1) :=
        lemma77FairBinomialMass_odd_le_central m k
      _ ≤ (((2 * (m + 1) + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
        lemma77CentralFairBinomialMass_le_rpow (m + 1)
      _ ≤ (((2 * m + 1 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
        apply Real.rpow_le_rpow_of_nonpos
        · positivity
        · exact_mod_cast (show 2 * m + 1 + 1 ≤ 2 * (m + 1) + 1 by omega)
        · norm_num

theorem lemma77FairBinomialMass_even_step_factor_le_exp
    (m r : ℕ) (hm : 0 < m) (hr : r < m) :
    ((m - r : ℕ) : ℝ) / ((m + r + 1 : ℕ) : ℝ) ≤
      Real.exp
        (-(((2 * r + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ))) := by
  have hratio :
      ((m - r : ℕ) : ℝ) / ((m + r + 1 : ℕ) : ℝ) =
        1 - (((2 * r + 1 : ℕ) : ℝ) /
          ((m + r + 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega : r ≤ m)]
    push_cast
    field_simp
    ring
  rw [hratio]
  calc
    1 - (((2 * r + 1 : ℕ) : ℝ) /
          ((m + r + 1 : ℕ) : ℝ)) ≤
        Real.exp
          (-(((2 * r + 1 : ℕ) : ℝ) /
            ((m + r + 1 : ℕ) : ℝ))) :=
      Real.one_sub_le_exp_neg _
    _ ≤ Real.exp
        (-(((2 * r + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ))) := by
      apply Real.exp_monotone
      have hnum : 0 ≤ ((2 * r + 1 : ℕ) : ℝ) := by positivity
      have hden_le :
          ((m + r + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        exact_mod_cast (show m + r + 1 ≤ 2 * m by omega)
      have hdiv := div_le_div_of_nonneg_left hnum (by positivity) hden_le
      linarith

theorem lemma77FairBinomialMass_odd_step_factor_le_exp
    (m r : ℕ) (hr : r < m) :
    ((m - r : ℕ) : ℝ) / ((m + r + 2 : ℕ) : ℝ) ≤
      Real.exp
        (-(((2 * r + 2 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) := by
  have hratio :
      ((m - r : ℕ) : ℝ) / ((m + r + 2 : ℕ) : ℝ) =
        1 - (((2 * r + 2 : ℕ) : ℝ) /
          ((m + r + 2 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega : r ≤ m)]
    push_cast
    field_simp
    ring
  rw [hratio]
  calc
    1 - (((2 * r + 2 : ℕ) : ℝ) /
          ((m + r + 2 : ℕ) : ℝ)) ≤
        Real.exp
          (-(((2 * r + 2 : ℕ) : ℝ) /
            ((m + r + 2 : ℕ) : ℝ))) :=
      Real.one_sub_le_exp_neg _
    _ ≤ Real.exp
        (-(((2 * r + 2 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) := by
      apply Real.exp_monotone
      have hnum : 0 ≤ ((2 * r + 2 : ℕ) : ℝ) := by positivity
      have hden_le :
          ((m + r + 2 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show m + r + 2 ≤ 2 * m + 1 by omega)
      have hdiv := div_le_div_of_nonneg_left hnum (by positivity) hden_le
      linarith

theorem lemma77FairBinomialMass_even_right_tail
    (m r : ℕ) (hm : 0 < m) (hr : r ≤ m) :
    lemma77FairBinomialMass (2 * m) (m + r) ≤
      lemma77CentralFairBinomialMass m *
        Real.exp (-((r : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ))) := by
  induction r with
  | zero =>
      simp [lemma77CentralFairBinomialMass]
  | succ r ih =>
      have hrm : r < m := by omega
      have hsub : 2 * m - (m + r) = m - r := by omega
      have hindex : m + (r + 1) = (m + r) + 1 := by omega
      rw [hindex, lemma77FairBinomialMass_succ_right, hsub]
      have hstep :=
        lemma77FairBinomialMass_even_step_factor_le_exp m r hm hrm
      calc
        ((m - r : ℕ) : ℝ) / ((m + r + 1 : ℕ) : ℝ) *
              lemma77FairBinomialMass (2 * m) (m + r) ≤
            ((m - r : ℕ) : ℝ) / ((m + r + 1 : ℕ) : ℝ) *
              (lemma77CentralFairBinomialMass m *
                Real.exp (-((r : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left (ih (by omega))
          positivity
        _ ≤ Real.exp
              (-(((2 * r + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ))) *
              (lemma77CentralFairBinomialMass m *
                Real.exp (-((r : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ)))) := by
          apply mul_le_mul_of_nonneg_right hstep
          exact mul_nonneg (lemma77CentralFairBinomialMass_nonneg m)
            (Real.exp_nonneg _)
        _ = lemma77CentralFairBinomialMass m *
              Real.exp
                (-(((r + 1 : ℕ) : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ))) := by
          calc
            _ = lemma77CentralFairBinomialMass m *
                  (Real.exp
                    (-(((2 * r + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ))) *
                    Real.exp
                      (-((r : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ)))) := by ring
            _ = lemma77CentralFairBinomialMass m *
                  Real.exp
                    (-(((r + 1 : ℕ) : ℝ) ^ 2 /
                      ((2 * m : ℕ) : ℝ))) := by
              rw [← Real.exp_add]
              congr 2
              field_simp
              push_cast
              ring

theorem lemma77FairBinomialMass_odd_right_tail
    (m r : ℕ) (hr : r ≤ m) :
    lemma77FairBinomialMass (2 * m + 1) (m + 1 + r) ≤
      lemma77CentralFairBinomialMass (m + 1) *
        Real.exp
          (-((r : ℝ) * ((r : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ))) := by
  induction r with
  | zero =>
      simpa using (lemma77FairBinomialMass_odd_mode m).le
  | succ r ih =>
      have hrm : r < m := by omega
      have hsub : 2 * m + 1 - (m + 1 + r) = m - r := by omega
      have hindex : m + 1 + (r + 1) = (m + 1 + r) + 1 := by omega
      rw [hindex, lemma77FairBinomialMass_succ_right, hsub]
      have hstep := lemma77FairBinomialMass_odd_step_factor_le_exp m r hrm
      calc
        ((m - r : ℕ) : ℝ) / ((m + 1 + r + 1 : ℕ) : ℝ) *
              lemma77FairBinomialMass (2 * m + 1) (m + 1 + r) ≤
            ((m - r : ℕ) : ℝ) / ((m + r + 2 : ℕ) : ℝ) *
              (lemma77CentralFairBinomialMass (m + 1) *
                Real.exp
                  (-((r : ℝ) * ((r : ℝ) + 1) /
                    ((2 * m + 1 : ℕ) : ℝ)))) := by
          rw [show m + 1 + r + 1 = m + r + 2 by omega]
          apply mul_le_mul_of_nonneg_left (ih (by omega))
          positivity
        _ ≤ Real.exp
              (-(((2 * r + 2 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) *
              (lemma77CentralFairBinomialMass (m + 1) *
                Real.exp
                  (-((r : ℝ) * ((r : ℝ) + 1) /
                    ((2 * m + 1 : ℕ) : ℝ)))) := by
          apply mul_le_mul_of_nonneg_right hstep
          exact mul_nonneg (lemma77CentralFairBinomialMass_nonneg (m + 1))
            (Real.exp_nonneg _)
        _ = lemma77CentralFairBinomialMass (m + 1) *
              Real.exp
                (-((((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1)) /
                  ((2 * m + 1 : ℕ) : ℝ))) := by
          calc
            _ = lemma77CentralFairBinomialMass (m + 1) *
                  (Real.exp
                    (-(((2 * r + 2 : ℕ) : ℝ) /
                      ((2 * m + 1 : ℕ) : ℝ))) *
                    Real.exp
                      (-((r : ℝ) * ((r : ℝ) + 1) /
                        ((2 * m + 1 : ℕ) : ℝ)))) := by ring
            _ = lemma77CentralFairBinomialMass (m + 1) *
                  Real.exp
                    (-((((r + 1 : ℕ) : ℝ) *
                        (((r + 1 : ℕ) : ℝ) + 1)) /
                      ((2 * m + 1 : ℕ) : ℝ))) := by
              rw [← Real.exp_add]
              congr 2
              field_simp
              push_cast
              ring

theorem lemma77FairBinomialMass_even_left_eq_right
    (m r : ℕ) (hr : r ≤ m) :
    lemma77FairBinomialMass (2 * m) (m - r) =
      lemma77FairBinomialMass (2 * m) (m + r) := by
  simp only [lemma77FairBinomialMass]
  rw [Nat.choose_symm_of_eq_add
    (show 2 * m = (m - r) + (m + r) by omega)]

theorem lemma77FairBinomialMass_even_left_tail
    (m r : ℕ) (hm : 0 < m) (hr : r ≤ m) :
    lemma77FairBinomialMass (2 * m) (m - r) ≤
      lemma77CentralFairBinomialMass m *
        Real.exp (-((r : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ))) := by
  rw [lemma77FairBinomialMass_even_left_eq_right m r hr]
  exact lemma77FairBinomialMass_even_right_tail m r hm hr

theorem lemma77FairBinomialMass_odd_left_eq_right
    (m r : ℕ) (hr : r ≤ m) :
    lemma77FairBinomialMass (2 * m + 1) (m - r) =
      lemma77FairBinomialMass (2 * m + 1) (m + 1 + r) := by
  simp only [lemma77FairBinomialMass]
  rw [Nat.choose_symm_of_eq_add
    (show 2 * m + 1 = (m - r) + (m + 1 + r) by omega)]

theorem lemma77FairBinomialMass_odd_left_tail
    (m r : ℕ) (hr : r ≤ m) :
    lemma77FairBinomialMass (2 * m + 1) (m - r) ≤
      lemma77CentralFairBinomialMass (m + 1) *
        Real.exp
          (-((r : ℝ) * ((r : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ))) := by
  rw [lemma77FairBinomialMass_odd_left_eq_right m r hr]
  exact lemma77FairBinomialMass_odd_right_tail m r hr

theorem lemma77FairBinomialMass_even_centered_gaussian
    (m k : ℕ) (hm : 0 < m) (hk : k ≤ 2 * m) :
    lemma77FairBinomialMass (2 * m) k ≤
      (((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.exp
          (1 / (4 * ((2 * m : ℕ) : ℝ)) -
            (((k : ℝ) - ((2 * m : ℕ) : ℝ) / 2) ^ 2 /
              ((2 * m : ℕ) : ℝ))) := by
  rcases le_total k m with hkm | hmk
  · let r := m - k
    have hrm : r ≤ m := by
      dsimp [r]
      omega
    have hkindex : m - r = k := by
      dsimp [r]
      omega
    have hcenter :
        ((k : ℝ) - ((2 * m : ℕ) : ℝ) / 2) ^ 2 = (r : ℝ) ^ 2 := by
      dsimp [r]
      rw [Nat.cast_sub hkm]
      push_cast
      ring
    calc
      lemma77FairBinomialMass (2 * m) k =
          lemma77FairBinomialMass (2 * m) (m - r) := by rw [hkindex]
      _ ≤ lemma77CentralFairBinomialMass m *
            Real.exp (-((r : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ))) :=
        lemma77FairBinomialMass_even_left_tail m r hm hrm
      _ ≤ (((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.exp (-((r : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (lemma77CentralFairBinomialMass_le_rpow m) (Real.exp_nonneg _)
      _ ≤ (((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.exp
              (1 / (4 * ((2 * m : ℕ) : ℝ)) -
                (((k : ℝ) - ((2 * m : ℕ) : ℝ) / 2) ^ 2 /
                  ((2 * m : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left
        · apply Real.exp_monotone
          rw [hcenter]
          have hcorr :
              0 ≤ (1 / (4 * ((2 * m : ℕ) : ℝ)) : ℝ) := by positivity
          linarith
        · positivity
  · let r := k - m
    have hrm : r ≤ m := by
      dsimp [r]
      omega
    have hkindex : m + r = k := by
      dsimp [r]
      omega
    have hcenter :
        ((k : ℝ) - ((2 * m : ℕ) : ℝ) / 2) ^ 2 = (r : ℝ) ^ 2 := by
      dsimp [r]
      rw [Nat.cast_sub hmk]
      push_cast
      ring
    calc
      lemma77FairBinomialMass (2 * m) k =
          lemma77FairBinomialMass (2 * m) (m + r) := by rw [hkindex]
      _ ≤ lemma77CentralFairBinomialMass m *
            Real.exp (-((r : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ))) :=
        lemma77FairBinomialMass_even_right_tail m r hm hrm
      _ ≤ (((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.exp (-((r : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (lemma77CentralFairBinomialMass_le_rpow m) (Real.exp_nonneg _)
      _ ≤ (((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.exp
              (1 / (4 * ((2 * m : ℕ) : ℝ)) -
                (((k : ℝ) - ((2 * m : ℕ) : ℝ) / 2) ^ 2 /
                  ((2 * m : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left
        · apply Real.exp_monotone
          rw [hcenter]
          have hcorr :
              0 ≤ (1 / (4 * ((2 * m : ℕ) : ℝ)) : ℝ) := by positivity
          linarith
        · positivity

theorem lemma77FairBinomialMass_odd_centered_gaussian
    (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    lemma77FairBinomialMass (2 * m + 1) k ≤
      (((2 * m + 1 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.exp
          (1 / (4 * ((2 * m + 1 : ℕ) : ℝ)) -
            (((k : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) ^ 2 /
              ((2 * m + 1 : ℕ) : ℝ))) := by
  have hmode :
      lemma77CentralFairBinomialMass (m + 1) ≤
        (((2 * m + 1 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [← lemma77FairBinomialMass_odd_mode m]
    exact lemma77FairBinomialMass_le_rpow (2 * m + 1) (m + 1)
  by_cases hleft : k ≤ m
  · have htail := lemma77FairBinomialMass_odd_left_tail m (m - k) (by omega)
    rw [show m - (m - k) = k by omega] at htail
    have hexp :
        -(((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) /
            ((2 * m + 1 : ℕ) : ℝ)) =
          1 / (4 * ((2 * m + 1 : ℕ) : ℝ)) -
            (((k : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) ^ 2 /
              ((2 * m + 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hleft]
      push_cast
      field_simp
      ring
    exact htail.trans <| by
      calc
        _ ≤ (((2 * m + 1 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
              Real.exp
                (-(((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) /
                  ((2 * m + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hmode (Real.exp_nonneg _)
        _ = _ := by rw [hexp]
  · have hright : m + 1 ≤ k := by omega
    have htail :=
      lemma77FairBinomialMass_odd_right_tail m (k - (m + 1)) (by omega)
    rw [show m + 1 + (k - (m + 1)) = k by omega] at htail
    have hexp :
        -(((k - (m + 1) : ℕ) : ℝ) *
            (((k - (m + 1) : ℕ) : ℝ) + 1) /
            ((2 * m + 1 : ℕ) : ℝ)) =
          1 / (4 * ((2 * m + 1 : ℕ) : ℝ)) -
            (((k : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) ^ 2 /
              ((2 * m + 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hright]
      push_cast
      field_simp
      ring
    exact htail.trans <| by
      calc
        _ ≤ (((2 * m + 1 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
              Real.exp
                (-(((k - (m + 1) : ℕ) : ℝ) *
                  (((k - (m + 1) : ℕ) : ℝ) + 1) /
                  ((2 * m + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hmode (Real.exp_nonneg _)
        _ = _ := by rw [hexp]

theorem lemma77FairBinomialMass_centered_gaussian
    (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    lemma77FairBinomialMass N k ≤
      (((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.exp
          (1 / (4 * (N : ℝ)) -
            (((k : ℝ) - (N : ℝ) / 2) ^ 2 / (N : ℝ))) := by
  rcases Nat.even_or_odd' N with ⟨m, hN | hN⟩
  · subst N
    exact lemma77FairBinomialMass_even_centered_gaussian m k (by omega) hk
  · subst N
    exact lemma77FairBinomialMass_odd_centered_gaussian m k hk

theorem lemma77HeightPotentialMass_eq_eighth_fairBinomialMass_of_support
    (start : TaoSection7RenewalPoint) {j s : ℕ}
    (hj : 2 ≤ j) (hs : 2 * j + 1 ≤ s) :
    lemma77HeightPotentialMass start (j : ℤ) s =
      (1 / 8 : ℝ) * lemma77FairBinomialMass (s - 4) (2 * j - 3) := by
  rw [lemma77HeightPotentialMass_eq_choose_of_support start hj hs]
  simp only [lemma77FairBinomialMass]
  have hexp : s - 1 = (s - 4) + 3 := by omega
  rw [hexp, pow_add]
  norm_num
  ring

theorem lemma77Pascal_prefactor_shift (N : ℕ) (hN : 0 < N) :
    (((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      2 * (((N + 5 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let A : ℝ := ((N + 1 : ℕ) : ℝ)
  let B : ℝ := ((N + 5 : ℕ) : ℝ)
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.2 hApos
  have hsqrtB : 0 < Real.sqrt B := Real.sqrt_pos.2 hBpos
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : Real.sqrt B ≤ 2 * Real.sqrt A := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt hApos.le]
      dsimp [A, B]
      push_cast
      nlinarith
  have hquot : Real.sqrt B / Real.sqrt A ≤ 2 :=
    (div_le_iff₀ hsqrtA).2 (by simpa [mul_comm] using hsq)
  rw [Real.rpow_neg hApos.le, ← Real.sqrt_eq_rpow,
    Real.rpow_neg hBpos.le, ← Real.sqrt_eq_rpow]
  apply (le_div_iff₀ hsqrtB).2
  simpa [div_eq_mul_inv, mul_comm] using! hquot

theorem lemma77Pascal_exponent_transfer (N : ℕ) (hN : 0 < N) (x : ℝ) :
    1 / (4 * (N : ℝ)) - (2 * x - 1) ^ 2 / (N : ℝ) ≤
      1 / 3 - x ^ 2 / ((N + 5 : ℕ) : ℝ) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let R : ℝ :=
    (7 * (N : ℝ) + 20) / (4 * (N : ℝ) * (3 * (N : ℝ) + 20))
  let C : ℝ :=
    (3 * (N : ℝ) + 20) / ((N : ℝ) * ((N + 5 : ℕ) : ℝ))
  let a : ℝ :=
    2 * ((N + 5 : ℕ) : ℝ) / (3 * (N : ℝ) + 20)
  have hid :
      1 / (4 * (N : ℝ)) - (2 * x - 1) ^ 2 / (N : ℝ) +
          x ^ 2 / ((N + 5 : ℕ) : ℝ) =
        R - C * (x - a) ^ 2 := by
    dsimp [R, C, a]
    push_cast
    field_simp
    ring
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hR : R ≤ 1 / 3 := by
    dsimp [R]
    apply (div_le_iff₀
      (by positivity : 0 < 4 * (N : ℝ) * (3 * (N : ℝ) + 20))).2
    nlinarith
  calc
    1 / (4 * (N : ℝ)) - (2 * x - 1) ^ 2 / (N : ℝ) =
        (1 / (4 * (N : ℝ)) - (2 * x - 1) ^ 2 / (N : ℝ) +
          x ^ 2 / ((N + 5 : ℕ) : ℝ)) -
            x ^ 2 / ((N + 5 : ℕ) : ℝ) := by ring
    _ = (R - C * (x - a) ^ 2) - x ^ 2 / ((N + 5 : ℕ) : ℝ) := by
      rw [hid]
    _ ≤ R - x ^ 2 / ((N + 5 : ℕ) : ℝ) :=
      sub_le_sub_right (sub_le_self R (mul_nonneg hC (sq_nonneg _))) _
    _ ≤ 1 / 3 - x ^ 2 / ((N + 5 : ℕ) : ℝ) :=
      sub_le_sub_right hR _

theorem lemma77_exp_one_third_le_three_halves :
    Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval
    (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem lemma77HeightPotentialMass_le_three_eighths_gaussian_of_support
    (start : TaoSection7RenewalPoint) {j s : ℕ}
    (hj : 2 ≤ j) (hs : 2 * j + 1 ≤ s) :
    lemma77HeightPotentialMass start (j : ℤ) s ≤
      (3 / 8 : ℝ) * (((s + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.exp
          (-(((j : ℝ) - (s : ℝ) / 4) ^ 2 /
            ((s + 1 : ℕ) : ℝ))) := by
  let N := s - 4
  let k := 2 * j - 3
  let x : ℝ := (j : ℝ) - (s : ℝ) / 4
  have hN : 0 < N := by
    dsimp [N]
    omega
  have hk : k ≤ N := by
    dsimp [k, N]
    omega
  have hN5 : N + 5 = s + 1 := by
    dsimp [N]
    omega
  have hcenter : ((k : ℝ) - (N : ℝ) / 2) = 2 * x - 1 := by
    dsimp [k, N, x]
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * j),
      Nat.cast_sub (by omega : 4 ≤ s)]
    push_cast
    ring
  let prefN : ℝ := (((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
  let prefB : ℝ := (((N + 5 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
  let expN : ℝ :=
    Real.exp
      (1 / (4 * (N : ℝ)) -
        (((k : ℝ) - (N : ℝ) / 2) ^ 2 / (N : ℝ)))
  let expB : ℝ := Real.exp (-(x ^ 2 / ((N + 5 : ℕ) : ℝ)))
  have hp : lemma77FairBinomialMass N k ≤ prefN * expN :=
    lemma77FairBinomialMass_centered_gaussian N k hN hk
  have hpre : prefN ≤ 2 * prefB := lemma77Pascal_prefactor_shift N hN
  have hE :
      1 / (4 * (N : ℝ)) -
          (((k : ℝ) - (N : ℝ) / 2) ^ 2 / (N : ℝ)) ≤
        1 / 3 - x ^ 2 / ((N + 5 : ℕ) : ℝ) := by
    rw [hcenter]
    exact lemma77Pascal_exponent_transfer N hN x
  have hExp : expN ≤ (3 / 2 : ℝ) * expB := by
    dsimp [expN, expB]
    calc
      Real.exp
          (1 / (4 * (N : ℝ)) -
            (((k : ℝ) - (N : ℝ) / 2) ^ 2 / (N : ℝ))) ≤
          Real.exp (1 / 3 - x ^ 2 / ((N + 5 : ℕ) : ℝ)) :=
        Real.exp_monotone hE
      _ = Real.exp (1 / 3) *
            Real.exp (-(x ^ 2 / ((N + 5 : ℕ) : ℝ))) := by
        rw [show (1 / 3 : ℝ) - x ^ 2 / ((N + 5 : ℕ) : ℝ) =
          1 / 3 + (-(x ^ 2 / ((N + 5 : ℕ) : ℝ))) by ring,
          Real.exp_add]
      _ ≤ (3 / 2 : ℝ) *
            Real.exp (-(x ^ 2 / ((N + 5 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right lemma77_exp_one_third_le_three_halves
          (Real.exp_nonneg _)
  rw [lemma77HeightPotentialMass_eq_eighth_fairBinomialMass_of_support
    start hj hs]
  change (1 / 8 : ℝ) * lemma77FairBinomialMass N k ≤ _
  calc
    (1 / 8 : ℝ) * lemma77FairBinomialMass N k ≤
        (1 / 8 : ℝ) * (prefN * expN) :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ (1 / 8 : ℝ) * ((2 * prefB) * expN) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpre (by dsimp [expN]; positivity))
        (by norm_num)
    _ ≤ (1 / 8 : ℝ) * ((2 * prefB) * ((3 / 2 : ℝ) * expB)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hExp (by dsimp [prefB]; positivity))
        (by norm_num)
    _ = (3 / 8 : ℝ) * prefB * expB := by ring
    _ = (3 / 8 : ℝ) * (((s + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.exp
            (-(((j : ℝ) - (s : ℝ) / 4) ^ 2 /
              ((s + 1 : ℕ) : ℝ))) := by
      dsimp [prefB, expB, x]
      rw [hN5]

theorem lemma77ThreeEighthsGaussian_le_heightPotentialKernel_nat
    (j s : ℕ) :
    (3 / 8 : ℝ) * (((s + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.exp
            (-(((j : ℝ) - (s : ℝ) / 4) ^ 2 /
              ((s + 1 : ℕ) : ℝ))) ≤
      lemma77HeightPotentialKernel (1 / 2) 1 (j : ℤ) s := by
  let H : ℝ := (((s + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
  let x : ℝ := (j : ℝ) - (s : ℝ) / 4
  let Q : ℝ := Real.exp (-(x ^ 2 / ((s + 1 : ℕ) : ℝ)))
  let L : ℝ := Real.exp (-|x|)
  have hH : 0 ≤ H := by
    dsimp [H]
    exact Real.rpow_nonneg (by positivity) _
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact Real.exp_nonneg _
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.exp_nonneg _
  change (3 / 8 : ℝ) * H * Q ≤ _
  calc
    (3 / 8 : ℝ) * H * Q ≤ (1 / 2 : ℝ) * H * Q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2) hH) hQ
    _ ≤ (1 / 2 : ℝ) * H * (Q + L) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL)
        (mul_nonneg (by norm_num) hH)
    _ = lemma77HeightPotentialKernel (1 / 2) 1 (j : ℤ) s := by
      simp [lemma77HeightPotentialKernel, taoLemma22GaussianWeight,
        H, Q, L, x, Nat.cast_add, Nat.cast_one, add_comm]

theorem lemma77HeightPotentialMass_le_kernel_of_support
    (start : TaoSection7RenewalPoint) {j s : ℕ}
    (hj : 2 ≤ j) (hs : 2 * j + 1 ≤ s) :
    lemma77HeightPotentialMass start (j : ℤ) s ≤
      lemma77HeightPotentialKernel (1 / 2) 1 (j : ℤ) s :=
  (lemma77HeightPotentialMass_le_three_eighths_gaussian_of_support
      start hj hs).trans
    (lemma77ThreeEighthsGaussian_le_heightPotentialKernel_nat j s)

theorem lemma77HeightPotentialMass_one_three_le_kernel
    (start : TaoSection7RenewalPoint) :
    lemma77HeightPotentialMass start (1 : ℤ) 3 ≤
      lemma77HeightPotentialKernel (1 / 2) 1 (1 : ℤ) 3 := by
  have hpref : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)), ← Real.sqrt_eq_rpow]
    norm_num
  have hquad : (63 / 64 : ℝ) ≤ Real.exp (-(1 / 64 : ℝ)) := by
    have h := Real.one_sub_le_exp_neg (1 / 64 : ℝ)
    norm_num at h ⊢
    exact h
  have hlinear : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have h := Real.one_sub_le_exp_neg (1 / 4 : ℝ)
    norm_num at h ⊢
    exact h
  have hsum :
      (1 : ℝ) ≤
        Real.exp (-(1 / 64 : ℝ)) + Real.exp (-(1 / 4 : ℝ)) := by
    calc
      (1 : ℝ) ≤ 63 / 64 + 3 / 4 := by norm_num
      _ ≤ Real.exp (-(1 / 64 : ℝ)) + Real.exp (-(1 / 4 : ℝ)) := add_le_add hquad hlinear
  have hkernel :
      lemma77HeightPotentialKernel (1 / 2) 1 (1 : ℤ) 3 =
        (1 / 4 : ℝ) *
          (Real.exp (-(1 / 64 : ℝ)) + Real.exp (-(1 / 4 : ℝ))) := by
    unfold lemma77HeightPotentialKernel taoLemma22GaussianWeight
    norm_num [hpref]
  rw [lemma77HeightPotentialMass_one_three]
  calc
    (1 / 4 : ℝ) = (1 / 4 : ℝ) * 1 := by ring
    _ ≤ (1 / 4 : ℝ) *
          (Real.exp (-(1 / 64 : ℝ)) + Real.exp (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = lemma77HeightPotentialKernel (1 / 2) 1 (1 : ℤ) 3 := hkernel.symm

theorem lemma77HeightPotentialMass_le_oneHalf_one_nat
    (start : TaoSection7RenewalPoint) (j s : ℕ) :
    lemma77HeightPotentialMass start (j : ℤ) s ≤
      lemma77HeightPotentialKernel (1 / 2) 1 (j : ℤ) s := by
  have hpiece := lemma77HeightPotentialMass_eq_piecewise start j s
  by_cases h00 : j = 0 ∧ s = 0
  · rcases h00 with ⟨rfl, rfl⟩
    rw [ite_eq_left (show (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 by simp)] at hpiece
    rw [hpiece]
    norm_num [lemma77HeightPotentialKernel, taoLemma22GaussianWeight]
  · by_cases h13 : j = 1 ∧ s = 3
    · rcases h13 with ⟨rfl, rfl⟩
      exact lemma77HeightPotentialMass_one_three_le_kernel start
    · by_cases hsupp : 2 ≤ j ∧ 2 * j + 1 ≤ s
      · exact lemma77HeightPotentialMass_le_kernel_of_support
          start hsupp.1 hsupp.2
      · have hzero : lemma77HeightPotentialMass start (j : ℤ) s = 0 := by
          simp only [ite_eq_right h00, ite_eq_right h13, ite_eq_right hsupp] at hpiece
          exact hpiece
        rw [hzero]
        exact lemma77HeightPotentialKernel_nonneg (by norm_num) (j : ℤ) s

theorem lemma77HeightPotentialMass_le_oneHalf_one
    (start : TaoSection7RenewalPoint) (j : ℤ) (s : ℕ) :
    lemma77HeightPotentialMass start j s ≤
      lemma77HeightPotentialKernel (1 / 2) 1 j s := by
  by_cases hj : j < 0
  · calc
      lemma77HeightPotentialMass start j s = 0 :=
        lemma77HeightPotentialMass_eq_zero_of_j_neg start hj s
      _ ≤ lemma77HeightPotentialKernel (1 / 2) 1 j s :=
        lemma77HeightPotentialKernel_nonneg (by norm_num) j s
  · have hj_nonneg : 0 ≤ j := le_of_not_gt hj
    have hj_cast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj_nonneg
    simpa only [hj_cast] using
      lemma77HeightPotentialMass_le_oneHalf_one_nat start j.toNat s

theorem lemma77HeightPotentialInput_oneHalf_one :
    Lemma77HeightPotentialInput (1 / 2) 1 where
  constants := by norm_num
  height_potential := by
    intro start j s
    exact lemma77HeightPotentialMass_le_oneHalf_one start j s

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Outer736SourceAlgebra
section
namespace Erdos1135

namespace Tao

namespace TaoSection7Outer736

theorem nat_add_sub_one_le_mul {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a + b - 1 ≤ a * b := by
  have hnonneg : 0 ≤ (a - 1 : ℤ) * (b - 1 : ℤ) :=
    mul_nonneg (by omega) (by omega)
  have hidentity :
      (a : ℤ) * (b : ℤ) =
        (a : ℤ) + (b : ℤ) - 1 + (a - 1 : ℤ) * (b - 1 : ℤ) := by
    ring
  have hcast : ((a + b - 1 : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) - 1 := by
    omega
  have hleZ : ((a + b - 1 : ℕ) : ℤ) ≤ ((a * b : ℕ) : ℤ) := by
    rw [hcast]
    norm_num
    nlinarith
  omega

theorem nat_le_eight_mul_pnat_mul_outerGap
    (n : ℕ) (j : ℕ+) :
    n ≤ 8 * (j : ℕ) * max (n / 2 - (j : ℕ)) 1 := by
  have hjpos : 1 ≤ (j : ℕ) := j.2
  by_cases hj : (j : ℕ) < n / 2
  · have hgap_pos : 1 ≤ n / 2 - (j : ℕ) := by
      omega
    rw [max_eq_left hgap_pos]
    have hprod : n / 2 - 1 ≤ (j : ℕ) * (n / 2 - (j : ℕ)) := by
      have hsum :
          (j : ℕ) + (n / 2 - (j : ℕ)) - 1 ≤
            (j : ℕ) * (n / 2 - (j : ℕ)) :=
        nat_add_sub_one_le_mul hjpos hgap_pos
      omega
    have hn_gap : n ≤ 8 * (n / 2 - 1) := by
      omega
    have hmul :
        8 * (n / 2 - 1) ≤ 8 * ((j : ℕ) * (n / 2 - (j : ℕ))) :=
      Nat.mul_le_mul_left 8 hprod
    exact le_trans hn_gap (by simpa [Nat.mul_assoc] using hmul)
  · have hgap_zero : n / 2 - (j : ℕ) = 0 := by
      omega
    rw [hgap_zero]
    norm_num
    have hn_floor : n ≤ 2 * (n / 2) + 1 := by
      omega
    have hfloor_j : n / 2 ≤ (j : ℕ) := by
      omega
    omega

theorem gapInvPow_le_eightPow
    (A n : ℕ) (j : ℕ+) (hn : 0 < n) :
    (((max (n / 2 - (j : ℕ)) 1 : ℕ) : ℝ) ^ A)⁻¹ ≤
      ((8 : ℝ) ^ A) * (((j : ℕ) : ℝ) ^ A) * (((n : ℝ) ^ A)⁻¹) := by
  let M : ℕ := max (n / 2 - (j : ℕ)) 1
  have hMpos_nat : 0 < M := by
    dsimp [M]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast hn
  have hMR : (0 : ℝ) < M := by
    exact_mod_cast hMpos_nat
  have hcore_nat : n ≤ 8 * (j : ℕ) * M := by
    simpa [M] using nat_le_eight_mul_pnat_mul_outerGap n j
  have hcoreR : (n : ℝ) ≤ (8 : ℝ) * ((j : ℕ) : ℝ) * (M : ℝ) := by
    exact_mod_cast hcore_nat
  have hbase :
      (M : ℝ)⁻¹ ≤ (8 : ℝ) * ((j : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
    field_simp [hnR.ne', hMR.ne']
    nlinarith [hcoreR]
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hMR.le) hbase A
  simpa [M, inv_pow, mul_pow, mul_assoc, mul_left_comm, mul_comm] using hpow

theorem sourceAlgebra_to_jPolynomial
    {Q : TaoSection7RenewalPoint → ℝ} {C : ℝ} {A n : ℕ}
    (hn : 0 < n) (hC0 : 0 ≤ C)
    (hpoint : ∀ h : TaoSection7RenewalPoint,
      Q h ≤ C * ((((max (n / 2 - (h.j : ℕ)) 1 : ℕ) : ℝ) ^ A)⁻¹)) :
    ∀ h : TaoSection7RenewalPoint,
      Q h ≤
        (C * ((8 : ℝ) ^ A) * (((n : ℝ) ^ A)⁻¹)) *
          (((h.j : ℕ) : ℝ) ^ A) := by
  intro h
  have halg := gapInvPow_le_eightPow A n h.j hn
  calc
    Q h ≤ C * ((((max (n / 2 - (h.j : ℕ)) 1 : ℕ) : ℝ) ^ A)⁻¹) :=
      hpoint h
    _ ≤ C * (((8 : ℝ) ^ A) * (((h.j : ℕ) : ℝ) ^ A) *
          (((n : ℝ) ^ A)⁻¹)) :=
      mul_le_mul_of_nonneg_left halg hC0
    _ = (C * ((8 : ℝ) ^ A) * (((n : ℝ) ^ A)⁻¹)) *
          (((h.j : ℕ) : ℝ) ^ A) := by
      ring

end TaoSection7Outer736

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case1Scalar
section
open scoped BigOperators Topology

namespace Erdos1135

namespace Tao

noncomputable def taoSection7Geom4ExpMoment (t : ℝ) : ℝ :=
  ∑' r : ℕ+,
    (geom4PNat r).toReal * Real.exp (t * (r : ℕ))

theorem taoSection7Geom4ExpMoment_eq
    {t : ℝ} (ht : 3 * Real.exp t < 4) :
    taoSection7Geom4ExpMoment t =
      Real.exp t / (4 - 3 * Real.exp t) := by
  have hratio0 : 0 ≤ (3 / 4 : ℝ) * Real.exp t := by positivity
  have hratio1 : (3 / 4 : ℝ) * Real.exp t < 1 := by nlinarith
  unfold taoSection7Geom4ExpMoment
  calc
    (∑' r : ℕ+,
      (geom4PNat r).toReal * Real.exp (t * (r : ℕ))) =
        ∑' n : ℕ,
          (geom4PNat (Equiv.pnatEquivNat.symm n)).toReal *
            Real.exp (t * ((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ)) := by
          exact (Equiv.pnatEquivNat.symm.tsum_eq _).symm
    _ = ∑' n : ℕ,
        (Real.exp t / 4) * (((3 / 4 : ℝ) * Real.exp t) ^ n) := by
          apply tsum_congr
          intro n
          rw [Equiv.pnatEquivNat_symm_apply]
          have hmass :
              (geom4PNat n.succPNat).toReal =
                (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
            simpa using geom4PNat_apply_nat_succ_toReal n
          have hcoe : ((n.succPNat : ℕ+) : ℕ) = n + 1 := by rfl
          rw [hmass, hcoe]
          rw [show t * (n + 1 : ℕ) = t + (n : ℝ) * t by
                push_cast
                ring,
            Real.exp_add, Real.exp_nat_mul]
          ring
    _ = (Real.exp t / 4) *
        ∑' n : ℕ, (((3 / 4 : ℝ) * Real.exp t) ^ n) := by
          rw [tsum_mul_left]
    _ = (Real.exp t / 4) *
        (1 - (3 / 4 : ℝ) * Real.exp t)⁻¹ := by
          rw [tsum_geometric_of_lt_one hratio0 hratio1]
    _ = Real.exp t / (4 - 3 * Real.exp t) := by
          have hden : 4 - 3 * Real.exp t ≠ 0 := by nlinarith
          field_simp

theorem summable_geom4PNat_mul_exp
    {t : ℝ} (ht : 3 * Real.exp t < 4) :
    Summable fun r : ℕ+ =>
      (geom4PNat r).toReal * Real.exp (t * (r : ℕ)) := by
  have hratio0 : 0 ≤ (3 / 4 : ℝ) * Real.exp t := by positivity
  have hratio1 : (3 / 4 : ℝ) * Real.exp t < 1 := by nlinarith
  apply (Equiv.pnatEquivNat.symm.summable_iff).mp
  have hs : Summable fun n : ℕ =>
      (Real.exp t / 4) * (((3 / 4 : ℝ) * Real.exp t) ^ n) :=
    (summable_geometric_of_norm_lt_one
      (show ‖(3 / 4 : ℝ) * Real.exp t‖ < 1 by
        rw [Real.norm_of_nonneg hratio0]
        exact hratio1)).mul_left _
  apply hs.congr
  intro n
  rw [Function.comp_apply, Equiv.pnatEquivNat_symm_apply]
  have hmass :
      (geom4PNat n.succPNat).toReal =
        (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
    simpa using geom4PNat_apply_nat_succ_toReal n
  have hcoe : ((n.succPNat : ℕ+) : ℕ) = n + 1 := by rfl
  rw [hmass, hcoe]
  rw [show t * (n + 1 : ℕ) = t + (n : ℝ) * t by
        push_cast
        ring,
    Real.exp_add, Real.exp_nat_mul]
  ring

noncomputable def taoSection7Case1Tau (delta : ℝ) : ℝ :=
  Real.log (4 / (3 + Real.exp (-delta)))

theorem taoSection7Case1Tau_exp {delta : ℝ} (_hdelta : 0 < delta) :
    Real.exp (taoSection7Case1Tau delta) =
      4 / (3 + Real.exp (-delta)) := by
  unfold taoSection7Case1Tau
  apply Real.exp_log
  positivity

theorem taoSection7Case1Tau_mgf_admissible
    {delta : ℝ} (hdelta : 0 < delta) :
    3 * Real.exp (taoSection7Case1Tau delta) < 4 := by
  rw [taoSection7Case1Tau_exp hdelta]
  have hden : 0 < 3 + Real.exp (-delta) := by positivity
  calc
    3 * (4 / (3 + Real.exp (-delta))) =
        12 / (3 + Real.exp (-delta)) := by ring
    _ < 4 := (div_lt_iff₀ hden).2 (by
      nlinarith [Real.exp_pos (-delta)])

theorem taoSection7Geom4ExpMoment_tau
    {delta : ℝ} (hdelta : 0 < delta) :
    taoSection7Geom4ExpMoment (taoSection7Case1Tau delta) =
      Real.exp delta := by
  have htau := taoSection7Case1Tau_exp hdelta
  have hmgf := taoSection7Case1Tau_mgf_admissible hdelta
  rw [taoSection7Geom4ExpMoment_eq hmgf, htau]
  rw [Real.exp_neg]
  have he : Real.exp delta ≠ 0 := ne_of_gt (Real.exp_pos delta)
  field_simp
  ring

noncomputable def taoSection7Case1InvPow (A m : ℕ) (r : ℕ+) : ℝ :=
  (((max (m - (r : ℕ)) 1 : ℕ) : ℝ)⁻¹) ^ A

noncomputable def taoSection7Case1Rate (A m : ℕ) : ℝ :=
  4 * (A : ℝ) * (1 + Real.log (m : ℝ)) / (m : ℝ)

private theorem one_sub_inv_le_exp_two_mul
    {x : ℝ} (hx : 0 ≤ x) (hxhalf : 2 * x ≤ 1) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hden : 0 < 1 - x := by linarith
  calc
    (1 - x)⁻¹ ≤ 1 + 2 * x := (inv_le_iff_one_le_mul₀ hden).2 (by
      nlinarith [mul_nonneg hx (by linarith : 0 ≤ 1 - 2 * x)])
    _ = 2 * x + 1 := by ring
    _ ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)

theorem taoSection7Case1InvPow_le_expEnvelope
    (A m : ℕ) (r : ℕ+) (hm : 2 ≤ m) :
    taoSection7Case1InvPow A m r ≤
      ((m : ℝ)⁻¹ ^ A) *
        Real.exp (taoSection7Case1Rate A m * (r : ℕ)) := by
  have hm0 : 0 < (m : ℝ) := by positivity
  have hm1 : 1 ≤ (m : ℝ) := by
    exact_mod_cast (show 1 ≤ m by omega)
  have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hr0 : 0 ≤ (r : ℝ) := by positivity
  by_cases hsmall : 2 * (r : ℕ) ≤ m
  · have hrm : (r : ℕ) < m := by omega
    have hsub : 1 ≤ m - (r : ℕ) := by omega
    have hx0 : 0 ≤ (r : ℝ) / (m : ℝ) := by positivity
    have hxhalf : 2 * ((r : ℝ) / (m : ℝ)) ≤ 1 := by
      rw [show 2 * ((r : ℝ) / (m : ℝ)) =
        (2 * (r : ℝ)) / (m : ℝ) by ring]
      rw [div_le_one hm0]
      exact_mod_cast hsmall
    have hratio :
        (((m - (r : ℕ) : ℕ) : ℝ)⁻¹) ≤
          (m : ℝ)⁻¹ * Real.exp (2 * ((r : ℝ) / (m : ℝ))) := by
      rw [Nat.cast_sub hrm.le]
      have hfactor :
          ((m : ℝ) - (r : ℝ))⁻¹ =
            (m : ℝ)⁻¹ * (1 - (r : ℝ) / (m : ℝ))⁻¹ := by
        field_simp
      rw [hfactor]
      gcongr
      exact one_sub_inv_le_exp_two_mul hx0 hxhalf
    unfold taoSection7Case1InvPow
    rw [max_eq_left hsub]
    calc
      (((m - (r : ℕ) : ℕ) : ℝ)⁻¹) ^ A ≤
          ((m : ℝ)⁻¹ *
            Real.exp (2 * ((r : ℝ) / (m : ℝ)))) ^ A :=
        pow_le_pow_left₀ (by positivity) hratio A
      _ = ((m : ℝ)⁻¹ ^ A) *
          Real.exp ((2 * (A : ℝ) / (m : ℝ)) * (r : ℝ)) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      _ ≤ ((m : ℝ)⁻¹ ^ A) *
          Real.exp (taoSection7Case1Rate A m * (r : ℕ)) := by
        gcongr
        unfold taoSection7Case1Rate
        have hA : 0 ≤ (A : ℝ) := by positivity
        rw [div_le_div_iff_of_pos_right hm0]
        nlinarith [mul_nonneg hA hlog0]
  · have hlarge : m < 2 * (r : ℕ) := by omega
    have hfactor : 1 ≤ 4 * (r : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm0]
      norm_num
      exact_mod_cast (show m ≤ 4 * (r : ℕ) by omega)
    have hexponent :
        (A : ℝ) * Real.log (m : ℝ) ≤
          taoSection7Case1Rate A m * (r : ℕ) := by
      calc
        (A : ℝ) * Real.log (m : ℝ) =
            ((A : ℝ) * Real.log (m : ℝ)) * 1 := by ring
        _ ≤ ((A : ℝ) * Real.log (m : ℝ)) *
            (4 * (r : ℝ) / (m : ℝ)) := by gcongr
        _ ≤ ((A : ℝ) * (1 + Real.log (m : ℝ))) *
            (4 * (r : ℝ) / (m : ℝ)) := by
          gcongr
          linarith
        _ = taoSection7Case1Rate A m * (r : ℕ) := by
          unfold taoSection7Case1Rate
          ring
    have hinvpow : taoSection7Case1InvPow A m r ≤ 1 := by
      unfold taoSection7Case1InvPow
      apply (pow_le_one₀ (by positivity) ?_)
      exact inv_le_one_of_one_le₀ (by
        exact_mod_cast (le_max_right (m - (r : ℕ)) 1))
    calc
      taoSection7Case1InvPow A m r ≤ 1 := hinvpow
      _ = ((m : ℝ)⁻¹ ^ A) *
          Real.exp ((A : ℝ) * Real.log (m : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hm0, ← mul_pow]
        field_simp
        simp
      _ ≤ ((m : ℝ)⁻¹ ^ A) *
          Real.exp (taoSection7Case1Rate A m * (r : ℕ)) := by
        gcongr

noncomputable def taoSection7Case1InvPowMoment (A m : ℕ) : ℝ :=
  ∑' r : ℕ+, (geom4PNat r).toReal * taoSection7Case1InvPow A m r

theorem taoSection7Case1InvPowMoment_le_of_rate
    (A m : ℕ) {delta : ℝ} (hm : 2 ≤ m) (hdelta : 0 < delta)
    (hrate : taoSection7Case1Rate A m ≤ taoSection7Case1Tau delta) :
    taoSection7Case1InvPowMoment A m ≤
      ((m : ℝ)⁻¹ ^ A) * Real.exp delta := by
  let c : ℝ := (m : ℝ)⁻¹ ^ A
  let tau : ℝ := taoSection7Case1Tau delta
  have hsExp : Summable fun r : ℕ+ =>
      (geom4PNat r).toReal * Real.exp (tau * (r : ℕ)) := by
    apply summable_geom4PNat_mul_exp
    exact taoSection7Case1Tau_mgf_admissible hdelta
  have hpoint : ∀ r : ℕ+,
      (geom4PNat r).toReal * taoSection7Case1InvPow A m r ≤
        (geom4PNat r).toReal * (c * Real.exp (tau * (r : ℕ))) := by
    intro r
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    calc
      taoSection7Case1InvPow A m r ≤
          c * Real.exp (taoSection7Case1Rate A m * (r : ℕ)) := by
        exact taoSection7Case1InvPow_le_expEnvelope A m r hm
      _ ≤ c * Real.exp (tau * (r : ℕ)) := by
        gcongr
  have hsUpper : Summable fun r : ℕ+ =>
      (geom4PNat r).toReal * (c * Real.exp (tau * (r : ℕ))) := by
    exact (hsExp.mul_left c).congr (fun r => by ring)
  have hsLower : Summable fun r : ℕ+ =>
      (geom4PNat r).toReal * taoSection7Case1InvPow A m r :=
    Summable.of_nonneg_of_le (fun r => by
      apply mul_nonneg ENNReal.toReal_nonneg
      unfold taoSection7Case1InvPow
      positivity) hpoint hsUpper
  unfold taoSection7Case1InvPowMoment
  calc
    (∑' r : ℕ+, (geom4PNat r).toReal * taoSection7Case1InvPow A m r) ≤
        ∑' r : ℕ+,
          (geom4PNat r).toReal * (c * Real.exp (tau * (r : ℕ))) :=
      hsLower.tsum_le_tsum hpoint hsUpper
    _ = c * taoSection7Geom4ExpMoment tau := by
      unfold taoSection7Geom4ExpMoment
      rw [← tsum_mul_left]
      apply tsum_congr
      intro r
      ring
    _ = ((m : ℝ)⁻¹ ^ A) * Real.exp delta := by
      dsimp [c, tau]
      rw [taoSection7Geom4ExpMoment_tau hdelta]

theorem taoSection7Case1Geom4Contraction_half_of_rate
    (A m : ℕ) {epsilon : ℝ} (hm : 2 ≤ m) (hepsilon : 0 < epsilon)
    (hrate : taoSection7Case1Rate A m ≤
      taoSection7Case1Tau (epsilon ^ 3 / 2)) :
    Real.exp (-(epsilon ^ 3)) * taoSection7Case1InvPowMoment A m ≤
      Real.exp (-(epsilon ^ 3 / 2)) * ((m : ℝ)⁻¹ ^ A) := by
  have hdelta : 0 < epsilon ^ 3 / 2 := by positivity
  have hmom := taoSection7Case1InvPowMoment_le_of_rate
    A m hm hdelta hrate
  calc
    Real.exp (-(epsilon ^ 3)) * taoSection7Case1InvPowMoment A m ≤
        Real.exp (-(epsilon ^ 3)) *
          (((m : ℝ)⁻¹ ^ A) * Real.exp (epsilon ^ 3 / 2)) := by
      gcongr
    _ = ((m : ℝ)⁻¹ ^ A) *
        (Real.exp (-(epsilon ^ 3)) * Real.exp (epsilon ^ 3 / 2)) := by ring
    _ = ((m : ℝ)⁻¹ ^ A) *
        Real.exp (-(epsilon ^ 3) + epsilon ^ 3 / 2) := by
      rw [Real.exp_add]
    _ = Real.exp (-(epsilon ^ 3 / 2)) * ((m : ℝ)⁻¹ ^ A) := by
      rw [show -(epsilon ^ 3) + epsilon ^ 3 / 2 =
        -(epsilon ^ 3 / 2) by ring]
      ring

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QmStatement
section
namespace Erdos1135

namespace Tao

abbrev TaoSection7Q := TaoSection7RenewalPoint → ℝ

def taoSection7QDistanceToCutoff
    (J : ℕ) (p : TaoSection7RenewalPoint) : ℕ :=
  max (J - (p.j : ℕ)) 1

def taoSection7QmTail
    (J m : ℕ) (p : TaoSection7RenewalPoint) : Prop :=
  J - m ≤ (p.j : ℕ)

def taoSection7QmBoundary
    (J m : ℕ) (p : TaoSection7RenewalPoint) : Prop :=
  (p.j : ℕ) + m = J

noncomputable def taoSection7QmWeightedValue
    (J A : ℕ) (Q : TaoSection7Q)
    (p : TaoSection7RenewalPoint) : ℝ :=
  (taoSection7QDistanceToCutoff J p : ℝ) ^ A * Q p

noncomputable def taoSection7QmValueSet
    (J A : ℕ) (Q : TaoSection7Q) (m : ℕ) : Set ℝ :=
  {x | ∃ p : TaoSection7RenewalPoint,
      taoSection7QmTail J m p ∧
        x = taoSection7QmWeightedValue J A Q p}

noncomputable def taoSection7SourceQm
    (J A : ℕ) (Q : TaoSection7Q) (m : ℕ) : ℝ :=
  sSup (taoSection7QmValueSet J A Q m)

noncomputable def taoSection7SourceActualQm
    (n J A m : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) : ℝ :=
  taoSection7SourceQm J A (taoSection7SourceActualQ n xi epsilon) m

noncomputable def taoSection7SourceActualQmAtCutoff
    (n A m : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) : ℝ :=
  taoSection7SourceActualQm n (n / 2) A m xi epsilon

theorem taoSection7QmValueSet_nonempty
    (J A : ℕ) (Q : TaoSection7Q) (m : ℕ) :
    (taoSection7QmValueSet J A Q m).Nonempty := by
  let p : TaoSection7RenewalPoint :=
    { j := ⟨J + 1, by omega⟩, l := 0 }
  refine ⟨taoSection7QmWeightedValue J A Q p, ?_⟩
  refine ⟨p, ?_, rfl⟩
  unfold taoSection7QmTail
  dsimp [p]
  omega

theorem taoSection7QmValueSet_mono
    {J A a b : ℕ} {Q : TaoSection7Q}
    (hab : a ≤ b) :
    taoSection7QmValueSet J A Q a ⊆
      taoSection7QmValueSet J A Q b := by
  rintro x ⟨p, hp, rfl⟩
  refine ⟨p, ?_, rfl⟩
  unfold taoSection7QmTail at *
  omega

theorem taoSection7QDistanceToCutoff_le_max
    {J m : ℕ} {p : TaoSection7RenewalPoint}
    (hp : taoSection7QmTail J m p) :
    taoSection7QDistanceToCutoff J p ≤ max m 1 := by
  unfold taoSection7QDistanceToCutoff taoSection7QmTail at *
  have hsub : J - (p.j : ℕ) ≤ m := by omega
  exact max_le (le_trans hsub (Nat.le_max_left m 1)) (Nat.le_max_right m 1)

theorem taoSection7QmWeightedValue_nonneg_of_nonneg
    {J A : ℕ} {Q : TaoSection7Q}
    (hQ : ∀ p : TaoSection7RenewalPoint, 0 ≤ Q p)
    (p : TaoSection7RenewalPoint) :
    0 ≤ taoSection7QmWeightedValue J A Q p := by
  unfold taoSection7QmWeightedValue
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) A) (hQ p)

theorem taoSection7QmWeightedValue_le_max_pow_of_bounded01
    {J A m : ℕ} {Q : TaoSection7Q}
    (hQ : TaoSection7QBounded01 Q)
    {p : TaoSection7RenewalPoint}
    (hp : taoSection7QmTail J m p) :
    taoSection7QmWeightedValue J A Q p ≤ ((max m 1 : ℕ) : ℝ) ^ A := by
  have hd := taoSection7QDistanceToCutoff_le_max
    (J := J) (m := m) (p := p) hp
  have hdReal :
      (taoSection7QDistanceToCutoff J p : ℝ) ≤ ((max m 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hd
  have hpow :
      (taoSection7QDistanceToCutoff J p : ℝ) ^ A ≤
        ((max m 1 : ℕ) : ℝ) ^ A :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdReal A
  have hweight0 : 0 ≤ (taoSection7QDistanceToCutoff J p : ℝ) ^ A :=
    pow_nonneg (Nat.cast_nonneg _) A
  unfold taoSection7QmWeightedValue
  calc
    (taoSection7QDistanceToCutoff J p : ℝ) ^ A * Q p
        ≤ (taoSection7QDistanceToCutoff J p : ℝ) ^ A * 1 := by
          exact mul_le_mul_of_nonneg_left (hQ p).2 hweight0
    _ = (taoSection7QDistanceToCutoff J p : ℝ) ^ A := by ring
    _ ≤ ((max m 1 : ℕ) : ℝ) ^ A := hpow

theorem taoSection7QmValueSet_bddAbove_of_bounded01
    {J A m : ℕ} {Q : TaoSection7Q}
    (hQ : TaoSection7QBounded01 Q) :
    BddAbove (taoSection7QmValueSet J A Q m) := by
  refine ⟨((max m 1 : ℕ) : ℝ) ^ A, ?_⟩
  intro x hx
  rcases hx with ⟨p, hp, rfl⟩
  exact taoSection7QmWeightedValue_le_max_pow_of_bounded01
    (J := J) (A := A) (m := m) (Q := Q) hQ hp

theorem taoSection7SourceQm_mono_of_le
    {J A a b : ℕ} {Q : TaoSection7Q}
    (hab : a ≤ b)
    (hbdd : BddAbove (taoSection7QmValueSet J A Q b)) :
    taoSection7SourceQm J A Q a ≤
      taoSection7SourceQm J A Q b := by
  unfold taoSection7SourceQm
  exact csSup_le_csSup hbdd
    (taoSection7QmValueSet_nonempty J A Q a)
    (taoSection7QmValueSet_mono hab)

theorem taoSection7SourceQm_nonneg_of_nonneg_bddAbove
    {J A m : ℕ} {Q : TaoSection7Q}
    (hQ : ∀ p : TaoSection7RenewalPoint, 0 ≤ Q p)
    (hbdd : BddAbove (taoSection7QmValueSet J A Q m)) :
    0 ≤ taoSection7SourceQm J A Q m := by
  unfold taoSection7SourceQm
  rcases taoSection7QmValueSet_nonempty J A Q m with ⟨x, hx⟩
  have hx_nonneg : 0 ≤ x := by
    rcases hx with ⟨p, _hp, rfl⟩
    exact taoSection7QmWeightedValue_nonneg_of_nonneg
      (J := J) (A := A) (Q := Q) hQ p
  exact le_trans hx_nonneg (le_csSup hbdd hx)

theorem taoSection7SourceActualQm_nonneg
    {n J A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    0 ≤ taoSection7SourceActualQm n J A m xi epsilon := by
  unfold taoSection7SourceActualQm
  exact taoSection7SourceQm_nonneg_of_nonneg_bddAbove
    (J := J) (A := A) (m := m)
    (Q := taoSection7SourceActualQ n xi epsilon)
    (fun p => taoSection7SourceActualQ_nonneg
      (n := n) (xi := xi) hepsilon p)
    (taoSection7QmValueSet_bddAbove_of_bounded01
      (J := J) (A := A) (m := m)
      (Q := taoSection7SourceActualQ n xi epsilon)
      (taoSection7SourceActualQ_bounded01
        (n := n) (xi := xi) hepsilon))

theorem taoSection7SourceActualQmAtCutoff_nonneg
    {n A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    0 ≤ taoSection7SourceActualQmAtCutoff n A m xi epsilon := by
  unfold taoSection7SourceActualQmAtCutoff
  exact taoSection7SourceActualQm_nonneg
    (J := n / 2) (A := A) (m := m) (xi := xi) hepsilon

theorem taoSection7SourceActualQmAtCutoff_mono_of_le
    {n A a b : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hab : a ≤ b) :
    taoSection7SourceActualQmAtCutoff n A a xi epsilon ≤
      taoSection7SourceActualQmAtCutoff n A b xi epsilon := by
  unfold taoSection7SourceActualQmAtCutoff taoSection7SourceActualQm
  exact taoSection7SourceQm_mono_of_le hab
    (taoSection7QmValueSet_bddAbove_of_bounded01
      (taoSection7SourceActualQ_bounded01
        (n := n) (xi := xi) hepsilon))

theorem taoSection7QmTail_split_prev_or_boundary
    {J m : ℕ} {p : TaoSection7RenewalPoint}
    (hm : 1 ≤ m)
    (hp : taoSection7QmTail J m p) :
    taoSection7QmTail J (m - 1) p ∨
      taoSection7QmBoundary J m p := by
  by_cases hprev : taoSection7QmTail J (m - 1) p
  · exact Or.inl hprev
  · right
    unfold taoSection7QmTail taoSection7QmBoundary at *
    omega

theorem taoSection7QDistanceToCutoff_eq_of_boundary
    {J m : ℕ} {p : TaoSection7RenewalPoint}
    (hm : 1 ≤ m) (hboundary : taoSection7QmBoundary J m p) :
    taoSection7QDistanceToCutoff J p = m := by
  unfold taoSection7QDistanceToCutoff taoSection7QmBoundary at *
  have hsub : J - (p.j : ℕ) = m := by omega
  rw [hsub]
  exact max_eq_left hm

theorem taoSection7Prop78Monotonicity_of_boundary741
    {J A m : ℕ} {Q : TaoSection7Q}
    (hm : 1 ≤ m)
    (hprev_bdd : BddAbove (taoSection7QmValueSet J A Q (m - 1)))
    (hboundary : ∀ p : TaoSection7RenewalPoint,
      taoSection7QmBoundary J m p →
        Q p ≤ ((m : ℝ) ^ A)⁻¹ *
          taoSection7SourceQm J A Q (m - 1)) :
    taoSection7SourceQm J A Q m ≤
      taoSection7SourceQm J A Q (m - 1) := by
  unfold taoSection7SourceQm
  refine csSup_le (taoSection7QmValueSet_nonempty J A Q m) ?_
  intro x hx
  rcases hx with ⟨p, hp, rfl⟩
  rcases taoSection7QmTail_split_prev_or_boundary (J := J) (m := m)
      (p := p) hm hp with hprev | hbd
  · exact le_csSup hprev_bdd ⟨p, hprev, rfl⟩
  · have hdist := taoSection7QDistanceToCutoff_eq_of_boundary
      (J := J) (m := m) (p := p) hm hbd
    have hpow_nonneg : 0 ≤ ((m : ℝ) ^ A) :=
      pow_nonneg (Nat.cast_nonneg m) A
    have hpow_ne : ((m : ℝ) ^ A) ≠ 0 := by
      exact ne_of_gt (pow_pos
        (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)) A)
    unfold taoSection7QmWeightedValue
    rw [hdist]
    calc
      (m : ℝ) ^ A * Q p
          ≤ (m : ℝ) ^ A *
              (((m : ℝ) ^ A)⁻¹ *
                sSup (taoSection7QmValueSet J A Q (m - 1))) := by
            exact mul_le_mul_of_nonneg_left (hboundary p hbd) hpow_nonneg
      _ = sSup (taoSection7QmValueSet J A Q (m - 1)) := by
            field_simp [hpow_ne]

theorem taoSection7SourceActualQm_monotonicity_of_boundary741
    {n J A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hm : 1 ≤ m)
    (hboundary : ∀ p : TaoSection7RenewalPoint,
      taoSection7QmBoundary J m p →
        taoSection7SourceActualQ n xi epsilon p ≤
          ((m : ℝ) ^ A)⁻¹ *
            taoSection7SourceActualQm n J A (m - 1) xi epsilon) :
    taoSection7SourceActualQm n J A m xi epsilon ≤
      taoSection7SourceActualQm n J A (m - 1) xi epsilon := by
  unfold taoSection7SourceActualQm
  exact taoSection7Prop78Monotonicity_of_boundary741
    (J := J) (A := A) (m := m)
    (Q := taoSection7SourceActualQ n xi epsilon)
    hm
    (taoSection7QmValueSet_bddAbove_of_bounded01
      (J := J) (A := A) (m := m - 1)
      (Q := taoSection7SourceActualQ n xi epsilon)
      (taoSection7SourceActualQ_bounded01
        (n := n) (xi := xi) hepsilon))
    hboundary

def taoSection7Prop78LowerThreshold : ℕ := 1

theorem taoSection7SourceProp78Monotonicity
    {n A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (hm_low : taoSection7Prop78LowerThreshold ≤ m)
    (hm_hi : m ≤ n / 2)
    (hboundary : ∀ p : TaoSection7RenewalPoint,
      taoSection7QmBoundary (n / 2) m p →
        taoSection7SourceActualQ n xi epsilon p ≤
          ((m : ℝ) ^ A)⁻¹ *
            taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon) :
    taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
      taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
  have hm : 1 ≤ m := by
    simpa [taoSection7Prop78LowerThreshold] using hm_low
  have _hm_hi : m ≤ n / 2 := hm_hi
  unfold taoSection7SourceActualQmAtCutoff at *
  exact taoSection7SourceActualQm_monotonicity_of_boundary741
    (n := n) (J := n / 2) (A := A) (m := m)
    (xi := xi) (epsilon := epsilon) hepsilon hm hboundary

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Outer736HoldExpectation
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped BigOperators

theorem taoSection7Geom4PNat_polynomial_moment_summable (A : ℕ) :
    Summable fun j : ℕ+ =>
      (geom4PNat j).toReal * (((j : ℕ) : ℝ) ^ A) := by
  apply (Equiv.pnatEquivNat.symm.summable_iff).mp
  have hbase :
      Summable fun n : ℕ =>
        ((n : ℝ) ^ A) * (3 / 4 : ℝ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one A (by norm_num)
  have hshift :
      Summable fun n : ℕ =>
        (((n + 1 : ℕ) : ℝ) ^ A) *
          (3 / 4 : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hbase
  refine (hshift.mul_left (1 / 3 : ℝ)).congr ?_
  intro n
  rw [Function.comp_apply, Equiv.pnatEquivNat_symm_apply]
  have hcoe : ((n.succPNat : ℕ+) : ℕ) = n + 1 := by rfl
  have hmass :
      (geom4PNat n.succPNat).toReal =
        (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
    simpa using geom4PNat_apply_nat_succ_toReal n
  rw [hmass, hcoe, pow_succ]
  ring

noncomputable def taoSection7Geom4PolynomialMoment (A : ℕ) : ℝ :=
  ∑' j : ℕ+,
    (geom4PNat j).toReal * (((j : ℕ) : ℝ) ^ A)

theorem taoSection7HoldExpectationFull_le_scale_mul_geom4PolynomialMoment
    (A : ℕ) {F : TaoSection7RenewalPoint → ℝ}
    (hF : TaoSection7QBounded01 F)
    {scale : ℝ} (hscale : 0 ≤ scale)
    (hpoint : ∀ h : TaoSection7RenewalPoint,
      F h ≤ scale * (((h.j : ℕ) : ℝ) ^ A)) :
    taoSection7HoldExpectationFull F ≤
      scale * taoSection7Geom4PolynomialMoment A := by
  let W : ℕ+ → ℝ :=
    fun j => min 1 (scale * (((j : ℕ) : ℝ) ^ A))
  have hW0 : ∀ j, 0 ≤ W j := by
    intro j
    dsimp [W]
    exact le_min (by norm_num)
      (mul_nonneg hscale (pow_nonneg (Nat.cast_nonneg _) A))
  have hW1 : ∀ j, W j ≤ 1 := by
    intro j
    exact min_le_left _ _
  have hFW : ∀ h : TaoSection7RenewalPoint, F h ≤ W h.j := by
    intro h
    exact le_min (hF h).2 (hpoint h)
  have hmono :
      taoSection7HoldExpectationFull F ≤
        taoSection7HoldExpectationFull (fun h => W h.j) :=
    taoSection7HoldExpectationFull_mono_of_bounded01
      (fun h => (hF h).1) (fun h => (hF h).2)
      (fun h => hW0 h.j) (fun h => hW1 h.j) hFW
  have htransport :=
    pmf_map_weighted_tsum_toReal_eq_of_bounded01
      taoSection7HoldPMF
      (fun h : TaoSection7RenewalPoint => h.j)
      W hW0 hW1
  have hmap := taoSection7HoldPMF_map_j_eq_geom4PNat_checked
  unfold taoSection7HoldPMF_map_j_eq_geom4PNat at hmap
  rw [hmap] at htransport
  have hupper : Summable fun j : ℕ+ =>
      (geom4PNat j).toReal *
        (scale * (((j : ℕ) : ℝ) ^ A)) := by
    exact
      ((taoSection7Geom4PNat_polynomial_moment_summable A).mul_left scale).congr
        (fun j => by ring)
  have hterm : ∀ j : ℕ+,
      (geom4PNat j).toReal * W j ≤
        (geom4PNat j).toReal *
          (scale * (((j : ℕ) : ℝ) ^ A)) := by
    intro j
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) ENNReal.toReal_nonneg
  calc
    taoSection7HoldExpectationFull F ≤
        taoSection7HoldExpectationFull (fun h => W h.j) := hmono
    _ = ∑' j : ℕ+, (geom4PNat j).toReal * W j := by
      unfold taoSection7HoldExpectationFull
      exact htransport.2.2.symm
    _ ≤ ∑' j : ℕ+, (geom4PNat j).toReal *
          (scale * (((j : ℕ) : ℝ) ^ A)) :=
      htransport.1.tsum_le_tsum hterm hupper
    _ = scale * taoSection7Geom4PolynomialMoment A := by
      unfold taoSection7Geom4PolynomialMoment
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      ring

theorem taoSection7SourceActualQ_outer736_of_pointwise_decay
    {n A : ℕ} {xi : ZMod (3 ^ n)} {epsilon D : ℝ}
    (hn : 0 < n) (hepsilon : 0 ≤ epsilon) (hD : 0 ≤ D)
    (hpoint : ∀ h : TaoSection7RenewalPoint,
      taoSection7SourceActualQ n xi epsilon h ≤
        D *
          ((((taoSection7QDistanceToCutoff (n / 2) h : ℝ) ^ A)⁻¹))) :
    taoSection7HoldExpectationFull
        (taoSection7SourceActualQ n xi epsilon) ≤
      (D * (8 : ℝ) ^ A * taoSection7Geom4PolynomialMoment A) /
        (n : ℝ) ^ A := by
  let scale : ℝ := D * (8 : ℝ) ^ A * (((n : ℝ) ^ A)⁻¹)
  have hscale : 0 ≤ scale := by
    dsimp [scale]
    positivity
  have hpoly : ∀ h : TaoSection7RenewalPoint,
      taoSection7SourceActualQ n xi epsilon h ≤
        scale * (((h.j : ℕ) : ℝ) ^ A) := by
    simpa [scale] using
      (TaoSection7Outer736.sourceAlgebra_to_jPolynomial
        hn hD hpoint)
  have hbound :=
    taoSection7HoldExpectationFull_le_scale_mul_geom4PolynomialMoment
      A
      (taoSection7SourceActualQ_bounded01
        (n := n) (xi := xi) hepsilon)
      hscale hpoly
  calc
    taoSection7HoldExpectationFull
        (taoSection7SourceActualQ n xi epsilon) ≤
      scale * taoSection7Geom4PolynomialMoment A := hbound
    _ = (D * (8 : ℝ) ^ A * taoSection7Geom4PolynomialMoment A) /
        (n : ℝ) ^ A := by
      dsimp [scale]
      rw [div_eq_mul_inv]
      ring

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.VerticalFirstPassageBasic
section
namespace Erdos1135

namespace Tao

def taoSection7AllHoldIncrementsLGeOne
    (holds : List TaoSection7RenewalPoint) : Prop :=
  ∀ h : TaoSection7RenewalPoint, h ∈ holds → (1 : ℤ) ≤ h.l

theorem taoSection7AllHoldIncrementsLGeOne_tail
    {h : TaoSection7RenewalPoint} {hs : List TaoSection7RenewalPoint}
    (hall : taoSection7AllHoldIncrementsLGeOne (h :: hs)) :
    taoSection7AllHoldIncrementsLGeOne hs := by
  intro h' hh'
  exact hall h' (by simp [hh'])

theorem taoSection7RenewalPathPoint_l_growth_ge_steps
    (p : TaoSection7RenewalPoint) :
    ∀ (holds : List TaoSection7RenewalPoint) (n : ℕ),
      n ≤ holds.length →
        taoSection7AllHoldIncrementsLGeOne holds →
          p.l + (n : ℤ) ≤
            (taoSection7RenewalPathPoint p holds n).l := by
  intro holds
  induction holds generalizing p with
  | nil =>
      intro n hn _hall
      have hn0 : n = 0 := by simpa using hn
      subst hn0
      simp [taoSection7RenewalPathPoint]
  | cons h hs ih =>
      intro n hn hall
      cases n with
      | zero =>
          simp [taoSection7RenewalPathPoint]
      | succ n =>
          have hn_tail : n ≤ hs.length := by
            simpa using Nat.succ_le_succ_iff.mp hn
          have htail : taoSection7AllHoldIncrementsLGeOne hs :=
            taoSection7AllHoldIncrementsLGeOne_tail hall
          have hhead : (1 : ℤ) ≤ h.l := hall h (by simp)
          have hrec :
              (p + h).l + (n : ℤ) ≤
                (taoSection7RenewalPathPoint (p + h) hs n).l :=
            ih (p + h) n hn_tail htail
          calc
            p.l + ((n + 1 : ℕ) : ℤ) = p.l + ((n : ℤ) + 1) := by norm_num
            _ = (p.l + h.l) + (n : ℤ) + (1 - h.l) := by ring
            _ ≤ (p.l + h.l) + (n : ℤ) := by omega
            _ = (p + h).l + (n : ℤ) := by simp
            _ ≤ (taoSection7RenewalPathPoint (p + h) hs n).l := hrec

namespace TaoSection7Lemma710

structure VerticalFirstPassagePrefix
    (start : TaoSection7RenewalPoint) (s K : ℕ)
    (pre : List TaoSection7RenewalPoint) : Prop where
  K_pos : 0 < K
  length_eq : pre.length = K
  crosses :
    start.l + (s : ℤ) < (taoSection7RenewalPathPoint start pre K).l
  minimal :
    ∀ k : ℕ, k < K →
      (taoSection7RenewalPathPoint start pre k).l ≤ start.l + (s : ℤ)

end TaoSection7Lemma710

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.HoldFirstPassagePMF
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

def lemma79DecodeHoldSourcePrefixes
    (xs : List (ℕ × List ℕ)) : List TaoSection7RenewalPoint :=
  xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2

@[simp] theorem lemma79DecodeHoldSourcePrefixes_length
    (xs : List (ℕ × List ℕ)) :
    (lemma79DecodeHoldSourcePrefixes xs).length = xs.length := by
  simp [lemma79DecodeHoldSourcePrefixes]

theorem lemma79DecodeHoldSourcePrefixes_all_l_ge_one
    (xs : List (ℕ × List ℕ)) :
    taoSection7AllHoldIncrementsLGeOne
      (lemma79DecodeHoldSourcePrefixes xs) := by
  intro h hh
  rw [lemma79DecodeHoldSourcePrefixes] at hh
  rcases List.mem_map.mp hh with ⟨x, _hx, rfl⟩
  change (1 : ℤ) ≤ Int.ofNat (x.2.sum + 3)
  exact Int.ofNat_le.mpr (show 1 ≤ x.2.sum + 3 by omega)

theorem taoSection7HoldListPMF_ne_zero_all_l_ge_one
    {N : ℕ} {full : List TaoSection7RenewalPoint}
    (hfull : taoSection7HoldListPMF N full ≠ 0) :
    taoSection7AllHoldIncrementsLGeOne full := by
  have hmem : full ∈ (taoSection7HoldListPMF N).support := hfull
  rw [← taoSection7HoldSourcePrefixListPMF_map_holdPoint_eq N] at hmem
  rcases (PMF.mem_support_map_iff _ _ _).mp hmem with
    ⟨src, _hsrc, hdecode⟩
  have hdecode' : lemma79DecodeHoldSourcePrefixes src = full := by
    simpa [lemma79DecodeHoldSourcePrefixes] using hdecode
  rw [← hdecode']
  exact lemma79DecodeHoldSourcePrefixes_all_l_ge_one src

noncomputable def lemma79VerticalFirstPassageCut
    (start : TaoSection7RenewalPoint) (gap : ℕ)
    (full : List TaoSection7RenewalPoint) : ℕ := by
  classical
  exact if h : ∃ K : ℕ,
      0 < K ∧ K ≤ full.length ∧
        start.l + (gap : ℤ) <
          (taoSection7RenewalPathPoint start full K).l then
    Nat.find h
  else
    0

theorem lemma79VerticalFirstPassageCut_append_eq
    {start : TaoSection7RenewalPoint} {gap K : ℕ}
    {pre : List TaoSection7RenewalPoint}
    (tail : List TaoSection7RenewalPoint)
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre) :
    lemma79VerticalFirstPassageCut start gap (pre ++ tail) = K := by
  let full := pre ++ tail
  let P : ℕ → Prop := fun k =>
    0 < k ∧ k ≤ full.length ∧
      start.l + (gap : ℤ) <
        (taoSection7RenewalPathPoint start full k).l
  have hpre_take : full.take K = pre := by
    simp [full, ← hfirst.length_eq]
  have hKle : K ≤ full.length := by
    simp [full, hfirst.length_eq]
  have hpath_K :
      taoSection7RenewalPathPoint start full K =
        taoSection7RenewalPathPoint start pre K := by
    calc
      taoSection7RenewalPathPoint start full K =
          taoSection7RenewalPathPoint start (full.take K) K :=
        (taoSection7RenewalPathPoint_take_eq_of_le
          start full K K le_rfl).symm
      _ = taoSection7RenewalPathPoint start pre K := by rw [hpre_take]
  have hKmem : P K :=
    ⟨hfirst.K_pos, hKle, by simpa [hpath_K] using hfirst.crosses⟩
  have hex : ∃ k, P k := ⟨K, hKmem⟩
  rw [lemma79VerticalFirstPassageCut, dite_eq_left hex]
  apply Nat.le_antisymm
  · exact Nat.find_min' hex hKmem
  · by_contra hnot
    have hfind_lt : Nat.find hex < K := Nat.lt_of_not_ge hnot
    have hspec : P (Nat.find hex) := Nat.find_spec hex
    have hpath_find :
        taoSection7RenewalPathPoint start pre (Nat.find hex) =
          taoSection7RenewalPathPoint start full (Nat.find hex) := by
      calc
        taoSection7RenewalPathPoint start pre (Nat.find hex) =
            taoSection7RenewalPathPoint start (full.take K) (Nat.find hex) := by
          rw [hpre_take]
        _ = taoSection7RenewalPathPoint start full (Nat.find hex) :=
          taoSection7RenewalPathPoint_take_eq_of_le
            start full (Nat.find hex) K (Nat.le_of_lt hfind_lt)
    have hbefore := hfirst.minimal (Nat.find hex) hfind_lt
    have hcross_find :
        start.l + (gap : ℤ) <
          (taoSection7RenewalPathPoint start pre (Nat.find hex)).l := by
      simpa [hpath_find] using hspec.2.2
    exact (not_lt_of_ge hbefore) hcross_find

theorem lemma79VerticalFirstPassageCut_le_length
    (start : TaoSection7RenewalPoint) (gap : ℕ)
    (full : List TaoSection7RenewalPoint) :
    lemma79VerticalFirstPassageCut start gap full ≤ full.length := by
  classical
  by_cases h : ∃ K : ℕ,
      0 < K ∧ K ≤ full.length ∧
        start.l + (gap : ℤ) <
          (taoSection7RenewalPathPoint start full K).l
  · rw [lemma79VerticalFirstPassageCut, dite_eq_left h]
    exact (Nat.find_spec h).2.1
  · rw [lemma79VerticalFirstPassageCut, dite_eq_right h]
    exact Nat.zero_le full.length

theorem lemma79VerticalFirstPassagePrefix_take_cut_of_pos
    (start : TaoSection7RenewalPoint) (gap : ℕ)
    (full : List TaoSection7RenewalPoint)
    (hpos : 0 < lemma79VerticalFirstPassageCut start gap full) :
    TaoSection7Lemma710.VerticalFirstPassagePrefix
      start gap (lemma79VerticalFirstPassageCut start gap full)
        (full.take (lemma79VerticalFirstPassageCut start gap full)) := by
  classical
  let K := lemma79VerticalFirstPassageCut start gap full
  let P : ℕ → Prop := fun k =>
    0 < k ∧ k ≤ full.length ∧
      start.l + (gap : ℤ) <
        (taoSection7RenewalPathPoint start full k).l
  have hex : ∃ k, P k := by
    by_contra hnone
    have hzero : K = 0 := by
      dsimp [K]
      rw [lemma79VerticalFirstPassageCut, dite_eq_right (by simpa [P] using hnone)]
    exact (Nat.ne_of_gt hpos) hzero
  have hKfind : K = Nat.find hex := by
    dsimp [K]
    rw [lemma79VerticalFirstPassageCut, dite_eq_left (by simpa [P] using hex)]
  have hspec : P K := by
    rw [hKfind]
    exact Nat.find_spec hex
  refine
    { K_pos := hspec.1
      length_eq := by
        change (full.take K).length = K
        simp [List.length_take, hspec.2.1]
      crosses := ?_
      minimal := ?_ }
  · have hpath :
        taoSection7RenewalPathPoint start (full.take K) K =
          taoSection7RenewalPathPoint start full K :=
      taoSection7RenewalPathPoint_take_eq_of_le start full K K le_rfl
    simpa [K, hpath] using hspec.2.2
  · intro k hk
    by_cases hk0 : k = 0
    · subst k
      simp
    · have hpath :
          taoSection7RenewalPathPoint start (full.take K) k =
            taoSection7RenewalPathPoint start full k :=
        taoSection7RenewalPathPoint_take_eq_of_le
          start full k K (Nat.le_of_lt hk)
      by_contra hnot
      have hcross_full :
          start.l + (gap : ℤ) <
            (taoSection7RenewalPathPoint start full k).l := by
        have hcross_take :
            start.l + (gap : ℤ) <
              (taoSection7RenewalPathPoint start (full.take K) k).l :=
          lt_of_not_ge hnot
        simpa [hpath] using hcross_take
      have hkfind : k < Nat.find hex := by
        rw [← hKfind]
        exact hk
      exact (Nat.find_min (p := P) hex hkfind)
        ⟨Nat.pos_of_ne_zero hk0,
          (Nat.le_of_lt hk).trans hspec.2.1, hcross_full⟩

theorem lemma79VerticalFirstPassageCut_decode_pos_le_gap_add_one
    (start : TaoSection7RenewalPoint) (gap : ℕ)
    (src : List (ℕ × List ℕ))
    (hlen : gap + 1 ≤ src.length) :
    0 < lemma79VerticalFirstPassageCut start gap
        (lemma79DecodeHoldSourcePrefixes src) ∧
      lemma79VerticalFirstPassageCut start gap
        (lemma79DecodeHoldSourcePrefixes src) ≤ gap + 1 := by
  let full := lemma79DecodeHoldSourcePrefixes src
  let B := gap + 1
  have hBlen : B ≤ full.length := by simpa [B, full] using hlen
  have hgrowth :
      start.l + (B : ℤ) ≤
        (taoSection7RenewalPathPoint start full B).l :=
    taoSection7RenewalPathPoint_l_growth_ge_steps start full B hBlen
      (lemma79DecodeHoldSourcePrefixes_all_l_ge_one src)
  have hcross :
      start.l + (gap : ℤ) <
        (taoSection7RenewalPathPoint start full B).l := by
    have hgap_lt_B : (gap : ℤ) < (B : ℤ) := by simp [B]
    omega
  let P : ℕ → Prop := fun K =>
    0 < K ∧ K ≤ full.length ∧
      start.l + (gap : ℤ) <
        (taoSection7RenewalPathPoint start full K).l
  have hBmem : P B := ⟨by simp [B], hBlen, hcross⟩
  have hex : ∃ K, P K := ⟨B, hBmem⟩
  have hcut : lemma79VerticalFirstPassageCut start gap full = Nat.find hex := by
    rw [lemma79VerticalFirstPassageCut, dite_eq_left hex]
  rw [show lemma79DecodeHoldSourcePrefixes src = full from rfl, hcut]
  exact ⟨(Nat.find_spec hex).1, Nat.find_min' hex hBmem⟩

theorem lemma79VerticalFirstPassagePrefix_take_cut_decode_and_le
    (start : TaoSection7RenewalPoint) (gap : ℕ)
    (src : List (ℕ × List ℕ))
    (hlen : gap + 1 ≤ src.length) :
    let full := lemma79DecodeHoldSourcePrefixes src
    let K := lemma79VerticalFirstPassageCut start gap full
    TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K (full.take K) ∧
      K ≤ gap + 1 := by
  dsimp
  have hcut := lemma79VerticalFirstPassageCut_decode_pos_le_gap_add_one
    start gap src hlen
  exact ⟨lemma79VerticalFirstPassagePrefix_take_cut_of_pos
    start gap (lemma79DecodeHoldSourcePrefixes src) hcut.1, hcut.2⟩

theorem lemma79VerticalFirstPassagePrefix_take_cut_decode
    (start : TaoSection7RenewalPoint) (gap : ℕ)
    (src : List (ℕ × List ℕ))
    (hlen : gap + 1 ≤ src.length) :
    let full := lemma79DecodeHoldSourcePrefixes src
    let K := lemma79VerticalFirstPassageCut start gap full
    TaoSection7Lemma710.VerticalFirstPassagePrefix
      start gap K (full.take K) := by
  exact (lemma79VerticalFirstPassagePrefix_take_cut_decode_and_le
    start gap src hlen).1

theorem lemma79VerticalFirstPassageCut_eq_of_take_eq
    {start : TaoSection7RenewalPoint} {gap K : ℕ}
    {pre full : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre)
    (htake : full.take K = pre) :
    lemma79VerticalFirstPassageCut start gap full = K := by
  have hfull : full = pre ++ full.drop K := by
    calc
      full = full.take K ++ full.drop K := (List.take_append_drop K full).symm
      _ = pre ++ full.drop K := by rw [htake]
  rw [hfull]
  exact lemma79VerticalFirstPassageCut_append_eq (full.drop K) hfirst

theorem lemma79_map_apply_eq_of_fiber_iff
    {Src A B : Type*} (rho : PMF Src)
    (f : Src → A) (g : Src → B) (a : A) (b : B)
    (hfiber : ∀ src, a = f src ↔ b = g src) :
    (rho.map f) a = (rho.map g) b := by
  classical
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro src
  by_cases ha : a = f src
  · have hb : b = g src := (hfiber src).mp ha
    simp [ha, hb]
  · have hb : b ≠ g src := fun hb => ha ((hfiber src).mpr hb)
    simp [ha, hb]

noncomputable def lemma77CanonicalFirstPassagePrefixPMF
    (start : TaoSection7RenewalPoint) (gap : ℕ) :
    PMF (List TaoSection7RenewalPoint) :=
  (taoSection7HoldSourcePrefixListPMF (gap + 1)).map fun src =>
    let full := lemma79DecodeHoldSourcePrefixes src
    full.take (lemma79VerticalFirstPassageCut start gap full)

theorem lemma77CanonicalFirstPassageTake_eq_iff_take_eq
    {start : TaoSection7RenewalPoint} {gap K : ℕ}
    {pre full : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre) :
    full.take (lemma79VerticalFirstPassageCut start gap full) = pre ↔
      full.take K = pre := by
  constructor
  · intro hpre
    have hcut_le := lemma79VerticalFirstPassageCut_le_length start gap full
    have hcut : lemma79VerticalFirstPassageCut start gap full = K := by
      calc
        lemma79VerticalFirstPassageCut start gap full =
            (full.take (lemma79VerticalFirstPassageCut start gap full)).length := by
          simp [List.length_take, hcut_le]
        _ = pre.length := congrArg List.length hpre
        _ = K := hfirst.length_eq
    simpa [hcut] using hpre
  · intro htake
    have hcut := lemma79VerticalFirstPassageCut_eq_of_take_eq hfirst htake
    simpa [hcut] using htake

theorem lemma77CanonicalFirstPassagePrefixPMF_apply_of_firstPassage
    {start : TaoSection7RenewalPoint} {gap K : ℕ}
    {pre : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre)
    (hK : K ≤ gap + 1) :
    lemma77CanonicalFirstPassagePrefixPMF start gap pre =
      taoSection7HoldListPMF K pre := by
  unfold lemma77CanonicalFirstPassagePrefixPMF
  have hmap :
      ((taoSection7HoldSourcePrefixListPMF (gap + 1)).map
          (fun src =>
            let full := lemma79DecodeHoldSourcePrefixes src
            full.take (lemma79VerticalFirstPassageCut start gap full))) pre =
        ((taoSection7HoldSourcePrefixListPMF (gap + 1)).map
          (fun src => (lemma79DecodeHoldSourcePrefixes src).take K)) pre :=
    lemma79_map_apply_eq_of_fiber_iff
      (taoSection7HoldSourcePrefixListPMF (gap + 1)) _ _ pre pre (by
        intro src
        simpa only [eq_comm] using
          lemma77CanonicalFirstPassageTake_eq_iff_take_eq
            (full := lemma79DecodeHoldSourcePrefixes src) hfirst)
  rw [hmap]
  have htake := taoSection7HoldSourcePrefixListPMF_map_take_holdPoint_eq_of_le hK
  exact congrArg (fun rho : PMF (List TaoSection7RenewalPoint) => rho pre)
    (by simpa [lemma79DecodeHoldSourcePrefixes] using htake)

theorem lemma77CanonicalFirstPassagePrefixPMF_nonzero_certifies
    {start : TaoSection7RenewalPoint} {gap : ℕ}
    {pre : List TaoSection7RenewalPoint}
    (hne : lemma77CanonicalFirstPassagePrefixPMF start gap pre ≠ 0) :
    TaoSection7Lemma710.VerticalFirstPassagePrefix
        start gap pre.length pre ∧
      pre.length ≤ gap + 1 := by
  classical
  have hmem : pre ∈ (lemma77CanonicalFirstPassagePrefixPMF start gap).support := hne
  unfold lemma77CanonicalFirstPassagePrefixPMF at hmem
  rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨src, hsrc, hout⟩
  have hsrc_length : src.length = gap + 1 := by
    by_contra hneq
    exact hsrc (taoSection7HoldSourcePrefixListPMF_apply_eq_zero_of_length_ne
      (gap + 1) src hneq)
  let full := lemma79DecodeHoldSourcePrefixes src
  let K := lemma79VerticalFirstPassageCut start gap full
  have hcert := lemma79VerticalFirstPassagePrefix_take_cut_decode_and_le
    start gap src (by omega)
  change
    TaoSection7Lemma710.VerticalFirstPassagePrefix
        start gap K (full.take K) ∧ K ≤ gap + 1 at hcert
  have hpre : full.take K = pre := by
    change full.take K = pre at hout
    exact hout
  have hK : K = pre.length := by
    calc
      K = (full.take K).length := hcert.1.length_eq.symm
      _ = pre.length := congrArg List.length hpre
  have hfirst :
      TaoSection7Lemma710.VerticalFirstPassagePrefix
        start gap pre.length pre := by
    rw [← hK, ← hpre]
    exact hcert.1
  exact ⟨hfirst, by simpa [← hK] using hcert.2⟩

theorem lemma77CanonicalFirstPassagePrefixPMF_apply_eq_zero_of_invalid
    {start : TaoSection7RenewalPoint} {gap : ℕ}
    {pre : List TaoSection7RenewalPoint}
    (hinvalid :
      ¬ (TaoSection7Lemma710.VerticalFirstPassagePrefix
          start gap pre.length pre ∧ pre.length ≤ gap + 1)) :
    lemma77CanonicalFirstPassagePrefixPMF start gap pre = 0 := by
  by_contra hne
  exact hinvalid (lemma77CanonicalFirstPassagePrefixPMF_nonzero_certifies hne)

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.CanonicalFirstPassageEndpoint
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

open TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

def lemma77EndpointOfPrefix
    (start : TaoSection7RenewalPoint)
    (pre : List TaoSection7RenewalPoint) : ℕ × ℤ :=
  (lemma77HoldPrefixIncrement start pre.length pre,
    lemma77HoldPrefixVerticalIncrement start pre.length pre)

def lemma77RenewalPointOfRelativeEndpoint
    (start : TaoSection7RenewalPoint) (x : ℕ × ℤ) :
    TaoSection7RenewalPoint :=
  { j := taoSection7ShiftIndex start.j x.1
    l := start.l + x.2 }

@[simp] theorem lemma77RenewalPointOfRelativeEndpoint_j
    (start : TaoSection7RenewalPoint) (x : ℕ × ℤ) :
    ((lemma77RenewalPointOfRelativeEndpoint start x).j : ℕ) =
      (start.j : ℕ) + x.1 := by
  rfl

@[simp] theorem lemma77RenewalPointOfRelativeEndpoint_l
    (start : TaoSection7RenewalPoint) (x : ℕ × ℤ) :
    (lemma77RenewalPointOfRelativeEndpoint start x).l =
      start.l + x.2 := by
  rfl

theorem lemma77RenewalPointOfRelativeEndpoint_endpointOfPrefix
    (start : TaoSection7RenewalPoint)
    (pre : List TaoSection7RenewalPoint) :
    lemma77RenewalPointOfRelativeEndpoint start
        (lemma77EndpointOfPrefix start pre) =
      taoSection7RenewalPathPoint start pre pre.length := by
  apply TaoSection7RenewalPoint.ext
  · apply PNat.eq
    simp only [lemma77RenewalPointOfRelativeEndpoint_j, lemma77EndpointOfPrefix]
    rw [lemma77HoldPrefixIncrement_eq_horizontalDelta,
      lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta]
  · simp only [lemma77RenewalPointOfRelativeEndpoint_l, lemma77EndpointOfPrefix]
    simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement]

noncomputable def lemma77CanonicalFirstPassageEndpointPMF
    (start : TaoSection7RenewalPoint) (s : ℕ) : PMF (ℕ × ℤ) :=
  (lemma77CanonicalFirstPassagePrefixPMF start s).map
    (lemma77EndpointOfPrefix start)

theorem pmf_map_apply_eq_tsum_fiber
    {α β : Type*} (p : PMF α) (f : α → β) (b : β) :
    (p.map f) b = ∑' a : {a : α // f a = b}, p a := by
  classical
  rw [PMF.map_apply]
  symm
  calc
    (∑' a : {a : α // f a = b}, p a) =
        ∑' a : {a : α // f a = b}, if b = f a then p a else 0 := by
      apply tsum_congr
      intro a
      rw [ite_eq_left a.property.symm]
    _ = ∑' a : α, if b = f a then p a else 0 := by
      have hsupp :
          Function.support (fun a : α => if b = f a then p a else 0) ⊆
            {a : α | f a = b} := by
        intro a ha
        by_contra h
        have hb : b ≠ f a := fun hba => h hba.symm
        simp [hb] at ha
      exact tsum_subtype_eq_of_support_subset
        (f := fun a : α => if b = f a then p a else 0)
        (s := {a : α | f a = b}) hsupp

theorem lemma77CanonicalFirstPassageEndpointPMF_apply_eq_tsum_fiber
    (start : TaoSection7RenewalPoint) (s r : ℕ) (ell : ℤ) :
    lemma77CanonicalFirstPassageEndpointPMF start s (r, ell) =
      ∑' pre : {pre : List TaoSection7RenewalPoint //
          lemma77EndpointOfPrefix start pre = (r, ell)},
        lemma77CanonicalFirstPassagePrefixPMF start s pre.1 := by
  exact pmf_map_apply_eq_tsum_fiber
    (lemma77CanonicalFirstPassagePrefixPMF start s)
    (lemma77EndpointOfPrefix start) (r, ell)

def Lemma77CanonicalEndpointSupportFiber
    (start : TaoSection7RenewalPoint) (s r : ℕ) (ell : ℤ) :=
  {pre : {pre : List TaoSection7RenewalPoint //
      lemma77EndpointOfPrefix start pre = (r, ell)} //
    lemma77CanonicalFirstPassagePrefixPMF start s pre.1 ≠ 0}

theorem lemma77CanonicalFirstPassageEndpointPMF_apply_eq_tsum_supportFiber
    (start : TaoSection7RenewalPoint) (s r : ℕ) (ell : ℤ) :
    lemma77CanonicalFirstPassageEndpointPMF start s (r, ell) =
      ∑' pre : Lemma77CanonicalEndpointSupportFiber start s r ell,
        lemma77CanonicalFirstPassagePrefixPMF start s pre.1.1 := by
  rw [lemma77CanonicalFirstPassageEndpointPMF_apply_eq_tsum_fiber]
  let f : {pre : List TaoSection7RenewalPoint //
      lemma77EndpointOfPrefix start pre = (r, ell)} → ENNReal :=
    fun pre => lemma77CanonicalFirstPassagePrefixPMF start s pre.1
  have hsupp : Function.support f ⊆ {pre | f pre ≠ 0} := by
    intro pre hpre
    exact hpre
  exact (tsum_subtype_eq_of_support_subset
    (f := f) (s := {pre | f pre ≠ 0}) hsupp).symm

theorem lemma77CanonicalFirstPassageEndpointPMF_nonzero_support
    {start : TaoSection7RenewalPoint} {s r : ℕ} {ell : ℤ}
    (hne : lemma77CanonicalFirstPassageEndpointPMF start s (r, ell) ≠ 0) :
    0 < r ∧ (s : ℤ) < ell := by
  classical
  have hmem :
      (r, ell) ∈ (lemma77CanonicalFirstPassageEndpointPMF start s).support := hne
  unfold lemma77CanonicalFirstPassageEndpointPMF at hmem
  rcases (PMF.mem_support_map_iff _ _ _).mp hmem with
    ⟨pre, hpre, hendpoint⟩
  have hfirst := lemma77CanonicalFirstPassagePrefixPMF_nonzero_certifies hpre
  have hr : lemma77HoldPrefixIncrement start pre.length pre = r := by
    simpa [lemma77EndpointOfPrefix] using congrArg Prod.fst hendpoint
  have hell : lemma77HoldPrefixVerticalIncrement start pre.length pre = ell := by
    simpa [lemma77EndpointOfPrefix] using congrArg Prod.snd hendpoint
  constructor
  · rw [← hr, lemma77HoldPrefixIncrement_eq_horizontalDelta]
    exact lt_of_lt_of_le hfirst.1.K_pos
      (lemma77HoldPrefixHorizontalDelta_ge_steps (by rfl))
  · have hcross := hfirst.1.crosses
    dsimp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement] at hell
    omega

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.HoldStoppedTail
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

theorem taoSection7HoldListMass_append
    (pre tail : List TaoSection7RenewalPoint) :
    taoSection7HoldListMass (pre ++ tail) =
      taoSection7HoldListMass pre * taoSection7HoldListMass tail := by
  simp [taoSection7HoldListMass, List.map_append, List.prod_append]

theorem taoSection7HoldListPMF_append_toReal
    (pre tail : List TaoSection7RenewalPoint) :
    (taoSection7HoldListPMF (pre.length + tail.length)
      (pre ++ tail)).toReal =
      (taoSection7HoldListPMF pre.length pre).toReal *
        (taoSection7HoldListPMF tail.length tail).toReal := by
  have hlen : (pre ++ tail).length = pre.length + tail.length := by
    simp [List.length_append]
  rw [← hlen]
  rw [taoSection7HoldListPMF_apply_length_toReal]
  rw [taoSection7HoldListPMF_apply_length_toReal]
  rw [taoSection7HoldListPMF_apply_length_toReal]
  simp [taoSection7HoldListMass_append]

theorem taoSection7HoldListPMF_append_toReal_of_lengths
    {K p : ℕ} {pre tail : List TaoSection7RenewalPoint}
    (hpre : pre.length = K) (htail : tail.length = p) :
    (taoSection7HoldListPMF (K + p) (pre ++ tail)).toReal =
      (taoSection7HoldListPMF K pre).toReal *
        (taoSection7HoldListPMF p tail).toReal := by
  subst K
  subst p
  exact taoSection7HoldListPMF_append_toReal pre tail

theorem taoSection7HoldListPMF_singleton_toReal
    (last : TaoSection7RenewalPoint) :
    (taoSection7HoldListPMF 1 [last]).toReal =
      (taoSection7HoldPMF last).toReal := by
  simpa [taoSection7HoldListMass] using
    (taoSection7HoldListPMF_apply_length_toReal [last])

theorem taoSection7HoldListPMF_snoc_toReal
    (pre : List TaoSection7RenewalPoint) (last : TaoSection7RenewalPoint) :
    (taoSection7HoldListPMF (pre.length + 1) (pre ++ [last])).toReal =
      (taoSection7HoldListPMF pre.length pre).toReal *
        (taoSection7HoldPMF last).toReal := by
  simpa [taoSection7HoldListPMF_singleton_toReal] using
    (taoSection7HoldListPMF_append_toReal pre [last])

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.SeparatedWindowSum
section
namespace Erdos1135

namespace Tao

open scoped BigOperators

noncomputable section

def taoSection7IntIccWindow (R : ℕ) (c : ℤ) : Finset ℤ :=
  Finset.Icc (c - (R : ℤ)) (c + (R : ℤ))

theorem mem_taoSection7IntIccWindow {R : ℕ} {c x : ℤ} :
    x ∈ taoSection7IntIccWindow R c ↔ c - (R : ℤ) ≤ x ∧ x ≤ c + (R : ℤ) := by
  simp [taoSection7IntIccWindow]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma710KernelWindow
section
namespace Erdos1135

namespace Tao

open scoped BigOperators

noncomputable section

namespace TaoSection7Lemma710

theorem j_mem_intWindow_of_distSq_le
    {R : ℕ} {p q : TaoSection7Point}
    (h : p.distSq q ≤ (R : ℝ) ^ 2) :
    (((p.j : ℕ) : ℤ) ∈
      taoSection7IntIccWindow R (((q.j : ℕ) : ℤ))) := by
  rw [mem_taoSection7IntIccWindow]
  have hsq_horiz :
      (p.jReal - q.jReal) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have hv : 0 ≤ (p.lReal - q.lReal) ^ 2 := sq_nonneg _
    dsimp [TaoSection7Point.distSq] at h
    nlinarith
  have hR : 0 ≤ (R : ℝ) := by positivity
  have hbounds := abs_le_of_sq_le_sq' hsq_horiz hR
  constructor
  · have hleft_real :
        ((q.j : ℕ) : ℝ) - (R : ℝ) ≤ ((p.j : ℕ) : ℝ) := by
      dsimp [TaoSection7Point.jReal] at hbounds
      linarith
    exact_mod_cast hleft_real
  · have hright_real :
        ((p.j : ℕ) : ℝ) ≤ ((q.j : ℕ) : ℝ) + (R : ℝ) := by
      dsimp [TaoSection7Point.jReal] at hbounds
      linarith
    exact_mod_cast hright_real

end TaoSection7Lemma710

end

end Tao

end Erdos1135
end
