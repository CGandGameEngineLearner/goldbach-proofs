import Conjectures.TriangleLogSaving.Gi03.HEnergy
import Conjectures.TriangleLogSaving.Gi03.HMain
import Conjectures.TriangleLogSaving.Gi03.HDecay

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, Goldbach.SingleNGallagherMajorArcGrh,
   at 133b0fd6fb. Modularized for GI03 and changed the input on zeros
   to unit interval estimates and compact finiteness. -/

namespace GIB.Harmonic
open MeasureTheory

/-! ### Continuity (used for integrability in the final step) -/

theorem continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

theorem continuous_primeSum_shift (W : ℝ → ℝ) (N : ℕ) (c : ℝ) :
    Continuous (fun β : ℝ => primeSum W N (c + β)) := by
  unfold primeSum
  refine continuous_finsetSum _ (fun n _ => ?_)
  exact continuous_const.mul (continuous_ee.comp (by fun_prop))

theorem continuous_smoothSum (W : ℝ → ℝ) (N : ℕ) : Continuous (smoothSum W N) := by
  unfold smoothSum
  refine continuous_finsetSum _ (fun n _ => ?_)
  exact continuous_const.mul (continuous_ee.comp (by fun_prop))

theorem continuous_charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℝ → ℝ) (N : ℕ) :
    Continuous (charSum χ W N) := by
  unfold charSum
  refine Continuous.sub (continuous_finsetSum _ (fun n _ => ?_)) ?_
  · exact continuous_const.mul (continuous_const.mul (continuous_ee.comp (by fun_prop)))
  · split_ifs
    · exact continuous_smoothSum W N
    · exact continuous_const

/-! ### Group J: assembly for one character -/

/-- The low-zero sum of the primitive character inducing chi. -/
noncomputable def zeroLowPrim {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (W : ℝ → ℝ)
    (N : ℕ) (T β : ℝ) : ℂ :=
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  zeroLow χ.primitiveCharacter W N T β

/-- Elementary size bookkeeping on the arc: T0 = 8 pi N Delta is at least 2, and the analytic
conductor cond * T0 is between 1 and N ^ 2. -/
theorem arc_scale_bounds {N q c : ℕ} {Δ : ℝ} (hN : 16 ≤ N) (hc1 : 1 ≤ c) (hcq : c ≤ q)
    (hΔlo : 1 / (N : ℝ) ≤ Δ) (hΔhi : Δ ≤ 1 / (2 * (q : ℝ))) :
    24 ≤ 8 * Real.pi * (N : ℝ) * Δ ∧ 1 ≤ Real.log (N : ℝ) ∧
      0 ≤ Real.log ((c : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) ∧
      Real.log ((c : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) ≤ 2 * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 1 ≤ q := le_trans hc1 hcq
    exact_mod_cast this
  have hc1' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hcq' : (c : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcq
  have hNΔ : 1 ≤ (N : ℝ) * Δ := by
    have h := (div_le_iff₀ hNpos).mp hΔlo
    linarith
  have hqΔ : (q : ℝ) * Δ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hΔhi
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hT : 24 ≤ 8 * Real.pi * (N : ℝ) * Δ := by
    have h1 : 8 * Real.pi * 1 ≤ 8 * Real.pi * ((N : ℝ) * Δ) :=
      mul_le_mul_of_nonneg_left hNΔ (by positivity)
    nlinarith
  have hlogN : 1 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hcT1 : 1 ≤ (c : ℝ) * (8 * Real.pi * (N : ℝ) * Δ) := by nlinarith
  have hcT2 : (c : ℝ) * (8 * Real.pi * (N : ℝ) * Δ) ≤ (N : ℝ) * (N : ℝ) := by
    have h1 : (c : ℝ) * Δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hcq' hΔpos.le).trans hqΔ
    have h2 : 8 * Real.pi * (N : ℝ) * ((c : ℝ) * Δ) ≤ 8 * Real.pi * (N : ℝ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 4 * Real.pi * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    nlinarith
  refine ⟨hT, hlogN, Real.log_nonneg hcT1, ?_⟩
  have h := Real.log_le_log (by linarith) hcT2
  rw [Real.log_mul hNpos.ne' hNpos.ne'] at h
  linarith

/-- Pointwise: everything except the low zeros is of size sqrt N * log N on the arc. -/
theorem charSum_add_zeroLow_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ β : ℝ),
      16 ≤ N → q ^ 4 ≤ N → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) → |β| ≤ Δ →
      ‖charSum χ W N β + zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ ≤
        K * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hWc : Continuous W := (hW 0).continuous
  obtain ⟨C₁, hC₁, h₁⟩ := charSum_sub_primitive_bound W hWc hsupp
  obtain ⟨C₃, hC₃, h₃⟩ := main_term_bound W hW hsupp
  obtain ⟨C₄, hC₄, h₄⟩ := trivSum_bound W hWc hsupp
  obtain ⟨C₆, hC₆, h₆⟩ := zeroHigh_bound W hW hsupp
  refine ⟨C₁ + C₃ + C₄ + C₆, by positivity, ?_⟩
  intro N q _ χ Δ β hN hqN hΔlo hΔhi hβ
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc1 : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hcq : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level
  obtain ⟨hT, hlogN, hlog0, hlog2⟩ := arc_scale_bounds hN hc1 hcq hΔlo hΔhi
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.one_le_sqrt]
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hβhalf : |β| ≤ 1 / 2 := by
    refine hβ.trans (hΔhi.trans ?_)
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hphase : 4 * Real.pi * (N : ℝ) * |β| ≤ 8 * Real.pi * (N : ℝ) * Δ := by
    have h := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 4 * Real.pi * (N : ℝ))
    have h' : 0 ≤ 4 * Real.pi * (N : ℝ) * Δ := by positivity
    linarith
  have e1 := h₁ N q χ β hN hqN
  have ef := mangoldtExpSum_eq_explicit W hW hsupp χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive N hN β (8 * Real.pi * (N : ℝ) * Δ)
  have e3 : ‖(if χ.conductor = 1 then LC W N β 1 else 0) -
      (if χ.conductor = 1 then smoothSum W N β else 0)‖ ≤ C₃ * Real.sqrt (N : ℝ) := by
    split_ifs
    · exact h₃ N β (by omega) hβhalf
    · simp only [sub_self, norm_zero]
      positivity
  have e4 := h₄ N χ.conductor χ.primitiveCharacter β hN
  have e6 := h₆ N χ.conductor χ.primitiveCharacter (8 * Real.pi * (N : ℝ) * Δ) β
    χ.primitiveCharacter_isPrimitive (hGRH χ.conductor χ.primitiveCharacter) (by omega)
    (by linarith) hphase
  have hid : charSum χ W N β + zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β =
      (charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
        (if χ.conductor = 1 then smoothSum W N β else 0))) +
      ((if χ.conductor = 1 then LC W N β 1 else 0) -
        (if χ.conductor = 1 then smoothSum W N β else 0)) -
      trivSum χ.primitiveCharacter W N β -
      zeroHigh χ.primitiveCharacter W N (8 * Real.pi * (N : ℝ) * Δ) β := by
    rw [ef]
    unfold zeroLowPrim
    ring
  rw [hid]
  have hnorm := (norm_sub_le
    ((charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
        (if χ.conductor = 1 then smoothSum W N β else 0))) +
      ((if χ.conductor = 1 then LC W N β 1 else 0) -
        (if χ.conductor = 1 then smoothSum W N β else 0)) -
      trivSum χ.primitiveCharacter W N β)
    (zeroHigh χ.primitiveCharacter W N (8 * Real.pi * (N : ℝ) * Δ) β))
  have hnorm2 := (norm_sub_le
    ((charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
        (if χ.conductor = 1 then smoothSum W N β else 0))) +
      ((if χ.conductor = 1 then LC W N β 1 else 0) -
        (if χ.conductor = 1 then smoothSum W N β else 0)))
    (trivSum χ.primitiveCharacter W N β))
  have hnorm3 := (norm_add_le
    (charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
        (if χ.conductor = 1 then smoothSum W N β else 0)))
    ((if χ.conductor = 1 then LC W N β 1 else 0) -
        (if χ.conductor = 1 then smoothSum W N β else 0)))
  -- the high zeros are at most C6 * sqrt N * log N
  have hTpos : 0 < 8 * Real.pi * (N : ℝ) * Δ := by linarith
  have hT2 : 8 ≤ (8 * Real.pi * (N : ℝ) * Δ) ^ 2 := by nlinarith
  have e6' : C₆ * Real.sqrt (N : ℝ) *
      (Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 6) /
        (8 * Real.pi * (N : ℝ) * Δ) ^ 2 ≤ C₆ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hA : 0 ≤ C₆ * Real.sqrt (N : ℝ) := by positivity
    have h1 : Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 6 ≤
        Real.log (N : ℝ) * (8 * Real.pi * (N : ℝ) * Δ) ^ 2 := by nlinarith
    calc C₆ * Real.sqrt (N : ℝ) *
          (Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 6)
        ≤ C₆ * Real.sqrt (N : ℝ) *
          (Real.log (N : ℝ) * (8 * Real.pi * (N : ℝ) * Δ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hA
      _ = C₆ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (8 * Real.pi * (N : ℝ) * Δ) ^ 2 := by
          ring
  have b3 : C₃ * Real.sqrt (N : ℝ) ≤ C₃ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
    le_mul_of_one_le_right (by positivity) hlogN
  have b4 : C₄ ≤ C₄ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have h1 : C₄ ≤ C₄ * Real.sqrt (N : ℝ) := le_mul_of_one_le_right hC₄ hsqrt1
    exact h1.trans (le_mul_of_one_le_right (by positivity) hlogN)
  have hfinal : (C₁ + C₃ + C₄ + C₆) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) =
      C₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + C₃ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
        C₄ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
          C₆ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
  rw [hfinal]
  linarith

/-- Mean square of the low-zero sum of the inducing primitive character over the arc. -/
theorem zeroLowPrim_L2_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ : ℝ),
      16 ≤ N → q ^ 4 ≤ N → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      IntervalIntegrable (fun β : ℝ => ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ ^ 2)
        MeasureTheory.volume (-Δ) Δ ∧
      intervalIntegral (fun β : ℝ => ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ ^ 2)
        (-Δ) Δ MeasureTheory.volume ≤ K * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := zeroLow_L2_bound W hW hsupp
  refine ⟨72 * Real.pi * C, by positivity, ?_⟩
  intro N q _ χ Δ hN _hqN hΔlo hΔhi
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc1 : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hcq : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level
  obtain ⟨hT, hlogN, hlog0, hlog2⟩ := arc_scale_bounds hN hc1 hcq hΔlo hΔhi
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  obtain ⟨hint, hI⟩ := h N χ.conductor χ.primitiveCharacter (8 * Real.pi * (N : ℝ) * Δ) Δ
    χ.primitiveCharacter_isPrimitive (hGRH χ.conductor χ.primitiveCharacter) (by omega)
    (by linarith) hΔpos.le
  refine ⟨hint, ?_⟩
  refine le_trans hI ?_
  have hsq : (Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 1) ^ 2 ≤
      9 * (Real.log (N : ℝ)) ^ 2 := by
    have h1 : Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 1 ≤
        3 * Real.log (N : ℝ) := by linarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith
  have hCT : 0 ≤ C * (8 * Real.pi * (N : ℝ) * Δ) := by positivity
  calc C * (8 * Real.pi * (N : ℝ) * Δ) *
        (Real.log ((χ.conductor : ℝ) * (8 * Real.pi * (N : ℝ) * Δ)) + 1) ^ 2
      ≤ C * (8 * Real.pi * (N : ℝ) * Δ) * (9 * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hCT
    _ = 72 * Real.pi * C * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring

theorem charSum_L2_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (Δ : ℝ), N₀ ≤ N → q ^ 4 ≤ N → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      intervalIntegral (fun β : ℝ => ‖charSum χ W N β‖ ^ 2) (-Δ) Δ MeasureTheory.volume ≤
        C * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨K₁, hK₁, h₁⟩ := charSum_add_zeroLow_bound hGRH W hW hsupp
  obtain ⟨K₂, hK₂, h₂⟩ := zeroLowPrim_L2_bound hGRH W hW hsupp
  refine ⟨4 * K₁ ^ 2 + 2 * K₂ + 1, by positivity, 16, le_rfl, ?_⟩
  intro N q _ χ Δ hN hqN hΔlo hΔhi
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  have hle : -Δ ≤ Δ := by linarith
  obtain ⟨hint, hI⟩ := h₂ N q χ Δ hN hqN hΔlo hΔhi
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
  have hpt : ∀ β ∈ Set.Icc (-Δ) Δ, ‖charSum χ W N β‖ ^ 2 ≤
      2 * ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ ^ 2 +
        2 * (K₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ^ 2 := by
    intro β hβ
    have hb := h₁ N q χ Δ β hN hqN hΔlo hΔhi (abs_le.mpr ⟨hβ.1, hβ.2⟩)
    have htri : ‖charSum χ W N β‖ ≤
        ‖charSum χ W N β + zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ +
          ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ := by
      have h := norm_sub_le (charSum χ W N β + zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β)
        (zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β)
      simpa using h
    have hle' : ‖charSum χ W N β‖ ≤ K₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
        ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖ := by linarith
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hle' 2
    nlinarith [sq_nonneg (K₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ) -
      ‖zeroLowPrim χ W N (8 * Real.pi * (N : ℝ) * Δ) β‖)]
  have hcont : Continuous (fun β : ℝ => ‖charSum χ W N β‖ ^ 2) :=
    ((continuous_charSum χ W N).norm).pow 2
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
    (hcont.intervalIntegrable _ _)
    ((hint.const_mul 2).add (intervalIntegrable_const (μ := MeasureTheory.volume)
      (c := 2 * (K₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ^ 2))) hpt
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add (hint.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  have hR : (K₁ * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ^ 2 =
      K₁ ^ 2 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, hsq]
  rw [hR]
  have hpos : 0 ≤ Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
  simp only [smul_eq_mul]
  nlinarith [hI, hpos]

end GIB.Harmonic

theorem GIB.Harmonic.majorMean : ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ W : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, 0 ≤ W x) → Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ (N q : ℕ) (Δ : ℝ), N₀ ≤ N → 1 ≤ q → q ^ 4 ≤ N → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) → let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I); let P : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 N) (fun n => ((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) * e ((n : ℝ) * α)); let M_arc : ℝ → ℂ := fun β => ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * Finset.sum (Finset.Icc 1 N) (fun n => (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)); intervalIntegral (fun β : ℝ => Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a => ‖P ((a : ℝ) / (q : ℝ) + β) - M_arc β‖ ^ 2)) (-Δ) Δ MeasureTheory.volume ≤ C * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  intro hGRH W hW _hW0 hsupp
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ :=
    GIB.Harmonic.charSum_L2_bound hGRH W hW hsupp
  refine ⟨C, hC, N₀, hN₀, ?_⟩
  intro N q Δ hN hq hqN hΔlo hΔhi e P M_arc
  have : NeZero q := ⟨by omega⟩
  have hN16 : 16 ≤ N := le_trans hN₀ hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  have hle : -Δ ≤ Δ := by linarith
  have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  -- rewrite the integrand through the named sums
  have hint : ∀ β : ℝ,
      Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
        (fun a => ‖P ((a : ℝ) / (q : ℝ) + β) - M_arc β‖ ^ 2) =
      Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
        (fun a => ‖GIB.Harmonic.primeSum W N ((a : ℝ) / (q : ℝ) + β) -
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            GIB.Harmonic.smoothSum W N β‖ ^ 2) := fun β => rfl
  simp only [hint]
  -- integrability
  have hcontL : Continuous (fun β : ℝ =>
      Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
        (fun a => ‖GIB.Harmonic.primeSum W N ((a : ℝ) / (q : ℝ) + β) -
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            GIB.Harmonic.smoothSum W N β‖ ^ 2)) := by
    refine continuous_finsetSum _ (fun a _ => ?_)
    exact (((GIB.Harmonic.continuous_primeSum_shift W N _).sub
      (continuous_const.mul (GIB.Harmonic.continuous_smoothSum W N))).norm).pow 2
  have hcontχ : ∀ χ : DirichletCharacter ℂ q,
      Continuous (fun β : ℝ => ‖GIB.Harmonic.charSum χ W N β‖ ^ 2) := fun χ =>
    ((GIB.Harmonic.continuous_charSum χ W N).norm).pow 2
  have hcontR : Continuous (fun β : ℝ => (q : ℝ) / (Nat.totient q : ℝ) *
      ∑ χ : DirichletCharacter ℂ q, ‖GIB.Harmonic.charSum χ W N β‖ ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ (fun χ _ => hcontχ χ))
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
    (hcontL.intervalIntegrable _ _) (hcontR.intervalIntegrable _ _)
    (fun β _ => GIB.Harmonic.coprime_sum_le_character_sum W hsupp N q hqN β)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun χ _ => (hcontχ χ).intervalIntegrable _ _)]
  have hsum : (∑ χ : DirichletCharacter ℂ q,
      intervalIntegral (fun β : ℝ => ‖GIB.Harmonic.charSum χ W N β‖ ^ 2) (-Δ) Δ
        MeasureTheory.volume) ≤
      ∑ _χ : DirichletCharacter ℂ q, C * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
    Finset.sum_le_sum (fun χ _ => hbound N q χ Δ hN hqN hΔlo hΔhi)
  have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = (Nat.totient q : ℝ) := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  calc (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ χ : DirichletCharacter ℂ q,
          intervalIntegral (fun β : ℝ => ‖GIB.Harmonic.charSum χ W N β‖ ^ 2) (-Δ) Δ
            MeasureTheory.volume
      ≤ (q : ℝ) / (Nat.totient q : ℝ) *
          ((Nat.totient q : ℝ) * (C * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        field_simp
