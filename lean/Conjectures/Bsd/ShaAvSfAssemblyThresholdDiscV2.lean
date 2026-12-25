import Mathlib
import Conjectures.Bsd.ClosureShaAvSfFixV1

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Standalone proof for task L-bsd-sha-av-sf-assembly-threshold-disc-v2.
Statement: Conjectures.Bsd.ShaAvSfFixV1.TermAsm.SfAssemblyThresholdDiscFixed
Source attribution: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0); OAI/NumberTheory/ShaAV/SF/Assembly/{Threshold,Discrepancy}.lean
-/

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaAvSfRestV1.TermAsm
open Conjectures.Bsd.ShaAvSfFixV1.TermAsm

private lemma proxy_arith_key {s g a Xv Yv Pv tv ic0 ic iD vol M E : ℝ}
    (hs : 0 < s) (hg : 0 < g) (ha : 0 < a)
    (hX : 0 < Xv) (hY : 0 < Yv) (hP : 0 < Pv) (ht : 0 < tv)
    (hM_nn : 0 ≤ M) (hM_le : M + 1 ≤ E) (h32_le : (32 : ℝ) ≤ E)
    (hYb : E ≤ Yv) (htb : E ≤ tv)
    (hys : Yv ≤ tv ^ (1 / 100000000 : ℝ)) (htX : tv ≤ Xv)
    (hvol : vol ≤ M) (hga' : g ≤ a * (2 * Pv / Xv ^ 60))
    (hc0' : ic0 ≤ Xv ^ 52 * s) (hc' : ic ≤ Xv ^ 52 * s) (hd' : iD ≤ a * (s * Pv / Yv ^ 20)) :
    (2 * g * ((ic0 + vol * s) + (ic + vol * s)) + iD) / (a * Pv) ≤ s / Yv ^ 15 := by
  have hnum1 : (ic0 + vol * s) + (ic + vol * s) ≤ 2 * (Xv ^ 52 * s + M * s) := by
    have := mul_le_mul_of_nonneg_right hvol hs.le; linarith
  have hfact_nn : 0 ≤ 2 * (Xv ^ 52 * s + M * s) := by
    have h1 := mul_nonneg (pow_nonneg hX.le 52) hs.le
    have h2 := mul_nonneg hM_nn hs.le
    linarith
  have hnum2 : 2 * g * ((ic0 + vol * s) + (ic + vol * s)) ≤
      4 * (a * (2 * Pv / Xv ^ 60)) * (Xv ^ 52 + M) * s := by
    have h1 := mul_le_mul_of_nonneg_left hnum1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg.le)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hga' (by norm_num : (0 : ℝ) ≤ 2)) hfact_nn
    calc 2 * g * ((ic0 + vol * s) + (ic + vol * s))
        ≤ 2 * g * (2 * (Xv ^ 52 * s + M * s)) := h1
      _ ≤ 2 * (a * (2 * Pv / Xv ^ 60)) * (2 * (Xv ^ 52 * s + M * s)) := h2
      _ = 4 * (a * (2 * Pv / Xv ^ 60)) * (Xv ^ 52 + M) * s := by ring
  have haP : 0 < a * Pv := mul_pos ha hP
  have hterm1 : 4 * (a * (2 * Pv / Xv ^ 60)) * (Xv ^ 52 + M) * s / (a * Pv) =
      8 * (Xv ^ 52 + M) / Xv ^ 60 * s := by
    field_simp [ha.ne', hP.ne', hX.ne']; ring
  have hY_ge2 : (2 : ℝ) ≤ Yv := by linarith
  have ht_ge1 : (1 : ℝ) ≤ tv := by linarith
  have hM_le_X : M ≤ Xv := by linarith
  have hX_ge1 : (1 : ℝ) ≤ Xv := by linarith
  have hY15_le_t : Yv ^ 15 ≤ tv := by
    have hpow : Yv ^ 15 ≤ (tv ^ (1 / 100000000 : ℝ)) ^ (15 : ℕ) :=
      pow_le_pow_left₀ hY.le hys 15
    have hrw : (tv ^ (1 / 100000000 : ℝ)) ^ (15 : ℕ) = tv ^ ((1 / 100000000 : ℝ) * 15) := by
      rw [← Real.rpow_natCast _ 15, ← Real.rpow_mul ht.le]; rfl
    have hexp1 : tv ^ ((1 / 100000000 : ℝ) * 15) ≤ tv ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
    rw [Real.rpow_one] at hexp1
    exact hpow.trans (hrw.le.trans hexp1)
  have hX_pow : M ≤ Xv ^ 52 := by
    have := pow_le_pow_right₀ hX_ge1 (by decide : 1 ≤ 52); rw [pow_one] at this; linarith
  have hX60 : 0 < Xv ^ 60 := pow_pos hX 60
  have hX8 : 0 < Xv ^ 8 := pow_pos hX 8
  have hY15 : 0 < Yv ^ 15 := pow_pos hY 15
  have hY20 : 0 < Yv ^ 20 := pow_pos hY 20
  have hstep1 : 8 * (Xv ^ 52 + M) / Xv ^ 60 ≤ 16 / Xv ^ 8 := by
    have hadd : 8 * (Xv ^ 52 + M) ≤ 16 * Xv ^ 52 := by linarith
    have hsplit : 16 / Xv ^ 8 = 16 * Xv ^ 52 / Xv ^ 60 := by
      field_simp [hX.ne']
    rw [hsplit]
    exact div_le_div_of_nonneg_right hadd hX60.le
  have h32_le_X7 : (32 : ℝ) ≤ Xv ^ 7 := by
    have := pow_le_pow_right₀ hX_ge1 (by decide : 1 ≤ 7); rw [pow_one] at this; linarith
  have hstep2 : 16 / Xv ^ 8 ≤ 1 / (2 * Yv ^ 15) := by
    rw [div_le_div_iff₀ hX8 (mul_pos (by norm_num) hY15)]
    have hmul := mul_le_mul h32_le_X7 (hY15_le_t.trans htX) hY15.le (pow_nonneg hX.le 7)
    calc 16 * (2 * Yv ^ 15) = 32 * Yv ^ 15 := by ring
      _ ≤ Xv ^ 7 * Xv := hmul
      _ = 1 * Xv ^ 8 := by ring
  have hfrac2 : 1 / Yv ^ 20 ≤ 1 / (2 * Yv ^ 15) := by
    rw [div_le_div_iff₀ hY20 (mul_pos (by norm_num) hY15)]
    have hY5 : (2 : ℝ) ≤ Yv ^ 5 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Yv) (by decide : 1 ≤ 5)
      rw [pow_one] at this; linarith
    calc 1 * (2 * Yv ^ 15) = 2 * Yv ^ 15 := by ring
      _ ≤ Yv ^ 5 * Yv ^ 15 := mul_le_mul_of_nonneg_right hY5 hY15.le
      _ = 1 * Yv ^ 20 := by ring
  have hG_step : 2 * g * ((ic0 + vol * s) + (ic + vol * s)) / (a * Pv) ≤
      8 * (Xv ^ 52 + M) / Xv ^ 60 * s := by
    calc _ ≤ 4 * (a * (2 * Pv / Xv ^ 60)) * (Xv ^ 52 + M) * s / (a * Pv) :=
          div_le_div_of_nonneg_right hnum2 haP.le
      _ = 8 * (Xv ^ 52 + M) / Xv ^ 60 * s := hterm1
  have hD_step : iD / (a * Pv) ≤ 1 / Yv ^ 20 * s := by
    calc iD / (a * Pv) ≤ (a * (s * Pv / Yv ^ 20)) / (a * Pv) :=
          div_le_div_of_nonneg_right hd' haP.le
      _ = 1 / Yv ^ 20 * s := by field_simp [ha.ne', hP.ne']
  have hsum_frac : 8 * (Xv ^ 52 + M) / Xv ^ 60 + 1 / Yv ^ 20 ≤ 1 / Yv ^ 15 := by
    have hhalf : 1 / (2 * Yv ^ 15) + 1 / (2 * Yv ^ 15) = 1 / Yv ^ 15 := by
      field_simp [hY15.ne']; ring
    linarith [hstep1.trans hstep2]
  rw [add_div]
  calc _ ≤ 8 * (Xv ^ 52 + M) / Xv ^ 60 * s + 1 / Yv ^ 20 * s := add_le_add hG_step hD_step
    _ = (8 * (Xv ^ 52 + M) / Xv ^ 60 + 1 / Yv ^ 20) * s := by ring
    _ ≤ (1 / Yv ^ 15) * s := mul_le_mul_of_nonneg_right hsum_frac hs.le
    _ = s / Yv ^ 15 := by ring

private lemma aux_young {r a b : ℝ} (hr : 0 < r) : a * b ≤ a ^ 2 / r + r * b ^ 2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ hr]
  linarith [sq_nonneg (a - r * b / 2), sq_nonneg (r * b)]

set_option maxRecDepth 4096 in
private lemma aux_param_pos (u : ParamV) :
    (0 : ℝ) < u.X ∧ (0 : ℝ) < u.P ∧ (0 : ℝ) < (u.Y : ℝ) ∧
    (0 : ℝ) < (u.base.t : ℝ) ∧ (u.base.t : ℝ) ≤ u.X := by
  have hX_eq : u.X = (2 : ℝ) ^ u.base.t := by
    change ((Param.pow2Aux u.base.t).val : ℝ) = (2 : ℝ) ^ u.base.t
    simp [Param.pow2Aux]
  have hX_pos : (0 : ℝ) < u.X := by rw [hX_eq]; exact pow_pos (by norm_num) _
  have hP_pos : (0 : ℝ) < u.P := by
    change 0 < (u.big.X) ^ 100
    have : u.big.X = (2 : ℝ) ^ u.big.t := by
      change ((Param.pow2Aux u.big.t).val : ℝ) = (2 : ℝ) ^ u.big.t
      simp [Param.pow2Aux]
    rw [this]; exact pow_pos (pow_pos (by norm_num) _) 100
  have hY_pos : (0 : ℝ) < (u.Y : ℝ) := lt_of_lt_of_le (Real.exp_pos _) u.y_big
  have ht_pos : (0 : ℝ) < (u.base.t : ℝ) := lt_of_lt_of_le (Real.exp_pos _) u.base.t_big
  have ht_le_X : (u.base.t : ℝ) ≤ u.X := by
    rw [hX_eq]; exact_mod_cast (Nat.lt_two_pow_self (n := u.base.t)).le
  exact ⟨hX_pos, hP_pos, hY_pos, ht_pos, ht_le_X⟩

private lemma aux_proxy_const_bounds :
    (0 : ℝ) ≤ 1e21 ∧ (1e21 : ℝ) + 1 ≤ Real.exp 1e100 ∧ (32 : ℝ) ≤ Real.exp 1e100 := by
  have h1 : (1e21 : ℝ) ≤ (1e100 : ℝ) := by norm_num
  have h2 : (32 : ℝ) ≤ (1e100 : ℝ) := by norm_num
  have h3 : (1e100 : ℝ) + 1 ≤ Real.exp 1e100 := Real.add_one_le_exp (1e100 : ℝ)
  exact ⟨by norm_num, by linarith, by linarith⟩

private lemma aux_proxy_int {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
    (u : ParamV) {s g a : ℝ} {c₀ c D : ℝ → ℝ}
    (i0 : Integrable c₀ (volume.restrict I))
    (i1 : Integrable c (volume.restrict I))
    (id : Integrable D (volume.restrict I)) :
    Integrable (fun t => proxyV u s g a (c₀ t) (c t) (D t)) (volume.restrict I) ∧
    (∫ t in I, proxyV u s g a (c₀ t) (c t) (D t)) =
      (2 * g * (((∫ t in I, c₀ t) + volume.real I * s) +
        ((∫ t in I, c t) + volume.real I * s)) + ∫ t in I, D t) / (a * u.P) := by
  have hconst : Integrable (fun _ : ℝ => s) (volume.restrict I) := integrable_const _
  have h0s : Integrable (fun t => c₀ t + s) (volume.restrict I) := i0.add hconst
  have h1s : Integrable (fun t => c t + s) (volume.restrict I) := i1.add hconst
  have hj : Integrable (fun t => 2 * g * ((c₀ t + s) + (c t + s))) (volume.restrict I) :=
    (h0s.add h1s).const_mul _
  refine ⟨(hj.add id).div_const _, ?_⟩
  unfold proxyV
  rw [integral_div, integral_add hj id, integral_const_mul, integral_add h0s h1s,
    integral_add i0 hconst, integral_add i1 hconst, setIntegral_const, smul_eq_mul]

set_option maxRecDepth 4096 in
private lemma aux_proxy {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
    (u : ParamV) {s g a : ℝ} {c₀ c D : ℝ → ℝ}
    (hi : volume.real I ≤ 1e21) (hs : 0 < s) (hg : 0 < g) (ha : 0 < a)
    (hga : g ≤ a * (2 * u.P / u.X ^ 60))
    (h0 : SmallIntegral I c₀ (u.X ^ 52 * s))
    (hc : SmallIntegral I c (u.X ^ 52 * s))
    (hd : SmallIntegral I D (a * (s * u.P / (u.Y : ℝ) ^ 20))) :
    SmallIntegral I (fun t => proxyV u s g a (c₀ t) (c t) (D t)) (s / (u.Y : ℝ) ^ 15) := by
  obtain ⟨hX_pos, hP_pos, hY_pos, ht_pos, ht_le_X⟩ := aux_param_pos u
  obtain ⟨hM_nn, hM_le, h32_le⟩ := aux_proxy_const_bounds
  obtain ⟨hint, heq⟩ := aux_proxy_int u h0.1 hc.1 hd.1
  refine ⟨hint, ?_⟩
  rw [heq]
  have hy_small' : (u.Y : ℝ) ≤ (u.base.t : ℝ) ^ (1 / 100000000 : ℝ) := by
    rw [show (1 / 100000000 : ℝ) = 1e-8 by norm_num]; exact u.y_small
  exact proxy_arith_key hs hg ha hX_pos hY_pos hP_pos ht_pos
    hM_nn hM_le h32_le u.y_big u.base.t_big hy_small' ht_le_X hi hga h0.2 hc.2 hd.2

private lemma aux_ahead {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)] {n k : ℕ}
    (u : ParamV) {s v : ℝ} {z : ℝ → ℝ} {c : Step n k → Bool → ℝ → ℝ}
    (hm : MeasurableSet I) (_hi : volume.real I ≤ 1e21) (_hs : 0 < s) (_hn : 0 < n)
    (zi : IntegrableOn z I volume)
    (hz : s / (u.Y : ℝ) ^ 7 ≤ ∫ t in I, z t)
    (hc : ∀ i b, SmallIntegral I (c i b) (s / (u.Y : ℝ) ^ 15))
    (hstrict : volume.real I * (v * s) + width * ((n : ℝ) * (k : ℝ) * 2 * (s / (u.Y : ℝ) ^ 15)) <
      (n : ℝ) * (s / (u.Y : ℝ) ^ 7)) :
    ∃ t ∈ I, AheadV v s (z t) (fun i b => c i b t) := by
  have j (i : Step n k) : Integrable (fun t => ∑ b : Bool, c i b t) (volume.restrict I) :=
    integrable_finsetSum _ (fun b _ => (hc i b).1)
  have js : Integrable (fun t => ∑ i : Step n k, ∑ b : Bool, c i b t) (volume.restrict I) :=
    integrable_finsetSum Finset.univ (fun i _ => j i)
  by_contra! h
  have h' (t) (ht : t ∈ I) :
      (n : ℝ) * z t ≤ v * s + width * ∑ i : Step n k, ∑ b : Bool, c i b t := by
    specialize h t ht
    unfold AheadV at h
    linarith
  have k₁ := setIntegral_mono_on (zi.const_mul (n : ℝ))
    ((integrable_const (v * s)).add (js.const_mul width)) hm h'
  simp only [Pi.add_apply] at k₁
  rw [integral_const_mul, integral_add (integrable_const _) (js.const_mul width),
    setIntegral_const, smul_eq_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => j i)] at k₁
  have k₂ : (∑ i : Step n k, ∫ t in I, ∑ b : Bool, c i b t) ≤
      ∑ _ : Step n k, ∑ _ : Bool, s / (u.Y : ℝ) ^ 15 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [integral_finsetSum _ (fun b _ => (hc i b).1)]
    exact Finset.sum_le_sum (fun b _ => (hc i b).2)
  simp only [Step, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at k₂
  have hw : 0 ≤ width := by unfold width; norm_num
  have hlow : (n : ℝ) * (s / (u.Y : ℝ) ^ 7) ≤ (n : ℝ) * ∫ t in I, z t :=
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n)
  have hhi : (∑ i : Step n k, ∫ t in I, ∑ b : Bool, c i b t) ≤
      (n : ℝ) * (k : ℝ) * 2 * (s / (u.Y : ℝ) ^ 15) := by linarith
  have := mul_le_mul_of_nonneg_left hhi hw
  linarith

private lemma aux_disc {ι : Type*} (e : Finset ι) (_he : e.Nonempty)
    (u : ParamV) {s : ℝ} (I : Set ℝ) (_hs : 0 < s)
    (X : ι → Type) [∀ i, Flags (X i)] [∀ i, CutTheory (X i)]
    (_hr : ∀ i, rate (X i) ≤ s * u.P)
    (x y : (i : ι) → X i)
    (_hd : (∑ i ∈ e, dist (x i) (y i) ^ 2) / (e.card : ℝ) ≤ s * u.P / u.L ^ (0.01 : ℝ)) :
    IntegrableOn (fun t => ∑ i ∈ e, dist (cut (x i) t) (cut (y i) t)) I volume :=
  (integrable_finsetSum e (fun i _ => CutTheory.integrable_dist_cut (x i) (y i))).integrableOn

theorem Conjectures.Bsd.ShaAvSfAssemblyThresholdDiscV2 :
    (Conjectures.Bsd.ShaAvSfFixV1.TermAsm.SfAssemblyThresholdDiscFixed) :=
  ⟨@aux_young, @aux_proxy, @aux_ahead, @aux_disc⟩
