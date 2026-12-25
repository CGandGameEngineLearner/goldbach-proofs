import Mathlib
import Conjectures.Bsd.ClosureUpperAirMidV1


noncomputable section
open Classical
open scoped Classical

namespace Farm10Freeze

open Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky

private lemma coarse_pos {r ℓ ballast : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ ballast) :
    0 < coarseK r ℓ ballast := by
  unfold coarseK
  have hl2 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  have hrl : 0 ≤ r * ℓ ^ 2 := mul_nonneg hr hl2
  nlinarith

private lemma coarse_ge_2rl {r ℓ ballast : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ ballast) :
    2 * (r * ℓ ^ 2) ≤ coarseK r ℓ ballast := by
  unfold coarseK
  have hl2 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  have hrl : 0 ≤ r * ℓ ^ 2 := mul_nonneg hr hl2
  nlinarith

private lemma coarse_ge_50b {r ℓ ballast : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ ballast) :
    50 * ballast ≤ coarseK r ℓ ballast := by
  unfold coarseK
  have hl2 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  have hrl : 0 ≤ r * ℓ ^ 2 := mul_nonneg hr hl2
  nlinarith

private lemma coarse_ge_100rl {r ℓ ballast : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ ballast) :
    100 * (r * ℓ ^ 2) ≤ coarseK r ℓ ballast := by
  unfold coarseK
  have hl2 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  have hrl : 0 ≤ r * ℓ ^ 2 := mul_nonneg hr hl2
  nlinarith

private lemma coarse_budget_proof :
    (∀ (r ℓ ballast : ℝ), 0 ≤ r → 0 ≤ ℓ → 0 ≤ ballast →
      0 < coarseK r ℓ ballast ∧
      2 * (r * ℓ ^ 2) ≤ coarseK r ℓ ballast ∧
      50 * ballast ≤ coarseK r ℓ ballast) ∧
    (∀ (r ℓ ballast a b t δ heat θ x sInv q depthChill : ℝ),
      0 ≤ r → 0 ≤ ℓ → 0 ≤ ballast →
      0 < a → a < b → b ≤ 2 * a → 0 < t →
      0 < δ → 0 < heat → heat ≤ δ → δ < heat * ℓ ^ 2 →
      0 ≤ θ → |x / Real.sqrt a| ≤ θ →
      0 ≤ sInv → sInv ≤ 1 →
      0 ≤ q → 0 ≤ depthChill → depthChill ≤ 5 * q * δ →
      x ^ 2 ≤ θ ^ 2 * a ∧
      r * x ^ 2 / heat * (1 + sInv) ≤ coarseK r ℓ ballast * θ ^ 2 / δ * a ∧
      t * (a⁻¹ - b⁻¹) ≤ t * Real.log (b / a) / a ∧
      2 * (ballast * (depthChill + (20 * q) * heat)) ≤ coarseK r ℓ ballast * q * δ) := by
  constructor
  · intro r ℓ ballast hr hl hb
    exact ⟨coarse_pos hr hb, coarse_ge_2rl hr hb, coarse_ge_50b hr hb⟩
  · intro r ℓ ballast a b t δ heat θ x sInv q depthChill hr hl hb ha hab hb2a ht
      hδ hheat hheatδ hδheatl hθ hx hsInv0 hsInv1 hq hdc hdcq
    have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) hx
    have hx2 : x ^ 2 ≤ θ ^ 2 * a := by
      have hsq1 : (|x / Real.sqrt a|) ^ 2 ≤ θ ^ 2 := by
        nlinarith [abs_nonneg (x / Real.sqrt a), hx, hθ0]
      have hsq2 : (x / Real.sqrt a) ^ 2 ≤ θ ^ 2 := by
        rwa [sq_abs] at hsq1
      have hsqrt2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
      have hdiv : x ^ 2 / a ≤ θ ^ 2 := by
        have heq : x ^ 2 / a = (x / Real.sqrt a) ^ 2 := by
          rw [div_pow, hsqrt2]
        rw [heq]
        exact hsq2
      exact (div_le_iff₀ ha).mp hdiv
    have hθa_nonneg : 0 ≤ θ ^ 2 * a := mul_nonneg (sq_nonneg θ) ha.le
    have h2 : r * x ^ 2 / heat * (1 + sInv) ≤ coarseK r ℓ ballast * θ ^ 2 / δ * a := by
      have hrl : 0 ≤ r * ℓ ^ 2 := mul_nonneg hr (sq_nonneg ℓ)
      have hcoarse_ge : 100 * (r * ℓ ^ 2) ≤ coarseK r ℓ ballast :=
        coarse_ge_100rl hr hb
      have hδheat : 2 * r * δ ≤ coarseK r ℓ ballast * heat := by
        have h1 : 2 * r * δ ≤ 2 * r * (heat * ℓ ^ 2) := by
          have := mul_le_mul_of_nonneg_left (le_of_lt hδheatl) hr
          nlinarith
        have h2 : 2 * r * (heat * ℓ ^ 2) ≤ 100 * heat * (r * ℓ ^ 2) := by
          nlinarith
        have h3 : 100 * heat * (r * ℓ ^ 2) ≤ heat * coarseK r ℓ ballast := by
          have hh := mul_le_mul_of_nonneg_left hcoarse_ge hheat.le
          nlinarith
        linarith
      have hcoef : 2 * r / heat ≤ coarseK r ℓ ballast / δ := by
        rw [div_le_div_iff₀ hheat hδ]
        nlinarith
      have hstep1 : r * x ^ 2 / heat * (1 + sInv) ≤ (2 * r / heat) * (θ ^ 2 * a) := by
        have hratio : r * x ^ 2 / heat * (1 + sInv) =
            (r / heat) * x ^ 2 * (1 + sInv) := by ring
        have h1 : (r / heat) * x ^ 2 * (1 + sInv) ≤
            (r / heat) * (θ ^ 2 * a) * (1 + sInv) := by
          have hrh : 0 ≤ r / heat := div_nonneg hr hheat.le
          have hx2a : 0 ≤ θ ^ 2 * a := hθa_nonneg
          have := mul_le_mul_of_nonneg_left hx2 hrh
          have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ 1 + sInv)
          nlinarith
        have h2 : (r / heat) * (θ ^ 2 * a) * (1 + sInv) ≤
            (r / heat) * (θ ^ 2 * a) * 2 := by
          have hrh : 0 ≤ r / heat := div_nonneg hr hheat.le
          have := mul_le_mul_of_nonneg_left (by linarith : (1 + sInv) ≤ 2)
            (mul_nonneg hrh hθa_nonneg)
          nlinarith
        have h3 : (r / heat) * (θ ^ 2 * a) * 2 = (2 * r / heat) * (θ ^ 2 * a) := by ring
        rw [hratio]
        linarith
      have hstep2 : (2 * r / heat) * (θ ^ 2 * a) ≤
          (coarseK r ℓ ballast / δ) * (θ ^ 2 * a) := by
        exact mul_le_mul_of_nonneg_right hcoef hθa_nonneg
      have hR : (coarseK r ℓ ballast / δ) * (θ ^ 2 * a) =
          coarseK r ℓ ballast * θ ^ 2 / δ * a := by ring
      linarith
    have h3 : t * (a⁻¹ - b⁻¹) ≤ t * Real.log (b / a) / a := by
      have hb0 : 0 < b := lt_trans ha hab
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha)
      have hratio : 1 - a / b = 1 - (b / a)⁻¹ := by
        field_simp [ha.ne', hb0.ne']
      have hinv : a⁻¹ - b⁻¹ = (1 / a) * (1 - a / b) := by
        field_simp [ha.ne', hb0.ne']
      have hmain : a⁻¹ - b⁻¹ ≤ Real.log (b / a) / a := by
        rw [hinv, hratio]
        have h1 : 0 ≤ 1 / a := by positivity
        have hm := mul_le_mul_of_nonneg_left hlog h1
        have heq : Real.log (b / a) / a = (1 / a) * Real.log (b / a) := by ring
        rw [heq]
        exact hm
      have := mul_le_mul_of_nonneg_left hmain ht.le
      have heq : t * (Real.log (b / a) / a) = t * Real.log (b / a) / a := by ring
      rwa [heq] at this
    have h4 : 2 * (ballast * (depthChill + (20 * q) * heat)) ≤
        coarseK r ℓ ballast * q * δ := by
      have hheatq : (20 * q) * heat ≤ (20 * q) * δ := by
        exact mul_le_mul_of_nonneg_left hheatδ (by nlinarith [hq])
      have hsum : depthChill + (20 * q) * heat ≤ 25 * q * δ := by
        have h5 : depthChill ≤ 5 * q * δ := hdcq
        have h20 : (20 * q) * heat ≤ 20 * q * δ := by
          have := mul_le_mul_of_nonneg_left hheatδ hq
          nlinarith
        nlinarith
      have hball : ballast * (depthChill + (20 * q) * heat) ≤
          ballast * (25 * q * δ) := mul_le_mul_of_nonneg_left hsum hb
      have h50 : 50 * ballast ≤ coarseK r ℓ ballast := coarse_ge_50b hr hb
      have hqd : 0 ≤ q * δ := mul_nonneg hq hδ.le
      calc 2 * (ballast * (depthChill + (20 * q) * heat))
          ≤ 2 * (ballast * (25 * q * δ)) := by linarith
        _ = 50 * ballast * (q * δ) := by ring
        _ ≤ coarseK r ℓ ballast * (q * δ) :=
            mul_le_mul_of_nonneg_right h50 hqd
        _ = coarseK r ℓ ballast * q * δ := by ring
    exact ⟨hx2, h2, h3, h4⟩

end Farm10Freeze

theorem Conjectures.Bsd.UpperAmFreezeCoarseBudget : (Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.AmFreezeCoarseBudget) := by
  exact Farm10Freeze.coarse_budget_proof

