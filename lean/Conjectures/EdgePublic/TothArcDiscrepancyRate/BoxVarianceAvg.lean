import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVariancePrep
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseCapacity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAvg

open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVariancePrep
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseCapacity
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign

/-!
# Section 15.4 Expectation Bound and Finite-Grid Layer-Cake Summation for Box-Averaged `sHit`

Pure Mathlib (finite sums only, no MeasureTheory):
1. Elementary real power, expectation Cauchy-Schwarz, and finite-grid layer-cake summation lemmas.
2. `prob_numActiveForced_gt_le`: Markov bound `P(4 * numActiveForced ex > N) ≤ 4 * d * V * β / N`.
3. `expect_highFrac_le_Q15_4`: pointwise-in-`h` expectation bound on `|B|⁻¹ |{i ∈ B \ {x} : f(i) > 2h}|`
   by averaging over usable quiet slices and applying `highPotential_assignment_Q15_2`,
   `CoarseCapacity.multiSource_capacity_Q11_Q12`, `CoarseCapacity.coarse_mean_tail_Q10`,
   and `CoarseGeometry.radius_tail_Q7`.
4. `box_sHit_avg_of_geom_bounds`: finite-grid layer-cake summation over `h_k = (k+1)/(4*M)` yielding
   the full abstract §15.4 box-averaged `sHit` bound `O(r^(2-d) + (q*V)⁻¹ + p_G + O(1/N) + exp(-c m^γ))`.
-/

section ElementaryPowerAndGrid

lemma rpow_subadd_le {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, add_zero, Real.zero_rpow hθ0.ne', add_zero]
  have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ θ :=
    Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ha hab_pos.le)
      ((div_le_one hab_pos).mpr (by linarith)) hθ0.le hθ1 |> fun h => by simpa using h
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ θ :=
    Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hb hab_pos.le)
      ((div_le_one hab_pos).mpr (by linarith)) hθ0.le hθ1 |> fun h => by simpa using h
  have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := by
    have hadd : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self hab_pos.ne']
    linarith
  rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hab_pos θ), one_mul] at hsum
  exact hsum

lemma rpow_le_one_add_pow {x α : ℝ} {k : ℕ} (hx : 0 ≤ x) (hα0 : 0 ≤ α) (hαk : α ≤ (k : ℝ)) :
    x ^ α ≤ 1 + x ^ k := by
  by_cases hx1 : x ≤ 1
  · have h1 : x ^ α ≤ 1 := Real.rpow_le_one hx hx1 hα0
    linarith [pow_nonneg hx k]
  · push Not at hx1
    have h1 : x ^ α ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hαk
    rw [Real.rpow_natCast] at h1
    linarith

lemma weighted_rpow_prod_le {Ω : Type*} [Fintype Ω] {w A B : Ω → ℝ}
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (hA_nn : ∀ ω, 0 ≤ A ω) (hB_nn : ∀ ω, 0 ≤ B ω)
    {d : ℕ} (hd : 1 ≤ d) {lam MA MB : ℝ} (hlam0 : 0 < lam) (hlam2 : 2 * lam ≤ 4)
    (hMA_nn : 0 ≤ MA) (hMB_nn : 0 ≤ MB)
    (hA_bd : ∑ ω : Ω, w ω * A ω ≤ MA) (hB_bd : ∑ ω : Ω, w ω * (B ω) ^ 4 ≤ MB) :
    ∑ ω : Ω, w ω * ((A ω) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (B ω) ^ lam) ≤
      Real.sqrt (1 + MA) * Real.sqrt (1 + MB) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (univ : Finset Ω))
    (f := fun ω => Real.sqrt (w ω) * (A ω) ^ ((1 : ℝ) / (2 * (d : ℝ))))
    (g := fun ω => Real.sqrt (w ω) * (B ω) ^ lam)
  have hLHS : ∑ ω : Ω, (Real.sqrt (w ω) * (A ω) ^ ((1 : ℝ) / (2 * (d : ℝ)))) *
      (Real.sqrt (w ω) * (B ω) ^ lam) =
      ∑ ω : Ω, w ω * ((A ω) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (B ω) ^ lam) := by
    apply Finset.sum_congr rfl; intro ω _
    calc (Real.sqrt (w ω) * (A ω) ^ ((1 : ℝ) / (2 * (d : ℝ)))) * (Real.sqrt (w ω) * (B ω) ^ lam)
        = (Real.sqrt (w ω) * Real.sqrt (w ω)) * ((A ω) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (B ω) ^ lam) := by ring
      _ = w ω * ((A ω) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (B ω) ^ lam) := by rw [Real.mul_self_sqrt (hw_nn ω)]
  have hFA : ∑ ω : Ω, (Real.sqrt (w ω) * (A ω) ^ ((1 : ℝ) / (2 * (d : ℝ)))) ^ 2 ≤ 1 + MA := by
    calc ∑ ω : Ω, (Real.sqrt (w ω) * (A ω) ^ ((1 : ℝ) / (2 * (d : ℝ)))) ^ 2
        = ∑ ω : Ω, w ω * (A ω) ^ ((1 : ℝ) / (d : ℝ)) := by
          apply Finset.sum_congr rfl; intro ω _
          rw [mul_pow, Real.sq_sqrt (hw_nn ω), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (hA_nn ω)]
          congr 2; push_cast; field_simp [hd_pos.ne']
      _ ≤ ∑ ω : Ω, w ω * (1 + A ω) := by
          apply Finset.sum_le_sum; intro ω _
          apply mul_le_mul_of_nonneg_left _ (hw_nn ω)
          have h := rpow_le_one_add_pow (α := (1 : ℝ) / (d : ℝ)) (k := 1) (hA_nn ω) (by positivity)
            (by rw [Nat.cast_one, div_le_one hd_pos]; exact hd1)
          simpa using h
      _ = (∑ ω : Ω, w ω) + ∑ ω : Ω, w ω * A ω := by
          simp_rw [mul_add, mul_one]; exact Finset.sum_add_distrib
      _ ≤ 1 + MA := by rw [hw_sum]; linarith
  have hFB : ∑ ω : Ω, (Real.sqrt (w ω) * (B ω) ^ lam) ^ 2 ≤ 1 + MB := by
    calc ∑ ω : Ω, (Real.sqrt (w ω) * (B ω) ^ lam) ^ 2
        = ∑ ω : Ω, w ω * (B ω) ^ (2 * lam) := by
          apply Finset.sum_congr rfl; intro ω _
          rw [mul_pow, Real.sq_sqrt (hw_nn ω), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (hB_nn ω)]
          congr 2; push_cast; ring
      _ ≤ ∑ ω : Ω, w ω * (1 + (B ω) ^ 4) := by
          apply Finset.sum_le_sum; intro ω _
          apply mul_le_mul_of_nonneg_left _ (hw_nn ω)
          exact rpow_le_one_add_pow (k := 4) (hB_nn ω) (by linarith) (by norm_num; exact hlam2)
      _ = (∑ ω : Ω, w ω) + ∑ ω : Ω, w ω * (B ω) ^ 4 := by
          simp_rw [mul_add, mul_one]; exact Finset.sum_add_distrib
      _ ≤ 1 + MB := by rw [hw_sum]; linarith
  rw [hLHS] at hcs
  have hsq : (∑ ω : Ω, w ω * ((A ω) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (B ω) ^ lam)) ^ 2 ≤
      (1 + MA) * (1 + MB) :=
    hcs.trans (mul_le_mul hFA hFB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith))
  have hnn : 0 ≤ ∑ ω : Ω, w ω * ((A ω) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (B ω) ^ lam) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw_nn ω) (mul_nonneg (Real.rpow_nonneg (hA_nn ω) _)
      (Real.rpow_nonneg (hB_nn ω) _))
  rw [← Real.sqrt_sq hnn]
  exact (Real.sqrt_le_sqrt hsq).trans (le_of_eq (Real.sqrt_mul (by linarith) (1 + MB)))

lemma weighted_rpow_single_le {Ω : Type*} [Fintype Ω] {w A : Ω → ℝ}
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1) (hA_nn : ∀ ω, 0 ≤ A ω)
    {d : ℕ} (hd : 1 ≤ d) {MA : ℝ} (hA_bd : ∑ ω : Ω, w ω * A ω ≤ MA) :
    ∑ ω : Ω, w ω * (A ω) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ 1 + MA := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  calc ∑ ω : Ω, w ω * (A ω) ^ ((1 : ℝ) / (2 * (d : ℝ)))
      ≤ ∑ ω : Ω, w ω * (1 + A ω) := by
        apply Finset.sum_le_sum; intro ω _
        apply mul_le_mul_of_nonneg_left _ (hw_nn ω)
        have h := rpow_le_one_add_pow (α := (1 : ℝ) / (2 * (d : ℝ))) (k := 1) (hA_nn ω) (by positivity)
          (by rw [Nat.cast_one, div_le_one (by positivity)]; linarith)
        simpa using h
    _ = (∑ ω : Ω, w ω) + ∑ ω : Ω, w ω * A ω := by
        simp_rw [mul_add, mul_one]; exact Finset.sum_add_distrib
    _ ≤ 1 + MA := by rw [hw_sum]; linarith

lemma expect_min_one_mul_le {Ω : Type*} [Fintype Ω] {w Y : Ω → ℝ}
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    {CY Z : ℝ} (hCY : 1 ≤ CY) (hZ : 0 ≤ Z)
    (hY : ∑ ω : Ω, w ω * Y ω ≤ CY) :
    ∑ ω : Ω, w ω * min 1 (Y ω * Z) ≤ CY * min 1 Z := by
  have h1 : ∑ ω : Ω, w ω * min 1 (Y ω * Z) ≤ CY := by
    calc ∑ ω : Ω, w ω * min 1 (Y ω * Z)
        ≤ ∑ ω : Ω, w ω * 1 := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (min_le_left _ _) (hw_nn ω)
      _ = 1 := by simp [hw_sum]
      _ ≤ CY := hCY
  have h2 : ∑ ω : Ω, w ω * min 1 (Y ω * Z) ≤ CY * Z := by
    calc ∑ ω : Ω, w ω * min 1 (Y ω * Z)
        ≤ ∑ ω : Ω, w ω * (Y ω * Z) := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hw_nn ω)
      _ = (∑ ω : Ω, w ω * Y ω) * Z := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ω _; ring
      _ ≤ CY * Z := mul_le_mul_of_nonneg_right hY hZ
  have hmin : min CY (CY * Z) = CY * min 1 Z := by
    rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ CY), mul_one]
  rw [← hmin]
  exact le_min h1 h2

/-- Finite uniform grid layer-cake bound for any `a ∈ [0, 1]` and `M ≥ 1`:
`a ≤ 1/M + (1/M) * #{k ∈ range M | 2 * ((k+1) / (4*M)) < a}`. -/
lemma val_le_grid_sum {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    a ≤ (1 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ) *
      ∑ k ∈ range M, if 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < a then (1 : ℝ) else 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases ha_half : 1 / 2 < a
  · have hall : ∀ k ∈ range M, 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < a := by
      intro k hk
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
      have hle : 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) ≤ 1 / 2 := by
        rw [show 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) = ((k + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hsum : (∑ k ∈ range M, if 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < a then (1 : ℝ) else 0) = (M : ℝ) := by
      calc _ = ∑ _k ∈ range M, (1 : ℝ) := Finset.sum_congr rfl fun k hk => by rw [if_pos (hall k hk)]
        _ = (M : ℝ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [hsum, one_div_mul_cancel hMpos.ne']
    have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith
  · push Not at ha_half
    by_cases hsmall : 2 * (M : ℝ) * a ≤ 1
    · have ha_le : a ≤ (1 : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos]; nlinarith
      have hnn : 0 ≤ (1 : ℝ) / (M : ℝ) *
          ∑ k ∈ range M, if 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < a then (1 : ℝ) else 0 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      linarith
    · push Not at hsmall
      let c : ℕ := Nat.ceil (2 * (M : ℝ) * a) - 1
      have hceil_ge2 : 2 ≤ Nat.ceil (2 * (M : ℝ) * a) := by
        have h1 : 1 < Nat.ceil (2 * (M : ℝ) * a) := Nat.lt_ceil.mpr (by simpa using hsmall)
        omega
      have hceil_leM : Nat.ceil (2 * (M : ℝ) * a) ≤ M :=
        Nat.ceil_le.mpr (by nlinarith)
      have hc_le : c ≤ M := by dsimp only [c]; omega
      have hlt_c : ∀ k ∈ range c, 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < a := by
        intro k hk
        have hk_lt : k + 1 < Nat.ceil (2 * (M : ℝ) * a) := by
          have := mem_range.mp hk; dsimp only [c] at this; omega
        have hk_real : ((k + 1 : ℕ) : ℝ) < 2 * (M : ℝ) * a := by
          by_contra hge; push Not at hge
          have := Nat.ceil_le.mpr hge
          omega
        have heq : 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) = ((k + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) := by ring
        rw [heq, div_lt_iff₀ (by positivity)]
        linarith
      have hsum_ge : (c : ℝ) ≤
          ∑ k ∈ range M, if 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < a then (1 : ℝ) else 0 := by
        calc (c : ℝ) = ∑ _k ∈ range c, (1 : ℝ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
          _ = ∑ k ∈ range c, if 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < a then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun k hk => by rw [if_pos (hlt_c k hk)]
          _ ≤ ∑ k ∈ range M, if 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < a then (1 : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hc_le)
                fun _ _ _ => by split_ifs <;> norm_num
      have hceil_eq : (1 : ℝ) + (c : ℝ) = (Nat.ceil (2 * (M : ℝ) * a) : ℝ) := by
        have hnat : 1 + c = Nat.ceil (2 * (M : ℝ) * a) := by dsimp only [c]; omega
        exact_mod_cast hnat
      have hceil_ge : 2 * (M : ℝ) * a ≤ (Nat.ceil (2 * (M : ℝ) * a) : ℝ) := Nat.le_ceil _
      have hRHS_ge : 2 * a ≤ (1 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ) * (c : ℝ) := by
        rw [show (1 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ) * (c : ℝ) = (1 + (c : ℝ)) / (M : ℝ) by ring,
          hceil_eq, le_div_iff₀ hMpos]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ))
      linarith

/-- Elementary convexity step for `α > 1` via `Real.add_one_le_exp` (no calculus):
`(x + 1) ^ (-α) ≤ (x ^ (1 - α) - (x + 1) ^ (1 - α)) / (α - 1)` for `x > 0`. -/
lemma rpow_neg_step_le_sub_gt_one {x α : ℝ} (hx : 0 < x) (hα : 1 < α) :
    (x + 1) ^ (-α) ≤ (x ^ (1 - α) - (x + 1) ^ (1 - α)) / (α - 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hlog : 1 / (x + 1) ≤ Real.log ((x + 1) / x) := by
    have hexp_neg : 1 - 1 / (x + 1) ≤ Real.exp (-(1 / (x + 1))) := by
      have := Real.add_one_le_exp (-(1 / (x + 1))); linarith
    have hfrac : 1 - 1 / (x + 1) = x / (x + 1) := by field_simp [hx1.ne']; ring
    rw [hfrac] at hexp_neg
    have hinv : Real.exp (1 / (x + 1)) ≤ (x + 1) / x := by
      rw [Real.exp_neg] at hexp_neg
      have h1 := inv_anti₀ (div_pos hx hx1) hexp_neg
      simpa [inv_div] using h1
    calc 1 / (x + 1) = Real.log (Real.exp (1 / (x + 1))) := (Real.log_exp _).symm
      _ ≤ Real.log ((x + 1) / x) := Real.log_le_log (Real.exp_pos _) hinv
  have hrpow : 1 + (α - 1) / (x + 1) ≤ ((x + 1) / x) ^ (α - 1) := by
    have h1 : 1 + (α - 1) / (x + 1) ≤ Real.exp ((α - 1) / (x + 1)) := by
      have := Real.add_one_le_exp ((α - 1) / (x + 1)); linarith
    have h2 : Real.exp ((α - 1) / (x + 1)) ≤ Real.exp ((α - 1) * Real.log ((x + 1) / x)) :=
      Real.exp_le_exp.mpr (by
        rw [show (α - 1) / (x + 1) = (α - 1) * (1 / (x + 1)) by ring]
        exact mul_le_mul_of_nonneg_left hlog hα1.le)
    have h3 : ((x + 1) / x) ^ (α - 1) = Real.exp ((α - 1) * Real.log ((x + 1) / x)) := by
      rw [Real.rpow_def_of_pos (div_pos hx1 hx)]; ring_nf
    linarith
  rw [le_div_iff₀ hα1]
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_pos_of_pos hx1 (1 - α)).le
  have hLHS : (x + 1) ^ (1 - α) * (1 + (α - 1) / (x + 1)) =
      (x + 1) ^ (1 - α) + (x + 1) ^ (-α) * (α - 1) := by
    have h1 : (x + 1) ^ (1 - α) / (x + 1) = (x + 1) ^ (-α) := by
      rw [← Real.rpow_sub_one hx1.ne', show 1 - α - 1 = -α by ring]
    rw [mul_add, mul_one, mul_div_left_comm, h1]; ring
  have hRHS : (x + 1) ^ (1 - α) * ((x + 1) / x) ^ (α - 1) = x ^ (1 - α) := by
    rw [Real.div_rpow hx1.le hx.le, ← mul_div_assoc, ← Real.rpow_add hx1,
      show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero, one_div,
      ← Real.rpow_neg hx.le, show -(α - 1) = 1 - α by ring]
  rw [hLHS, hRHS] at hmul
  linarith

/-- Elementary concavity step for `0 < θ < 1` via weighted AM-GM (no calculus):
`(x + 1) ^ (-θ) ≤ ((x + 1) ^ (1 - θ) - x ^ (1 - θ)) / (1 - θ)` for ALL `x ≥ 0`. -/
lemma rpow_neg_step_le_sub_lt_one {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (x + 1) ^ (-θ) ≤ ((x + 1) ^ (1 - θ) - x ^ (1 - θ)) / (1 - θ) := by
  have hx1 : 0 < x + 1 := by linarith
  have hr : 0 < 1 - θ := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted hr.le hθ0.le
    (div_nonneg hx hx1.le) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm (Real.rpow_pos_of_pos hx1 (1 - θ)).le
  have hLHS : (x + 1) ^ (1 - θ) * (x / (x + 1)) ^ (1 - θ) = x ^ (1 - θ) := by
    rw [Real.div_rpow hx hx1.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx1 (1 - θ)).ne']
  have hRHS : (x + 1) ^ (1 - θ) * ((1 - θ) * (x / (x + 1)) + θ) =
      (x + 1) ^ (1 - θ) - (1 - θ) * (x + 1) ^ (-θ) := by
    have hx_sub : (1 - θ) * (x / (x + 1)) + θ = 1 - (1 - θ) / (x + 1) := by
      field_simp [hx1.ne']; ring
    have h1 : (x + 1) ^ (1 - θ) / (x + 1) = (x + 1) ^ (-θ) := by
      rw [← Real.rpow_sub_one hx1.ne', show 1 - θ - 1 = -θ by ring]
    rw [hx_sub, mul_sub, mul_one, mul_div_left_comm, h1]
  rw [hLHS, hRHS] at hmul
  rw [le_div_iff₀ hr]
  linarith

/-- Finite uniform grid sum for `α > 1`:
`(1/M) * ∑_{k < M} min 1 ((h_k * A)^(-α)) ≤ (4 + 4 / (α - 1)) / A + 1/M`. -/
theorem grid_sum_min_rpow_gt_one {M : ℕ} (hM : 1 ≤ M) {α A : ℝ} (hα : 1 < α) (hA : 0 < A) :
    (1 / (M : ℝ)) * ∑ k ∈ range M,
      min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-α)) ≤
      (4 + 4 / (α - 1)) / A + 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hα1 : 0 < α - 1 := by linarith
  let k0 : ℕ := Nat.floor (4 * (M : ℝ) / A)
  let split : ℕ := min M (k0 + 1)
  have hsplit_le : split ≤ M := min_le_left _ _
  have hpart : range M = range split ∪ Ico split M := by
    ext k; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range split) (Ico split M) := by
    rw [Finset.disjoint_left]; intro k h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega
  rw [hpart, Finset.sum_union hdisj, mul_add]
  have hhead : (1 / (M : ℝ)) * ∑ k ∈ range split,
      min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-α)) ≤ 4 / A + 1 / (M : ℝ) := by
    have h1 : (∑ k ∈ range split, min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-α))) ≤ (split : ℝ) := by
      calc _ ≤ ∑ _k ∈ range split, (1 : ℝ) := Finset.sum_le_sum fun _ _ => min_le_left _ _
        _ = (split : ℝ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
    have h2 : (split : ℝ) ≤ 4 * (M : ℝ) / A + 1 := by
      have hs : split ≤ k0 + 1 := min_le_right _ _
      have hk0 : (k0 : ℝ) ≤ 4 * (M : ℝ) / A := Nat.floor_le (by positivity)
      have hsR : (split : ℝ) ≤ (k0 : ℝ) + 1 := by exact_mod_cast hs
      linarith
    calc (1 / (M : ℝ)) * ∑ k ∈ range split, _
        ≤ (1 / (M : ℝ)) * (4 * (M : ℝ) / A + 1) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = 4 / A + 1 / (M : ℝ) := by field_simp [hMpos.ne', hA.ne']
  have htail : (1 / (M : ℝ)) * ∑ k ∈ Ico split M,
      min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-α)) ≤ (4 / (α - 1)) / A := by
    by_cases hlt : M ≤ k0 + 1
    · have hsp : split = M := min_eq_left hlt
      rw [hsp, Finset.Ico_self, Finset.sum_empty, mul_zero]
      positivity
    · push Not at hlt
      have hsp : split = k0 + 1 := min_eq_right hlt.le
      rw [hsp]
      have htel : ∀ n : ℕ, k0 + 1 ≤ n →
          ∑ k ∈ Ico (k0 + 1) n, (((k : ℝ) ^ (1 - α) - ((k + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) =
            (((k0 + 1 : ℕ) : ℝ) ^ (1 - α) - (n : ℝ) ^ (1 - α)) / (α - 1) := by
        intro n hn
        induction n with
        | zero => omega
        | succ n' ih =>
          by_cases hge : k0 + 1 ≤ n'
          · rw [Nat.Ico_succ_right_eq_insert_Ico hge, Finset.sum_insert (by simp), ih hge]
            ring
          · have heq : n' + 1 = k0 + 1 := by omega
            rw [heq, Finset.Ico_self, Finset.sum_empty, sub_self, zero_div]
      have hsum_step : ∑ k ∈ Ico (k0 + 1) M, (((k + 1 : ℕ) : ℝ) ^ (-α)) ≤
          (((k0 + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
        calc ∑ k ∈ Ico (k0 + 1) M, (((k + 1 : ℕ) : ℝ) ^ (-α))
            ≤ ∑ k ∈ Ico (k0 + 1) M, (((k : ℝ) ^ (1 - α) - ((k + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) := by
              apply Finset.sum_le_sum; intro k hk
              have hk1 : 1 ≤ k := by have := (mem_Ico.mp hk).1; omega
              have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
              have hstep := rpow_neg_step_le_sub_gt_one hkpos hα
              simpa [Nat.cast_add, Nat.cast_one] using hstep
          _ = (((k0 + 1 : ℕ) : ℝ) ^ (1 - α) - (M : ℝ) ^ (1 - α)) / (α - 1) := htel M hlt.le
          _ ≤ (((k0 + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
              apply div_le_div_of_nonneg_right _ hα1.le
              have := Real.rpow_nonneg hMpos.le (1 - α)
              linarith
      have hterm_eq : ∀ k : ℕ, (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-α)) =
          (4 * (M : ℝ) / A) ^ α * ((k + 1 : ℕ) : ℝ) ^ (-α) := by
        intro k
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        rw [show (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A = ((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ) / A) by
          field_simp [hMpos.ne', hA.ne'],
          Real.div_rpow hkpos.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity),
          neg_neg, mul_comm]
      have hk0_gt : 4 * (M : ℝ) / A < ((k0 + 1 : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one (4 * (M : ℝ) / A)
        simpa [k0, Nat.cast_add, Nat.cast_one] using this
      have hpow_le : ((k0 + 1 : ℕ) : ℝ) ^ (1 - α) ≤ (4 * (M : ℝ) / A) ^ (1 - α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hk0_gt.le (by linarith)
      calc (1 / (M : ℝ)) * ∑ k ∈ Ico (k0 + 1) M, min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-α))
          ≤ (1 / (M : ℝ)) * ∑ k ∈ Ico (k0 + 1) M, (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-α)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => min_le_right _ _) (by positivity)
        _ = (1 / (M : ℝ)) * ((4 * (M : ℝ) / A) ^ α * ∑ k ∈ Ico (k0 + 1) M, ((k + 1 : ℕ) : ℝ) ^ (-α)) := by
            simp_rw [hterm_eq]; rw [← Finset.mul_sum]
        _ ≤ (1 / (M : ℝ)) * ((4 * (M : ℝ) / A) ^ α * ((((k0 + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_step (Real.rpow_nonneg (by positivity) _)) (by positivity)
        _ ≤ (1 / (M : ℝ)) * ((4 * (M : ℝ) / A) ^ α * (((4 * (M : ℝ) / A) ^ (1 - α)) / (α - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_le hα1.le)
              (Real.rpow_nonneg (by positivity) _)) (by positivity)
        _ = (4 / (α - 1)) / A := by
            rw [mul_div_assoc', ← Real.rpow_add (by positivity),
              show α + (1 - α) = 1 by ring, Real.rpow_one]
            field_simp [hMpos.ne', hA.ne', hα1.ne']
  calc _ ≤ (4 / A + 1 / (M : ℝ)) + (4 / (α - 1)) / A := add_le_add hhead htail
    _ = (4 + 4 / (α - 1)) / A + 1 / (M : ℝ) := by ring

/-- Finite uniform grid sum for `0 < θ < 1`:
`(1/M) * ∑_{k < M} min 1 ((h_k * A)^(-θ)) ≤ (4 / (1 - θ)) * A ^ (-θ)`. -/
theorem grid_sum_min_rpow_lt_one {M : ℕ} (hM : 1 ≤ M) {θ A : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hA : 0 < A) :
    (1 / (M : ℝ)) * ∑ k ∈ range M,
      min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-θ)) ≤
      (4 / (1 - θ)) * A ^ (-θ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hr : 0 < 1 - θ := by linarith
  have htel : ∀ n : ℕ,
      ∑ k ∈ range n, ((((k + 1 : ℕ) : ℝ) ^ (1 - θ) - (k : ℝ) ^ (1 - θ)) / (1 - θ)) =
        (n : ℝ) ^ (1 - θ) / (1 - θ) := by
    intro n
    induction n with
    | zero => simp [Real.zero_rpow hr.ne']
    | succ n' ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum_step : ∑ k ∈ range M, (((k + 1 : ℕ) : ℝ) ^ (-θ)) ≤ (M : ℝ) ^ (1 - θ) / (1 - θ) := by
    calc ∑ k ∈ range M, (((k + 1 : ℕ) : ℝ) ^ (-θ))
        ≤ ∑ k ∈ range M, ((((k + 1 : ℕ) : ℝ) ^ (1 - θ) - (k : ℝ) ^ (1 - θ)) / (1 - θ)) := by
          apply Finset.sum_le_sum; intro k _
          have h := rpow_neg_step_le_sub_lt_one (Nat.cast_nonneg k) hθ0 hθ1
          simpa [Nat.cast_add, Nat.cast_one] using h
      _ = (M : ℝ) ^ (1 - θ) / (1 - θ) := htel M
  have hterm_eq : ∀ k : ℕ, (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-θ)) =
      (4 * (M : ℝ)) ^ θ * A ^ (-θ) * ((k + 1 : ℕ) : ℝ) ^ (-θ) := by
    intro k
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [Real.mul_rpow (by positivity) hA.le, Real.div_rpow hkpos.le (by positivity),
      div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_neg]
    ring
  have h4le : (4 : ℝ) ^ θ ≤ 4 := by
    calc (4 : ℝ) ^ θ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
      _ = 4 := Real.rpow_one 4
  calc (1 / (M : ℝ)) * ∑ k ∈ range M, min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-θ))
      ≤ (1 / (M : ℝ)) * ∑ k ∈ range M, (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * A) ^ (-θ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => min_le_right _ _) (by positivity)
    _ = (1 / (M : ℝ)) * ((4 * (M : ℝ)) ^ θ * A ^ (-θ) * ∑ k ∈ range M, ((k + 1 : ℕ) : ℝ) ^ (-θ)) := by
        simp_rw [hterm_eq]; rw [← Finset.mul_sum]
    _ ≤ (1 / (M : ℝ)) * ((4 * (M : ℝ)) ^ θ * A ^ (-θ) * ((M : ℝ) ^ (1 - θ) / (1 - θ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_step (by positivity)) (by positivity)
    _ = ((4 : ℝ) ^ θ / (1 - θ)) * A ^ (-θ) := by
        rw [Real.mul_rpow (by norm_num) hMpos.le]
        have hMpow : (M : ℝ) ^ θ * (M : ℝ) ^ (1 - θ) = (M : ℝ) := by
          rw [← Real.rpow_add hMpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
        calc (1 / (M : ℝ)) * ((4 : ℝ) ^ θ * (M : ℝ) ^ θ * A ^ (-θ) * ((M : ℝ) ^ (1 - θ) / (1 - θ)))
            = ((M : ℝ) ^ θ * (M : ℝ) ^ (1 - θ)) / (M : ℝ) * (((4 : ℝ) ^ θ / (1 - θ)) * A ^ (-θ)) := by ring
          _ = ((M : ℝ) / (M : ℝ)) * (((4 : ℝ) ^ θ / (1 - θ)) * A ^ (-θ)) := by rw [hMpow]
          _ = ((4 : ℝ) ^ θ / (1 - θ)) * A ^ (-θ) := by rw [div_self hMpos.ne', one_mul]
    _ ≤ (4 / (1 - θ)) * A ^ (-θ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4le hr.le) (Real.rpow_nonneg hA.le _)

end ElementaryPowerAndGrid

section PointwiseHighFraction

lemma sum_jointWeight_filter_fst {d l N : ℕ} (p q : ℝ) (τ : SwitchCfg d l N) :
    ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => cfg.1 = τ),
      jointWeight d l N p q cfg = bernWeight d l N p τ := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have h1 : ∀ ω : SwitchCfg d l N, (∑ ξ : SoftCfg d l, if ω = τ then jointWeight d l N p q (ω, ξ) else 0) =
      if ω = τ then bernWeight d l N p ω else 0 := by
    intro ω
    split_ifs
    · unfold jointWeight; dsimp only; rw [← Finset.mul_sum, sum_softWeight_eq_one, mul_one]
    · simp
  simp_rw [h1]
  rw [Finset.sum_ite_eq' univ τ (fun ω => bernWeight d l N p ω), if_pos (mem_univ τ)]

lemma prob_flatCfg_single_bern (d l N : ℕ) (p : ℝ) (m : Fin (M_steps d l N)) :
    (∑ ω : SwitchCfg d l N, if flatCfg d l N ω m = true then bernWeight d l N p ω else 0) = p := by
  let K := K_edge d l
  let pr := (revProdEquiv N K).symm m
  have hrew : (∑ ω : SwitchCfg d l N, if flatCfg d l N ω m = true then bernWeight d l N p ω else 0) =
      ∑ b : Fin (M_steps d l N) → Bool,
        if b m = true then bernProdWeight (fun _ : Fin (M_steps d l N) => p) b else 0 := by
    rw [← Equiv.sum_comp (flatCfg d l N).symm]
    apply Finset.sum_congr rfl; intro b _
    rw [Equiv.apply_symm_apply, bernWeight_eq_bernProdWeight, Equiv.apply_symm_apply]
  rw [hrew]
  let f : Fin (M_steps d l N) → Bool → ℝ := fun k bk =>
    if k = m then (if bk = true then p else 0) else (if bk = true then p else 1 - p)
  have hprod : ∀ b : Fin (M_steps d l N) → Bool,
      (if b m = true then bernProdWeight (fun _ : Fin (M_steps d l N) => p) b else 0) =
        ∏ k : Fin (M_steps d l N), f k (b k) := by
    intro b
    unfold bernProdWeight
    by_cases hbm : b m = true
    · rw [if_pos hbm]
      apply Finset.prod_congr rfl; intro k _
      dsimp only [f]
      by_cases hkm : k = m
      · subst hkm; simp [hbm]
      · simp [hkm]
    · rw [if_neg hbm]
      symm
      exact Finset.prod_eq_zero (mem_univ m) (by simp [f, hbm])
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hfac : ∀ k : Fin (M_steps d l N), (∑ bk : Bool, f k bk) = if k = m then p else 1 := by
    intro k
    dsimp only [f]
    by_cases hkm : k = m
    · simp [hkm, Fintype.sum_bool]
    · simp [hkm, Fintype.sum_bool]
  simp_rw [hfac]
  rw [Finset.prod_ite_eq' univ m (fun _ => p), if_pos (mem_univ m)]

open Classical in
/-- Markov bound on `4 * numActiveForced ex > N`: since every active revealed step has
`flatCfg ω m = true` and `E[#{m : flatCfg ω m = true}] = d * V * β`,
`P(¬ (4 * numActiveForced ex ≤ N)) ≤ 4 * d * V * β / N`! -/
theorem prob_numActiveForced_gt_le {d l N : ℕ} {β q : ℝ}
    (hN : 1 ≤ N) (hβ0 : 0 ≤ β) (hβN : β ≤ (N : ℝ)) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : X d l) :
    ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        ¬ (4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N)),
      jointWeight d l N (β / (N : ℝ)) q cfg ≤
      4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let p := β / (N : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hβ0 hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβN
  have hmarkov : (N : ℝ) * ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
      ¬ (4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N)),
      jointWeight d l N p q cfg ≤
      4 * ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ((univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N cfg.1 m = true)).card : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_le_sum; intro cfg _
    have hw := jointWeight_nonneg d l N hp0 hp1 hq0 hq1 cfg
    have hsub : univ.filter (fun m : Fin (M_steps d l N) =>
        (extractExposure d l N {x} cfg.1 cfg.2).revealed m = some true) ⊆
        univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N cfg.1 m = true) := by
      intro m hm
      exact mem_filter.mpr ⟨mem_univ _, extractExposure_revealed_eq_flatCfg_T {x} cfg.1 cfg.2 m (mem_filter.mp hm).2⟩
    have hle_card : numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤
        (univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N cfg.1 m = true)).card :=
      card_le_card hsub
    by_cases hgt : 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N
    · rw [if_neg (not_not.mpr hgt)]
      exact mul_nonneg (by norm_num) (mul_nonneg hw (Nat.cast_nonneg _))
    · rw [if_pos hgt]
      have hgt' : N < 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) := lt_of_not_ge hgt
      have hNlt : (N : ℝ) ≤ 4 * ((univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N cfg.1 m = true)).card : ℝ) := by
        exact_mod_cast (show N ≤ 4 * (univ.filter (fun m => flatCfg d l N cfg.1 m = true)).card by omega)
      nlinarith only [hw, hNlt]
  have hexp_flat : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        ((univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N cfg.1 m = true)).card : ℝ) =
      (d : ℝ) * (V d l : ℝ) * β := by
    have hcard_eq : ∀ ω : SwitchCfg d l N,
        ((univ.filter (fun m : Fin (M_steps d l N) => flatCfg d l N ω m = true)).card : ℝ) =
        ∑ m : Fin (M_steps d l N), if flatCfg d l N ω m = true then (1 : ℝ) else 0 := fun ω => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hper_m : ∀ m : Fin (M_steps d l N),
        (∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg * if flatCfg d l N cfg.1 m = true then (1 : ℝ) else 0) = p := by
      intro m
      rw [Fintype.sum_prod_type]
      have hinner : ∀ ω : SwitchCfg d l N,
          (∑ ξ : SoftCfg d l, jointWeight d l N p q (ω, ξ) *
            if flatCfg d l N ω m = true then (1 : ℝ) else 0) =
          if flatCfg d l N ω m = true then bernWeight d l N p ω else 0 := by
        intro ω
        split_ifs
        · simp only [mul_one, jointWeight]; rw [← Finset.mul_sum, sum_softWeight_eq_one, mul_one]
        · simp
      simp_rw [hinner]
      exact prob_flatCfg_single_bern d l N p m
    simp_rw [hper_m, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold M_steps p
    push_cast
    field_simp [hNpos.ne']
  rw [hexp_flat] at hmarkov
  rw [le_div_iff₀ hNpos]
  linarith

/-- Explicit `SinglePin` value at seam `0` (extended by `0` outside `expHoles ex 0`). -/
noncomputable def singlePinVal {d l N : ℕ} (x : X d l) (p q : ℝ)
    (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) : ℝ :=
  let ex := extractExposure d l N {x} cfg.1 cfg.2
  if hi : i ∈ expHoles ex 0 then
    singlePinF x ex (extractExposure_valid d l N {x} cfg.1 cfg.2) p q ⟨i, hi⟩
  else 0

lemma singlePinVal_bounds {d l N : ℕ} (x : X d l) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) :
    0 ≤ singlePinVal x p q cfg i ∧ singlePinVal x p q cfg i ≤ 1 := by
  unfold singlePinVal; dsimp only
  split_ifs with hi
  · exact (singlePinF_spec x _ _ hp0 hp1 hq0 hq1).1 ⟨i, hi⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Combined constant for the pointwise-in-`h` §15.4 high-fraction expectation bound. -/
noncomputable def C_15_4 (d b : ℕ) (β : ℝ) : ℝ :=
  let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
  let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
  let MA : ℝ := momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)
  let MB : ℝ := M_Q d b 4
  let C_rad : ℝ := (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)
  let C_term1 : ℝ := max 1 ((54 : ℝ) ^ d * (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam *
    Real.sqrt (1 + MA) * Real.sqrt (1 + MB))
  let C_term2 : ℝ := max 1 ((54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ * (1 + MA))
  2 * (1 + C_b d + 100 * C_10 d b 2 + C_rad + C_term1 + C_term2)

lemma C_15_4_pos {d b : ℕ} {β : ℝ} (hd : 3 ≤ d) (hb : 1 ≤ b) (hβ : 1 ≤ β) :
    0 < C_15_4 d b β := by
  unfold C_15_4; dsimp only
  have hCb := (C_b_pos d).le
  have hC10 := (C_10_pos d b 2).le
  have hC7 := (C_7_pos d).le
  have hpe := (polyExpConst_pos (c_7 d) (γ_7 d) (2 * d - 2)).le
  exact mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg
            (add_pos_of_pos_of_nonneg zero_lt_one hCb)
            (mul_nonneg (by norm_num) hC10))
          (by positivity))
        (le_trans zero_le_one (le_max_left _ _)))
      (le_trans zero_le_one (le_max_left _ _)))

open Classical in
/-- Per-slice expectation bound (extracted from `expect_highFrac_le_Q15_4` for clean heartbeat margin). -/
private theorem expect_highFrac_perSlice_le {d l N b : ℕ} [NeZero ((l + 3) / b)]
    {β p_eff M0 q h p_G : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hb : b0_coarse d β ≤ b) (hN : b ≤ N) (hL : 200 * b ≤ l + 3)
    (hM0 : (2 * d : ℝ) ≤ M0) (hp0 : 0 ≤ p_eff) (hp_le : p_eff ≤ p0_coarse d b)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 4) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (z_box x : X d l) {r : ℕ} (hr_lo : 2 * b ≤ r) (hr_hi : r ≤ l + 3)
    (G : (SwitchCfg d l N × SoftCfg d l) → Prop)
    (hG_fail : ∑ cfg ∈ univ.filter (fun cfg => ¬ G cfg), jointWeight d l N (β / (N : ℝ)) q cfg ≤ p_G)
    (hsparse : ∀ (u : Fin N) (S : Finset (X d l)),
      (∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
        M0 * (1 + (rad : ℝ)) ^ alpha_coarse) →
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        G cfg ∧ S ⊆ expBlocked (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)),
        jointWeight d l N (β / (N : ℝ)) q cfg ≤ p_eff ^ S.card)
    (u : Fin N) :
    let p := β / (N : ℝ)
    let t := q * (V d l : ℝ)
    let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
    let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
    let Xh : (SwitchCfg d l N × SoftCfg d l) → ℝ := fun cfg =>
      ((((box d l z_box r).erase x).filter (fun i => 2 * h < singlePinVal x p q cfg i)).card : ℝ) / (r : ℝ) ^ d
    let isUsable : (SwitchCfg d l N × SoftCfg d l) → Fin N → Prop := fun cfg u =>
      let ex := extractExposure d l N {x} cfg.1 cfg.2
      let hval := extractExposure_valid d l N {x} cfg.1 cfg.2
      u ∈ quietSlices ex ∧
      holeDirichlet ex (u.val * K_edge d l)
        (fun y => min (singlePinV x ex hval p q (u.val * K_edge d l) y) h) ≤ 20 * h / β
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
      if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
      then jointWeight d l N p q cfg * Xh cfg else 0) ≤
    (1 + C_b d + 100 * C_10 d b 2 +
      (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2) +
      max 1 ((54 : ℝ) ^ d * (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam *
        Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) +
      max 1 ((54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ *
        (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)))) *
    (p_G +
     (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
     (r : ℝ) ^ (2 - (d : ℝ)) +
     min 1 ((h * t) ^ (-2 : ℝ)) +
     min 1 ((h * (r : ℝ) ^ ((d : ℤ) - 2)) ^ (-lam)) +
     min 1 ((h * (r : ℝ) ^ d) ^ (-θ))) := by
  intro p t θ lam Xh isUsable
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hb1 : 1 ≤ b := by omega
  have hN1 : 1 ≤ N := by omega
  have hLb : b ≤ l + 3 := by omega
  let m := (l + 3) / b
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le hb1).mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hβN_half : p ≤ 1 / 2 := by
    dsimp only [p]; rw [div_le_iff₀ hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (2 * Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * Nat.ceil β ≤ N by nlinarith)
    linarith
  have hp_pos : 0 < p := div_pos (by linarith) hNpos
  have hp_le1 : p ≤ 1 := by linarith
  have hq_le1 : q ≤ 1 := by linarith
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp_pos.le hp_le1 hq0.le hq_le1
  have hw_sum : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg = 1 :=
    sum_jointWeight_eq_one d l N p q
  have hθ0 : 0 < θ := by dsimp only [θ]; rw [sub_pos, div_lt_one (by positivity)]; linarith only [hd3]
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    have hnn : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) := by positivity
    linarith only [hnn]
  have hden_pos : 0 < 1 - 3 / (2 * (d : ℝ)) := by rw [sub_pos, div_lt_one (by positivity)]; linarith only [hd3]
  have hlam0 : 0 < lam := div_pos hθ0 hden_pos
  have hlam2 : 2 * lam ≤ 4 := by
    dsimp only [lam, θ]
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    have h1 : 2 * (1 - 1 / (2 * (d : ℝ))) = 2 - 1 / (d : ℝ) := by field_simp [hd_pos.ne']
    have h2 : 4 * (1 - 3 / (2 * (d : ℝ))) = 4 - 6 / (d : ℝ) := by field_simp [hd_pos.ne']; ring
    rw [h1, h2]
    have h3 : 5 / (d : ℝ) ≤ 2 := by rw [div_le_iff₀ hd_pos]; linarith only [hd3]
    have h4 : 6 / (d : ℝ) - 1 / (d : ℝ) = 5 / (d : ℝ) := by ring
    linarith only [h3, h4]
  have hXh_bounds : ∀ cfg, 0 ≤ Xh cfg ∧ Xh cfg ≤ 1 := fun cfg => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (pow_pos hrpos d)]
    have hsub : ((box d l z_box r).erase x).filter (fun i => 2 * h < singlePinVal x p q cfg i) ⊆
        box d l z_box r := (filter_subset _ _).trans (erase_subset _ _)
    have hle := (card_le_card hsub).trans (le_of_eq (card_box d l z_box r hr_hi))
    exact_mod_cast hle
  let s_r : ℕ := r / b + 2
  let z_Q : TPt d m := boxCoverCorner z_box r
  let s_Q : ℕ := boxCoverSide l b r
  let Q : Finset (TPt d m) := coarseBox d m z_Q s_Q
  have hsQ_bd := boxCoverSide_bounds hb1 hL hr_lo hr_hi
  have hsQ1 : 1 ≤ s_Q := hsQ_bd.1
  have hsQm : s_Q ≤ m := hsQ_bd.2.1
  have hsQ_lo : (r : ℝ) / (2 * (b : ℝ)) ≤ (s_Q : ℝ) := hsQ_bd.2.2.1
  have hsQ_hi : (s_Q : ℝ) ≤ 9 * ((r : ℝ) / (b : ℝ)) := hsQ_bd.2.2.2
  have hsQ_pos : (0 : ℝ) < (s_Q : ℝ) := Nat.cast_pos.mpr hsQ1
  have hQ_card : Q.card = s_Q ^ d := card_coarseBox z_Q hsQm
  have hmain_u : True →
      (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
        then jointWeight d l N p q cfg * Xh cfg else 0) ≤
      (1 + C_b d + 100 * C_10 d b 2 +
        (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2) +
        max 1 ((54 : ℝ) ^ d * (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam *
          Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) +
        max 1 ((54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ *
          (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)))) *
      (p_G +
       (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
       (r : ℝ) ^ (2 - (d : ℝ)) +
       min 1 ((h * t) ^ (-2 : ℝ)) +
       min 1 ((h * (r : ℝ) ^ ((d : ℤ) - 2)) ^ (-lam)) +
       min 1 ((h * (r : ℝ) ^ d) ^ (-θ))) := by
    intro _
    let B_fn : (SwitchCfg d l N × SoftCfg d l) → Finset (X d l) :=
      fun cfg => expBlocked (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)
    let gG := goodGeom d l N b Prod.fst (uDirty hN1 u) B_fn G
    let rad := radiusR d l N b Prod.fst (uDirty hN1 u) B_fn G
    let W' := coarseExt d l N b (by omega) Prod.fst (uDirty hN1 u) B_fn G (scaledTruncV x p q h u)
    let KQ := K_Q d l N b hd hbM hL Prod.fst (uDirty hN1 u) B_fn G z_Q s_Q
    let BallB : Finset (TPt d m) := univ.filter (fun y : TPt d m => torusDist d m (blockOf d l b z_box) y ≤ s_r)
    have hmarg : ∀ τ : SwitchCfg d l N,
        ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => cfg.1 = τ),
          jointWeight d l N p q cfg = bernWeight d l N p τ := sum_jointWeight_filter_fst p q
    -- Event 1: `¬ G cfg` -> `≤ p_G`
    -- Event 2: `G cfg ∧ ¬ gG cfg` -> `prob_not_goodGeom_le`
    have hE2 := prob_not_goodGeom_le hd hβ hb hN hL hM0 hp0 hp_le
      (jointWeight d l N p q) hw_nn hw_sum Prod.fst hmarg G (uDirty hN1 u) B_fn (hsparse u)
    -- Event 3: `gG cfg ∧ (h/10)/8 < coarseMean d m (W' cfg)` -> `coarse_mean_tail_Q10` with `K = 2`
    have hE3_raw := coarse_mean_tail_Q10 (h := h / 10) (q := q) hd hβ hb hN hL hM0 hp0 hp_le
      (by linarith) hq0 (jointWeight d l N p q) hw_nn hw_sum Prod.fst hmarg G (uDirty hN1 u) B_fn
      (hsparse u) (scaledTruncV x p q h u)
      (fun cfg y => (scaledTruncV_bounds x hp_pos.le hp_le1 hq0 hq_le1 hh0.le u cfg).1 y)
      (fun cfg => (scaledTruncV_bounds x hp_pos.le hp_le1 hq0 hq_le1 hh0.le u cfg).2) 2
    have hE3 : ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg)),
        jointWeight d l N p q cfg ≤ (100 * C_10 d b 2) * min 1 ((h * t) ^ (-2 : ℝ)) := by
      refine hE3_raw.trans ?_
      have hmin_le : min 1 (((h / 10) * t) ^ (-(2 : ℕ) : ℝ)) ≤ 100 * min 1 ((h * t) ^ (-2 : ℝ)) := by
        have ht_pos : 0 < t := mul_pos hq0 (Nat.cast_pos.mpr (V_pos d l))
        have hht_pos : 0 < h * t := mul_pos hh0 ht_pos
        have hrew : ((h / 10) * t) ^ (-(2 : ℕ) : ℝ) = 100 * (h * t) ^ (-2 : ℝ) := by
          rw [show (-(2 : ℕ) : ℝ) = (-2 : ℝ) by norm_num,
            show (h / 10) * t = (h * t) / 10 by ring,
            Real.div_rpow hht_pos.le (by norm_num : (0 : ℝ) ≤ 10),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10),
            show (10 : ℝ) ^ (2 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_cast]
          norm_num; ring
        rw [hrew]
        exact le_trans (min_le_min (by norm_num : (1 : ℝ) ≤ 100) le_rfl)
          (le_of_eq (by rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 100), mul_one]))
      calc C_10 d b 2 * min 1 (((h / 10) * t) ^ (-(2 : ℕ) : ℝ))
          ≤ C_10 d b 2 * (100 * min 1 ((h * t) ^ (-2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hmin_le (C_10_pos d b 2).le
        _ = (100 * C_10 d b 2) * min 1 ((h * t) ^ (-2 : ℝ)) := by ring
    -- Event 4: `gG cfg ∧ ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ)` -> union bound + `radius_tail_Q7`
    have hE4 : ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ)),
        jointWeight d l N p q cfg ≤
        ((18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)) *
          (r : ℝ) ^ (2 - (d : ℝ)) := by
      have hunion : ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ)),
          jointWeight d l N p q cfg ≤
          ∑ y ∈ BallB, ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ (s_r : ℝ) < (rad cfg y : ℝ)),
            jointWeight d l N p q cfg := by
        rw [Finset.sum_filter]
        calc _ ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ y ∈ BallB,
              if gG cfg ∧ (s_r : ℝ) < (rad cfg y : ℝ) then jointWeight d l N p q cfg else 0 :=
            Finset.sum_le_sum fun cfg _ => by
              have hnnB : ∀ y ∈ BallB, 0 ≤ if gG cfg ∧ (s_r : ℝ) < (rad cfg y : ℝ) then jointWeight d l N p q cfg else 0 :=
                fun _ _ => by split_ifs <;> [exact hw_nn cfg; exact le_rfl]
              split_ifs with hcond
              · obtain ⟨hg, y, hyB, hgt⟩ := hcond
                calc jointWeight d l N p q cfg =
                    if gG cfg ∧ (s_r : ℝ) < (rad cfg y : ℝ) then jointWeight d l N p q cfg else 0 := by
                      rw [if_pos ⟨hg, hgt⟩]
                  _ ≤ _ := Finset.single_le_sum hnnB hyB
              · exact Finset.sum_nonneg hnnB
          _ = ∑ y ∈ BallB, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                if gG cfg ∧ (s_r : ℝ) < (rad cfg y : ℝ) then jointWeight d l N p q cfg else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
      have hBall_card : (BallB.card : ℝ) ≤ (18 : ℝ) ^ d * ((r : ℝ) / (2 * (b : ℝ))) ^ d := by
        have hcomm : BallB = univ.filter (fun y : TPt d m => torusDist d m y (blockOf d l b z_box) ≤ s_r) := by
          ext y; simp [BallB, torusDist_comm]
        have hc1 : BallB.card ≤ (2 * s_r + 1) ^ d := by
          rw [hcomm]; exact card_torusBall_le d m (blockOf d l b z_box) s_r
        have hrb2 : 2 ≤ r / b := (Nat.le_div_iff_mul_le hb1).mpr (by omega)
        have hc2 : 2 * s_r + 1 ≤ 9 * (r / b) := by dsimp only [s_r]; omega
        have hc3 : (BallB.card : ℝ) ≤ (9 * ((r / b : ℕ) : ℝ)) ^ d := by
          exact_mod_cast hc1.trans (Nat.pow_le_pow_left hc2 d)
        have hdiv : ((r / b : ℕ) : ℝ) ≤ (r : ℝ) / (b : ℝ) := by
          rw [le_div_iff₀ hbpos]; exact_mod_cast Nat.div_mul_le_self r b
        have heq18 : 9 * ((r : ℝ) / (b : ℝ)) = 18 * ((r : ℝ) / (2 * (b : ℝ))) := by ring
        calc (BallB.card : ℝ) ≤ (9 * ((r / b : ℕ) : ℝ)) ^ d := hc3
          _ ≤ (9 * ((r : ℝ) / (b : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
          _ = (18 * ((r : ℝ) / (2 * (b : ℝ)))) ^ d := by rw [heq18]
          _ = (18 : ℝ) ^ d * ((r : ℝ) / (2 * (b : ℝ))) ^ d := mul_pow _ _ _
      have hsr_ge : (r : ℝ) / (2 * (b : ℝ)) ≤ (s_r : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : r ≤ (r / b + 1) * b := (Nat.lt_div_mul_add (a := r) (b := b) hb1).le.trans_eq (by ring)
        have h2 : (r / b + 1) * b ≤ s_r * (2 * b) := by
          dsimp only [s_r]
          calc (r / b + 1) * b ≤ (r / b + 2) * b := Nat.mul_le_mul_right b (by omega)
            _ ≤ (r / b + 2) * (2 * b) := Nat.mul_le_mul_left _ (by omega)
        have h12 : (r : ℝ) ≤ ((s_r * (2 * b) : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
        push_cast at h12; exact h12
      have hsr_pos : (0 : ℝ) < (s_r : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hexp_bd : ((r : ℝ) / (2 * (b : ℝ))) ^ d * Real.exp (-c_7 d * (s_r : ℝ) ^ (γ_7 d)) ≤
          (polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)) * (r : ℝ) ^ (2 - (d : ℝ)) := by
        have hpe := rpow_mul_exp_neg_le (c_7_pos d) (γ_7_pos d) hsr_pos.le (2 * d - 2)
        have hsr_pow : ((r : ℝ) / (2 * (b : ℝ))) ^ (2 * d - 2) ≤ (s_r : ℝ) ^ (2 * d - 2) :=
          pow_le_pow_left₀ (by positivity) hsr_ge (2 * d - 2)
        have hmul_le : ((r : ℝ) / (2 * (b : ℝ))) ^ (2 * d - 2) * Real.exp (-c_7 d * (s_r : ℝ) ^ (γ_7 d)) ≤
            polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) :=
          (mul_le_mul_of_nonneg_right hsr_pow (Real.exp_pos _).le).trans hpe
        have hsplit : ((r : ℝ) / (2 * (b : ℝ))) ^ (2 * d - 2) =
            ((r : ℝ) / (2 * (b : ℝ))) ^ d * ((r : ℝ) / (2 * (b : ℝ))) ^ (d - 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit] at hmul_le
        have hpos_d2 : 0 < ((r : ℝ) / (2 * (b : ℝ))) ^ (d - 2) := pow_pos (by positivity) _
        have hdiv : ((r : ℝ) / (2 * (b : ℝ))) ^ d * Real.exp (-c_7 d * (s_r : ℝ) ^ (γ_7 d)) ≤
            polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) / ((r : ℝ) / (2 * (b : ℝ))) ^ (d - 2) :=
          (le_div_iff₀ hpos_d2).mpr (by
            calc ((r : ℝ) / (2 * (b : ℝ))) ^ d * Real.exp (-c_7 d * (s_r : ℝ) ^ (γ_7 d)) *
                  ((r : ℝ) / (2 * (b : ℝ))) ^ (d - 2)
                = ((r : ℝ) / (2 * (b : ℝ))) ^ d * ((r : ℝ) / (2 * (b : ℝ))) ^ (d - 2) *
                  Real.exp (-c_7 d * (s_r : ℝ) ^ (γ_7 d)) := by ring
              _ ≤ polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) := hmul_le)
        refine hdiv.trans (le_of_eq ?_)
        have hr_inv : (r : ℝ) ^ (2 - (d : ℝ)) = ((r : ℝ) ^ (d - 2))⁻¹ := by
          rw [← Real.rpow_natCast (r : ℝ) (d - 2), ← Real.rpow_neg hrpos.le]
          congr 1; rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
        rw [div_pow, hr_inv]
        field_simp [hrpos.ne', hbpos.ne']
      calc ∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ)),
              jointWeight d l N p q cfg
          ≤ ∑ y ∈ BallB, (C_7 d * Real.exp (-c_7 d * (s_r : ℝ) ^ (γ_7 d))) :=
            hunion.trans (Finset.sum_le_sum fun y _ =>
              radius_tail_Q7 hd hβ hb hN hL hM0 hp0 hp_le (jointWeight d l N p q) hw_nn hw_sum
                Prod.fst hmarg G (uDirty hN1 u) B_fn (hsparse u) y (s_r : ℝ) hsr_pos.le)
        _ = (BallB.card : ℝ) * (C_7 d * Real.exp (-c_7 d * (s_r : ℝ) ^ (γ_7 d))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((18 : ℝ) ^ d * ((r : ℝ) / (2 * (b : ℝ))) ^ d) * (C_7 d * Real.exp (-c_7 d * (s_r : ℝ) ^ (γ_7 d))) :=
            mul_le_mul_of_nonneg_right hBall_card (mul_nonneg (C_7_pos d).le (Real.exp_pos _).le)
        _ = (18 : ℝ) ^ d * C_7 d * (((r : ℝ) / (2 * (b : ℝ))) ^ d * Real.exp (-c_7 d * (s_r : ℝ) ^ (γ_7 d))) := by ring
        _ ≤ (18 : ℝ) ^ d * C_7 d * ((polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)) * (r : ℝ) ^ (2 - (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_bd (mul_nonneg (by positivity) (C_7_pos d).le)
        _ = _ := by ring
    -- Event 5: Good event `Eok`: all geometric/capacity conditions hold!
    let Eok (cfg : SwitchCfg d l N × SoftCfg d l) : Prop :=
      4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u ∧
      gG cfg ∧ coarseMean d m (W' cfg) ≤ (h / 10) / 8 ∧
      ∀ y ∈ BallB, (rad cfg y : ℝ) ≤ (s_r : ℝ)
    -- Moment bounds for `A_rad` and `KQ` on `gG`:
    let Arad (cfg : SwitchCfg d l N × SoftCfg d l) : ℝ :=
      if gG cfg then (1 / (s_Q : ℝ) ^ d) * ∑ z ∈ Q, (rad cfg z : ℝ) ^ (2 * d ^ 2) else 0
    have hArad_nn : ∀ cfg, 0 ≤ Arad cfg := fun cfg => by
      dsimp only [Arad]; split_ifs
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
      · exact le_rfl
    have hArad_exp : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * Arad cfg ≤
        momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2) := by
      have hrew : (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * Arad cfg) =
          (1 / (s_Q : ℝ) ^ d) * ∑ z ∈ Q, ∑ cfg ∈ univ.filter gG,
            jointWeight d l N p q cfg * (rad cfg z : ℝ) ^ (2 * d ^ 2) := by
        have h1 : ∀ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * Arad cfg =
            (1 / (s_Q : ℝ) ^ d) * ∑ z ∈ Q, if gG cfg then jointWeight d l N p q cfg * (rad cfg z : ℝ) ^ (2 * d ^ 2) else 0 := by
          intro cfg; dsimp only [Arad]; split_ifs
          · rw [← mul_assoc, mul_comm (jointWeight d l N p q cfg), mul_assoc, Finset.mul_sum]
          · simp
        simp_rw [h1]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; apply Finset.sum_congr rfl; intro z _
        rw [← Finset.sum_filter]
      rw [hrew]
      calc (1 / (s_Q : ℝ) ^ d) * ∑ z ∈ Q, ∑ cfg ∈ univ.filter gG,
              jointWeight d l N p q cfg * (rad cfg z : ℝ) ^ (2 * d ^ 2)
          ≤ (1 / (s_Q : ℝ) ^ d) * ∑ _z ∈ Q, momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum fun z _ =>
              radius_moment_bound hd hβ hb hN hL hM0 hp0 hp_le (jointWeight d l N p q) hw_nn hw_sum
                Prod.fst hmarg G (uDirty hN1 u) B_fn (hsparse u) (2 * d ^ 2) z
        _ = (1 / (s_Q : ℝ) ^ d) * ((Q.card : ℝ) * momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2) := by
            rw [hQ_card, Nat.cast_pow]; field_simp [(pow_pos hsQ_pos d).ne']
    have hcap := multiSource_capacity_Q11_Q12 hd hβ hb hN hL hM0 hp0 hp_le
      (jointWeight d l N p q) hw_nn hw_sum Prod.fst hmarg G (uDirty hN1 u) B_fn (hsparse u)
      z_Q hsQ1 hsQm
    let KQpos (cfg : SwitchCfg d l N × SoftCfg d l) : ℝ := if gG cfg then KQ cfg else 0
    have hKQpos_nn : ∀ cfg, 0 ≤ KQpos cfg := fun cfg => by
      dsimp only [KQpos]; split_ifs with hg
      · dsimp only [KQ, K_Q]; rw [if_pos hg]
        apply add_nonneg
        · unfold K_near
          exact mul_nonneg (Real.rpow_nonneg (le_of_lt (C_ms_pos d)) _)
            (Real.rpow_nonneg (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)) _)
        · unfold K_far
          exact mul_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (zpow_nonneg (by norm_num) _)
              (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))
      · exact le_rfl
    have hKQ_exp : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * (KQpos cfg) ^ 4 ≤ M_Q d b 4 := by
      have hrew : (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * (KQpos cfg) ^ 4) =
          ∑ cfg ∈ univ.filter gG, jointWeight d l N p q cfg * (KQ cfg) ^ 4 := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro cfg _
        dsimp only [KQpos]; split_ifs <;> simp
      rw [hrew]
      exact hcap.1 4
    have hMA_nn : 0 ≤ momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2) :=
      momentConst_nonneg (C_7_pos d).le (c_7 d) (γ_7 d) (2 * d ^ 2)
    have hMB_nn : 0 ≤ M_Q d b 4 := le_trans (Finset.sum_nonneg fun cfg _ =>
      mul_nonneg (hw_nn cfg) (pow_nonneg (hKQpos_nn cfg) 4)) hKQ_exp
    -- Pointwise bound on `Eok`: `Xh cfg ≤ min 1 (Y1 cfg * Z1) + min 1 (Y2 cfg * Z2)`!
    let Y1 (cfg : SwitchCfg d l N × SoftCfg d l) : ℝ :=
      (54 : ℝ) ^ d * (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam *
        (Arad cfg) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (KQpos cfg) ^ lam
    let Y2 (cfg : SwitchCfg d l N × SoftCfg d l) : ℝ :=
      (54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ * (Arad cfg) ^ ((1 : ℝ) / (2 * (d : ℝ)))
    let Z1 : ℝ := (h * (r : ℝ) ^ ((d : ℤ) - 2)) ^ (-lam)
    let Z2 : ℝ := (h * (r : ℝ) ^ d) ^ (-θ)
    have hC12_nn : 0 ≤ C_12 d β := by
      unfold C_12; exact Real.rpow_nonneg (by positivity) _
    have hCexc_nn : 0 ≤ C_exc d b β := (C_exc_pos (by omega) (by linarith)).le
    have hpt_Eok : ∀ cfg : SwitchCfg d l N × SoftCfg d l, Eok cfg →
        Xh cfg ≤ min 1 (Y1 cfg * Z1) + min 1 (Y2 cfg * Z2) := by
      intro cfg ⟨hfor, hus, hg, hmean, hrad_ball⟩
      have hfor1 : numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N := by omega
      have hassign := highPotential_assignment_Q15_2 hd hβ hbM hL hN1 hβN_half hq0 hq1 hh0 hh1
        x u G cfg hg hfor1 hus.2
      dsimp only at hassign
      obtain ⟨E_marks, hE_card, hE_spec⟩ := hassign
      set A_hi : Finset (X d l) := ((box d l z_box r).erase x).filter (fun i => 2 * h < singlePinVal x p q cfg i)
      set S_hi : Finset (TPt d m) := univ.filter (fun z : TPt d m => (h / 10) / 4 ≤ W' cfg z)
      set M_Qset : Finset (TPt d m) := (S_hi ∩ Q) ∪ (E_marks ∩ Q)
      have hMQ_sub : M_Qset ⊆ Q := union_subset inter_subset_right inter_subset_right
      have hrad_ge1 : ∀ z ∈ M_Qset, 1 ≤ rad cfg z := fun z _ => by
        dsimp only [rad, radiusR]; rw [if_pos hg]; unfold coarseRadius; dsimp only; omega
      have hA_assign : ∀ i ∈ A_hi, ∃ z ∈ M_Qset, torusDist d m (blockOf d l b i) z ≤ rad cfg z := by
        intro i hiA
        have hi_er : i ∈ (box d l z_box r).erase x := (mem_filter.mp hiA).1
        have hix : i ≠ x := (mem_erase.mp hi_er).1
        have hi_box : i ∈ box d l z_box r := (mem_erase.mp hi_er).2
        have hval_gt : 2 * h < singlePinVal x p q cfg i := (mem_filter.mp hiA).2
        have hiH : i ∈ expHoles (extractExposure d l N {x} cfg.1 cfg.2) 0 := by
          by_contra hnot
          have hv0 : singlePinVal x p q cfg i = 0 := by unfold singlePinVal; rw [dif_neg hnot]
          linarith
        have hfi_gt : 2 * h < singlePinF x (extractExposure d l N {x} cfg.1 cfg.2)
            (extractExposure_valid d l N {x} cfg.1 cfg.2) p q ⟨i, hiH⟩ := by
          unfold singlePinVal at hval_gt; rw [dif_pos hiH] at hval_gt; exact hval_gt
        obtain ⟨z_m, hzm_mem, hdist1, hdist2⟩ := hE_spec i hiH hix hfi_gt
        have hbi_ball : blockOf d l b i ∈ BallB :=
          mem_filter.mpr ⟨mem_univ _, blockOf_mem_ball_of_mem_box hb1 hLb z_box r hi_box⟩
        have hrad_le_sr : rad cfg (blockOf d l b i) ≤ s_r := by
          exact_mod_cast hrad_ball (blockOf d l b i) hbi_ball
        have hzm_dist : torusDist d m (blockOf d l b z_box) z_m ≤ 2 * (r / b + 2) := by
          have htri := torusDist_triangle d m (blockOf d l b z_box) (blockOf d l b i) z_m
          have hb1' : torusDist d m (blockOf d l b z_box) (blockOf d l b i) ≤ r / b + 2 :=
            blockOf_mem_ball_of_mem_box hb1 hLb z_box r hi_box
          have hdist1' : torusDist d m (blockOf d l b i) z_m ≤ rad cfg (blockOf d l b i) := hdist1
          dsimp only [s_r] at hrad_le_sr
          omega
        have hzm_Q : z_m ∈ Q := mem_coarseBox_of_torusDist_le z_box r hzm_dist
        refine ⟨z_m, ?_, hdist2⟩
        rcases mem_union.mp hzm_mem with h1 | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨h1, hzm_Q⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨h2, hzm_Q⟩)
      have hcardA := card_assigned_fine_le hb1 hLb A_hi M_Qset (rad cfg) hrad_ge1 hA_assign
      have hholder := holder_radius_sum_le (d := d) (by omega) hMQ_sub hsQ_pos (fun z => (rad cfg z : ℝ))
        (fun z => Nat.cast_nonneg _)
      have hArad_eq : (1 / (s_Q : ℝ) ^ d) * ∑ z ∈ Q, (rad cfg z : ℝ) ^ (2 * d ^ 2) = Arad cfg := by
        dsimp only [Arad]; rw [if_pos hg]
      rw [hArad_eq] at hholder
      have hXh_step1 : Xh cfg ≤ (54 : ℝ) ^ d * (Arad cfg) ^ ((1 : ℝ) / (2 * (d : ℝ))) *
          ((M_Qset.card : ℝ) / (s_Q : ℝ) ^ d) ^ θ := by
        have hratio : (6 * (b : ℝ)) ^ d * ((s_Q : ℝ) ^ d / (r : ℝ) ^ d) ≤ (54 : ℝ) ^ d := by
          have hsr : (s_Q : ℝ) / (r : ℝ) ≤ 9 / (b : ℝ) := by
            rw [div_le_div_iff₀ hrpos hbpos]
            have h1 := (le_div_iff₀ hbpos).mp (show (s_Q : ℝ) / 9 ≤ (r : ℝ) / (b : ℝ) by linarith)
            linarith
          rw [← div_pow, ← mul_pow]
          apply pow_le_pow_left₀ (by positivity) _ d
          calc 6 * (b : ℝ) * ((s_Q : ℝ) / (r : ℝ)) ≤ 6 * (b : ℝ) * (9 / (b : ℝ)) :=
                mul_le_mul_of_nonneg_left hsr (by positivity)
            _ = 54 := by field_simp [hbpos.ne']; ring
        calc Xh cfg = (A_hi.card : ℝ) / (r : ℝ) ^ d := rfl
          _ ≤ ((6 * (b : ℝ)) ^ d * ∑ z ∈ M_Qset, (rad cfg z : ℝ) ^ d) / (r : ℝ) ^ d :=
              div_le_div_of_nonneg_right hcardA (by positivity)
          _ = ((6 * (b : ℝ)) ^ d * ((s_Q : ℝ) ^ d / (r : ℝ) ^ d)) *
              ((∑ z ∈ M_Qset, (rad cfg z : ℝ) ^ d) / (s_Q : ℝ) ^ d) := by
              field_simp [(pow_pos hrpos d).ne', (pow_pos hsQ_pos d).ne']
          _ ≤ (54 : ℝ) ^ d * ((Arad cfg) ^ ((1 : ℝ) / (2 * (d : ℝ))) * ((M_Qset.card : ℝ) / (s_Q : ℝ) ^ d) ^ θ) :=
              mul_le_mul hratio hholder (div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _) (by positivity)) (by positivity)
          _ = _ := by ring
      -- Bound `(M_Qset.card : ℝ) / s_Q^d ≤ |S_hi ∩ Q| / s_Q^d + |E_marks| / s_Q^d` via `hcap.2.2`!
      have hdir_scaled := fineHoleDirichlet_scaledTruncV_le x u cfg hus.2
      have hdens_S := hcap.2.2 (scaledTruncV x p q h u) (h / 10) cfg (S_hi ∩ Q) (by linarith) hg
        hdir_scaled hmean inter_subset_right (fun z hz => (mem_filter.mp (mem_inter.mp hz).1).2)
      have hM_split : (M_Qset.card : ℝ) / (s_Q : ℝ) ^ d ≤
          C_12 d β * (KQpos cfg / ((h / 10) * (s_Q : ℝ) ^ ((d : ℤ) - 2))) ^ ((1 : ℝ) / (1 - 3 / (2 * (d : ℝ)))) +
          C_exc d b β / (h * (s_Q : ℝ) ^ d) := by
        have hnat : M_Qset.card ≤ (S_hi ∩ Q).card + E_marks.card :=
          (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card inter_subset_left) _)
        have hcast : (M_Qset.card : ℝ) ≤ ((S_hi ∩ Q).card : ℝ) + (E_marks.card : ℝ) := by exact_mod_cast hnat
        have hKQeq : KQpos cfg = KQ cfg := by dsimp only [KQpos]; rw [if_pos hg]
        rw [hKQeq]
        calc (M_Qset.card : ℝ) / (s_Q : ℝ) ^ d
            ≤ ((S_hi ∩ Q).card : ℝ) / (s_Q : ℝ) ^ d + (E_marks.card : ℝ) / (s_Q : ℝ) ^ d := by
              rw [← add_div]; exact div_le_div_of_nonneg_right hcast (by positivity)
          _ ≤ C_12 d β * (KQ cfg / ((h / 10) * (s_Q : ℝ) ^ ((d : ℤ) - 2))) ^ ((1 : ℝ) / (1 - 3 / (2 * (d : ℝ)))) +
              (C_exc d b β / h) / (s_Q : ℝ) ^ d := by
              exact add_le_add hdens_S (div_le_div_of_nonneg_right hE_card (by positivity))
          _ = _ := by rw [div_div]
      -- Convert `s_Q` lower bound `r / (2 * b) ≤ s_Q`!
      have hsQ_d2_ge : (r : ℝ) ^ ((d : ℤ) - 2) / (2 * (b : ℝ)) ^ (d - 2) ≤ (s_Q : ℝ) ^ ((d : ℤ) - 2) := by
        have h1 : ((r : ℝ) / (2 * (b : ℝ))) ^ (d - 2) ≤ (s_Q : ℝ) ^ (d - 2) :=
          pow_le_pow_left₀ (by positivity) hsQ_lo (d - 2)
        have hzpow : ∀ y : ℝ, y ^ ((d : ℤ) - 2) = y ^ (d - 2) := fun y => by
          rw [show ((d : ℤ) - 2) = ((d - 2 : ℕ) : ℤ) by omega, zpow_natCast]
        rw [hzpow, hzpow, ← div_pow]; exact h1
      have hsQ_d_ge : (r : ℝ) ^ d / (2 * (b : ℝ)) ^ d ≤ (s_Q : ℝ) ^ d := by
        rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hsQ_lo d
      have hterm1_bound : (C_12 d β * (KQpos cfg / ((h / 10) * (s_Q : ℝ) ^ ((d : ℤ) - 2))) ^
            ((1 : ℝ) / (1 - 3 / (2 * (d : ℝ))))) ^ θ ≤
          (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam * (KQpos cfg) ^ lam * Z1 := by
        have hr_d2_pos : 0 < (r : ℝ) ^ ((d : ℤ) - 2) := zpow_pos hrpos _
        have hden_le : KQpos cfg / ((h / 10) * (s_Q : ℝ) ^ ((d : ℤ) - 2)) ≤
            (10 * (2 * (b : ℝ)) ^ (d - 2)) * KQpos cfg / (h * (r : ℝ) ^ ((d : ℤ) - 2)) := by
          have h1 : (h / 10) * ((r : ℝ) ^ ((d : ℤ) - 2) / (2 * (b : ℝ)) ^ (d - 2)) ≤
              (h / 10) * (s_Q : ℝ) ^ ((d : ℤ) - 2) := mul_le_mul_of_nonneg_left hsQ_d2_ge (by positivity)
          calc KQpos cfg / ((h / 10) * (s_Q : ℝ) ^ ((d : ℤ) - 2))
              ≤ KQpos cfg / ((h / 10) * ((r : ℝ) ^ ((d : ℤ) - 2) / (2 * (b : ℝ)) ^ (d - 2))) :=
                div_le_div_of_nonneg_left (hKQpos_nn cfg) (by positivity) h1
            _ = (10 * (2 * (b : ℝ)) ^ (d - 2)) * KQpos cfg / (h * (r : ℝ) ^ ((d : ℤ) - 2)) := by
                field_simp [hh0.ne', hr_d2_pos.ne', (pow_pos (by positivity : (0 : ℝ) < 2 * (b : ℝ)) (d - 2)).ne']
        rw [Real.mul_rpow hC12_nn (Real.rpow_nonneg (div_nonneg (hKQpos_nn cfg) (by positivity)) _),
          ← Real.rpow_mul (div_nonneg (hKQpos_nn cfg) (by positivity)),
          show (1 : ℝ) / (1 - 3 / (2 * (d : ℝ))) * θ = lam by dsimp only [lam]; ring]
        calc (C_12 d β) ^ θ * (KQpos cfg / ((h / 10) * (s_Q : ℝ) ^ ((d : ℤ) - 2))) ^ lam
            ≤ (C_12 d β) ^ θ * ((10 * (2 * (b : ℝ)) ^ (d - 2)) * KQpos cfg / (h * (r : ℝ) ^ ((d : ℤ) - 2))) ^ lam :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (hKQpos_nn cfg) (by positivity)) hden_le hlam0.le)
                (Real.rpow_nonneg hC12_nn _)
          _ = (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam * (KQpos cfg) ^ lam * Z1 := by
              rw [Real.div_rpow (mul_nonneg (by positivity) (hKQpos_nn cfg)) (by positivity),
                Real.mul_rpow (by positivity) (hKQpos_nn cfg),
                div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
              dsimp only [Z1]; ring
      have hterm2_bound : (C_exc d b β / (h * (s_Q : ℝ) ^ d)) ^ θ ≤
          (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ * Z2 := by
        have h1 : C_exc d b β / (h * (s_Q : ℝ) ^ d) ≤
            (C_exc d b β * (2 * (b : ℝ)) ^ d) / (h * (r : ℝ) ^ d) := by
          calc C_exc d b β / (h * (s_Q : ℝ) ^ d)
              ≤ C_exc d b β / (h * ((r : ℝ) ^ d / (2 * (b : ℝ)) ^ d)) :=
                div_le_div_of_nonneg_left hCexc_nn (by positivity) (mul_le_mul_of_nonneg_left hsQ_d_ge hh0.le)
            _ = (C_exc d b β * (2 * (b : ℝ)) ^ d) / (h * (r : ℝ) ^ d) := by
                field_simp [hh0.ne', (pow_pos hrpos d).ne', (pow_pos (by positivity : (0 : ℝ) < 2 * (b : ℝ)) d).ne']
        calc (C_exc d b β / (h * (s_Q : ℝ) ^ d)) ^ θ
            ≤ ((C_exc d b β * (2 * (b : ℝ)) ^ d) / (h * (r : ℝ) ^ d)) ^ θ :=
              Real.rpow_le_rpow (by positivity) h1 hθ0.le
          _ = (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ * Z2 := by
              rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
                ← Real.rpow_neg (by positivity)]
      have hsum_bd : Xh cfg ≤ Y1 cfg * Z1 + Y2 cfg * Z2 := by
        have hsubadd : ((M_Qset.card : ℝ) / (s_Q : ℝ) ^ d) ^ θ ≤
            (C_12 d β * (KQpos cfg / ((h / 10) * (s_Q : ℝ) ^ ((d : ℤ) - 2))) ^ ((1 : ℝ) / (1 - 3 / (2 * (d : ℝ))))) ^ θ +
            (C_exc d b β / (h * (s_Q : ℝ) ^ d)) ^ θ :=
          (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hsQ_pos.le d)) hM_split hθ0.le).trans
            (rpow_subadd_le (mul_nonneg hC12_nn (Real.rpow_nonneg (div_nonneg (hKQpos_nn cfg)
              (mul_nonneg (by linarith only [hh0]) (zpow_nonneg hsQ_pos.le _))) _))
              (div_nonneg hCexc_nn (mul_nonneg hh0.le (pow_nonneg hsQ_pos.le d))) hθ0 hθ1)
        have hcoef_nn : 0 ≤ (54 : ℝ) ^ d * (Arad cfg) ^ ((1 : ℝ) / (2 * (d : ℝ))) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (hArad_nn cfg) _)
        calc Xh cfg ≤ (54 : ℝ) ^ d * (Arad cfg) ^ ((1 : ℝ) / (2 * (d : ℝ))) *
              ((C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam * (KQpos cfg) ^ lam * Z1 +
               (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ * Z2) :=
              hXh_step1.trans (mul_le_mul_of_nonneg_left (hsubadd.trans (add_le_add hterm1_bound hterm2_bound)) hcoef_nn)
          _ = Y1 cfg * Z1 + Y2 cfg * Z2 := by dsimp only [Y1, Y2]; ring
      have hXh1 := (hXh_bounds cfg).2
      have h1_nn : 0 ≤ Y1 cfg * Z1 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg hC12_nn _)) (by positivity)) (Real.rpow_nonneg (hArad_nn cfg) _))
          (Real.rpow_nonneg (hKQpos_nn cfg) _)) (Real.rpow_nonneg (by positivity) _)
      have h2_nn : 0 ≤ Y2 cfg * Z2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg (hArad_nn cfg) _)) (Real.rpow_nonneg (by positivity) _)
      -- `a ≤ 1 ∧ a ≤ b + c` with `b, c ≥ 0` implies `a ≤ min 1 b + min 1 c`!
      by_cases hb1' : 1 ≤ Y1 cfg * Z1
      · rw [min_eq_left hb1']; linarith [le_min zero_le_one h2_nn]
      · by_cases hc1' : 1 ≤ Y2 cfg * Z2
        · rw [min_eq_left hc1']; linarith [le_min zero_le_one h1_nn]
        · push Not at hb1' hc1'
          rw [min_eq_right hb1'.le, min_eq_right hc1'.le]
          exact hsum_bd
    -- Bound expectations of `Y1` and `Y2`, then apply `expect_min_one_mul_le`!
    let C_t1 : ℝ := max 1 ((54 : ℝ) ^ d * (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam *
      Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4))
    let C_t2 : ℝ := max 1 ((54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ *
      (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)))
    have hEY1 : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * Y1 cfg ≤ C_t1 := by
      have hprod := weighted_rpow_prod_le hw_nn hw_sum hArad_nn hKQpos_nn (by omega : 1 ≤ d)
        hlam0 hlam2 hMA_nn hMB_nn hArad_exp hKQ_exp
      have hfac_nn : 0 ≤ (54 : ℝ) ^ d * (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hC12_nn _)) (by positivity)
      calc ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * Y1 cfg
          = ((54 : ℝ) ^ d * (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam) *
              ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
                ((Arad cfg) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (KQpos cfg) ^ lam) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro cfg _; dsimp only [Y1]; ring
        _ ≤ ((54 : ℝ) ^ d * (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam) *
              (Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) :=
            mul_le_mul_of_nonneg_left hprod hfac_nn
        _ ≤ C_t1 := by dsimp only [C_t1]; rw [← mul_assoc]; exact le_max_right _ _
    have hEY2 : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * Y2 cfg ≤ C_t2 := by
      have hsing := weighted_rpow_single_le hw_nn hw_sum hArad_nn (by omega : 1 ≤ d) hArad_exp
      have hfac_nn : 0 ≤ (54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
      calc ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * Y2 cfg
          = ((54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ) *
              ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
                (Arad cfg) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro cfg _; dsimp only [Y2]; ring
        _ ≤ ((54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ) *
              (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) :=
            mul_le_mul_of_nonneg_left hsing hfac_nn
        _ ≤ C_t2 := le_max_right _ _
    have hE5_1 := expect_min_one_mul_le (Z := Z1) hw_nn hw_sum (le_max_left 1 _) (Real.rpow_nonneg (by positivity) _) hEY1
    have hE5_2 := expect_min_one_mul_le (Z := Z2) hw_nn hw_sum (le_max_left 1 _) (Real.rpow_nonneg (by positivity) _) hEY2
    -- Combine Events 1–5 pointwise and sum!
    have hsplit_pt : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
        (if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
         then jointWeight d l N p q cfg * Xh cfg else 0) ≤
        (if ¬ G cfg then jointWeight d l N p q cfg else 0) +
        (if G cfg ∧ ¬ gG cfg then jointWeight d l N p q cfg else 0) +
        (if gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg) then jointWeight d l N p q cfg else 0) +
        (if gG cfg ∧ ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ) then jointWeight d l N p q cfg else 0) +
        jointWeight d l N p q cfg * min 1 (Y1 cfg * Z1) +
        jointWeight d l N p q cfg * min 1 (Y2 cfg * Z2) := by
      intro cfg
      have hw := hw_nn cfg
      have h1nn : 0 ≤ if ¬ G cfg then jointWeight d l N p q cfg else 0 := by
        by_cases h1c : ¬ G cfg <;> [rw [if_pos h1c]; rw [if_neg h1c]] <;> first | exact hw | exact le_rfl
      have h2nn : 0 ≤ if G cfg ∧ ¬ gG cfg then jointWeight d l N p q cfg else 0 := by
        by_cases h2c : G cfg ∧ ¬ gG cfg <;> [rw [if_pos h2c]; rw [if_neg h2c]] <;> first | exact hw | exact le_rfl
      have h3nn : 0 ≤ if gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg) then jointWeight d l N p q cfg else 0 := by
        by_cases h3c : gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg) <;> [rw [if_pos h3c]; rw [if_neg h3c]] <;> first | exact hw | exact le_rfl
      have h4nn : 0 ≤ if gG cfg ∧ ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ) then jointWeight d l N p q cfg else 0 := by
        by_cases h4c : gG cfg ∧ ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ) <;> [rw [if_pos h4c]; rw [if_neg h4c]] <;> first | exact hw | exact le_rfl
      have h5nn : 0 ≤ jointWeight d l N p q cfg * min 1 (Y1 cfg * Z1) :=
        mul_nonneg hw (le_min zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg hC12_nn _)) (by positivity)) (Real.rpow_nonneg (hArad_nn cfg) _))
          (Real.rpow_nonneg (hKQpos_nn cfg) _)) (Real.rpow_nonneg (by positivity) _)))
      have h6nn : 0 ≤ jointWeight d l N p q cfg * min 1 (Y2 cfg * Z2) :=
        mul_nonneg hw (le_min zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (hArad_nn cfg) _))
          (Real.rpow_nonneg (by positivity) _)))
      by_cases hbase : 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
      · rw [if_pos hbase]
        have hXh_le_w : jointWeight d l N p q cfg * Xh cfg ≤ jointWeight d l N p q cfg :=
          mul_le_of_le_one_right hw (hXh_bounds cfg).2
        by_cases hG : G cfg
        · by_cases hg : gG cfg
          · by_cases hm : coarseMean d m (W' cfg) ≤ (h / 10) / 8
            · by_cases hrb : ∀ y ∈ BallB, (rad cfg y : ℝ) ≤ (s_r : ℝ)
              · have hok := hpt_Eok cfg ⟨hbase.1, hbase.2, hg, hm, hrb⟩
                have hmul := mul_le_mul_of_nonneg_left hok hw
                linarith only [hmul, h1nn, h2nn, h3nn, h4nn]
              · have hrb' : ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ) := by
                  rcases Classical.not_forall.mp hrb with ⟨y, hy⟩
                  rcases Classical.not_imp.mp hy with ⟨hyB, hgt⟩
                  exact ⟨y, hyB, lt_of_not_ge hgt⟩
                have h4eq : (if gG cfg ∧ ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ) then jointWeight d l N p q cfg else 0) =
                    jointWeight d l N p q cfg := if_pos ⟨hg, hrb'⟩
                linarith only [hXh_le_w, h4eq, h1nn, h2nn, h3nn, h5nn, h6nn]
            · have hm' : (h / 10) / 8 < coarseMean d m (W' cfg) := lt_of_not_ge hm
              have h3eq : (if gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg) then jointWeight d l N p q cfg else 0) =
                  jointWeight d l N p q cfg := if_pos ⟨hg, hm'⟩
              linarith only [hXh_le_w, h3eq, h1nn, h2nn, h4nn, h5nn, h6nn]
          · have h2eq : (if G cfg ∧ ¬ gG cfg then jointWeight d l N p q cfg else 0) =
                jointWeight d l N p q cfg := if_pos ⟨hG, hg⟩
            linarith only [hXh_le_w, h2eq, h1nn, h3nn, h4nn, h5nn, h6nn]
        · have h1eq : (if ¬ G cfg then jointWeight d l N p q cfg else 0) =
              jointWeight d l N p q cfg := if_pos hG
          linarith only [hXh_le_w, h1eq, h2nn, h3nn, h4nn, h5nn, h6nn]
      · rw [if_neg hbase]; linarith only [h1nn, h2nn, h3nn, h4nn, h5nn, h6nn]
    have hsum_all : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
          then jointWeight d l N p q cfg * Xh cfg else 0) ≤
        p_G +
        C_b d * (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
        (100 * C_10 d b 2) * min 1 ((h * t) ^ (-2 : ℝ)) +
        ((18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)) * (r : ℝ) ^ (2 - (d : ℝ)) +
        C_t1 * min 1 Z1 + C_t2 * min 1 Z2 := by
      calc _ ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            ((if ¬ G cfg then jointWeight d l N p q cfg else 0) +
             (if G cfg ∧ ¬ gG cfg then jointWeight d l N p q cfg else 0) +
             (if gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg) then jointWeight d l N p q cfg else 0) +
             (if gG cfg ∧ ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ) then jointWeight d l N p q cfg else 0) +
             jointWeight d l N p q cfg * min 1 (Y1 cfg * Z1) +
             jointWeight d l N p q cfg * min 1 (Y2 cfg * Z2)) := Finset.sum_le_sum fun cfg _ => hsplit_pt cfg
        _ = (∑ cfg ∈ univ.filter (fun cfg => ¬ G cfg), jointWeight d l N p q cfg) +
            (∑ cfg ∈ univ.filter (fun cfg => G cfg ∧ ¬ gG cfg), jointWeight d l N p q cfg) +
            (∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ (h / 10) / 8 < coarseMean d m (W' cfg)), jointWeight d l N p q cfg) +
            (∑ cfg ∈ univ.filter (fun cfg => gG cfg ∧ ∃ y ∈ BallB, (s_r : ℝ) < (rad cfg y : ℝ)), jointWeight d l N p q cfg) +
            (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * min 1 (Y1 cfg * Z1)) +
            (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * min 1 (Y2 cfg * Z2)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_filter]
        _ ≤ _ := by linarith only [hG_fail, hE2, hE3, hE4, hE5_1, hE5_2]
    -- Absorb each individual positive constant into the sum of all constants!
    set A1 : ℝ := p_G
    set A2 : ℝ := (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d))
    set A3 : ℝ := (r : ℝ) ^ (2 - (d : ℝ))
    set A4 : ℝ := min 1 ((h * t) ^ (-2 : ℝ))
    set A5 : ℝ := min 1 Z1
    set A6 : ℝ := min 1 Z2
    set Ktot : ℝ := 1 + C_b d + 100 * C_10 d b 2 +
      (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2) +
      C_t1 + C_t2
    have hA1_nn : 0 ≤ A1 := le_trans (Finset.sum_nonneg fun cfg _ => hw_nn cfg) hG_fail
    have hA2_nn : 0 ≤ A2 := by dsimp only [A2]; positivity
    have hA3_nn : 0 ≤ A3 := Real.rpow_nonneg hrpos.le _
    have hA4_nn : 0 ≤ A4 := le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
    have hA5_nn : 0 ≤ A5 := le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
    have hA6_nn : 0 ≤ A6 := le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
    have hCb_nn : 0 ≤ C_b d := (C_b_pos d).le
    have hC10_nn : 0 ≤ 100 * C_10 d b 2 := mul_nonneg (by norm_num) (C_10_pos d b 2).le
    have hCrad_nn : 0 ≤ (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (C_7_pos d).le)
        (polyExpConst_pos _ _ _).le) (by positivity)
    have hCt1_nn : 0 ≤ C_t1 := le_trans zero_le_one (le_max_left _ _)
    have hCt2_nn : 0 ≤ C_t2 := le_trans zero_le_one (le_max_left _ _)
    refine hsum_all.trans ?_
    have h1 : 1 * A1 ≤ Ktot * A1 := mul_le_mul_of_nonneg_right (by dsimp only [Ktot]; linarith only [hCb_nn, hC10_nn, hCrad_nn, hCt1_nn, hCt2_nn]) hA1_nn
    have h2 : C_b d * A2 ≤ Ktot * A2 := mul_le_mul_of_nonneg_right (by dsimp only [Ktot]; linarith only [hC10_nn, hCrad_nn, hCt1_nn, hCt2_nn]) hA2_nn
    have h3 : (100 * C_10 d b 2) * A4 ≤ Ktot * A4 := mul_le_mul_of_nonneg_right (by dsimp only [Ktot]; linarith only [hCb_nn, hCrad_nn, hCt1_nn, hCt2_nn]) hA4_nn
    have h4 : ((18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)) * A3 ≤ Ktot * A3 :=
      mul_le_mul_of_nonneg_right (by dsimp only [Ktot]; linarith only [hCb_nn, hC10_nn, hCt1_nn, hCt2_nn]) hA3_nn
    have h5 : C_t1 * A5 ≤ Ktot * A5 := mul_le_mul_of_nonneg_right (by dsimp only [Ktot]; linarith only [hCb_nn, hC10_nn, hCrad_nn, hCt2_nn]) hA5_nn
    have h6 : C_t2 * A6 ≤ Ktot * A6 := mul_le_mul_of_nonneg_right (by dsimp only [Ktot]; linarith only [hCb_nn, hC10_nn, hCrad_nn, hCt1_nn]) hA6_nn
    have hmul_assoc : C_b d * (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) =
        C_b d * A2 := by dsimp only [A2]; ring
    rw [hmul_assoc]
    linarith only [h1, h2, h3, h4, h5, h6]
  exact hmain_u trivial

open Classical in
/-- §15.4 Pointwise-in-`h` Expectation Bound on High-Potential Box Fraction! -/
theorem expect_highFrac_le_Q15_4 {d l N b : ℕ} [NeZero ((l + 3) / b)] {β p_eff M0 q h p_G : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hb : b0_coarse d β ≤ b) (hN : b ≤ N) (hL : 200 * b ≤ l + 3)
    (hM0 : (2 * d : ℝ) ≤ M0) (hp0 : 0 ≤ p_eff) (hp_le : p_eff ≤ p0_coarse d b)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 4) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (hN_err : 32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * (β / (N : ℝ)) ^ 3 ≤ h)
    (z_box x : X d l) {r : ℕ} (hr_lo : 2 * b ≤ r) (hr_hi : r ≤ l + 3)
    (G : (SwitchCfg d l N × SoftCfg d l) → Prop)
    (hG_fail : ∑ cfg ∈ univ.filter (fun cfg => ¬ G cfg), jointWeight d l N (β / (N : ℝ)) q cfg ≤ p_G)
    (hsparse : ∀ (u : Fin N) (S : Finset (X d l)),
      (∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
        M0 * (1 + (rad : ℝ)) ^ alpha_coarse) →
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        G cfg ∧ S ⊆ expBlocked (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)),
        jointWeight d l N (β / (N : ℝ)) q cfg ≤ p_eff ^ S.card) :
    let p := β / (N : ℝ)
    let t := q * (V d l : ℝ)
    let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
    let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        ((((box d l z_box r).erase x).filter (fun i => 2 * h < singlePinVal x p q cfg i)).card : ℝ) /
          (r : ℝ) ^ d ≤
      C_15_4 d b β *
        (p_G +
         4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
         (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
         (r : ℝ) ^ (2 - (d : ℝ)) +
         min 1 ((h * t) ^ (-2 : ℝ)) +
         min 1 ((h * (r : ℝ) ^ ((d : ℤ) - 2)) ^ (-lam)) +
         min 1 ((h * (r : ℝ) ^ d) ^ (-θ))) := by
  intro p t θ lam
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hb1 : 1 ≤ b := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβN_half : p ≤ 1 / 2 := by
    dsimp only [p]; rw [div_le_iff₀ hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (2 * Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * Nat.ceil β ≤ N by nlinarith)
    linarith
  have hp_pos : 0 < p := div_pos (by linarith) hNpos
  have hp_le1 : p ≤ 1 := by linarith
  have hq_le1 : q ≤ 1 := by linarith
  have hNp : (N : ℝ) * p = β := mul_div_cancel₀ β hNpos.ne'
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp_pos.le hp_le1 hq0.le hq_le1
  let Xh (cfg : SwitchCfg d l N × SoftCfg d l) : ℝ :=
    ((((box d l z_box r).erase x).filter (fun i => 2 * h < singlePinVal x p q cfg i)).card : ℝ) / (r : ℝ) ^ d
  have hXh_bounds : ∀ cfg, 0 ≤ Xh cfg ∧ Xh cfg ≤ 1 := fun cfg => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (pow_pos hrpos d)]
    have hsub : ((box d l z_box r).erase x).filter (fun i => 2 * h < singlePinVal x p q cfg i) ⊆
        box d l z_box r := (filter_subset _ _).trans (erase_subset _ _)
    have hle := (card_le_card hsub).trans (le_of_eq (card_box d l z_box r hr_hi))
    exact_mod_cast hle
  let isUsable (cfg : SwitchCfg d l N × SoftCfg d l) (u : Fin N) : Prop :=
    let ex := extractExposure d l N {x} cfg.1 cfg.2
    let hval := extractExposure_valid d l N {x} cfg.1 cfg.2
    u ∈ quietSlices ex ∧
    holeDirichlet ex (u.val * K_edge d l)
      (fun y => min (singlePinV x ex hval p q (u.val * K_edge d l) y) h) ≤ 20 * h / β
  have hpt_avg : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg * Xh cfg ≤
        (if ¬ (4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N)
         then jointWeight d l N p q cfg else 0) +
        (2 / (N : ℝ)) * ∑ u : Fin N,
          if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
          then jointWeight d l N p q cfg * Xh cfg else 0 := by
    intro cfg
    by_cases hfor : 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N
    · rw [if_neg (not_not.mpr hfor), zero_add]
      have hcard := card_usableQuietSlices_ge x (extractExposure d l N {x} cfg.1 cfg.2)
        (extractExposure_valid d l N {x} cfg.1 cfg.2) hp_pos hβN_half hq0 hq_le1 hh0 (by linarith) hfor hN_err
      have hsum_u : (∑ u : Fin N, if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
          then jointWeight d l N p q cfg * Xh cfg else 0) =
          (((quietSlices (extractExposure d l N {x} cfg.1 cfg.2)).filter (fun u : Fin N =>
            holeDirichlet (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)
              (fun y => min (singlePinV x (extractExposure d l N {x} cfg.1 cfg.2)
                (extractExposure_valid d l N {x} cfg.1 cfg.2) p q (u.val * K_edge d l) y) h) ≤
              20 * h / ((N : ℝ) * p))).card : ℝ) * (jointWeight d l N p q cfg * Xh cfg) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1; apply congrArg (Nat.cast : ℕ → ℝ); apply congrArg Finset.card; ext u
        simp only [mem_filter, mem_univ, true_and, isUsable, hfor, hNp]
      rw [hsum_u]
      have hNle : (N : ℝ) ≤ 2 * (((quietSlices (extractExposure d l N {x} cfg.1 cfg.2)).filter (fun u : Fin N =>
          holeDirichlet (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)
            (fun y => min (singlePinV x (extractExposure d l N {x} cfg.1 cfg.2)
              (extractExposure_valid d l N {x} cfg.1 cfg.2) p q (u.val * K_edge d l) y) h) ≤
            20 * h / ((N : ℝ) * p))).card : ℝ) := by exact_mod_cast hcard
      have hcoef : (1 : ℝ) ≤ (2 / (N : ℝ)) * (((quietSlices (extractExposure d l N {x} cfg.1 cfg.2)).filter (fun u : Fin N =>
          holeDirichlet (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)
            (fun y => min (singlePinV x (extractExposure d l N {x} cfg.1 cfg.2)
              (extractExposure_valid d l N {x} cfg.1 cfg.2) p q (u.val * K_edge d l) y) h) ≤
            20 * h / ((N : ℝ) * p))).card : ℝ) := by
        rw [div_mul_eq_mul_div, one_le_div hNpos]; exact hNle
      have hnn := mul_nonneg (hw_nn cfg) (hXh_bounds cfg).1
      calc jointWeight d l N p q cfg * Xh cfg = 1 * (jointWeight d l N p q cfg * Xh cfg) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hnn
        _ = _ := mul_assoc _ _ _
    · rw [if_pos hfor]
      have h1 : jointWeight d l N p q cfg * Xh cfg ≤ jointWeight d l N p q cfg :=
        mul_le_of_le_one_right (hw_nn cfg) (hXh_bounds cfg).2
      have hnn : 0 ≤ (2 / (N : ℝ)) * ∑ u : Fin N,
          if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
          then jointWeight d l N p q cfg * Xh cfg else 0 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => by
          by_cases hc : 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
          · rw [if_pos hc]; exact mul_nonneg (hw_nn cfg) (hXh_bounds cfg).1
          · rw [if_neg hc])
      linarith only [h1, hnn]
  have hper_u : ∀ u : Fin N, _ := fun u =>
    expect_highFrac_perSlice_le hd hβ hb hN hL hM0 hp0 hp_le hq0 hq1 hh0 hh1 z_box x hr_lo hr_hi G hG_fail hsparse u
  -- Step 3: Sum `hpt_avg` over `cfg`, swap `u` and `cfg`, and combine with `prob_numActiveForced_gt_le`!
  have hfor_prob := prob_numActiveForced_gt_le (d := d) (l := l) (N := N) hN1 (by linarith only [hβ])
    (by have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
        have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil β ≤ N by nlinarith only [hb_β, hN, hd])
        linarith only [h1, h2]) hq0.le hq_le1 x
  have hsum_step : (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * Xh cfg) ≤
      4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
      (2 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
        then jointWeight d l N p q cfg * Xh cfg else 0 := by
    calc ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * Xh cfg
        ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            ((if ¬ (4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N)
              then jointWeight d l N p q cfg else 0) +
             (2 / (N : ℝ)) * ∑ u : Fin N,
               if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
               then jointWeight d l N p q cfg * Xh cfg else 0) := Finset.sum_le_sum fun cfg _ => hpt_avg cfg
      _ = (∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
              ¬ (4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N)),
            jointWeight d l N p q cfg) +
          (2 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
            then jointWeight d l N p q cfg * Xh cfg else 0 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ _ := add_le_add hfor_prob le_rfl
  set K1 : ℝ := 1 + C_b d + 100 * C_10 d b 2 +
    (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2) +
    max 1 ((54 : ℝ) ^ d * (C_12 d β) ^ θ * (10 * (2 * (b : ℝ)) ^ (d - 2)) ^ lam *
      Real.sqrt (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)) * Real.sqrt (1 + M_Q d b 4)) +
    max 1 ((54 : ℝ) ^ d * (C_exc d b β * (2 * (b : ℝ)) ^ d) ^ θ *
      (1 + momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d ^ 2)))
  have hK1_ge1 : 1 ≤ K1 := by
    have hCb := (C_b_pos d).le
    have hC10 := (C_10_pos d b 2).le
    have hcr : 0 ≤ (18 : ℝ) ^ d * C_7 d * polyExpConst (c_7 d) (γ_7 d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2) := by
      have := (C_7_pos d).le; have := (polyExpConst_pos (c_7 d) (γ_7 d) (2 * d - 2)).le; positivity
    dsimp only [K1]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg
          (le_add_of_le_of_nonneg
            (le_add_of_le_of_nonneg le_rfl hCb)
            (mul_nonneg (by norm_num) hC10))
          hcr)
        (le_trans zero_le_one (le_max_left _ _)))
      (le_trans zero_le_one (le_max_left _ _))
  have hC154_eq : C_15_4 d b β = 2 * K1 := rfl
  have hsum_u : (2 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        (if 4 * numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N ∧ isUsable cfg u
         then jointWeight d l N p q cfg * Xh cfg else 0) ≤
      (2 * K1) *
        (p_G +
         (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
         (r : ℝ) ^ (2 - (d : ℝ)) +
         min 1 ((h * t) ^ (-2 : ℝ)) +
         min 1 ((h * (r : ℝ) ^ ((d : ℤ) - 2)) ^ (-lam)) +
         min 1 ((h * (r : ℝ) ^ d) ^ (-θ))) := by
    calc _ ≤ (2 / (N : ℝ)) * ∑ _u : Fin N, (K1 * _) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hper_u u) (by positivity)
      _ = (2 / (N : ℝ)) * ((N : ℝ) * (K1 * _)) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (2 * K1) * _ := by
          rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hNpos.ne']
  have hrew_goal : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        ((((box d l z_box r).erase x).filter (fun i => 2 * h < singlePinVal x p q cfg i)).card : ℝ) /
          (r : ℝ) ^ d) =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * Xh cfg := by
    apply Finset.sum_congr rfl; intro cfg _; dsimp only [Xh]; ring
  rw [hrew_goal, hC154_eq]
  have hfor_nn : 0 ≤ 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) := by positivity
  have h1_le_2K : 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) ≤ (2 * K1) * (4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ)) := by
    nlinarith only [hK1_ge1, hfor_nn]
  linarith only [hsum_step, hsum_u, h1_le_2K]

end PointwiseHighFraction

section LayerCakeBoxAverage

/-- Rewrite `sHit d l N p q i x` as the `jointWeight`-expectation of `singlePinVal x p q cfg i`! -/
lemma sHit_eq_expect_singlePinVal {d l N : ℕ} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (x i : X d l) :
    sHit d l N p q i x =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * singlePinVal x p q cfg i := by
  rw [discrete_singlePin_Q15_1 d l N hp0 hp1 hq0 hq1 x i]
  let g : Exposure d l N → ℝ := fun ex =>
    if hval : isValidExposure d l N {x} ex then
      if hi : i ∈ expHoles ex 0 then singlePinF x ex hval p q ⟨i, hi⟩ else 0
    else 0
  have hLHS : (∑ ex : Exposure d l N,
      if hval : isValidExposure d l N {x} ex then
        expProb d l N p q {x} ex *
          if hi : i ∈ expHoles ex 0 then
            let D : Matrix (H0 ex) (H0 ex) ℝ :=
              Matrix.diagonal (fun y : H0 ex => if y.1 = x then 0 else 1 - q)
            ((1 - D * expKernel ex hval p)⁻¹ *ᵥ (fun y : H0 ex => if y.1 = x then 1 else 0)) ⟨i, hi⟩
          else 0
      else 0) =
      ∑ ex : Exposure d l N, expProb d l N p q {x} ex * g ex := by
    apply Finset.sum_congr rfl; intro ex _
    dsimp only [g, singlePinF]
    split_ifs <;> ring
  rw [hLHS]
  have hpull : ∑ ex : Exposure d l N, expProb d l N p q {x} ex * g ex =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * g (extractExposure d l N {x} cfg.1 cfg.2) := by
    unfold expProb
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro cfg _
    rw [Finset.sum_ite_eq univ (extractExposure d l N {x} cfg.1 cfg.2)
      (fun ex => jointWeight d l N p q cfg * g ex), if_pos (mem_univ _)]
  rw [hpull]
  apply Finset.sum_congr rfl; intro cfg _
  congr 1
  dsimp only [g, singlePinVal]
  rw [dif_pos (extractExposure_valid d l N {x} cfg.1 cfg.2)]

/-- Combined abstract constant for the §15.4 box-averaged `sHit` bound! -/
noncomputable def C_Q5_abs (d b : ℕ) (β : ℝ) : ℝ :=
  let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
  let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
  1 + C_15_4 d b β * (10 + 4 / (lam - 1) + 4 / (1 - θ))

lemma C_Q5_abs_pos {d b : ℕ} {β : ℝ} (hd : 3 ≤ d) (hb : 1 ≤ b) (hβ : 1 ≤ β) :
    0 < C_Q5_abs d b β := by
  unfold C_Q5_abs
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hθ1 : 0 < 1 - (1 - 1 / (2 * (d : ℝ))) := by ring_nf; positivity
  have hlam1 : 0 < (1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ))) - 1 := by
    have hden : 0 < 1 - 3 / (2 * (d : ℝ)) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
    rw [sub_pos, one_lt_div hden]
    have : 1 / (2 * (d : ℝ)) < 3 / (2 * (d : ℝ)) := by
      apply div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  have hC := C_15_4_pos hd hb hβ
  positivity

open Classical in
/-- Abstract §15.4 Box-Averaged `sHit` Theorem (finite-grid layer-cake summation):
Under the geometric sparsity hypothesis on an event `G` with `P(¬ G) ≤ p_G`, for ANY box
`box d l z_box r` with `2 * b ≤ r ≤ l + 3`, `1 ≤ q * V`, `q ≤ 1/4`, and `N` large enough that
`32 * N * d^3 * V * (β/N)^3 ≤ 1 / (4 * M_grid)`:
`(1 / r^d) * ∑ i ∈ (box d l z_box r).erase x, sHit d l N (β/N) q i x ≤
  C_Q5_abs d b β * (p_G + 4*d*V*β/N + m^d * exp(-c_b * (m/100)^γ_b) + r^(2-d) + (q*V)⁻¹)`! -/
theorem box_sHit_avg_of_geom_bounds {d l N b : ℕ} [NeZero ((l + 3) / b)] {β p_eff M0 q p_G : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hb : b0_coarse d β ≤ b) (hN : b ≤ N) (hL : 200 * b ≤ l + 3)
    (hM0 : (2 * d : ℝ) ≤ M0) (hp0 : 0 ≤ p_eff) (hp_le : p_eff ≤ p0_coarse d b)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 4) (ht1 : 1 ≤ q * (V d l : ℝ))
    (z_box x : X d l) {r : ℕ} (hr_lo : 2 * b ≤ r) (hr_hi : r ≤ l + 3)
    (hN_grid : 32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * (β / (N : ℝ)) ^ 3 ≤
      1 / (4 * ((max 4 (Nat.ceil (max ((r : ℝ) ^ d) (q * (V d l : ℝ)))) : ℕ) : ℝ)))
    (G : (SwitchCfg d l N × SoftCfg d l) → Prop)
    (hG_fail : ∑ cfg ∈ univ.filter (fun cfg => ¬ G cfg), jointWeight d l N (β / (N : ℝ)) q cfg ≤ p_G)
    (hsparse : ∀ (u : Fin N) (S : Finset (X d l)),
      (∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
        M0 * (1 + (rad : ℝ)) ^ alpha_coarse) →
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        G cfg ∧ S ⊆ expBlocked (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)),
        jointWeight d l N (β / (N : ℝ)) q cfg ≤ p_eff ^ S.card) :
    (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase x, sHit d l N (β / (N : ℝ)) q i x ≤
      C_Q5_abs d b β *
        (p_G +
         4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
         (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
         (r : ℝ) ^ (2 - (d : ℝ)) +
         (q * (V d l : ℝ))⁻¹) := by
  let p := β / (N : ℝ)
  let t := q * (V d l : ℝ)
  let M : ℕ := max 4 (Nat.ceil (max ((r : ℝ) ^ d) t))
  have hM4 : 4 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hb1 : 1 ≤ b := by omega
  have hN1 : 1 ≤ N := by omega
  have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_pos : 0 < p := div_pos (by linarith) hNpos
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil β ≤ N by nlinarith)
    linarith
  have hq_le1 : q ≤ 1 := by linarith
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp_pos.le hp_le1 hq0.le hq_le1
  have hw_sum : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg = 1 :=
    sum_jointWeight_eq_one d l N p q
  -- Step 1: Apply `val_le_grid_sum` termwise and swap sums!
  have hgrid_step : (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase x, sHit d l N p q i x ≤
      1 / (M : ℝ) + (1 / (M : ℝ)) * ∑ k ∈ range M,
        ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            ((((box d l z_box r).erase x).filter (fun i =>
              2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < singlePinVal x p q cfg i)).card : ℝ) /
              (r : ℝ) ^ d := by
    have hrew1 : (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase x, sHit d l N p q i x =
        ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
          ((1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase x, singlePinVal x p q cfg i) := by
      simp_rw [sHit_eq_expect_singlePinVal hp_pos.le hp_le1 hq0 hq_le1 x]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro cfg _
      rw [← Finset.mul_sum]; ring
    rw [hrew1]
    have hper_cfg : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
        (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase x, singlePinVal x p q cfg i ≤
        1 / (M : ℝ) + (1 / (M : ℝ)) * ∑ k ∈ range M,
          ((((box d l z_box r).erase x).filter (fun i =>
            2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < singlePinVal x p q cfg i)).card : ℝ) /
            (r : ℝ) ^ d := by
      intro cfg
      have hcard_er : (((box d l z_box r).erase x).card : ℝ) ≤ (r : ℝ) ^ d := by
        have h := (card_le_card (erase_subset x (box d l z_box r))).trans (le_of_eq (card_box d l z_box r hr_hi))
        exact_mod_cast h
      calc (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase x, singlePinVal x p q cfg i
          ≤ (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase x,
              ((1 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ) *
                ∑ k ∈ range M, if 2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < singlePinVal x p q cfg i then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
              val_le_grid_sum (singlePinVal_bounds x hp_pos.le hp_le1 hq0 hq_le1 cfg i).1
                (singlePinVal_bounds x hp_pos.le hp_le1 hq0 hq_le1 cfg i).2 hM1) (by positivity)
        _ = ((((box d l z_box r).erase x).card : ℝ) / (r : ℝ) ^ d) * (1 / (M : ℝ)) +
            (1 / (M : ℝ)) * ∑ k ∈ range M,
              ((((box d l z_box r).erase x).filter (fun i =>
                2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < singlePinVal x p q cfg i)).card : ℝ) /
                (r : ℝ) ^ d := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
              Finset.sum_comm, mul_add]
            congr 1
            · ring
            · rw [mul_left_comm, Finset.mul_sum]
              congr 1; apply Finset.sum_congr rfl; intro k _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
        _ ≤ 1 * (1 / (M : ℝ)) + (1 / (M : ℝ)) * ∑ k ∈ range M, _ := by
            apply add_le_add _ le_rfl
            exact mul_le_mul_of_nonneg_right ((div_le_one (pow_pos hrpos d)).mpr hcard_er) (by positivity)
        _ = _ := by rw [one_mul]
    calc ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
            ((1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase x, singlePinVal x p q cfg i)
        ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
            (1 / (M : ℝ) + (1 / (M : ℝ)) * ∑ k ∈ range M,
              ((((box d l z_box r).erase x).filter (fun i =>
                2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < singlePinVal x p q cfg i)).card : ℝ) /
                (r : ℝ) ^ d) :=
          Finset.sum_le_sum fun cfg _ => mul_le_mul_of_nonneg_left (hper_cfg cfg) (hw_nn cfg)
      _ = (∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg) * (1 / (M : ℝ)) +
          (1 / (M : ℝ)) * ∑ k ∈ range M, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            jointWeight d l N p q cfg *
              ((((box d l z_box r).erase x).filter (fun i =>
                2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < singlePinVal x p q cfg i)).card : ℝ) /
                (r : ℝ) ^ d := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          simp_rw [mul_left_comm (jointWeight d l N p q _) (1 / (M : ℝ)), ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro cfg _; ring
      _ = _ := by rw [hw_sum, one_mul]
  -- Step 2: Apply `expect_highFrac_le_Q15_4` to each `k ∈ range M` and sum via our grid lemmas!
  let θ : ℝ := 1 - 1 / (2 * (d : ℝ))
  let lam : ℝ := θ / (1 - 3 / (2 * (d : ℝ)))
  have hθ0 : 0 < θ := by dsimp only [θ]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith [show (0 : ℝ) < 1 / (2 * (d : ℝ)) by positivity]
  have hden_pos : 0 < 1 - 3 / (2 * (d : ℝ)) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hlam_gt1 : 1 < lam := by
    dsimp only [lam, θ]; rw [one_lt_div hden_pos]
    have : 1 / (2 * (d : ℝ)) < 3 / (2 * (d : ℝ)) := div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  have hM_ceil : (Nat.ceil (max ((r : ℝ) ^ d) t) : ℝ) ≤ (M : ℝ) := by
    dsimp only [M]; exact_mod_cast le_max_right 4 (Nat.ceil (max ((r : ℝ) ^ d) t))
  have h1M_le_rd : 1 / (M : ℝ) ≤ (r : ℝ) ^ (2 - (d : ℝ)) := by
    have hM_ge_rd : (r : ℝ) ^ d ≤ (M : ℝ) :=
      (le_max_left ((r : ℝ) ^ d) t).trans ((Nat.le_ceil _).trans hM_ceil)
    have h1 : 1 / (M : ℝ) ≤ 1 / (r : ℝ) ^ d := one_div_le_one_div_of_le (pow_pos hrpos d) hM_ge_rd
    have h2 : 1 / (r : ℝ) ^ d ≤ (r : ℝ) ^ (2 - (d : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast (r : ℝ) d, ← Real.rpow_neg hrpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hd3])
    exact h1.trans h2
  have h1M_le_t : 1 / (M : ℝ) ≤ t⁻¹ := by
    have hM_ge_t : t ≤ (M : ℝ) :=
      (le_max_right ((r : ℝ) ^ d) t).trans ((Nat.le_ceil _).trans hM_ceil)
    rw [one_div]
    exact inv_anti₀ (by linarith only [ht1]) hM_ge_t
  have hper_k : ∀ k ∈ range M,
      (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ((((box d l z_box r).erase x).filter (fun i =>
            2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < singlePinVal x p q cfg i)).card : ℝ) /
            (r : ℝ) ^ d) ≤
      C_15_4 d b β *
        (p_G +
         4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
         (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
         (r : ℝ) ^ (2 - (d : ℝ)) +
         min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * t) ^ (-2 : ℝ)) +
         min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * (r : ℝ) ^ ((d : ℤ) - 2)) ^ (-lam)) +
         min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * (r : ℝ) ^ d) ^ (-θ))) := by
    intro k hk
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hk_leM : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
    have hh_pos : 0 < ((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) := div_pos hk_pos (by positivity)
    have hh_le : ((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hh_err : 32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * (β / (N : ℝ)) ^ 3 ≤
        ((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) :=
      hN_grid.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos k) (by positivity))
    exact expect_highFrac_le_Q15_4 hd hβ hb hN hL hM0 hp0 hp_le hq0 hq1 hh_pos hh_le hh_err
      z_box x hr_lo hr_hi G hG_fail hsparse
  have hg_t := grid_sum_min_rpow_gt_one hM1 (α := (2 : ℝ)) (A := t) (by norm_num) (by linarith)
  have hg_r := grid_sum_min_rpow_gt_one hM1 (α := lam) (A := (r : ℝ) ^ ((d : ℤ) - 2)) hlam_gt1 (zpow_pos hrpos _)
  have hg_e := grid_sum_min_rpow_lt_one hM1 (θ := θ) (A := (r : ℝ) ^ d) hθ0 hθ_lt1 (pow_pos hrpos d)
  have hr_zpow_inv : 1 / (r : ℝ) ^ ((d : ℤ) - 2) = (r : ℝ) ^ (2 - (d : ℝ)) := by
    rw [one_div, ← Real.rpow_intCast (r : ℝ) ((d : ℤ) - 2), ← Real.rpow_neg hrpos.le]
    congr 1; push_cast; ring
  have hr_exc_le : ((r : ℝ) ^ d) ^ (-θ) ≤ (r : ℝ) ^ (2 - (d : ℝ)) := by
    rw [← Real.rpow_natCast (r : ℝ) d, ← Real.rpow_mul hrpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hr1
    dsimp only [θ]
    have hmul : (d : ℝ) * -(1 - 1 / (2 * (d : ℝ))) = 1 / 2 - (d : ℝ) := by
      field_simp [hd_pos.ne']; ring
    rw [hmul]; linarith
  have hgrid_avg : (1 / (M : ℝ)) * ∑ k ∈ range M,
      (p_G +
       4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
       (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
       (r : ℝ) ^ (2 - (d : ℝ)) +
       min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * t) ^ (-2 : ℝ)) +
       min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * (r : ℝ) ^ ((d : ℤ) - 2)) ^ (-lam)) +
       min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * (r : ℝ) ^ d) ^ (-θ))) ≤
      (10 + 4 / (lam - 1) + 4 / (1 - θ)) *
        (p_G +
         4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
         (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
         (r : ℝ) ^ (2 - (d : ℝ)) + t⁻¹) := by
    set Bconst : ℝ := p_G + 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
      (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
      (r : ℝ) ^ (2 - (d : ℝ))
    have hconst_avg : (1 / (M : ℝ)) * ∑ _k ∈ range M, Bconst = Bconst := by
      rw [Finset.sum_const, card_range, nsmul_eq_mul]; field_simp [hMpos.ne']
    have hrew_sum : (1 / (M : ℝ)) * ∑ k ∈ range M,
        (Bconst +
         min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * t) ^ (-2 : ℝ)) +
         min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * (r : ℝ) ^ ((d : ℤ) - 2)) ^ (-lam)) +
         min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * (r : ℝ) ^ d) ^ (-θ))) =
        Bconst +
        (1 / (M : ℝ)) * ∑ k ∈ range M, min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * t) ^ (-2 : ℝ)) +
        (1 / (M : ℝ)) * ∑ k ∈ range M, min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * (r : ℝ) ^ ((d : ℤ) - 2)) ^ (-lam)) +
        (1 / (M : ℝ)) * ∑ k ∈ range M, min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * (r : ℝ) ^ d) ^ (-θ)) := by
      simp only [Finset.sum_add_distrib, mul_add, hconst_avg]
    change (1 / (M : ℝ)) * ∑ k ∈ range M,
        (Bconst +
         min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * t) ^ (-2 : ℝ)) +
         min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * (r : ℝ) ^ ((d : ℤ) - 2)) ^ (-lam)) +
         min 1 (((((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) * (r : ℝ) ^ d) ^ (-θ))) ≤ _
    rw [hrew_sum]
    have hgt' : (4 + 4 / ((2 : ℝ) - 1)) / t + 1 / (M : ℝ) ≤ 9 * t⁻¹ := by
      rw [show (4 + 4 / ((2 : ℝ) - 1)) / t = 8 * t⁻¹ by norm_num; ring]
      linarith only [h1M_le_t]
    have hgr' : (4 + 4 / (lam - 1)) / (r : ℝ) ^ ((d : ℤ) - 2) + 1 / (M : ℝ) ≤
        (5 + 4 / (lam - 1)) * (r : ℝ) ^ (2 - (d : ℝ)) := by
      rw [div_eq_mul_one_div, hr_zpow_inv]; linarith only [h1M_le_rd]
    have hge' : (4 / (1 - θ)) * ((r : ℝ) ^ d) ^ (-θ) ≤ (4 / (1 - θ)) * (r : ℝ) ^ (2 - (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hr_exc_le (div_nonneg (by norm_num) (by linarith only [hθ_lt1]))
    have hB_nn : 0 ≤ Bconst := by
      have hpG_nn : 0 ≤ p_G := le_trans (Finset.sum_nonneg fun cfg _ => hw_nn cfg) hG_fail
      have hr2d_nn : 0 ≤ (r : ℝ) ^ (2 - (d : ℝ)) := Real.rpow_nonneg hrpos.le _
      dsimp only [Bconst]; positivity
    have ht_nn : 0 ≤ t⁻¹ := inv_nonneg.mpr (by linarith only [ht1])
    have hlam_nn : 0 ≤ 4 / (lam - 1) := div_nonneg (by norm_num) (by linarith only [hlam_gt1])
    have hθ_nn : 0 ≤ 4 / (1 - θ) := div_nonneg (by norm_num) (by linarith only [hθ_lt1])
    have hB_sub : (r : ℝ) ^ (2 - (d : ℝ)) ≤ Bconst := by
      have hpG_nn : 0 ≤ p_G := le_trans (Finset.sum_nonneg fun cfg _ => hw_nn cfg) hG_fail
      have h4_nn : (0 : ℝ) ≤ 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) := by positivity
      have he_nn : (0 : ℝ) ≤ (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) := by positivity
      dsimp only [Bconst]; linarith only [hpG_nn, h4_nn, he_nn]
    have hmul_lam : (4 / (lam - 1)) * (r : ℝ) ^ (2 - (d : ℝ)) ≤ (4 / (lam - 1)) * Bconst :=
      mul_le_mul_of_nonneg_left hB_sub hlam_nn
    have hmul_θ : (4 / (1 - θ)) * (r : ℝ) ^ (2 - (d : ℝ)) ≤ (4 / (1 - θ)) * Bconst :=
      mul_le_mul_of_nonneg_left hB_sub hθ_nn
    have hmul_t1 : 0 ≤ (4 / (lam - 1)) * t⁻¹ := mul_nonneg hlam_nn ht_nn
    have hmul_t2 : 0 ≤ (4 / (1 - θ)) * t⁻¹ := mul_nonneg hθ_nn ht_nn
    have hsum_le : Bconst + 9 * t⁻¹ + (5 + 4 / (lam - 1)) * (r : ℝ) ^ (2 - (d : ℝ)) +
        (4 / (1 - θ)) * (r : ℝ) ^ (2 - (d : ℝ)) ≤
        (10 + 4 / (lam - 1) + 4 / (1 - θ)) * (Bconst + t⁻¹) := by
      linarith only [hB_nn, ht_nn, hB_sub, hmul_lam, hmul_θ, hmul_t1, hmul_t2]
    linarith only [hg_t, hg_r, hg_e, hgt', hgr', hge', hsum_le]
  have hC154_nn : 0 ≤ C_15_4 d b β := (C_15_4_pos hd hb1 hβ).le
  have hmain : (1 / (M : ℝ)) * ∑ k ∈ range M,
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ((((box d l z_box r).erase x).filter (fun i =>
            2 * (((k + 1 : ℕ) : ℝ) / (4 * (M : ℝ))) < singlePinVal x p q cfg i)).card : ℝ) /
            (r : ℝ) ^ d ≤
      C_15_4 d b β * (10 + 4 / (lam - 1) + 4 / (1 - θ)) *
        (p_G +
         4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
         (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
         (r : ℝ) ^ (2 - (d : ℝ)) + t⁻¹) := by
    calc _ ≤ (1 / (M : ℝ)) * ∑ k ∈ range M, (C_15_4 d b β * _) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_k) (by positivity)
      _ = C_15_4 d b β * ((1 / (M : ℝ)) * ∑ k ∈ range M, _) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ C_15_4 d b β * ((10 + 4 / (lam - 1) + 4 / (1 - θ)) * _) :=
          mul_le_mul_of_nonneg_left hgrid_avg hC154_nn
      _ = _ := by ring
  have h1M_total : 1 / (M : ℝ) ≤
      p_G + 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) +
      (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) +
      (r : ℝ) ^ (2 - (d : ℝ)) + t⁻¹ := by
    have hpG_nn : 0 ≤ p_G := le_trans (Finset.sum_nonneg fun cfg _ => hw_nn cfg) hG_fail
    have h4_nn : 0 ≤ 4 * (d : ℝ) * (V d l : ℝ) * β / (N : ℝ) := by positivity
    have he_nn : 0 ≤ (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) := by positivity
    have ht_nn : 0 ≤ t⁻¹ := by positivity
    linarith [h1M_le_rd]
  change (1 / (r : ℝ) ^ d) * ∑ i ∈ (box d l z_box r).erase x, sHit d l N p q i x ≤
    (1 + C_15_4 d b β * (10 + 4 / (lam - 1) + 4 / (1 - θ))) * _
  linarith

end LayerCakeBoxAverage

end Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAvg

