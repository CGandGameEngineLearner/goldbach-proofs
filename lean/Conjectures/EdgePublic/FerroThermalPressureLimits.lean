import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.PressureFn
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict
import Conjectures.EdgePublic.FerroThermalPressureLimits.LowerBoundGlobal
import Conjectures.EdgePublic.FerroThermalPressureLimits.UpperBound

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalPressureLimits
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

theorem Conjectures.EdgePublic.FerroThermalPressureLimits : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let fix := fun {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) =>
 (((Finset.univ.powersetCard p).filter (fun A : Finset (X l) => A.image σ = A)).card:ℝ)
let W := fun l t p => bg l t (fix p)-(if p = 0 then 0 else bg l t (fix (p-1)))
let pr := fun l t p => ((V l:ℝ)-2*p+1)*W l t p/Z l t

∀ β : ℕ → ℝ, (∀ l, 0 < β l) → Filter.Tendsto β Filter.atTop Filter.atTop →
 Filter.Tendsto (fun l => β l/R l^2) Filter.atTop (nhds 0) →

let Q := fun l => (V l:ℝ)*(β l)^(-(3:ℝ)/2)
let P := fun b : ℝ => (2*Real.pi)^(-(3:ℝ)/2)*
 (∑' j : ℕ, Real.exp (-b*((j:ℝ)+1))/((j:ℝ)+1)^((5:ℝ)/2))
let S := fun x : ℝ => sInf {z : ℝ | ∃ b : ℝ, 0 ≤ b ∧ z = P b+b*x}

(∀ b : ℝ, 0 ≤ b →
 Filter.Tendsto (fun l => Real.log (∑ p ∈ Finset.range (V l/2+1),
 Real.exp (-b*(p:ℝ))*W l (β l) p)/Q l) Filter.atTop (nhds (P b))) ∧
 Filter.Tendsto (fun l => Real.log (Z l (β l)/((V l:ℝ)+1))/Q l) Filter.atTop (nhds (P 0)))) := by
  classical
  dsimp only
  intro β hβ_pos hβ_top hβR_zero
  let R : ℕ → ℝ := fun l => (l : ℝ) + 3
  let Q : ℕ → ℝ := fun l => (ferroV l : ℝ) * (β l) ^ (-(3 : ℝ) / 2)
  have hQ_pos : ∀ l, 0 < Q l := fun l => by
    dsimp [Q]; exact mul_pos (Nat.cast_pos.mpr (by dsimp [ferroV]; positivity)) (Real.rpow_pos_of_pos (hβ_pos l) _)
  have hQ_eq : ∀ l, Q l = (R l / Real.sqrt (β l)) ^ 3 := fun l => by
    dsimp [Q, R, ferroV]; push_cast
    rw [div_pow, show (Real.sqrt (β l)) ^ 3 = (β l) ^ ((3 : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hβ_pos l).le]
      exact congrArg ((β l) ^ ·) (by norm_num),
      show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (hβ_pos l).le, ← div_eq_mul_inv]
  -- `R l / √(β l) → +∞` and hence `Q l → +∞`!
  have hratio_top : Filter.Tendsto (fun l => R l / Real.sqrt (β l)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro M
    by_cases hM : M ≤ 0
    · exact ⟨0, fun l _ => le_trans hM (by positivity)⟩
    push Not at hM
    have hev := (hβR_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / M ^ 2)))
    rw [Filter.eventually_atTop] at hev; rcases hev with ⟨L0, hL0⟩
    refine ⟨L0, fun l hl => ?_⟩
    have hlt := hL0 l hl
    have hR_pos : 0 < R l := by dsimp [R]; positivity
    have h1 : β l * M ^ 2 ≤ R l ^ 2 := by
      have := (div_lt_iff₀ (sq_pos_of_pos hR_pos)).mp hlt
      have h2 := mul_le_mul_of_nonneg_right this.le (sq_nonneg M)
      have hcancel : (1 / M ^ 2) * R l ^ 2 * M ^ 2 = R l ^ 2 := by field_simp [hM.ne']
      linarith
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (hβ_pos l))]
    have hsq : (M * Real.sqrt (β l)) ^ 2 ≤ R l ^ 2 := by rw [mul_pow, Real.sq_sqrt (hβ_pos l).le]; linarith
    nlinarith [mul_nonneg hM.le (Real.sqrt_nonneg (β l)), hR_pos]
  have hQ_top : Filter.Tendsto Q Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro M
    have h := (Filter.tendsto_atTop_atTop.mp hratio_top) (max M 1)
    rcases h with ⟨L0, hL0⟩
    exact ⟨L0, fun l hl => by
      rw [hQ_eq l]
      have h1 : max M 1 ≤ R l / Real.sqrt (β l) := hL0 l hl
      have h2 : 1 ≤ R l / Real.sqrt (β l) := (le_max_right _ _).trans h1
      calc M ≤ max M 1 := le_max_left _ _
        _ ≤ R l / Real.sqrt (β l) := h1
        _ ≤ (R l / Real.sqrt (β l)) ^ 3 := by
            have := pow_le_pow_right₀ h2 (by norm_num : 1 ≤ 3)
            simpa using this⟩
  -- For any fixed `K`, eventually `10 * (K + 1)^2 * √(β l) ≤ R l`!
  have hev_Rbig : ∀ K : ℕ, ∀ᶠ l in Filter.atTop, 10 * ((K : ℝ) + 1) ^ 2 * Real.sqrt (β l) ≤ R l := fun K => by
    have h := (Filter.tendsto_atTop_atTop.mp hratio_top) (10 * ((K : ℝ) + 1) ^ 2)
    filter_upwards [Filter.eventually_ge_atTop h.choose] with l hl
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (hβ_pos l))).mp (h.choose_spec l hl)
  -- Helper: lower bound on `∑_{p ≤ V_l / 4} e^{-b p} W_l(β l, p)` for `b > 0`
  have hlb_quarter : ∀ (b ε : ℝ), 0 < b → 0 < ε →
      ∀ᶠ l in Filter.atTop, pressP b - ε ≤
        Real.log (∑ p ∈ Finset.range (ferroV l / 4 + 1), Real.exp (-b * (p : ℝ)) * ferroW l (β l) p) / Q l := by
    intro b ε hb hε
    obtain ⟨K0, _, hF_lb⟩ := ferroF_lower_bound hb (show 0 < ε / 2 by linarith)
    obtain ⟨B0, _, hlb⟩ := hF_lb K0 le_rfl
    have hc_pos : 0 < (1 / 4 : ℝ) * (1 - Real.exp (-b)) :=
      mul_pos (by norm_num) (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)])
    have hev_β := hβ_top.eventually (Filter.eventually_ge_atTop B0)
    have hev_Q := hQ_top.eventually (Filter.eventually_ge_atTop (max (2 * |Real.log ((1 / 4 : ℝ) * (1 - Real.exp (-b)))| / ε) 1))
    filter_upwards [hev_β, hev_Rbig K0, hev_Q] with l hlβ hlR hlQ
    have hsum_lb := hlb l (β l) hlβ hlR
    have hlog := Real.log_le_log (mul_pos hc_pos (Real.exp_pos _)) hsum_lb
    rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hc_bd : -Q l * (ε / 2) ≤ Real.log ((1 / 4 : ℝ) * (1 - Real.exp (-b))) := by
      have h1 : 2 * |Real.log ((1 / 4 : ℝ) * (1 - Real.exp (-b)))| / ε ≤ Q l := (le_max_left _ _).trans hlQ
      have h2 := (div_le_iff₀ hε).mp h1
      linarith [neg_abs_le (Real.log ((1 / 4 : ℝ) * (1 - Real.exp (-b))))]
    rw [le_div_iff₀ (hQ_pos l)]; dsimp only [Q] at hlog hc_bd ⊢; linarith
  -- Upper bound for ANY `b ≥ 0`
  have hub_all : ∀ (b ε : ℝ), 0 ≤ b → 0 < ε →
      ∀ᶠ l in Filter.atTop,
        Real.log (∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l (β l) p) / Q l ≤
          pressP b + ε := by
    intro b ε hb hε
    obtain ⟨K0, _, hF_ub⟩ := ferroF_upper_bound hb hε
    obtain ⟨B0, _, hub⟩ := hF_ub K0 le_rfl
    have hev_β := hβ_top.eventually (Filter.eventually_ge_atTop B0)
    filter_upwards [hev_β, hev_Rbig K0] with l hlβ hlR
    have hsum_ub := hub l (β l) hlβ hlR
    have hsum_pos : 0 < ∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l (β l) p := by
      refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ?_
      refine le_trans ?_ (Finset.single_le_sum (fun p hp => mul_nonneg (Real.exp_pos _).le
        (ferroW_nonneg l (β l) (by have := Finset.mem_range.mp hp; omega))) (Finset.mem_range.mpr (Nat.succ_pos _)))
      simp [ferroW_zero]
    have hlog := Real.log_le_log hsum_pos hsum_ub
    rw [Real.log_exp] at hlog
    rw [div_le_iff₀ (hQ_pos l)]; dsimp only [Q] at hlog ⊢; linarith
  -- Lower bound on `∑_{p ≤ V_l / 4} W_l(β l, p)` at `b = 0` via `b → 0+`!
  have hlb_zero_quarter : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ l in Filter.atTop, pressP 0 - ε ≤
        Real.log (∑ p ∈ Finset.range (ferroV l / 4 + 1), ferroW l (β l) p) / Q l := by
    intro ε hε
    have hlim := tendsto_pressP_zero
    have hev := hlim.eventually (le_mem_nhds (by linarith : pressP 0 - ε / 2 < pressP 0))
    rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
    rcases hev with ⟨r, hr, hball⟩
    have hb_pos : 0 < r / 2 := by linarith
    have hPb : pressP 0 - ε / 2 ≤ pressP (r / 2) :=
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hb_pos]; linarith, Set.mem_Ioi.mpr hb_pos⟩
    filter_upwards [hlb_quarter (r / 2) (ε / 2) hb_pos (by linarith)] with l hl
    have hmono : ∑ p ∈ Finset.range (ferroV l / 4 + 1), Real.exp (-(r / 2) * (p : ℝ)) * ferroW l (β l) p ≤
        ∑ p ∈ Finset.range (ferroV l / 4 + 1), ferroW l (β l) p :=
      Finset.sum_le_sum fun p hp => by
        have hw_nn := ferroW_nonneg l (β l) (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) (Nat.div_le_div_left (by norm_num : 2 ≤ 4) (by norm_num : 0 < 2)))
        have he1 : Real.exp (-(r / 2) * (p : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
        calc Real.exp (-(r / 2) * (p : ℝ)) * ferroW l (β l) p
            ≤ 1 * ferroW l (β l) p := mul_le_mul_of_nonneg_right he1 hw_nn
          _ = ferroW l (β l) p := one_mul _
    have hpos_l : 0 < ∑ p ∈ Finset.range (ferroV l / 4 + 1), Real.exp (-(r / 2) * (p : ℝ)) * ferroW l (β l) p :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (by simp [ferroW_zero])
        (Finset.single_le_sum (fun p hp => mul_nonneg (Real.exp_pos _).le (ferroW_nonneg l (β l) (by have := Finset.mem_range.mp hp; omega)))
          (Finset.mem_range.mpr (Nat.succ_pos _))))
    have hlog := div_le_div_of_nonneg_right (Real.log_le_log hpos_l hmono) (hQ_pos l).le
    linarith
  -- Assemble the two `Tendsto` conclusions!
  constructor
  · intro b hb
    rw [Metric.tendsto_atTop]; intro ε hε
    have hub := hub_all b (ε / 4) hb (by linarith)
    have hlb : ∀ᶠ l in Filter.atTop, pressP b - ε / 4 ≤
        Real.log (∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l (β l) p) / Q l := by
      by_cases hb0 : 0 < b
      · filter_upwards [hlb_quarter b (ε / 4) hb0 (by linarith)] with l hl
        have hmono : ∑ p ∈ Finset.range (ferroV l / 4 + 1), Real.exp (-b * (p : ℝ)) * ferroW l (β l) p ≤
            ∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l (β l) p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun p hp _ =>
            mul_nonneg (Real.exp_pos _).le (ferroW_nonneg l (β l) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)))
        have hpos_l : 0 < ∑ p ∈ Finset.range (ferroV l / 4 + 1), Real.exp (-b * (p : ℝ)) * ferroW l (β l) p :=
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (by simp [ferroW_zero])
            (Finset.single_le_sum (fun p hp => mul_nonneg (Real.exp_pos _).le (ferroW_nonneg l (β l) (by have := Finset.mem_range.mp hp; omega)))
              (Finset.mem_range.mpr (Nat.succ_pos _))))
        exact hl.trans (div_le_div_of_nonneg_right (Real.log_le_log hpos_l hmono) (hQ_pos l).le)
      · have hbe : b = 0 := le_antisymm (not_lt.mp hb0) hb
        subst hbe
        filter_upwards [hlb_zero_quarter (ε / 4) (by linarith)] with l hl
        simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
        have hmono : ∑ p ∈ Finset.range (ferroV l / 4 + 1), ferroW l (β l) p ≤
            ∑ p ∈ Finset.range (ferroV l / 2 + 1), ferroW l (β l) p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun p hp _ =>
            ferroW_nonneg l (β l) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
        have hpos_l : 0 < ∑ p ∈ Finset.range (ferroV l / 4 + 1), ferroW l (β l) p :=
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (by simp [ferroW_zero])
            (Finset.single_le_sum (fun p hp => ferroW_nonneg l (β l) (by have := Finset.mem_range.mp hp; omega))
              (Finset.mem_range.mpr (Nat.succ_pos _))))
        exact hl.trans (div_le_div_of_nonneg_right (Real.log_le_log hpos_l hmono) (hQ_pos l).le)
    rcases Filter.eventually_atTop.mp (hlb.and hub) with ⟨L0, hL0⟩
    exact ⟨L0, fun l hl => by
      have ⟨h1, h2⟩ := hL0 l hl
      have hmid : |Real.log (∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l (β l) p) / Q l - pressP b| < ε := by
        rw [abs_lt]; constructor <;> linarith
      exact hmid⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    have hub := hub_all 0 (ε / 2) le_rfl (by linarith)
    have hlb := hlb_zero_quarter (ε / 4) (by linarith)
    have hev_Q := hQ_top.eventually (Filter.eventually_ge_atTop (max (4 * Real.log 2 / ε) 1))
    rcases Filter.eventually_atTop.mp (hlb.and (hub.and hev_Q)) with ⟨L0, hL0⟩
    refine ⟨L0, fun l hl => ?_⟩
    obtain ⟨h1, h2, hQ⟩ := hL0 l hl
    have hZ_eq := ferroZ_eq_sum_ferroW l (β l)
    have hV_pos : (0 : ℝ) < (ferroV l : ℝ) + 1 := by positivity
    -- Upper bound: `Z / (V + 1) ≤ F_0`
    have hZ_ub : ferroZ l (β l) / ((ferroV l : ℝ) + 1) ≤ ∑ p ∈ Finset.range (ferroV l / 2 + 1), ferroW l (β l) p := by
      rw [hZ_eq, div_le_iff₀ hV_pos, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [mul_comm (ferroW l (β l) p)]
      refine mul_le_mul_of_nonneg_right ?_
        (ferroW_nonneg l (β l) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)))
      linarith [Nat.cast_nonneg (α := ℝ) p]
    -- Lower bound: `(1/2) * ∑_{p ≤ V/4} W_l ≤ Z / (V + 1)`
    have hZ_lb : (1 / 2 : ℝ) * ∑ p ∈ Finset.range (ferroV l / 4 + 1), ferroW l (β l) p ≤
        ferroZ l (β l) / ((ferroV l : ℝ) + 1) := by
      rw [hZ_eq, le_div_iff₀ hV_pos, mul_assoc]
      calc (1 / 2 : ℝ) * ((∑ p ∈ Finset.range (ferroV l / 4 + 1), ferroW l (β l) p) * ((ferroV l : ℝ) + 1))
          = ∑ p ∈ Finset.range (ferroV l / 4 + 1), (((ferroV l : ℝ) + 1) / 2) * ferroW l (β l) p := by
              rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ p ∈ Finset.range (ferroV l / 4 + 1), ((ferroV l : ℝ) - 2 * (p : ℝ) + 1) * ferroW l (β l) p :=
              Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by
                have hp' : 4 * p ≤ ferroV l := by have := Finset.mem_range.mp hp; omega
                have hpr : 4 * (p : ℝ) ≤ (ferroV l : ℝ) := by exact_mod_cast hp'
                linarith) (ferroW_nonneg l (β l) (by have := Finset.mem_range.mp hp; omega))
        _ ≤ ∑ p ∈ Finset.range (ferroV l / 2 + 1), ((ferroV l : ℝ) - 2 * (p : ℝ) + 1) * ferroW l (β l) p :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun p hp _ =>
                mul_nonneg (by
                  have hp' : 2 * p ≤ ferroV l := by have := Finset.mem_range.mp hp; omega
                  have hpr : 2 * (p : ℝ) ≤ (ferroV l : ℝ) := by exact_mod_cast hp'
                  linarith) (ferroW_nonneg l (β l) (by have := Finset.mem_range.mp hp; omega))
    have hq_pos : 0 < ∑ p ∈ Finset.range (ferroV l / 4 + 1), ferroW l (β l) p :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (by simp [ferroW_zero])
        (Finset.single_le_sum (fun p hp => ferroW_nonneg l (β l) (by have := Finset.mem_range.mp hp; omega))
          (Finset.mem_range.mpr (Nat.succ_pos _))))
    have hZ_pos : 0 < ferroZ l (β l) / ((ferroV l : ℝ) + 1) := lt_of_lt_of_le (by positivity) hZ_lb
    have hlog_ub : Real.log (ferroZ l (β l) / ((ferroV l : ℝ) + 1)) / Q l < pressP 0 + ε := by
      have := div_le_div_of_nonneg_right (Real.log_le_log hZ_pos hZ_ub) (hQ_pos l).le
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h2; linarith
    have hlog_lb : pressP 0 - ε < Real.log (ferroZ l (β l) / ((ferroV l : ℝ) + 1)) / Q l := by
      have hlog := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hZ_lb) (hQ_pos l).le
      rw [Real.log_mul (by norm_num) hq_pos.ne', show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at hlog
      have hlog2_bd : Real.log 2 / Q l ≤ ε / 4 := by
        rw [div_le_iff₀ (hQ_pos l)]
        have := (div_le_iff₀ hε).mp ((le_max_left _ _).trans hQ); linarith
      rw [add_div, neg_div] at hlog; linarith
    have hmid : |Real.log (ferroZ l (β l) / ((ferroV l : ℝ) + 1)) / Q l - pressP 0| < ε := by
      rw [abs_lt]; constructor <;> linarith
    exact hmid
