import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.Sec4Sampling
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.SpectralBridge
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.Theorem12Cycles

/-!
# Section 9 Analytic, Bisection, Balance, and `q`-Cancellation Helpers for Theorem 1.2

Provides the complete analytic and combinatorial helper theorems imported by `Theorem12.lean`:
1. Analytic threshold inequalities (`exists_rpow_log_le`, `exists_log_sq_le_rpow`,
   `exists_rpow_le_rpow`, `exists_d_exp_neg_poly_le`, `sec6_K_bounds`, `nu_neg_two_ell_le_T`).
2. Graph bisection from a `Prop_Lemma54` signing (`bisect_of_signing`), nested induced-subgraph
   transport (`transport_induce_subset`), linear forest endpoint parity and balance
   (`endSet_card_and_balance`, `balanced_W_of_P0_cycles_Q`), and Step 5 `q`-cancellation
   transfer of Condition `(B)` onto `W = V \ (U ∪ B)` (`conditionB_on_W_of_q_cancel`).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open Conjectures.Erdos.P585.Spec

/-! ## Section 1: Analytic Threshold Helpers -/

lemma log_le_rpow_div {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)]
  rw [Real.log_rpow hx] at h1
  exact (le_div_iff₀' hα).mpr h1

lemma exists_rpow_log_le {α C ε : ℝ} (hα : 0 < α) (hC : 0 < C) (hε : 0 < ε) :
    ∃ D₀ : ℝ, 16 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → C * D ^ (-α) * Real.log D ≤ ε := by
  let M : ℝ := 2 * C / (α * ε)
  have hM : 0 < M := by positivity
  refine ⟨max 16 (M ^ (2 / α) + 1), le_max_left _ _, fun D hD => ?_⟩
  have hD16 : 16 ≤ D := le_trans (le_max_left _ _) hD
  have hDpos : 0 < D := by linarith
  have hDM : M ^ (2 / α) ≤ D := by linarith [le_trans (le_max_right 16 _) hD]
  have hlog : Real.log D ≤ D ^ (α / 2) / (α / 2) := log_le_rpow_div (by positivity) hDpos
  have hrpow_combine : D ^ (-α) * D ^ (α / 2) = D ^ (-(α / 2)) := by
    rw [← Real.rpow_add hDpos]; ring_nf
  have hpow_ge : M ≤ D ^ (α / 2) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) hDM (by positivity : 0 ≤ α / 2)
    rw [← Real.rpow_mul hM.le] at h1
    have hmul : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
    rwa [hmul, Real.rpow_one] at h1
  have hneg_le : D ^ (-(α / 2)) ≤ M⁻¹ := by
    rw [Real.rpow_neg hDpos.le]
    exact inv_anti₀ hM hpow_ge
  have hstep1 : C * D ^ (-α) * Real.log D ≤ (2 * C / α) * D ^ (-(α / 2)) := by
    have hnn : 0 ≤ C * D ^ (-α) := mul_nonneg hC.le (Real.rpow_nonneg hDpos.le (-α))
    have h1 := mul_le_mul_of_nonneg_left hlog hnn
    have h2 : C * D ^ (-α) * (D ^ (α / 2) / (α / 2)) = (2 * C / α) * (D ^ (-α) * D ^ (α / 2)) := by
      field_simp [hα.ne']
    rw [h2, hrpow_combine] at h1
    exact h1
  have hstep2 : (2 * C / α) * D ^ (-(α / 2)) ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hneg_le (by positivity : 0 ≤ 2 * C / α)
    have h2 : (2 * C / α) * M⁻¹ = ε := by
      simp only [M]; field_simp [hα.ne', hC.ne', hε.ne']
    linarith
  exact le_trans hstep1 hstep2

lemma exists_log_sq_le_rpow {α : ℝ} (hα : 0 < α) :
    ∃ D₀ : ℝ, 16 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → (Real.log D) ^ 2 ≤ D ^ α := by
  obtain ⟨D₀, h16, hbound⟩ := exists_rpow_log_le (α := α / 2) (C := 1) (ε := 1)
    (by positivity) one_pos one_pos
  refine ⟨D₀, h16, fun D hD => ?_⟩
  have hDpos : 0 < D := by linarith [le_trans h16 hD]
  have h1 := hbound D hD
  rw [one_mul] at h1
  have hlog_nn : 0 ≤ Real.log D := Real.log_nonneg (by linarith [le_trans h16 hD])
  have hle : Real.log D ≤ D ^ (α / 2) := by
    have hpos_rpow : 0 < D ^ (α / 2) := Real.rpow_pos_of_pos hDpos _
    have hmul := mul_le_mul_of_nonneg_left h1 hpos_rpow.le
    have hcancel : D ^ (α / 2) * (D ^ (-(α / 2)) * Real.log D) = Real.log D := by
      rw [← mul_assoc, ← Real.rpow_add hDpos, add_neg_cancel, Real.rpow_zero, one_mul]
    linarith
  have hsq := pow_le_pow_left₀ hlog_nn hle 2
  have hrpow_sq : (D ^ (α / 2)) ^ 2 = D ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
    congr 1; ring
  rwa [hrpow_sq] at hsq

lemma exists_rpow_le_rpow {α β C : ℝ} (_hα : 0 < α) (hβ : α < β) (hC : 0 < C) :
    ∃ D₀ : ℝ, 16 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → C * D ^ (-β) ≤ D ^ (-α) := by
  let δ : ℝ := β - α
  have hδ : 0 < δ := by linarith
  refine ⟨max 16 (C ^ (1 / δ) + 1), le_max_left _ _, fun D hD => ?_⟩
  have hD16 : 16 ≤ D := le_trans (le_max_left _ _) hD
  have hDpos : 0 < D := by linarith
  have hDC : C ^ (1 / δ) ≤ D := by linarith [le_trans (le_max_right 16 _) hD]
  have hpow : C ≤ D ^ δ := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) hDC hδ.le
    rw [← Real.rpow_mul hC.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hDpos.le (-β))
  have hcomb : D ^ δ * D ^ (-β) = D ^ (-α) := by
    rw [← Real.rpow_add hDpos]; congr 1; simp only [δ]; ring
  rwa [hcomb] at hmul

lemma exists_d_exp_neg_poly_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      Real.exp 1 * (2 * Real.exp (-δ * (d : ℝ) / 32)) * (4 * (d : ℝ) ^ 2 + 1) ≤ 1 := by
  let B : ℝ := 10 * Real.exp 1 * 6 * (32 / δ) ^ 3
  refine ⟨max 16 (Nat.ceil B + 1), le_max_left _ _, fun d hd => ?_⟩
  have hd16 : 16 ≤ d := le_trans (le_max_left _ _) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd_ge_B : B ≤ (d : ℝ) := by
    have h1 : Nat.ceil B ≤ d := by omega
    exact le_trans (Nat.le_ceil B) (by exact_mod_cast h1)
  let x : ℝ := δ * (d : ℝ) / 32
  have hx : 0 < x := by positivity
  have hexp_ge : x ^ 3 / 6 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    nlinarith [sq_nonneg x]
  have hexp_neg : Real.exp (-x) ≤ 6 / x ^ 3 := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx 3)]
    have h1 := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr (Real.exp_pos x).le)
    rw [inv_mul_cancel₀ (Real.exp_pos x).ne'] at h1
    linarith
  have hpoly : 4 * (d : ℝ) ^ 2 + 1 ≤ 5 * (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    linarith
  have hrew : -δ * (d : ℝ) / 32 = -x := by simp only [x]; ring
  rw [hrew]
  calc Real.exp 1 * (2 * Real.exp (-x)) * (4 * (d : ℝ) ^ 2 + 1)
      ≤ Real.exp 1 * (2 * (6 / x ^ 3)) * (5 * (d : ℝ) ^ 2) := by
          refine mul_le_mul ?_ hpoly (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_neg (by norm_num))
            (Real.exp_pos 1).le
    _ = B / (d : ℝ) := by
          simp only [B, x]
          field_simp [hδ.ne', hd_pos.ne']
          ring
    _ ≤ 1 := (div_le_one hd_pos).mpr hd_ge_B

lemma sec6_K_bounds {d : ℕ} {T : ℝ} (hd : 16 ≤ d) (hT : 2 ≤ T)
    (hlog : Real.log (d : ℝ) ≤ 10000 * Real.log T) :
    1 ≤ sec6_u d T ∧
    16 ≤ sec6_K d T ∧
    T ^ (10000 : ℕ) ≤ (sec6_K d T : ℝ) ∧
    (sec6_K d T : ℝ) ≤ (d : ℝ) * T ^ (10000 : ℕ) ∧
    (sec6_ell d T : ℝ) ≤ 1000000 * (Real.log T / Real.log (d : ℝ)) + 100 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hratio_ge1 : 1 ≤ 10000 * (Real.log T / Real.log (d : ℝ)) := by
    rw [← mul_div_assoc, one_le_div hlogd_pos]; linarith
  have hu_ge1 : 1 ≤ sec6_u d T := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle := Nat.le_ceil (10000 * (Real.log T / Real.log (d : ℝ)))
    change (10000 : ℝ) * (Real.log T / Real.log (d : ℝ)) ≤ (sec6_u d T : ℝ) at hle
    rw [h0, Nat.cast_zero] at hle
    linarith)
  have hK_ge16 : 16 ≤ sec6_K d T := by
    unfold sec6_K
    calc 16 ≤ d := hd
      _ = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ sec6_u d T := Nat.pow_le_pow_right (by omega) hu_ge1
  have hK_lb : T ^ (10000 : ℕ) ≤ (sec6_K d T : ℝ) := by
    have hceil : 10000 * (Real.log T / Real.log (d : ℝ)) ≤ (sec6_u d T : ℝ) := Nat.le_ceil _
    have hlog_le : Real.log (T ^ (10000 : ℕ)) ≤ Real.log ((sec6_K d T : ℝ)) := by
      rw [Real.log_pow, sec6_K, Nat.cast_pow, Real.log_pow]
      have h1 := mul_le_mul_of_nonneg_right hceil hlogd_pos.le
      have h2 : 10000 * (Real.log T / Real.log (d : ℝ)) * Real.log (d : ℝ) = 10000 * Real.log T := by
        field_simp [hlogd_pos.ne']
      rw [h2] at h1
      simpa using h1
    have hK_pos : (0 : ℝ) < (sec6_K d T : ℝ) := by exact_mod_cast (by omega : 0 < sec6_K d T)
    exact (Real.log_le_log_iff (pow_pos hT_pos _) hK_pos).mp hlog_le
  have hK_ub : (sec6_K d T : ℝ) ≤ (d : ℝ) * T ^ (10000 : ℕ) := by
    have hlt : (sec6_u d T : ℝ) < 10000 * (Real.log T / Real.log (d : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlog_le : Real.log ((sec6_K d T : ℝ)) ≤ Real.log ((d : ℝ) * T ^ (10000 : ℕ)) := by
      rw [sec6_K, Nat.cast_pow, Real.log_pow, Real.log_mul hd_pos.ne' (pow_pos hT_pos _).ne',
        Real.log_pow]
      have h1 := mul_le_mul_of_nonneg_right hlt.le hlogd_pos.le
      have h2 : (10000 * (Real.log T / Real.log (d : ℝ)) + 1) * Real.log (d : ℝ) =
          10000 * Real.log T + Real.log (d : ℝ) := by
        field_simp [hlogd_pos.ne']
      rw [h2] at h1
      push_cast
      linarith
    have hK_pos : (0 : ℝ) < (sec6_K d T : ℝ) := by exact_mod_cast (by omega : 0 < sec6_K d T)
    exact (Real.log_le_log_iff hK_pos (mul_pos hd_pos (pow_pos hT_pos _))).mp hlog_le
  have hell_ub : (sec6_ell d T : ℝ) ≤ 1000000 * (Real.log T / Real.log (d : ℝ)) + 100 := by
    have hlt : (sec6_u d T : ℝ) < 10000 * (Real.log T / Real.log (d : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    unfold sec6_ell
    push_cast
    linarith
  exact ⟨hu_ge1, hK_ge16, hK_lb, hK_ub, hell_ub⟩

lemma nu_neg_two_ell_le_T {ν T : ℝ} {d : ℕ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hd : 16 ≤ d) (hT : 2 ≤ T)
    (hd_log : 4000000 * Real.log (1 / ν) ≤ Real.log (d : ℝ))
    (hT_nu : ((1 / ν) ^ (200 : ℕ)) ^ 2 ≤ T)
    (hlog : Real.log (d : ℝ) ≤ 10000 * Real.log T) :
    ν ^ (-(2 * (sec6_ell d T : ℤ))) ≤ T := by
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlognu_nn : 0 ≤ Real.log (1 / ν) := Real.log_nonneg ((one_le_div hν0).mpr hν1)
  have hell := (sec6_K_bounds hd hT hlog).2.2.2.2
  have hpow_eq : ν ^ (-(2 * (sec6_ell d T : ℤ))) = (1 / ν) ^ (2 * sec6_ell d T) := by
    rw [zpow_neg, show (2 : ℤ) * (sec6_ell d T : ℤ) = ((2 * sec6_ell d T : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, one_div, inv_pow]
  rw [hpow_eq]
  have hlog_lhs : Real.log ((1 / ν) ^ (2 * sec6_ell d T)) ≤ Real.log T := by
    rw [Real.log_pow]
    have h1 : ((2 * sec6_ell d T : ℕ) : ℝ) * Real.log (1 / ν) ≤
        (2000000 * (Real.log T / Real.log (d : ℝ)) + 200) * Real.log (1 / ν) := by
      have h2ell : ((2 * sec6_ell d T : ℕ) : ℝ) ≤ 2000000 * (Real.log T / Real.log (d : ℝ)) + 200 := by
        push_cast; linarith
      exact mul_le_mul_of_nonneg_right h2ell hlognu_nn
    have h2 : 2000000 * (Real.log T / Real.log (d : ℝ)) * Real.log (1 / ν) ≤ (1 / 2 : ℝ) * Real.log T := by
      have hdiv : 2000000 * Real.log (1 / ν) / Real.log (d : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hlogd_pos]; linarith
      calc 2000000 * (Real.log T / Real.log (d : ℝ)) * Real.log (1 / ν)
          = (2000000 * Real.log (1 / ν) / Real.log (d : ℝ)) * Real.log T := by ring
        _ ≤ (1 / 2 : ℝ) * Real.log T := mul_le_mul_of_nonneg_right hdiv hlogT_pos.le
    have h3 : 200 * Real.log (1 / ν) ≤ (1 / 2 : ℝ) * Real.log T := by
      have hlog_nu : Real.log (((1 / ν) ^ (200 : ℕ)) ^ 2) ≤ Real.log T :=
        Real.log_le_log (by positivity) hT_nu
      rw [Real.log_pow, Real.log_pow] at hlog_nu
      push_cast at hlog_nu
      linarith
    linarith
  exact (Real.log_le_log_iff (pow_pos (one_div_pos.mpr hν0) _) (by linarith)).mp hlog_lhs

/-! ## Section 2: Graph Bisection, Iso Transport, Linear Forest Balance, and `q`-Cancellation -/

private lemma dirichletEnergy_indicator_eq_cut_add {X : Type} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj]
    (L R : Set X) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) (S : Finset X) :
    dirichletEnergy G (fun x => if x ∈ S then (1 : ℝ) else 0) =
      (cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ) := by
  let f : X → ℝ := fun x => if x ∈ S then 1 else 0
  have hcut : (cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ) =
      ∑ x ∈ S, ((G.neighborFinset x \ S).card : ℝ) := by
    unfold cutLeftCount cutRightCount
    rw [Nat.cast_sum, Nat.cast_sum]
    have hnotL : S.filter (fun u => u ∉ L) = S.filter (· ∈ R) := by
      ext u; simp [hbip.mem_right_iff_not_mem_left]
    rw [← hnotL, Finset.sum_filter_add_sum_filter_not]
  rw [hcut]
  unfold dirichletEnergy localDirichlet
  have h1 : ∀ x : X, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 =
      (if x ∈ S then ((G.neighborFinset x \ S).card : ℝ)
       else ((G.neighborFinset x ∩ S).card : ℝ)) := by
    intro x
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]
      have hterm : ∀ y ∈ G.neighborFinset x, (f x - f y) ^ 2 = if y ∉ S then (1 : ℝ) else 0 := by
        intro y _
        by_cases hy : y ∈ S <;> simp [f, hx, hy]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt_eq : (G.neighborFinset x).filter (fun y => y ∉ S) = G.neighborFinset x \ S := by
        ext y; simp
      rw [hfilt_eq]
    · simp only [hx, ↓reduceIte]
      have hterm : ∀ y ∈ G.neighborFinset x, (f x - f y) ^ 2 = if y ∈ S then (1 : ℝ) else 0 := by
        intro y _
        by_cases hy : y ∈ S <;> simp [f, hx, hy]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt_eq : (G.neighborFinset x).filter (fun y => y ∈ S) = G.neighborFinset x ∩ S := by
        ext y; simp
      rw [hfilt_eq]
  change (1 / 2 : ℝ) * ∑ x : X, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 = _
  simp_rw [h1]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hA : ∑ x ∈ Finset.univ.filter (· ∈ S),
      (if x ∈ S then ((G.neighborFinset x \ S).card : ℝ) else ((G.neighborFinset x ∩ S).card : ℝ)) =
      ∑ x ∈ S, ((G.neighborFinset x \ S).card : ℝ) := by
    have hfilt : Finset.univ.filter (· ∈ S) = S := by ext x; simp
    rw [hfilt]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  have hB : ∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
      (if x ∈ S then ((G.neighborFinset x \ S).card : ℝ) else ((G.neighborFinset x ∩ S).card : ℝ)) =
      ∑ x ∈ S, ((G.neighborFinset x \ S).card : ℝ) := by
    have hrew1 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
        (if x ∈ S then ((G.neighborFinset x \ S).card : ℝ) else ((G.neighborFinset x ∩ S).card : ℝ)) =
        ∑ x ∈ Finset.univ \ S, ∑ y ∈ S, if G.Adj x y then (1 : ℝ) else 0 := by
      have hfilt : Finset.univ.filter (fun x => x ∉ S) = Finset.univ \ S := by ext x; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x ∉ S := (Finset.mem_sdiff.mp hx).2
      simp only [hx', ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hrew1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  rw [hA, hB]
  ring

/-- Bisect a bipartite graph `G` using a signing `σ` from `Prop_Lemma54` (with `F = G` and
`ε = 1 / 100`), producing two edge-disjoint spanning subgraphs preserving `(P)` and `(B)`. -/
theorem bisect_of_signing {X : Type} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj]
    (L R : Set X) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R)
    {C_P T D γ C_54 : ℝ} (hγ0 : 0 ≤ γ)
    (hP : ConditionP G C_P T)
    (hB : ConditionB G L R D γ)
    (hC54_le : C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D ≤ 1 / 100)
    (σ : X → X → ℝ)
    (hσ_symm : ∀ u v : X, σ u v = σ v u)
    (hσ_pm : ∀ u v : X, G.Adj u v → σ u v = 1 ∨ σ u v = -1)
    (hσ_dir : ∀ f : X → ℝ,
      |(1 / 2 : ℝ) * ∑ x : X, ∑ y ∈ G.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
        (1 / 100 : ℝ) * dirichletEnergy G f)
    (hσ_cut : ∀ S : Finset X,
      |∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x, σ x y| ≤
        C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D *
          ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ))) :
    ∃ (G₁ G₂ : SimpleGraph X) (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj),
      G₁ ≤ G ∧ G₂ ≤ G ∧ EdgeDisjoint G₁ G₂ ∧
      ConditionP G₁ (4 * C_P) T ∧ ConditionP G₂ (4 * C_P) T ∧
      ConditionB G₁ L R (D / 2) ((γ + 1 / 100) / (99 / 100)) ∧
      ConditionB G₂ L R (D / 2) ((γ + 1 / 100) / (99 / 100)) := by
  classical
  let G₁ : SimpleGraph X :=
    { Adj := fun u v => G.Adj u v ∧ σ u v = 1
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [hσ_symm, h.2]⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  let G₂ : SimpleGraph X :=
    { Adj := fun u v => G.Adj u v ∧ σ u v = -1
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [hσ_symm, h.2]⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have hG₁_le : G₁ ≤ G := fun _ _ h => h.1
  have hG₂_le : G₂ ≤ G := fun _ _ h => h.1
  have hdisj : EdgeDisjoint G₁ G₂ := fun u v ⟨h1, h2⟩ => by linarith [h1.2, h2.2]
  have hnbhd_disj : ∀ x : X, Disjoint (G₁.neighborFinset x) (G₂.neighborFinset x) := by
    intro x
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact hdisj x y ⟨(G₁.mem_neighborFinset x y).mp hy1, (G₂.mem_neighborFinset x y).mp hy2⟩
  have hnbhd_union : ∀ x : X, G₁.neighborFinset x ∪ G₂.neighborFinset x = G.neighborFinset x := by
    intro x
    ext y
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, G₁, G₂]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases hσ_pm x y h with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  have hdir_sum : ∀ f : X → ℝ, dirichletEnergy G₁ f + dirichletEnergy G₂ f = dirichletEnergy G f := by
    intro f
    unfold dirichletEnergy localDirichlet
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_union (hnbhd_disj x), hnbhd_union x]
  have hdir_diff : ∀ f : X → ℝ,
      dirichletEnergy G₁ f - dirichletEnergy G₂ f =
        (1 / 2 : ℝ) * ∑ x : X, ∑ y ∈ G.neighborFinset x, σ x y * (f x - f y) ^ 2 := by
    intro f
    unfold dirichletEnergy localDirichlet
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hnbhd_union x, Finset.sum_union (hnbhd_disj x)]
    have h1 : ∑ y ∈ G₁.neighborFinset x, σ x y * (f x - f y) ^ 2 =
        ∑ y ∈ G₁.neighborFinset x, (f x - f y) ^ 2 :=
      Finset.sum_congr rfl fun y hy => by
        have h := ((G₁.mem_neighborFinset x y).mp hy).2
        simp [h]
    have h2 : ∑ y ∈ G₂.neighborFinset x, σ x y * (f x - f y) ^ 2 =
        -(∑ y ∈ G₂.neighborFinset x, (f x - f y) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      have h := ((G₂.mem_neighborFinset x y).mp hy).2
      simp [h]
    rw [h1, h2]
    ring
  have hdir_ge : ∀ f : X → ℝ,
      (99 / 200 : ℝ) * dirichletEnergy G f ≤ dirichletEnergy G₁ f ∧
      (99 / 200 : ℝ) * dirichletEnergy G f ≤ dirichletEnergy G₂ f := by
    intro f
    have hsum := hdir_sum f
    have hdiff := hσ_dir f
    rw [← hdir_diff f] at hdiff
    have habs := abs_le.mp hdiff
    constructor <;> linarith
  have hdeg_le₁ : ∀ x : X, (G₁.degree x : ℝ) ≤ (G.degree x : ℝ) := fun x => by
    rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    exact_mod_cast Finset.card_le_card (fun y hy =>
      (G.mem_neighborFinset x y).mpr (hG₁_le ((G₁.mem_neighborFinset x y).mp hy)))
  have hdeg_le₂ : ∀ x : X, (G₂.degree x : ℝ) ≤ (G.degree x : ℝ) := fun x => by
    rw [← G₂.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    exact_mod_cast Finset.card_le_card (fun y hy =>
      (G.mem_neighborFinset x y).mpr (hG₂_le ((G₂.mem_neighborFinset x y).mp hy)))
  have hP₁ : ConditionP G₁ (4 * C_P) T := by
    intro f
    rcases hP f with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hnorm : degNormSq G₁ (fun x => f x - a) ≤ degNormSq G (fun x => f x - a) := by
      rw [degNormSq_eq_sum_sq, degNormSq_eq_sum_sq]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hdeg_le₁ x) (sq_nonneg _)
    have hE_ge := (hdir_ge f).1
    have hE_nn := dirichletEnergy_nonneg G f
    by_cases hE0 : dirichletEnergy G f = 0
    · have hE10 : dirichletEnergy G₁ f = 0 := by
        have h1 := dirichletEnergy_nonneg G₁ f
        have h2 := dirichletEnergy_nonneg G₂ f
        linarith [hdir_sum f]
      rw [hE0, mul_zero] at ha
      rw [hE10, mul_zero]
      exact le_trans hnorm ha
    · have hE_pos : 0 < dirichletEnergy G f := lt_of_le_of_ne hE_nn (Ne.symm hE0)
      have hCT_nn : 0 ≤ C_P * T ^ 2 :=
        nonneg_of_mul_nonneg_left (le_trans (degNormSq_nonneg G _) ha) hE_pos
      have h4 : dirichletEnergy G f ≤ 4 * dirichletEnergy G₁ f := by linarith
      calc degNormSq G₁ (fun x => f x - a)
          ≤ C_P * T ^ 2 * dirichletEnergy G f := le_trans hnorm ha
        _ ≤ C_P * T ^ 2 * (4 * dirichletEnergy G₁ f) := mul_le_mul_of_nonneg_left h4 hCT_nn
        _ = 4 * C_P * T ^ 2 * dirichletEnergy G₁ f := by ring
  have hP₂ : ConditionP G₂ (4 * C_P) T := by
    intro f
    rcases hP f with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hnorm : degNormSq G₂ (fun x => f x - a) ≤ degNormSq G (fun x => f x - a) := by
      rw [degNormSq_eq_sum_sq, degNormSq_eq_sum_sq]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hdeg_le₂ x) (sq_nonneg _)
    have hE_ge := (hdir_ge f).2
    have hE_nn := dirichletEnergy_nonneg G f
    by_cases hE0 : dirichletEnergy G f = 0
    · have hE20 : dirichletEnergy G₂ f = 0 := by
        have h1 := dirichletEnergy_nonneg G₁ f
        have h2 := dirichletEnergy_nonneg G₂ f
        linarith [hdir_sum f]
      rw [hE0, mul_zero] at ha
      rw [hE20, mul_zero]
      exact le_trans hnorm ha
    · have hE_pos : 0 < dirichletEnergy G f := lt_of_le_of_ne hE_nn (Ne.symm hE0)
      have hCT_nn : 0 ≤ C_P * T ^ 2 :=
        nonneg_of_mul_nonneg_left (le_trans (degNormSq_nonneg G _) ha) hE_pos
      have h4 : dirichletEnergy G f ≤ 4 * dirichletEnergy G₂ f := by linarith
      calc degNormSq G₂ (fun x => f x - a)
          ≤ C_P * T ^ 2 * dirichletEnergy G f := le_trans hnorm ha
        _ ≤ C_P * T ^ 2 * (4 * dirichletEnergy G₂ f) := mul_le_mul_of_nonneg_left h4 hCT_nn
        _ = 4 * C_P * T ^ 2 * dirichletEnergy G₂ f := by ring
  have hcut_ident : ∀ S : Finset X,
      (cutLeftCount G₁ L S : ℝ) + (cutLeftCount G₂ L S : ℝ) = (cutLeftCount G L S : ℝ) ∧
      (cutRightCount G₁ R S : ℝ) + (cutRightCount G₂ R S : ℝ) = (cutRightCount G R S : ℝ) ∧
      ((cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ)) -
        ((cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ)) =
        ∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x, σ x y := by
    intro S
    have hsdiff_disj : ∀ x : X, Disjoint (G₁.neighborFinset x \ S) (G₂.neighborFinset x \ S) :=
      fun x => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hnbhd_disj x)
    have hsdiff_union : ∀ x : X,
        (G₁.neighborFinset x \ S) ∪ (G₂.neighborFinset x \ S) = G.neighborFinset x \ S := by
      intro x; rw [← Finset.union_sdiff_distrib, hnbhd_union x]
    have hLsum : (cutLeftCount G₁ L S : ℝ) + (cutLeftCount G₂ L S : ℝ) = (cutLeftCount G L S : ℝ) := by
      unfold cutLeftCount
      rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Nat.cast_add, ← Finset.card_union_of_disjoint (hsdiff_disj x), hsdiff_union x]
    have hRsum : (cutRightCount G₁ R S : ℝ) + (cutRightCount G₂ R S : ℝ) = (cutRightCount G R S : ℝ) := by
      unfold cutRightCount
      rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Nat.cast_add, ← Finset.card_union_of_disjoint (hsdiff_disj x), hsdiff_union x]
    have hsig_eq : ∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x, σ x y =
        ((cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ)) -
        ((cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ)) := by
      have hsplit : ∀ x ∈ S, ∑ y ∈ G.neighborFinset x, σ x y =
          (∑ y ∈ G.neighborFinset x \ S, σ x y) + ∑ y ∈ G.neighborFinset x ∩ S, σ x y := fun x _ => by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
      have hcancel : ∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x ∩ S, σ x y = 0 := by
        have hrew : ∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x ∩ S, σ x y =
            ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then partSign L x * σ x y else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
        rw [hrew]
        have hneg : ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then partSign L x * σ x y else 0) =
            -(∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then partSign L x * σ x y else 0) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : G.Adj x y
          · have hyx : G.Adj y x := hxy.symm
            have hsign : partSign L y = -partSign L x := by
              rcases hbip.edges_between hxy with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
              · simp [partSign, hxL, hbip.not_mem_left_of_mem_right hyR]
              · simp [partSign, hyL, hbip.not_mem_left_of_mem_right hxR]
            simp [hxy, hyx, hsign, hσ_symm y x]
          · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
            simp [hxy, hyx]
        linarith
      have hsum_split : ∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x, σ x y =
          ∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x \ S, σ x y := by
        have h1 : ∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x, σ x y =
            (∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x \ S, σ x y) +
            (∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x ∩ S, σ x y) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx => by rw [hsplit x hx, mul_add]
        rw [h1, hcancel, add_zero]
      rw [hsum_split]
      have hrow : ∀ x : X, ∑ y ∈ G.neighborFinset x \ S, σ x y =
          ((G₁.neighborFinset x \ S).card : ℝ) - ((G₂.neighborFinset x \ S).card : ℝ) := by
        intro x
        rw [← hsdiff_union x, Finset.sum_union (hsdiff_disj x)]
        have h1 : ∑ y ∈ G₁.neighborFinset x \ S, σ x y = ((G₁.neighborFinset x \ S).card : ℝ) := by
          have : ∀ y ∈ G₁.neighborFinset x \ S, σ x y = 1 :=
            fun y hy => ((G₁.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy).1).2
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ y ∈ G₂.neighborFinset x \ S, σ x y = -((G₂.neighborFinset x \ S).card : ℝ) := by
          have : ∀ y ∈ G₂.neighborFinset x \ S, σ x y = -1 :=
            fun y hy => ((G₂.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy).1).2
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
          ring
        rw [h1, h2]; ring
      simp_rw [hrow]
      rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ L)]
      have hnotL : S.filter (fun u => u ∉ L) = S.filter (· ∈ R) := by
        ext u; simp [hbip.mem_right_iff_not_mem_left]
      rw [hnotL]
      have hLpart : ∑ x ∈ S.filter (· ∈ L),
          partSign L x * (((G₁.neighborFinset x \ S).card : ℝ) - ((G₂.neighborFinset x \ S).card : ℝ)) =
          (cutLeftCount G₁ L S : ℝ) - (cutLeftCount G₂ L S : ℝ) := by
        unfold cutLeftCount
        rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => by simp [partSign, (Finset.mem_filter.mp hx).2]
      have hRpart : ∑ x ∈ S.filter (· ∈ R),
          partSign L x * (((G₁.neighborFinset x \ S).card : ℝ) - ((G₂.neighborFinset x \ S).card : ℝ)) =
          (cutRightCount G₂ R S : ℝ) - (cutRightCount G₁ R S : ℝ) := by
        unfold cutRightCount
        rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => by
          have hxL : x ∉ L := hbip.not_mem_left_of_mem_right (Finset.mem_filter.mp hx).2
          simp [partSign, hxL]
      rw [hLpart, hRpart]
      ring
    exact ⟨hLsum, hRsum, hsig_eq.symm⟩
  have hB_both :
      ConditionB G₁ L R (D / 2) ((γ + 1 / 100) / (99 / 100)) ∧
      ConditionB G₂ L R (D / 2) ((γ + 1 / 100) / (99 / 100)) := by
    have hstep : ∀ S : Finset X,
        |(cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ) - (D / 2) * partImbalance L S| ≤
          ((γ + 1 / 100) / (99 / 100)) * ((cutLeftCount G₁ L S : ℝ) + (cutRightCount G₁ R S : ℝ)) ∧
        |(cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ) - (D / 2) * partImbalance L S| ≤
          ((γ + 1 / 100) / (99 / 100)) * ((cutLeftCount G₂ L S : ℝ) + (cutRightCount G₂ R S : ℝ)) := by
      intro S
      rcases hcut_ident S with ⟨hLs, hRs, hdiff⟩
      let f : X → ℝ := fun x => if x ∈ S then 1 else 0
      have hE_G := dirichletEnergy_indicator_eq_cut_add G L R hbip S
      have hE_G₁ := dirichletEnergy_indicator_eq_cut_add G₁ L R (hbip.mono hG₁_le) S
      have hE_G₂ := dirichletEnergy_indicator_eq_cut_add G₂ L R (hbip.mono hG₂_le) S
      rcases hdir_ge f with ⟨hE1_ge, hE2_ge⟩
      rw [hE_G, hE_G₁] at hE1_ge
      rw [hE_G, hE_G₂] at hE2_ge
      have hBH := hB S
      have hsig := hσ_cut S
      rw [← hdiff] at hsig
      have hcut_nn : 0 ≤ (cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ) := by positivity
      have hsig' :
          |((cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ)) -
            ((cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ))| ≤
          (1 / 100 : ℝ) * ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ)) :=
        le_trans hsig (mul_le_mul_of_nonneg_right hC54_le hcut_nn)
      have h1_id :
          2 * ((cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ) - (D / 2) * partImbalance L S) =
            ((cutLeftCount G L S : ℝ) - (cutRightCount G R S : ℝ) - D * partImbalance L S) +
            (((cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ)) -
              ((cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ))) := by linarith
      have h2_id :
          2 * ((cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ) - (D / 2) * partImbalance L S) =
            ((cutLeftCount G L S : ℝ) - (cutRightCount G R S : ℝ) - D * partImbalance L S) -
            (((cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ)) -
              ((cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ))) := by linarith
      have hγ_nn : 0 ≤ γ + 1 / 100 := by linarith
      constructor
      · have habs1 : 2 * |(cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ) - (D / 2) * partImbalance L S| ≤
            (γ + 1 / 100) * ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ)) := by
          have h2eq : |2 * ((cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ) - (D / 2) * partImbalance L S)| =
              2 * |(cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ) - (D / 2) * partImbalance L S| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [← h2eq, h1_id]
          exact le_trans (abs_add_le _ _) (by linarith)
        have hscale : (1 / 2 : ℝ) * ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ)) ≤
            (100 / 99 : ℝ) * ((cutLeftCount G₁ L S : ℝ) + (cutRightCount G₁ R S : ℝ)) := by linarith
        calc |(cutLeftCount G₁ L S : ℝ) - (cutRightCount G₁ R S : ℝ) - (D / 2) * partImbalance L S|
            ≤ (γ + 1 / 100) * ((1 / 2 : ℝ) * ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ))) := by linarith
          _ ≤ (γ + 1 / 100) * ((100 / 99 : ℝ) * ((cutLeftCount G₁ L S : ℝ) + (cutRightCount G₁ R S : ℝ))) :=
                mul_le_mul_of_nonneg_left hscale hγ_nn
          _ = ((γ + 1 / 100) / (99 / 100)) * ((cutLeftCount G₁ L S : ℝ) + (cutRightCount G₁ R S : ℝ)) := by ring
      · have habs2 : 2 * |(cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ) - (D / 2) * partImbalance L S| ≤
            (γ + 1 / 100) * ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ)) := by
          have h2eq : |2 * ((cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ) - (D / 2) * partImbalance L S)| =
              2 * |(cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ) - (D / 2) * partImbalance L S| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [← h2eq, h2_id]
          exact le_trans (abs_sub _ _) (by linarith)
        have hscale : (1 / 2 : ℝ) * ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ)) ≤
            (100 / 99 : ℝ) * ((cutLeftCount G₂ L S : ℝ) + (cutRightCount G₂ R S : ℝ)) := by linarith
        calc |(cutLeftCount G₂ L S : ℝ) - (cutRightCount G₂ R S : ℝ) - (D / 2) * partImbalance L S|
            ≤ (γ + 1 / 100) * ((1 / 2 : ℝ) * ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ))) := by linarith
          _ ≤ (γ + 1 / 100) * ((100 / 99 : ℝ) * ((cutLeftCount G₂ L S : ℝ) + (cutRightCount G₂ R S : ℝ))) :=
                mul_le_mul_of_nonneg_left hscale hγ_nn
          _ = ((γ + 1 / 100) / (99 / 100)) * ((cutLeftCount G₂ L S : ℝ) + (cutRightCount G₂ R S : ℝ)) := by ring
    exact ⟨fun S => (hstep S).1, fun S => (hstep S).2⟩
  exact ⟨G₁, G₂, inferInstance, inferInstance, hG₁_le, hG₂_le, hdisj, hP₁, hP₂, hB_both.1, hB_both.2⟩

/-- Transport `ConditionP` and `ConditionB` from nested induced subgraph `H[U₀][W_U]` to `H[U]`. -/
theorem transport_induce_subset {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (U₀ : Finset V) (W_U : Finset U₀)
    {C_P T D γ : ℝ}
    (hP : ConditionP (induceFinset (induceFinset H U₀) W_U) C_P T)
    (hB : ConditionB (induceFinset (induceFinset H U₀) W_U)
      (induceLeft (induceLeft L U₀) W_U) (induceRight (induceRight R U₀) W_U) D γ) :
    let U : Finset V := W_U.map ⟨Subtype.val, Subtype.val_injective⟩
    ConditionP (induceFinset H U) C_P T ∧
    ConditionB (induceFinset H U) (induceLeft L U) (induceRight R U) D γ := by
  intro U
  have hmemU₀ : ∀ y : U, y.1 ∈ U₀ := fun y => by
    rcases Finset.mem_map.mp y.2 with ⟨z, _, hz⟩
    exact hz ▸ z.2
  have hmemWU : ∀ y : U, (⟨y.1, hmemU₀ y⟩ : U₀) ∈ W_U := fun y => by
    rcases Finset.mem_map.mp y.2 with ⟨z, hzW, hz⟩
    have : (⟨y.1, hmemU₀ y⟩ : U₀) = z := Subtype.ext hz.symm
    exact this ▸ hzW
  let e : W_U ≃ U :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨⟨y.1, hmemU₀ y⟩, hmemWU y⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  let G1 := induceFinset (induceFinset H U₀) W_U
  let G2 := induceFinset H U
  have hadj : ∀ x y : W_U, G1.Adj x y ↔ G2.Adj (e x) (e y) := fun _ _ => Iff.rfl
  have hdeg : ∀ x : W_U, G1.degree x = G2.degree (e x) := by
    intro x
    rw [← G1.card_neighborFinset_eq_degree, ← G2.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy
      exact (G2.mem_neighborFinset (e x) (e y)).mpr ((hadj x y).mp ((G1.mem_neighborFinset x y).mp hy))
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro z hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      exact (G1.mem_neighborFinset x (e.symm z)).mpr
        ((hadj x (e.symm z)).mpr (by rw [e.apply_symm_apply]; exact (G2.mem_neighborFinset (e x) z).mp hz))
  constructor
  · intro f
    rcases hP (f ∘ e) with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hnorm : degNormSq G2 (fun y => f y - a) = degNormSq G1 (fun x => (f ∘ e) x - a) := by
      rw [degNormSq_eq_sum_sq, degNormSq_eq_sum_sq]
      symm
      refine Fintype.sum_equiv e _ _ fun x => ?_
      rw [hdeg x]; rfl
    have hdir : dirichletEnergy G2 f = dirichletEnergy G1 (f ∘ e) := by
      unfold dirichletEnergy localDirichlet
      congr 1
      symm
      refine Fintype.sum_equiv e _ _ fun x => ?_
      refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro y hy
        exact (G2.mem_neighborFinset (e x) (e y)).mpr ((hadj x y).mp ((G1.mem_neighborFinset x y).mp hy))
      · intro y₁ _ y₂ _ h; exact e.injective h
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        exact (G1.mem_neighborFinset x (e.symm z)).mpr
          ((hadj x (e.symm z)).mpr (by rw [e.apply_symm_apply]; exact (G2.mem_neighborFinset (e x) z).mp hz))
    rw [hnorm, hdir]
    exact ha
  · intro S
    let S' : Finset W_U := S.map e.symm.toEmbedding
    have hmem_S' : ∀ x : W_U, x ∈ S' ↔ e x ∈ S := fun x => by simp [S']
    have hL_eq : cutLeftCount G2 (induceLeft L U) S =
        cutLeftCount G1 (induceLeft (induceLeft L U₀) W_U) S' := by
      unfold cutLeftCount
      symm
      refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨(hmem_S' x).mp hx'.1, hx'.2⟩
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        refine ⟨e.symm y, Finset.mem_filter.mpr ⟨(hmem_S' (e.symm y)).mpr (by simpa using hy'.1), hy'.2⟩,
          e.apply_symm_apply y⟩
      · intro x _
        refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
        · intro y hy
          have hy' := Finset.mem_sdiff.mp hy
          exact Finset.mem_sdiff.mpr ⟨(G2.mem_neighborFinset (e x) (e y)).mpr
            ((hadj x y).mp ((G1.mem_neighborFinset x y).mp hy'.1)), fun hm => hy'.2 ((hmem_S' y).mpr hm)⟩
        · intro y₁ _ y₂ _ h; exact e.injective h
        · intro z hz
          have hz' := Finset.mem_sdiff.mp hz
          refine ⟨e.symm z, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, e.apply_symm_apply z⟩
          · exact (G1.mem_neighborFinset x (e.symm z)).mpr
              ((hadj x (e.symm z)).mpr (by rw [e.apply_symm_apply]; exact (G2.mem_neighborFinset (e x) z).mp hz'.1))
          · intro hm; exact hz'.2 (by simpa using (hmem_S' (e.symm z)).mp hm)
    have hR_eq : cutRightCount G2 (induceRight R U) S =
        cutRightCount G1 (induceRight (induceRight R U₀) W_U) S' := by
      unfold cutRightCount
      symm
      refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨(hmem_S' x).mp hx'.1, hx'.2⟩
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        refine ⟨e.symm y, Finset.mem_filter.mpr ⟨(hmem_S' (e.symm y)).mpr (by simpa using hy'.1), hy'.2⟩,
          e.apply_symm_apply y⟩
      · intro x _
        refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
        · intro y hy
          have hy' := Finset.mem_sdiff.mp hy
          exact Finset.mem_sdiff.mpr ⟨(G2.mem_neighborFinset (e x) (e y)).mpr
            ((hadj x y).mp ((G1.mem_neighborFinset x y).mp hy'.1)), fun hm => hy'.2 ((hmem_S' y).mpr hm)⟩
        · intro y₁ _ y₂ _ h; exact e.injective h
        · intro z hz
          have hz' := Finset.mem_sdiff.mp hz
          refine ⟨e.symm z, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, e.apply_symm_apply z⟩
          · exact (G1.mem_neighborFinset x (e.symm z)).mpr
              ((hadj x (e.symm z)).mpr (by rw [e.apply_symm_apply]; exact (G2.mem_neighborFinset (e x) z).mp hz'.1))
          · intro hm; exact hz'.2 (by simpa using (hmem_S' (e.symm z)).mp hm)
    have hj_eq : partImbalance (induceLeft L U) S =
        partImbalance (induceLeft (induceLeft L U₀) W_U) S' := by
      unfold partImbalance
      symm
      refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx; exact (hmem_S' x).mp hx
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro y hy
        exact ⟨e.symm y, (hmem_S' _).mpr (by simpa using hy), e.apply_symm_apply y⟩
    rw [hL_eq, hR_eq, hj_eq]
    exact hB S'

/-- For a spanning linear forest `P_base` on nonempty balanced `U` containing a perfect matching `M`,
its end set `P₀` has cardinality `2 * s` (`1 ≤ s`) and zero bipartition imbalance `j(P₀) = 0`. -/
theorem endSet_card_and_balance {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    (U : Finset V) (hUne : U.Nonempty)
    (hUbal : (U.filter (· ∈ L)).card = (U.filter (· ∈ R)).card)
    (M P_base : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel P_base.Adj]
    (hMP : M ≤ P_base) (hPU : P_base ≤ induceFinset H U)
    (hM : IsPerfectMatching M) (hLF : IsLinearForest P_base) :
    let P₀ : Finset V := (endSet P_base).map ⟨Subtype.val, Subtype.val_injective⟩
    (∃ s : ℕ, 1 ≤ s ∧ P₀.card = 2 * s) ∧
    signedCardInt (fun x => if x ∈ L then (1 : ℤ) else -1) P₀ = 0 := by
  classical
  intro P₀
  have : Nonempty U := hUne.to_subtype
  have hdeg_ge1 : ∀ u : U, 1 ≤ P_base.degree u := by
    intro u
    rw [← hM u, ← M.card_neighborFinset_eq_degree, ← P_base.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun v hv =>
      (P_base.mem_neighborFinset u v).mpr (hMP ((M.mem_neighborFinset u v).mp hv))
  have hdeg_sum : ∑ u : U, P_base.degree u + (endSet P_base).card = 2 * Fintype.card U := by
    have hpt : ∀ u : U, P_base.degree u + (if P_base.degree u = 1 then 1 else 0) = 2 := by
      intro u
      have h1 := hdeg_ge1 u
      have h2 := hLF.2 u
      split_ifs with h <;> omega
    calc ∑ u : U, P_base.degree u + (endSet P_base).card
        = ∑ u : U, (P_base.degree u + if P_base.degree u = 1 then 1 else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            rfl
      _ = ∑ _u : U, 2 := Finset.sum_congr rfl fun u _ => hpt u
      _ = 2 * Fintype.card U := by simp [mul_comm]
  have hcard_eq : P₀.card = (endSet P_base).card := Finset.card_map _
  have heven_P0 : Even P₀.card := by
    rw [hcard_eq]
    have h2e := P_base.sum_degrees_eq_twice_card_edges
    refine ⟨Fintype.card U - P_base.edgeFinset.card, ?_⟩
    omega
  have hne0_P0 : P₀.card ≠ 0 := by
    intro h0
    rw [hcard_eq] at h0
    have h2e := P_base.sum_degrees_eq_twice_card_edges
    have hcard_le : Fintype.card U ≤ P_base.edgeFinset.card := by omega
    have hncard : Nat.card U ≤ P_base.edgeSet.ncard := by
      rw [Nat.card_eq_fintype_card, ← P_base.coe_edgeFinset, Set.ncard_coe_finset]
      exact hcard_le
    obtain ⟨u, c, hc⟩ := P_base.exists_isCycle_of_card_le hncard
    exact hLF.1 c hc
  have hex_s : ∃ s : ℕ, 1 ≤ s ∧ P₀.card = 2 * s := by
    rcases heven_P0 with ⟨s, hs⟩
    exact ⟨s, by omega, by omega⟩
  let ε : V → ℤ := fun x => if x ∈ L then 1 else -1
  let K : SimpleGraph V :=
    { Adj := fun x y => ∃ (hx : x ∈ U) (hy : y ∈ U), P_base.Adj ⟨x, hx⟩ ⟨y, hy⟩
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hx, _, h⟩ => P_base.loopless.irrefl ⟨_, hx⟩ h⟩ }
  have hK_bip : ∀ x y : V, K.Adj x y → ε x + ε y = 0 := by
    intro x y ⟨hx, hy, h⟩
    have hH : H.Adj x y := hPU h
    rcases hbip.edges_between hH with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
    · simp [ε, hxL, hbip.not_mem_left_of_mem_right hyR]
    · simp [ε, hyL, hbip.not_mem_left_of_mem_right hxR]
  have hK_deg_in : ∀ u : U, K.degree u.1 = P_base.degree u := by
    intro u
    rw [← K.card_neighborFinset_eq_degree, ← P_base.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      exact (K.mem_neighborFinset u.1 v.1).mpr ⟨u.2, v.2, (P_base.mem_neighborFinset u v).mp hv⟩
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro y hy
      rcases (K.mem_neighborFinset u.1 y).mp hy with ⟨_, hyU, h⟩
      exact ⟨⟨y, hyU⟩, (P_base.mem_neighborFinset u ⟨y, hyU⟩).mpr h, rfl⟩
  have hK_deg_out : ∀ x : V, x ∉ U → K.degree x = 0 := by
    intro x hx
    rw [← K.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
    rintro ⟨hxU, _, _⟩
    exact hx hxU
  have hsum0 := sec9_bipartite_deg_sign_sum_eq_zero K ε hK_bip
  have hU_zero : signedCardInt ε U = 0 := by
    unfold signedCardInt
    rw [← Finset.sum_filter_add_sum_filter_not U (· ∈ L)]
    have hnotL : U.filter (fun x => x ∉ L) = U.filter (· ∈ R) := by
      ext x; simp [hbip.mem_right_iff_not_mem_left]
    rw [hnotL]
    have hL : ∑ x ∈ U.filter (· ∈ L), ε x = ((U.filter (· ∈ L)).card : ℤ) := by
      have : ∀ x ∈ U.filter (· ∈ L), ε x = 1 := fun x hx => by simp [ε, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hR : ∑ x ∈ U.filter (· ∈ R), ε x = -((U.filter (· ∈ R)).card : ℤ) := by
      have : ∀ x ∈ U.filter (· ∈ R), ε x = -1 := fun x hx => by
        simp [ε, hbip.not_mem_left_of_mem_right (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hL, hR, hUbal]; ring
  have hP0_sub : P₀ ⊆ U := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
    exact u.2
  have hK_split : ∑ x : V, ε x * (K.degree x : ℤ) = 2 * signedCardInt ε U - signedCardInt ε P₀ := by
    have h1 : ∑ x : V, ε x * (K.degree x : ℤ) = ∑ x ∈ U, ε x * (K.degree x : ℤ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ U) fun x _ hx => by simp [hK_deg_out x hx]
    rw [h1, ← Finset.sum_sdiff hP0_sub]
    have hP0_sum : ∑ x ∈ P₀, ε x * (K.degree x : ℤ) = signedCardInt ε P₀ := by
      unfold signedCardInt
      refine Finset.sum_congr rfl fun x hx => ?_
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      simp only [Function.Embedding.coeFn_mk]
      have hdeg1 : P_base.degree u = 1 := (Finset.mem_filter.mp hu).2
      rw [hK_deg_in u, hdeg1]; simp
    have hrest_sum : ∑ x ∈ U \ P₀, ε x * (K.degree x : ℤ) = 2 * signedCardInt ε (U \ P₀) := by
      unfold signedCardInt
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
      have hxnot : x ∉ P₀ := (Finset.mem_sdiff.mp hx).2
      have hdeg_ne1 : P_base.degree ⟨x, hxU⟩ ≠ 1 := fun h1 =>
        hxnot (Finset.mem_map.mpr ⟨⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      have hdeg2 : P_base.degree ⟨x, hxU⟩ = 2 := by
        have := hdeg_ge1 ⟨x, hxU⟩; have := hLF.2 ⟨x, hxU⟩; omega
      have hK2 : K.degree x = 2 := by simpa [hdeg2] using hK_deg_in ⟨x, hxU⟩
      rw [hK2]; ring
    have hU_split : signedCardInt ε U = signedCardInt ε (U \ P₀) + signedCardInt ε P₀ := by
      unfold signedCardInt
      rw [← Finset.sum_sdiff hP0_sub]
    rw [hP0_sum, hrest_sum]
    linarith
  have hP0_bal : signedCardInt ε P₀ = 0 := by linarith
  exact ⟨hex_s, hP0_bal⟩

/-- Deduce balance of `W = univ \ (U ∪ (C ∪ Z))` from balance of `V, U, P₀`, 2-regular cycles `Cyc`,
and path realization `Q`. -/
theorem balanced_W_of_P0_cycles_Q {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    (hVbal : (Finset.univ.filter (· ∈ L)).card = (Finset.univ.filter (· ∈ R)).card)
    (U P₀ Z : Finset V) (hUbal : (U.filter (· ∈ L)).card = (U.filter (· ∈ R)).card)
    {s : ℕ} (Cyc : Fin (s - 1) → SimpleGraph V) [∀ i, DecidableRel (Cyc i).Adj]
    (CVert : Fin (s - 1) → Finset V)
    (hCyc_le : ∀ i, Cyc i ≤ H)
    (hC_disj : ∀ i j, i ≠ j → Disjoint (CVert i) (CVert j))
    (hCyc_adj : ∀ i, ∀ u v : V, (Cyc i).Adj u v → u ∈ CVert i ∧ v ∈ CVert i)
    (hCyc_deg : ∀ i, ∀ u ∈ CVert i, (Cyc i).degree u = 2)
    (hP0_bal : signedCardInt (fun x => if x ∈ L then (1 : ℤ) else -1) P₀ = 0)
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (hQ_le : Q ≤ H)
    (hUC_disj : Disjoint U (Finset.univ.biUnion CVert))
    (hP0_sub : P₀ ⊆ U)
    (hZ_disj : Disjoint Z (U ∪ Finset.univ.biUnion CVert))
    (hQ_degA : ∀ u ∈ P₀ ∪ Finset.univ.biUnion CVert, Q.degree u = 1)
    (hQ_degZ : ∀ u ∈ Z, Q.degree u = 2)
    (hQ_deg0 : ∀ u ∉ (P₀ ∪ Finset.univ.biUnion CVert) ∪ Z, Q.degree u = 0) :
    let C : Finset V := Finset.univ.biUnion CVert
    let W : Finset V := Finset.univ \ (U ∪ (C ∪ Z))
    (W.filter (· ∈ L)).card = (W.filter (· ∈ R)).card := by
  intro C W
  let ε : V → ℤ := fun x => if x ∈ L then 1 else -1
  have hbip_le : ∀ (K : SimpleGraph V), K ≤ H → ∀ x y : V, K.Adj x y → ε x + ε y = 0 := by
    intro K hK x y hxy
    rcases hbip.edges_between (hK hxy) with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
    · simp [ε, hxL, hbip.not_mem_left_of_mem_right hyR]
    · simp [ε, hyL, hbip.not_mem_left_of_mem_right hxR]
  have hbal_iff : ∀ A : Finset V,
      signedCardInt ε A = 0 ↔ (A.filter (· ∈ L)).card = (A.filter (· ∈ R)).card := by
    intro A
    unfold signedCardInt
    rw [← Finset.sum_filter_add_sum_filter_not A (· ∈ L)]
    have hnotL : A.filter (fun x => x ∉ L) = A.filter (· ∈ R) := by
      ext x; simp [hbip.mem_right_iff_not_mem_left]
    rw [hnotL]
    have hL : ∑ x ∈ A.filter (· ∈ L), ε x = ((A.filter (· ∈ L)).card : ℤ) := by
      have : ∀ x ∈ A.filter (· ∈ L), ε x = 1 := fun x hx => by simp [ε, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hR : ∑ x ∈ A.filter (· ∈ R), ε x = -((A.filter (· ∈ R)).card : ℤ) := by
      have : ∀ x ∈ A.filter (· ∈ R), ε x = -1 := fun x hx => by
        simp [ε, hbip.not_mem_left_of_mem_right (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hL, hR]
    omega
  have hCi_zero : ∀ i : Fin (s - 1), signedCardInt ε (CVert i) = 0 := by
    intro i
    have h0 := sec9_bipartite_deg_sign_sum_eq_zero (Cyc i) ε (hbip_le (Cyc i) (hCyc_le i))
    have hdeg_out : ∀ x : V, x ∉ CVert i → (Cyc i).degree x = 0 := by
      intro x hx
      rw [← (Cyc i).card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      intro hadj; exact hx (hCyc_adj i x y hadj).1
    have hsum : ∑ x : V, ε x * ((Cyc i).degree x : ℤ) = 2 * signedCardInt ε (CVert i) := by
      have hsub : ∑ x : V, ε x * ((Cyc i).degree x : ℤ) =
          ∑ x ∈ CVert i, ε x * ((Cyc i).degree x : ℤ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hdeg_out x hx]
      rw [hsub]
      unfold signedCardInt
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => by rw [hCyc_deg i x hx]; ring
    omega
  have hC_zero : signedCardInt ε C = 0 := by
    unfold signedCardInt C
    rw [Finset.sum_biUnion (fun i _ j _ h => hC_disj i j h)]
    exact Finset.sum_eq_zero fun i _ => hCi_zero i
  have hP0C_disj : Disjoint P₀ C := Disjoint.mono_left hP0_sub hUC_disj
  have hZ_disj_A : Disjoint Z (P₀ ∪ C) :=
    Disjoint.mono_right (Finset.union_subset_union_left hP0_sub) hZ_disj
  have hQ_bal := sec9_balancing_identity Q ε (hbip_le Q hQ_le) Z (P₀ ∪ C) hZ_disj_A hQ_degZ hQ_degA
    (fun x hxZ hxA => hQ_deg0 x (fun hm => (Finset.mem_union.mp hm).elim hxA hxZ))
  have hA_zero : signedCardInt ε (P₀ ∪ C) = 0 := by
    unfold signedCardInt
    rw [Finset.sum_union hP0C_disj]
    have h1 : (∑ x ∈ P₀, ε x) = 0 := hP0_bal
    have h2 : (∑ x ∈ C, ε x) = 0 := hC_zero
    linarith
  have hZ_zero : signedCardInt ε Z = 0 := hQ_bal.2 hA_zero
  have hU_zero : signedCardInt ε U = 0 := (hbal_iff U).mpr hUbal
  have hV_zero : signedCardInt ε Finset.univ = 0 := (hbal_iff Finset.univ).mpr hVbal
  have hCZ_disj : Disjoint C Z := (Disjoint.mono_right Finset.subset_union_right hZ_disj).symm
  have hUCZ_disj : Disjoint U (C ∪ Z) :=
    Finset.disjoint_union_right.mpr ⟨hUC_disj, (Disjoint.mono_right Finset.subset_union_left hZ_disj).symm⟩
  have hW_zero : signedCardInt ε W = 0 := by
    have hsplit : signedCardInt ε Finset.univ =
        signedCardInt ε W + signedCardInt ε (U ∪ (C ∪ Z)) := by
      unfold signedCardInt W
      rw [Finset.sum_sdiff (Finset.subset_univ _)]
    have hUB : signedCardInt ε (U ∪ (C ∪ Z)) =
        signedCardInt ε U + (signedCardInt ε C + signedCardInt ε Z) := by
      unfold signedCardInt
      rw [Finset.sum_union hUCZ_disj, Finset.sum_union hCZ_disj]
    linarith
  exact (hbal_iff W).mp hW_zero

private local instance instDecPartSignOne {V : Type} (L : Set V) [DecidablePred (· ∈ L)] :
    DecidablePred (fun x : V => partSign L x = 1) :=
  fun x => if hx : x ∈ L then isTrue (by simp [partSign, hx])
    else isFalse (by simp only [partSign, hx, ↓reduceIte]; norm_num)

private local instance instDecPartSignNegOne {V : Type} (L : Set V) [DecidablePred (· ∈ L)] :
    DecidablePred (fun x : V => partSign L x = -1) :=
  fun x => if hx : x ∈ L then isFalse (by simp only [partSign, hx, ↓reduceIte]; norm_num)
    else isTrue (by simp [partSign, hx])

/-- Bridge between `cutLeftCount`/`cutRightCount` on `induceFinset H A` and `inducedCutPos`/`inducedCutNeg`. -/
private lemma inducedCut_eq_cutCount_induce {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    [DecidablePred (fun x : V => partSign L x = 1)]
    [DecidablePred (fun x : V => partSign L x = -1)]
    (hbip : BipartiteParts H L R)
    (A : Finset V) (S : Finset A) :
    let S_V : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
    inducedCutPos H (partSign L) A S_V = cutLeftCount (induceFinset H A) (induceLeft L A) S ∧
    inducedCutNeg H (partSign L) A S_V = cutRightCount (induceFinset H A) (induceRight R A) S ∧
    signedCard (partSign L) S_V = partImbalance (induceLeft L A) S := by
  intro S_V
  have hmem_SV : ∀ x : A, x.1 ∈ S_V ↔ x ∈ S := fun x => by simp [S_V]
  have hpos : inducedCutPos H (partSign L) A S_V =
      cutLeftCount (induceFinset H A) (induceLeft L A) S := by
    unfold inducedCutPos cutLeftCount
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun p hp =>
        have hp' := Finset.mem_filter.mp hp
        (⟨⟨p.1, (Finset.mem_product.mp hp'.1).1⟩, ⟨p.2, (Finset.mem_product.mp hp'.1).2⟩⟩ : Σ _ : A, A))
      ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp1A : p.1 ∈ A := (Finset.mem_product.mp hp'.1).1
      have hp2A : p.2 ∈ A := (Finset.mem_product.mp hp'.1).2
      have hp1L : p.1 ∈ L := by
        by_contra h; simp only [partSign, h, ↓reduceIte] at hp'; norm_num at hp'
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨(hmem_SV ⟨p.1, hp1A⟩).mp hp'.2.2.1, hp1L⟩, ?_⟩
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact ((induceFinset H A).mem_neighborFinset ⟨p.1, hp1A⟩ ⟨p.2, hp2A⟩).mpr hp'.2.1
      · intro h2; exact hp'.2.2.2.1 ((hmem_SV ⟨p.2, hp2A⟩).mpr h2)
    · intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, Subtype.mk.injEq] at heq
      rcases heq with ⟨rfl, h2⟩
      have : b₁ = b₂ := by
        have hq := eq_of_heq h2
        exact congrArg Subtype.val hq
      subst this
      rfl
    · intro q hq
      rw [Finset.mem_sigma] at hq
      have hq1 := Finset.mem_filter.mp hq.1
      have hq2 := Finset.mem_sdiff.mp hq.2
      have hadj : H.Adj q.1.1 q.2.1 :=
        ((induceFinset H A).mem_neighborFinset q.1 q.2).mp hq2.1
      refine ⟨(q.1.1, q.2.1), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.1.2, q.2.2⟩, hadj, ?_, ?_, ?_⟩
      · exact (hmem_SV q.1).mpr hq1.1
      · intro hm; exact hq2.2 ((hmem_SV q.2).mp hm)
      · have hL : q.1.1 ∈ L := hq1.2
        simp [partSign, hL]
  have hneg : inducedCutNeg H (partSign L) A S_V =
      cutRightCount (induceFinset H A) (induceRight R A) S := by
    unfold inducedCutNeg cutRightCount
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun p hp =>
        have hp' := Finset.mem_filter.mp hp
        (⟨⟨p.1, (Finset.mem_product.mp hp'.1).1⟩, ⟨p.2, (Finset.mem_product.mp hp'.1).2⟩⟩ : Σ _ : A, A))
      ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp1A : p.1 ∈ A := (Finset.mem_product.mp hp'.1).1
      have hp2A : p.2 ∈ A := (Finset.mem_product.mp hp'.1).2
      have hp1R : p.1 ∈ R := by
        rw [hbip.mem_right_iff_not_mem_left]
        intro h; simp only [partSign, h, ↓reduceIte] at hp'; norm_num at hp'
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨(hmem_SV ⟨p.1, hp1A⟩).mp hp'.2.2.1, hp1R⟩, ?_⟩
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact ((induceFinset H A).mem_neighborFinset ⟨p.1, hp1A⟩ ⟨p.2, hp2A⟩).mpr hp'.2.1
      · intro h2; exact hp'.2.2.2.1 ((hmem_SV ⟨p.2, hp2A⟩).mpr h2)
    · intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, Subtype.mk.injEq] at heq
      rcases heq with ⟨rfl, h2⟩
      have : b₁ = b₂ := by
        have hq := eq_of_heq h2
        exact congrArg Subtype.val hq
      subst this
      rfl
    · intro q hq
      rw [Finset.mem_sigma] at hq
      have hq1 := Finset.mem_filter.mp hq.1
      have hq2 := Finset.mem_sdiff.mp hq.2
      have hadj : H.Adj q.1.1 q.2.1 :=
        ((induceFinset H A).mem_neighborFinset q.1 q.2).mp hq2.1
      refine ⟨(q.1.1, q.2.1), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.1.2, q.2.2⟩, hadj, ?_, ?_, ?_⟩
      · exact (hmem_SV q.1).mpr hq1.1
      · intro hm; exact hq2.2 ((hmem_SV q.2).mp hm)
      · simp [partSign, hbip.not_mem_left_of_mem_right hq1.2]
  have hj : signedCard (partSign L) S_V = partImbalance (induceLeft L A) S := by
    unfold signedCard partImbalance S_V
    rw [Finset.sum_map]
    rfl
  exact ⟨hpos, hneg, hj⟩

private lemma inducedCut_univ_eq_cutCount {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    [DecidablePred (fun x : V => partSign L x = 1)]
    [DecidablePred (fun x : V => partSign L x = -1)]
    (hbip : BipartiteParts H L R) (S_star : Finset V) :
    inducedCutPos H (partSign L) Finset.univ S_star = cutLeftCount H L S_star ∧
    inducedCutNeg H (partSign L) Finset.univ S_star = cutRightCount H R S_star := by
  constructor
  · unfold inducedCutPos cutLeftCount
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (⟨p.1, p.2⟩ : Σ _ : V, V)) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp1L : p.1 ∈ L := by
        by_contra h; simp only [partSign, h, ↓reduceIte] at hp'; norm_num at hp'
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_filter.mpr ⟨hp'.2.2.1, hp1L⟩,
        Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset p.1 p.2).mpr hp'.2.1, hp'.2.2.2.1⟩⟩
    · intro p₁ _ p₂ _ h; rcases p₁ with ⟨_, _⟩; rcases p₂ with ⟨_, _⟩; cases h; rfl
    · intro q hq
      rw [Finset.mem_sigma] at hq
      have hq1 := Finset.mem_filter.mp hq.1
      have hq2 := Finset.mem_sdiff.mp hq.2
      refine ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        (H.mem_neighborFinset q.1 q.2).mp hq2.1, hq1.1, hq2.2, by simp [partSign, hq1.2]⟩, rfl⟩
  · unfold inducedCutNeg cutRightCount
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (⟨p.1, p.2⟩ : Σ _ : V, V)) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp1R : p.1 ∈ R := by
        rw [hbip.mem_right_iff_not_mem_left]
        intro h; simp only [partSign, h, ↓reduceIte] at hp'; norm_num at hp'
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_filter.mpr ⟨hp'.2.2.1, hp1R⟩,
        Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset p.1 p.2).mpr hp'.2.1, hp'.2.2.2.1⟩⟩
    · intro p₁ _ p₂ _ h; rcases p₁ with ⟨_, _⟩; rcases p₂ with ⟨_, _⟩; cases h; rfl
    · intro q hq
      rw [Finset.mem_sigma] at hq
      have hq1 := Finset.mem_filter.mp hq.1
      have hq2 := Finset.mem_sdiff.mp hq.2
      refine ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        (H.mem_neighborFinset q.1 q.2).mp hq2.1, hq1.1, hq2.2,
        by simp [partSign, hbip.not_mem_left_of_mem_right hq1.2]⟩, rfl⟩

/-- Complement symmetry of Condition `(B)` on a balanced bipartite graph. -/
private lemma conditionB_of_half {X : Type} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj]
    (L R : Set X) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R)
    (hbal : (Finset.univ.filter (· ∈ L)).card = (Finset.univ.filter (· ∈ R)).card)
    {D γ : ℝ}
    (hhalf : ∀ S : Finset X, 2 * S.card ≤ Fintype.card X →
      |(cutLeftCount G L S : ℝ) - (cutRightCount G R S : ℝ) - D * partImbalance L S| ≤
        γ * ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ))) :
    ConditionB G L R D γ := by
  intro S
  by_cases hle : 2 * S.card ≤ Fintype.card X
  · exact hhalf S hle
  · let S' : Finset X := Finset.univ \ S
    have hle' : 2 * S'.card ≤ Fintype.card X := by
      have hcard : S'.card = Fintype.card X - S.card := by
        simp [S', Finset.card_sdiff, Finset.card_univ]
      omega
    have hL_swap : cutLeftCount G L S' = cutRightCount G R S := by
      unfold cutLeftCount cutRightCount
      rw [← Finset.card_sigma, ← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma] at hp ⊢
        have hp1 := Finset.mem_filter.mp hp.1
        have hp2 := Finset.mem_sdiff.mp hp.2
        have hadj : G.Adj p.1 p.2 := (G.mem_neighborFinset p.1 p.2).mp hp2.1
        have hp2S : p.2 ∈ S := by
          by_contra h; exact hp2.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        refine ⟨Finset.mem_filter.mpr ⟨hp2S, hbip.adj_mem_right_of_mem_left hadj hp1.2⟩, ?_⟩
        exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset p.2 p.1).mpr hadj.symm,
          (Finset.mem_sdiff.mp hp1.1).2⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, h2⟩; cases h2; rfl
      · intro q hq
        rw [Finset.mem_sigma] at hq
        have hq1 := Finset.mem_filter.mp hq.1
        have hq2 := Finset.mem_sdiff.mp hq.2
        have hadj : G.Adj q.1 q.2 := (G.mem_neighborFinset q.1 q.2).mp hq2.1
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq2.2⟩,
          hbip.adj_mem_left_of_mem_right hadj hq1.2⟩, ?_⟩
        refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset q.2 q.1).mpr hadj.symm, ?_⟩
        intro hm; exact (Finset.mem_sdiff.mp hm).2 hq1.1
    have hR_swap : cutRightCount G R S' = cutLeftCount G L S := by
      unfold cutLeftCount cutRightCount
      rw [← Finset.card_sigma, ← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma] at hp ⊢
        have hp1 := Finset.mem_filter.mp hp.1
        have hp2 := Finset.mem_sdiff.mp hp.2
        have hadj : G.Adj p.1 p.2 := (G.mem_neighborFinset p.1 p.2).mp hp2.1
        have hp2S : p.2 ∈ S := by
          by_contra h; exact hp2.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        refine ⟨Finset.mem_filter.mpr ⟨hp2S, hbip.adj_mem_left_of_mem_right hadj hp1.2⟩, ?_⟩
        exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset p.2 p.1).mpr hadj.symm,
          (Finset.mem_sdiff.mp hp1.1).2⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, h2⟩; cases h2; rfl
      · intro q hq
        rw [Finset.mem_sigma] at hq
        have hq1 := Finset.mem_filter.mp hq.1
        have hq2 := Finset.mem_sdiff.mp hq.2
        have hadj : G.Adj q.1 q.2 := (G.mem_neighborFinset q.1 q.2).mp hq2.1
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq2.2⟩,
          hbip.adj_mem_right_of_mem_left hadj hq1.2⟩, ?_⟩
        refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset q.2 q.1).mpr hadj.symm, ?_⟩
        intro hm; exact (Finset.mem_sdiff.mp hm).2 hq1.1
    have hj_swap : partImbalance L S' = -partImbalance L S := by
      have huniv : partImbalance L Finset.univ = 0 := by
        rw [partImbalance_univ hbip, hbal, sub_self]
      have hsplit : partImbalance L Finset.univ = partImbalance L S' + partImbalance L S := by
        unfold partImbalance S'
        rw [Finset.sum_sdiff (Finset.subset_univ S)]
      linarith
    have hS' := hhalf S' hle'
    rw [hL_swap, hR_swap, hj_swap] at hS'
    have hneg_eq :
        |(cutRightCount G R S : ℝ) - (cutLeftCount G L S : ℝ) - D * -partImbalance L S| =
        |(cutLeftCount G L S : ℝ) - (cutRightCount G R S : ℝ) - D * partImbalance L S| := by
      rw [← abs_neg]; congr 1; ring
    rw [hneg_eq, add_comm (cutRightCount G R S : ℝ)] at hS'
    exact hS'

private lemma q_cancel_poincare_g {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (Z_del W S_V S_star : Finset V) {d : ℕ} {η T : ℝ}
    (_hη_nn : 0 ≤ η) (hη_le16 : η ≤ 1 / 16)
    (hpos_deg : ∀ x : V, 0 < H.degree x)
    (hdeg_H : ∀ x : V, (9 / 10 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ (11 / 10 : ℝ) * (d : ℝ))
    (hP_H : ConditionP H 1 T)
    (hW_eq : W = Finset.univ \ Z_del)
    (hS_V_sub : S_V ⊆ W) (hS_V_half : 2 * S_V.card ≤ W.card)
    (hZ_deg : ∀ x : V, ((H.neighborFinset x ∩ Z_del).card : ℝ) ≤ η * (H.degree x : ℝ))
    (hagree : S_star \ Z_del = S_V)
    (hmaj : ∀ x ∈ S_star ∩ Z_del,
      ((H.neighborFinset x \ Z_del).card : ℝ) ≤ 2 * ((H.neighborFinset x ∩ S_V).card : ℝ))
    (g : V → ℝ) (hdg_le_df : degNormSq H g ≤ degNormSq H (fun x => if x ∈ S_star then 1 else 0)) :
    degreeNormSq H g ≤ 3 * T ^ 2 * totalEnergy H (fun x => if x ∈ S_star then 1 else 0) := by
  let f : V → ℝ := fun x => if x ∈ S_star then 1 else 0
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hvol := lemma51_majority_volume_bound H Z_del S_V S_star η (by linarith) hZ_deg hagree hmaj
  have hWS_card : S_V.card ≤ (W \ S_V).card := by
    have hnat := Finset.card_sdiff_add_card_eq_card hS_V_sub
    omega
  have hvol_S : ∑ y ∈ S_V, (H.degree y : ℝ) ≤ (11 / 10 : ℝ) * (d : ℝ) * (S_V.card : ℝ) := by
    calc ∑ y ∈ S_V, (H.degree y : ℝ)
        ≤ ∑ _y ∈ S_V, ((11 / 10 : ℝ) * (d : ℝ)) := Finset.sum_le_sum fun y _ => (hdeg_H y).2
      _ = (11 / 10 : ℝ) * (d : ℝ) * (S_V.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hvol_WS : (9 / 10 : ℝ) * (d : ℝ) * ((W \ S_V).card : ℝ) ≤ ∑ y ∈ W \ S_V, (H.degree y : ℝ) := by
    calc (9 / 10 : ℝ) * (d : ℝ) * ((W \ S_V).card : ℝ)
        = ∑ _y ∈ W \ S_V, ((9 / 10 : ℝ) * (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ W \ S_V, (H.degree y : ℝ) := Finset.sum_le_sum fun y _ => (hdeg_H y).1
  have hfac : 1 + 2 * η / (1 - η) ≤ 17 / 15 := by
    have hdiv : 2 * η / (1 - η) ≤ 2 / 15 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - η)]; linarith
    linarith
  have hSstar_le_2WS : ∑ x ∈ S_star, (H.degree x : ℝ) ≤ 2 * ∑ y ∈ W \ S_V, (H.degree y : ℝ) := by
    have hScard_le : (S_V.card : ℝ) ≤ ((W \ S_V).card : ℝ) := by exact_mod_cast hWS_card
    have hvol_nn : 0 ≤ ∑ y ∈ S_V, (H.degree y : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : ∑ x ∈ S_star, (H.degree x : ℝ) ≤ (17 / 15 : ℝ) * ∑ y ∈ S_V, (H.degree y : ℝ) :=
      le_trans hvol (mul_le_mul_of_nonneg_right hfac hvol_nn)
    nlinarith
  have hdisj_Sstar_WS : Disjoint S_star (W \ S_V) := by
    rw [Finset.disjoint_left]
    intro x hxS hxWS
    have hxW : x ∈ W := (Finset.mem_sdiff.mp hxWS).1
    have hxnV : x ∉ S_V := (Finset.mem_sdiff.mp hxWS).2
    have hxnZ : x ∉ Z_del := (Finset.mem_sdiff.mp (hW_eq ▸ hxW)).2
    exact hxnV (hagree ▸ Finset.mem_sdiff.mpr ⟨hxS, hxnZ⟩)
  have hvol_all_ge : (∑ x ∈ S_star, (H.degree x : ℝ)) + (∑ y ∈ W \ S_V, (H.degree y : ℝ)) ≤
      ∑ x : V, (H.degree x : ℝ) := by
    rw [← Finset.sum_union hdisj_Sstar_WS]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  let Vtot : ℝ := ∑ x : V, (H.degree x : ℝ)
  let Vs : ℝ := ∑ x ∈ S_star, (H.degree x : ℝ)
  have hVs_le : 3 * Vs ≤ 2 * Vtot := by linarith
  have hVtot_pos : 0 < Vtot :=
    Finset.sum_pos (fun x _ => Nat.cast_pos.mpr (hpos_deg x)) Finset.univ_nonempty
  have hmu_eq : degMean H f = Vs / Vtot := by
    unfold degMean
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ S_star)]
    · refine Finset.sum_congr rfl fun x hx => by simp [f, hx]
    · intro x _ hx; simp [f, hx]
  have hnorm_f : degNormSq H f = Vs := by
    rw [degNormSq_eq_sum_sq, ← Finset.sum_subset (Finset.subset_univ S_star)]
    · refine Finset.sum_congr rfl fun x hx => by simp [f, hx]
    · intro x _ hx; simp [f, hx]
  have hvar_f : degNormSq H (fun x => f x - degMean H f) = Vs * (1 - degMean H f) := by
    rw [degNormSq_eq_sum_sq]
    have hsum_f : ∑ x : V, (H.degree x : ℝ) * f x = Vs := by
      rw [← Finset.sum_subset (Finset.subset_univ S_star)]
      · refine Finset.sum_congr rfl fun x hx => by simp [f, hx]
      · intro x _ hx; simp [f, hx]
    have hsq_f : ∀ x : V, (H.degree x : ℝ) * (f x - degMean H f) ^ 2 =
        (H.degree x : ℝ) * f x - 2 * degMean H f * ((H.degree x : ℝ) * f x) +
          (degMean H f) ^ 2 * (H.degree x : ℝ) := fun x => by
      by_cases hx : x ∈ S_star <;> simp [f, hx] <;> ring
    simp_rw [hsq_f, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_f]
    rw [hmu_eq]
    field_simp [hVtot_pos.ne']
    ring
  have h1m_ge : (1 / 3 : ℝ) ≤ 1 - degMean H f := by
    rw [hmu_eq]
    have : Vs / Vtot ≤ 2 / 3 := (div_le_iff₀ hVtot_pos).mpr (by linarith)
    linarith
  have hVs_nn : 0 ≤ Vs := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hP_f := (conditionP_iff_degMean H 1 T).mp hP_H f
  rw [hvar_f, one_mul] at hP_f
  have hf_le : degNormSq H f ≤ 3 * T ^ 2 * dirichletEnergy H f := by
    rw [hnorm_f]; nlinarith
  rw [show degreeNormSq H g = degNormSq H g from (degNormSq_eq_sum_sq H g).symm]
  exact le_trans hdg_le_df hf_le

private lemma q_cancel_condB_U_ind {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    (U S_star : Finset V) {D_U γ_U : ℝ}
    (hB_U : ConditionB (induceFinset H U) (induceLeft L U) (induceRight R U) D_U γ_U) :
    |(inducedCutPos H (partSign L) U S_star : ℝ) - (inducedCutNeg H (partSign L) U S_star : ℝ) -
      D_U * signedCard (partSign L) (U ∩ S_star)| ≤
    γ_U * ((inducedCutPos H (partSign L) U S_star : ℝ) +
      (inducedCutNeg H (partSign L) U S_star : ℝ)) := by
  let SU : Finset U := Finset.univ.filter (fun u : U => u.1 ∈ S_star)
  have hSU_map : SU.map ⟨Subtype.val, Subtype.val_injective⟩ = U ∩ S_star := by
    ext x; simp only [SU, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_inter]
    constructor
    · rintro ⟨⟨y, hyU⟩, hyS, rfl⟩; exact ⟨hyU, hyS⟩
    · rintro ⟨hxU, hxS⟩; exact ⟨⟨x, hxU⟩, hxS, rfl⟩
  have hbridge := inducedCut_eq_cutCount_induce H L R hbip U SU
  rw [hSU_map] at hbridge
  have hpos_eq : inducedCutPos H (partSign L) U S_star = inducedCutPos H (partSign L) U (U ∩ S_star) := by
    unfold inducedCutPos
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
    tauto
  have hneg_eq : inducedCutNeg H (partSign L) U S_star = inducedCutNeg H (partSign L) U (U ∩ S_star) := by
    unfold inducedCutNeg
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
    tauto
  rw [hpos_eq, hneg_eq, hbridge.1, hbridge.2.1, hbridge.2.2]
  exact hB_U SU

/-- Step 5: `q`-cancellation transfer proving Condition `(B)` with error `1 / 20` on `H[W]`. -/
theorem conditionB_on_W_of_q_cancel {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    (U B : Finset V) (hUB_disj : Disjoint U B)
    {d ℓ : ℕ} {q δ_tot ν γ_H γ_U T : ℝ}
    (hd : 16 ≤ d) (hq : 0 < q) (hδ_tot : 0 ≤ δ_tot)
    (hqδ_small : q + δ_tot ≤ 1 / 1000000)
    (hν0 : 0 < ν) (hν_half : ν ≤ 1 / 2) (hT : 2 ≤ T)
    (hγH_le : γ_H ≤ 1 / 100) (hγU_le : γ_U ≤ 1 / 20)
    (hP_H : ConditionP H 1 T)
    (hB_H : ConditionB H L R (d : ℝ) γ_H)
    (hdeg_H : ∀ x : V, (9 / 10 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ (11 / 10 : ℝ) * (d : ℝ))
    (hB_U : ConditionB (induceFinset H U) (induceLeft L U) (induceRight R U) (q * (d : ℝ)) γ_U)
    (hDelta_U : ∀ x ∈ U, ((H.neighborFinset x ∩ U).card : ℝ) ≤ 2 * q * (d : ℝ))
    (hW_bal : ((Finset.univ \ (U ∪ B)).filter (· ∈ L)).card =
      ((Finset.univ \ (U ∪ B)).filter (· ∈ R)).card)
    (hZ_mass : ∀ x : V, rwMass H 1 x (U ∪ B) ≤ 4 * q + 2 * δ_tot)
    (hZ_loc : ∀ g ∈ spectralSubspace H ν,
      ∑ x ∈ U ∪ B, localDirichlet H x g ≤ (4 * q + 2 * δ_tot) * dirichletEnergy H g)
    (hU_en : ∀ g ∈ spectralSubspace H ν,
      dirichletEnergy (induceFinset H U) (fun x => g x.1) ≤ 2 * q ^ 2 * dirichletEnergy H g)
    (hB_mass_l : rwMassLe H ℓ B (2 * T ^ (-10 : ℤ)))
    (hnu_T : ν ^ (-(2 * (ℓ : ℤ))) ≤ T)
    (hT7_le : 12 * T ^ (-7 : ℤ) ≤ δ_tot) :
    let W : Finset V := Finset.univ \ (U ∪ B)
    ConditionB (induceFinset H W) (induceLeft L W) (induceRight R W) (d : ℝ) (1 / 20) := by
  intro W
  let Z_del : Finset V := U ∪ B
  let η : ℝ := 4 * q + 2 * δ_tot
  have hη_nn : 0 ≤ η := by positivity
  have hη_le16 : η ≤ 1 / 16 := by linarith
  have hη_le_4qd : η ≤ 4 * (q + δ_tot) := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpos_deg : ∀ x : V, 0 < H.degree x := fun x => by
    have : (0 : ℝ) < (H.degree x : ℝ) := by linarith [(hdeg_H x).1]
    exact Nat.cast_pos.mp this
  have hW_bal_sub : (Finset.univ.filter (· ∈ induceLeft L W)).card =
      (Finset.univ.filter (· ∈ induceRight R W)).card := by
    have hL : (Finset.univ.filter (· ∈ induceLeft L W)).card = (W.filter (· ∈ L)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        exact ⟨⟨y, hy'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.2⟩, rfl⟩
    have hR : (Finset.univ.filter (· ∈ induceRight R W)).card = (W.filter (· ∈ R)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        exact ⟨⟨y, hy'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.2⟩, rfl⟩
    rw [hL, hR]
    exact hW_bal
  refine conditionB_of_half (induceFinset H W) (induceLeft L W) (induceRight R W)
    (hbip.induce W) hW_bal_sub ?_
  intro S hS_half
  let S_V : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_V_sub : S_V ⊆ W := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩
    exact w.2
  have hZ_deg : ∀ x : V, ((H.neighborFinset x ∩ Z_del).card : ℝ) ≤ η * (H.degree x : ℝ) := by
    intro x
    have hm := hZ_mass x
    rw [t12_rwMass_one_eq_card_div_deg] at hm
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hpos_deg x))).mp hm
  let S_star : Finset V := S_V ∪ Z_del.filter (fun x =>
    (H.neighborFinset x \ Z_del).card ≤ 2 * (H.neighborFinset x ∩ S_V).card)
  let f : V → ℝ := fun x => if x ∈ S_star then 1 else 0
  have hagree : S_star \ Z_del = S_V := by
    ext x
    simp only [S_star, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hxV | ⟨hxZ, _⟩, hxnZ⟩
      · exact hxV
      · exact False.elim (hxnZ hxZ)
    · intro hxV
      exact ⟨Or.inl hxV, (Finset.mem_sdiff.mp (hS_V_sub hxV)).2⟩
  have hmaj : ∀ x ∈ S_star ∩ Z_del,
      ((H.neighborFinset x \ Z_del).card : ℝ) ≤ 2 * ((H.neighborFinset x ∩ S_V).card : ℝ) := by
    intro x hx
    have hxS := (Finset.mem_inter.mp hx).1
    have hxZ := (Finset.mem_inter.mp hx).2
    simp only [S_star, Finset.mem_union, Finset.mem_filter] at hxS
    rcases hxS with hxV | ⟨_, hcond⟩
    · exact False.elim ((Finset.mem_sdiff.mp (hS_V_sub hxV)).2 hxZ)
    · exact_mod_cast hcond
  have hext : ∀ x ∈ Z_del, ∀ c : ℝ,
      ∑ y ∈ H.neighborFinset x \ Z_del, (f x - f y) ^ 2 ≤
        2 * ∑ y ∈ H.neighborFinset x \ Z_del, (c - f y) ^ 2 := by
    intro x hxZ c
    let A : Finset V := H.neighborFinset x \ Z_del
    have hA_ne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsplit : (A.card : ℝ) + ((H.neighborFinset x ∩ Z_del).card : ℝ) = (H.degree x : ℝ) := by
        have hnat := Finset.card_sdiff_add_card_inter (H.neighborFinset x) Z_del
        rw [H.card_neighborFinset_eq_degree] at hnat
        exact_mod_cast hnat
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_add] at hsplit
      have hpos_x : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hpos_deg x)
      nlinarith [hZ_deg x]
    have hf_01 : ∀ y ∈ A, f y = 0 ∨ f y = 1 := fun y _ => by
      simp only [f]; split_ifs <;> simp
    have hsum_f : ∑ y ∈ A, f y = ((H.neighborFinset x ∩ S_V).card : ℝ) := by
      have hfilt : A.filter (fun y => y ∈ S_star) = H.neighborFinset x ∩ S_V := by
        ext y
        simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨⟨hyN, hynZ⟩, hyS⟩
          exact ⟨hyN, hagree ▸ Finset.mem_sdiff.mpr ⟨hyS, hynZ⟩⟩
        · rintro ⟨hyN, hyV⟩
          exact ⟨⟨hyN, (Finset.mem_sdiff.mp (hS_V_sub hyV)).2⟩, Finset.mem_union_left _ hyV⟩
      rw [← hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ => by simp [f]
    have hfx_eq : f x = if (1 / 2 : ℝ) ≤ (∑ y ∈ A, f y) / (A.card : ℝ) then 1 else 0 := by
      have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
      have hiff : x ∈ S_star ↔ (1 / 2 : ℝ) ≤ (∑ y ∈ A, f y) / (A.card : ℝ) := by
        rw [hsum_f, le_div_iff₀ hA_pos]
        simp only [S_star, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (hxV | ⟨_, hcond⟩)
          · exact False.elim ((Finset.mem_sdiff.mp (hS_V_sub hxV)).2 hxZ)
          · have hR : (A.card : ℝ) ≤ 2 * ((H.neighborFinset x ∩ S_V).card : ℝ) := by exact_mod_cast hcond
            linarith
        · intro hle
          right
          refine ⟨hxZ, ?_⟩
          have hR : (A.card : ℝ) ≤ 2 * ((H.neighborFinset x ∩ S_V).card : ℝ) := by linarith
          exact_mod_cast hR
      by_cases hxS : x ∈ S_star
      · have h1 := hiff.mp hxS
        change (if x ∈ S_star then (1 : ℝ) else 0) =
          if (1 / 2 : ℝ) ≤ (∑ y ∈ A, f y) / (A.card : ℝ) then 1 else 0
        simp only [hxS, h1, ↓reduceIte]
      · have h1 : ¬ ((1 / 2 : ℝ) ≤ (∑ y ∈ A, f y) / (A.card : ℝ)) := mt hiff.mpr hxS
        change (if x ∈ S_star then (1 : ℝ) else 0) =
          if (1 / 2 : ℝ) ≤ (∑ y ∈ A, f y) / (A.card : ℝ) then 1 else 0
        simp only [hxS, h1, ↓reduceIte]
    rw [hfx_eq]
    exact unif_majority_sq_error_le A hA_ne f hf_01 c
  obtain ⟨g, h, hdecomp, hg_mem, hh_orth⟩ := spectral_decomp_exists H hpos_deg ν f
  have hE_split : dirichletEnergy H f = dirichletEnergy H g + dirichletEnergy H h := by
    have hfun : f = fun x => g x + h x := funext hdecomp
    rw [hfun]
    exact spectral_decomp_energy_add H hpos_deg hg_mem hh_orth
  have hEg_le_Ef : dirichletEnergy H g ≤ dirichletEnergy H f := by
    linarith [dirichletEnergy_nonneg H h]
  have hEh_le_Ef : dirichletEnergy H h ≤ dirichletEnergy H f := by
    linarith [dirichletEnergy_nonneg H g]
  have hh_norm : degreeNormSq H h ≤ 2 * totalEnergy H f := by
    have h1 := (spectral_orth_norm_le_two_energy H hpos_deg hν0 hν_half hh_orth).2
    have h2 : degreeNormSq H h = degNormSq H h := (degNormSq_eq_sum_sq H h).symm
    have h3 : totalEnergy H f = dirichletEnergy H f := rfl
    rw [h2, h3]
    linarith
  have hdg_le_df : degNormSq H g ≤ degNormSq H f := by
    have hnorm_split : degNormSq H f = degNormSq H g + degNormSq H h := by
      unfold degNormSq degInner
      have hgh0 : ∑ x : V, (H.degree x : ℝ) * g x * h x = 0 := hh_orth g hg_mem
      have hpt : ∀ x : V, (H.degree x : ℝ) * f x * f x =
          (H.degree x : ℝ) * g x * g x + (H.degree x : ℝ) * h x * h x +
            2 * ((H.degree x : ℝ) * g x * h x) := fun x => by
        rw [hdecomp x]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hgh0]
      ring
    linarith [degNormSq_nonneg H h]
  have hg_loc : ∑ x ∈ Z_del, localEnergy H g x ≤ η * totalEnergy H f := by
    have h1 := hZ_loc g hg_mem
    have h2 : ∑ x ∈ Z_del, localEnergy H g x = ∑ x ∈ Z_del, localDirichlet H x g := rfl
    have h3 : totalEnergy H f = dirichletEnergy H f := rfl
    rw [h2, h3]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hEg_le_Ef hη_nn)
  have h51 := lemma51_energy_bound H Z_del η hη_nn (by linarith) hZ_deg f g h hdecomp hext hg_loc hh_norm
  have hEx_UB : ∑ x ∈ U ∪ B, localEnergy H f x ≤ 312 * (q + δ_tot) * totalEnergy H f := by
    have h1 : ∑ x ∈ Z_del, localEnergy H f x ≤
        ∑ x ∈ Z_del, (localEnergy H f x + (H.degree x : ℝ) * (h x) ^ 2) :=
      Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    have hEf_nn : 0 ≤ totalEnergy H f := dirichletEnergy_nonneg H f
    calc ∑ x ∈ U ∪ B, localEnergy H f x
        ≤ 78 * η * totalEnergy H f := le_trans h1 h51
      _ ≤ 78 * (4 * (q + δ_tot)) * totalEnergy H f :=
            mul_le_mul_of_nonneg_right (by linarith) hEf_nn
      _ = 312 * (q + δ_tot) * totalEnergy H f := by ring
  have hh_U : (d : ℝ) * ∑ x ∈ U, (h x) ^ 2 ≤ 624 * (q + δ_tot) * totalEnergy H f := by
    have h1 : (d : ℝ) * ∑ x ∈ U, (h x) ^ 2 ≤ 2 * ∑ x ∈ Z_del, (H.degree x : ℝ) * (h x) ^ 2 := by
      have hsub : ∑ x ∈ U, (H.degree x : ℝ) * (h x) ^ 2 ≤
          ∑ x ∈ Z_del, (H.degree x : ℝ) * (h x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have hdegU : (d : ℝ) * ∑ x ∈ U, (h x) ^ 2 ≤ 2 * ∑ x ∈ U, (H.degree x : ℝ) * (h x) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hlo := (hdeg_H x).1
        have hsq := sq_nonneg (h x)
        nlinarith
      linarith
    have h2 : ∑ x ∈ Z_del, (H.degree x : ℝ) * (h x) ^ 2 ≤
        ∑ x ∈ Z_del, (localEnergy H f x + (H.degree x : ℝ) * (h x) ^ 2) :=
      Finset.sum_le_sum fun x _ => le_add_of_nonneg_left (localDirichlet_nonneg H x f)
    have hEf_nn : 0 ≤ totalEnergy H f := dirichletEnergy_nonneg H f
    calc (d : ℝ) * ∑ x ∈ U, (h x) ^ 2
        ≤ 2 * (78 * η * totalEnergy H f) := by linarith
      _ ≤ 2 * (78 * (4 * (q + δ_tot)) * totalEnergy H f) := by nlinarith
      _ = 624 * (q + δ_tot) * totalEnergy H f := by ring
  have hpoinc_g : degreeNormSq H g ≤ 3 * T ^ 2 * totalEnergy H f := by
    have hS_V_half : 2 * S_V.card ≤ W.card := by
      have h1 : S_V.card = S.card := Finset.card_map _
      have h2 : W.card = Fintype.card W := (Fintype.card_coe W).symm
      omega
    exact q_cancel_poincare_g H Z_del W S_V S_star hη_nn hη_le16 hpos_deg hdeg_H hP_H rfl
      hS_V_sub hS_V_half hZ_deg hagree hmaj g hdg_le_df
  have hB_small : (d : ℝ) * ((B ∩ S_star).card : ℝ) ≤ 1250 * (q + δ_tot) * totalEnergy H f := by
    have hlocB_42 := eq42_degNormSq_on_subset H hpos_deg hν0 hg_mem hB_mass_l
    have hbeta_le : (2 * T ^ (-10 : ℤ)) * ν ^ (-(2 * (ℓ : ℤ))) ≤ 2 * T ^ (-9 : ℤ) := by
      have h1 := mul_le_mul_of_nonneg_left hnu_T (by positivity : 0 ≤ 2 * T ^ (-10 : ℤ))
      have hT_ne : T ≠ 0 := by linarith
      have hpow : 2 * T ^ (-10 : ℤ) * T = 2 * T ^ (-9 : ℤ) := by
        rw [mul_assoc, ← zpow_add_one₀ hT_ne]; norm_num
      linarith
    have hlocB : ∑ x ∈ B, (H.degree x : ℝ) * (g x) ^ 2 ≤
        (2 * T ^ (-9 : ℤ)) * degreeNormSq H g := by
      rw [show degreeNormSq H g = degNormSq H g from (degNormSq_eq_sum_sq H g).symm]
      exact le_trans hlocB_42 (mul_le_mul_of_nonneg_right hbeta_le (degNormSq_nonneg H g))
    have hhZ : ∑ x ∈ Z_del, (H.degree x : ℝ) * (h x) ^ 2 ≤ 78 * η * totalEnergy H f := by
      have h1 : ∑ x ∈ Z_del, (H.degree x : ℝ) * (h x) ^ 2 ≤
          ∑ x ∈ Z_del, (localEnergy H f x + (H.degree x : ℝ) * (h x) ^ 2) :=
        Finset.sum_le_sum fun x _ => le_add_of_nonneg_left (localDirichlet_nonneg H x f)
      exact le_trans h1 h51
    have hsmall := lemma51_small_set_bound H Z_del B Finset.subset_union_right f g h hdecomp
      (d : ℝ) (1 / 2) (2 * T ^ (-9 : ℤ)) 3 T 78 η (by positivity)
      (fun x _ => by linarith [(hdeg_H x).1]) hlocB hpoinc_g hhZ
    have hfilt_eq : B.filter (fun x => f x = 1) = B ∩ S_star := by
      ext x; simp [f]
    rw [hfilt_eq] at hsmall
    have hT_ne : T ≠ 0 := by linarith
    have hTpow : 2 * (2 * T ^ (-9 : ℤ)) * 3 * T ^ 2 = 12 * T ^ (-7 : ℤ) := by
      have h2 : T ^ (-9 : ℤ) * T ^ (2 : ℕ) = T ^ (-7 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ hT_ne]; norm_num
      calc 2 * (2 * T ^ (-9 : ℤ)) * 3 * T ^ 2
          = 12 * (T ^ (-9 : ℤ) * T ^ (2 : ℕ)) := by ring
        _ = 12 * T ^ (-7 : ℤ) := by rw [h2]
    rw [hTpow] at hsmall
    have hEf_nn : 0 ≤ totalEnergy H f := dirichletEnergy_nonneg H f
    have hcoeff : 2 * (12 * T ^ (-7 : ℤ) + 2 * 78 * η) ≤ 1250 * (q + δ_tot) := by
      linarith only [hT7_le, hη_le_4qd, hq, hδ_tot]
    have hmul2 : (d : ℝ) * ((B ∩ S_star).card : ℝ) ≤
        2 * (12 * T ^ (-7 : ℤ) + 2 * 78 * η) * totalEnergy H f := by
      linarith only [hsmall]
    exact le_trans hmul2 (mul_le_mul_of_nonneg_right hcoeff hEf_nn)
  have hε : ∀ x : V, partSign L x = 1 ∨ partSign L x = -1 := fun x => by
    unfold partSign; split_ifs <;> simp
  have hB_U_ind := q_cancel_condB_U_ind H L R hbip U S_star hB_U
  have hB_H_ind :
      |(inducedCutPos H (partSign L) Finset.univ S_star : ℝ) -
        (inducedCutNeg H (partSign L) Finset.univ S_star : ℝ) -
        (d : ℝ) * signedCard (partSign L) S_star| ≤
      γ_H * ((inducedCutPos H (partSign L) Finset.univ S_star : ℝ) +
        (inducedCutNeg H (partSign L) Finset.univ S_star : ℝ)) := by
    have hbr := inducedCut_univ_eq_cutCount H L R hbip S_star
    rw [hbr.1, hbr.2]
    exact hB_H S_star
  have hE_U_g : inducedEnergy H U g ≤ 2 * q ^ 2 * totalEnergy H f := by
    have heq : inducedEnergy H U g = dirichletEnergy (induceFinset H U) (fun x => g x.1) := by
      unfold inducedEnergy dirichletEnergy localDirichlet
      congr 1
      rw [← Finset.sum_coe_sort U]
      refine Finset.sum_congr rfl fun x _ => ?_
      symm
      refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro y hy
        exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x.1 y.1).mpr
          (((induceFinset H U).mem_neighborFinset x y).mp hy), y.2⟩
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro y hy
        have hy' := Finset.mem_inter.mp hy
        exact ⟨⟨y, hy'.2⟩, ((induceFinset H U).mem_neighborFinset x ⟨y, hy'.2⟩).mpr
          ((H.mem_neighborFinset x.1 y).mp hy'.1), rfl⟩
    rw [heq]
    exact le_trans (hU_en g hg_mem) (mul_le_mul_of_nonneg_left hEg_le_Ef (by positivity))
  have htrans := sec9_q_cancellation_transfer H (partSign L) hε U B S_V S_star hUB_disj hagree g h
    hdecomp q δ_tot (d : ℝ) γ_U γ_H 312 624 1250 hq hδ_tot hd_pos (by linarith)
    hB_U_ind hDelta_U hE_U_g hh_U hEx_UB hB_small hB_H_ind
  rcases htrans with ⟨_, _, hnum, hden⟩
  have hbridge_W := inducedCut_eq_cutCount_induce H L R hbip W S
  rw [hbridge_W.1, hbridge_W.2.1, hbridge_W.2.2] at hnum
  rw [hbridge_W.1, hbridge_W.2.1] at hden
  have hEf_nn : 0 ≤ totalEnergy H f := dirichletEnergy_nonneg H f
  have hcoeff_ok : γ_H + (312 + 8 + 16 * 624 + 1250) * (q + δ_tot) ≤
      (1 / 20 : ℝ) * (1 - 312 * (q + δ_tot)) := by linarith
  have h1 := mul_le_mul_of_nonneg_right hcoeff_ok hEf_nn
  linarith

end Conjectures.Erdos.P585
