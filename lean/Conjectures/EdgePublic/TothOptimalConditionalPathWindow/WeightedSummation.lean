import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RWOffDiag
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TwoSidedTail

namespace TothOCW

open Finset BigOperators Matrix MeasureTheory
open scoped Classical Matrix

noncomputable section


/-! ## Section 4: Exact Summation of `(D10)` Across `d = 3`, `d = 4`, `d ≥ 5` -/

set_option maxHeartbeats 1100000 in
/-- For `u ∈ (0, 1]` and `s = d/2 ≥ 3/2`, both `u ≤ err` and `u^(s - 1) ≤ err`. -/
lemma u_and_u_rpow_le_err {d : ℕ} (hd3 : 3 ≤ d) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    let s : ℝ := (d : ℝ) / 2
    let err : ℝ := if s < 2 then u ^ (s - 1) else if s = 2 then u * (1 - Real.log u) else u
    u ≤ err ∧ u ^ (s - 1) ≤ err := by
  intro s err
  have hs_ge : (3 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith only [show (3 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd3]
  have hlog : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  dsimp only [err]
  split_ifs with hlt heq
  · constructor
    · exact (Real.rpow_one u).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith))
    · exact le_rfl
  · constructor
    · nlinarith
    · rw [heq, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; nlinarith
  · have hs_gt : 2 < s := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    constructor
    · exact le_rfl
    · exact (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith : 1 ≤ s-1)).trans_eq (Real.rpow_one u)

set_option maxHeartbeats 1100000 in
/-- Exact summation of the weighted `(D10)` bound over `1 ≤ j ≤ 2 * n` (`n = ⌊D⌋₊`, `J ≤ D`)
using `pMom = d`, across all three dimension regimes `d = 3`, `d = 4`, `d ≥ 5`! -/
lemma weighted_D10_sum_le {d : ℕ} (hd3 : 3 ≤ d) {β : ℝ} (hβ1 : 1 ≤ β)
    (x y : Fin d → ℤ) :
    let s : ℝ := (d : ℝ) / 2
    let D : ℝ := β ^ (s - 1)
    let J : ℝ := 1 + (∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2) / β
    let u : ℝ := J / D
    let err : ℝ := if s < 2 then u ^ (s - 1) else if s = 2 then u * (1 - Real.log u) else u
    let n : ℕ := Nat.floor D
    J ≤ D →
    ∑ j ∈ Finset.Icc 1 (2 * n),
      ((j : ℝ) * β) ^ (-s) * ((j : ℝ) * β ^ (1 - s)) /
        (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d ≤
    ((8 * (d : ℝ)) ^ s + (4 + 2 / ((d : ℝ) / 2 - 2 + 1) + 4)) * β ^ (-s) * J ^ (1 - s) * err := by
  intro s D J u err n hJD
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hβ0 : 0 < β := by linarith
  have hs_ge : (3 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith
  have hD_ge1 : 1 ≤ D := Real.one_le_rpow hβ1 (by linarith)
  have hD0 : 0 < D := by linarith
  have hR2_nn : 0 ≤ ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hJ_ge1 : 1 ≤ J := by dsimp only [J]; linarith [div_nonneg hR2_nn hβ0.le]
  have hJ0 : 0 < J := by linarith
  have hu0 : 0 < u := div_pos hJ0 hD0
  have hu1 : u ≤ 1 := (div_le_one hD0).mpr hJD
  have hu_err := u_and_u_rpow_le_err hd3 hu0 hu1
  have hn_le_D : (n : ℝ) ≤ D := Nat.floor_le hD0.le
  -- Factor `β^(-s) / D` out of every summand:
  have hterm_eq : ∀ j ∈ Finset.Icc 1 (2 * n),
      ((j : ℝ) * β) ^ (-s) * ((j : ℝ) * β ^ (1 - s)) /
        (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d =
      (β ^ (-s) / D) * ((j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d) := by
    intro j hj
    have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hDinv : β ^ (1 - s) = D⁻¹ := by
      dsimp only [D]; rw [← Real.rpow_neg hβ0.le]; congr 1; ring
    have hjpow : (j : ℝ) ^ (-s) * (j : ℝ) = (j : ℝ) ^ (1 - s) := by
      rw [← Real.rpow_add_one hj0.ne', show -s + 1 = 1 - s by ring]
    rw [Real.mul_rpow hj0.le hβ0.le, hDinv, ← hjpow]
    ring





  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  -- Split `Icc 1 (2*n)` into `j < J` and `J ≤ j`:
  let S_lo := (Finset.Icc 1 (2 * n)).filter (fun j : ℕ => (j : ℝ) < J)
  let S_hi := (Finset.Icc 1 (2 * n)).filter (fun j : ℕ => ¬ ((j : ℝ) < J))
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * n))
    (fun j => (j : ℝ) < J)
    (fun j => (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d)).symm
  -- Part A: `S_lo` (`1 ≤ j < J`) bounded by `(8 * d)^s * J^(2 - s)`:
  have hLo : ∑ j ∈ S_lo, (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d ≤
      (8 * (d : ℝ)) ^ s * J ^ (2 - s) := by
    by_cases hJ2 : J ≤ 2
    · have hsub1 : S_lo ⊆ ({1} : Finset ℕ) := by
        intro j hj; rw [Finset.mem_singleton]
        have hj1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        have hjlt : (j : ℝ) < 2 := lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hJ2
        have hjltN : j < 2 := by exact_mod_cast hjlt
        omega
      have hnn : ∀ j ∈ ({1} : Finset ℕ),
          0 ≤ (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d := fun j _ => by
        have : 0 ≤ rhoZ y x := rhoZ_nonneg y x; positivity
      have h1 : ∑ j ∈ S_lo, (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d ≤ 1 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun j hj _ => hnn j hj)).trans ?_
        simp only [Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
        have hge1 : 1 ≤ (1 + rhoZ y x / (2 * Real.sqrt (1 * β))) ^ d :=
          one_le_pow₀ (by have := rhoZ_nonneg y x; linarith [div_nonneg this (by positivity : 0 ≤ 2 * Real.sqrt (1 * β))])
        exact div_le_one_of_le₀ hge1 (by linarith)
      have h2 : 1 ≤ (8 * (d : ℝ)) ^ s * J ^ (2 - s) := by
        have hJpow : J ^ (s - 2) ≤ (8 * (d : ℝ)) ^ s := by
          calc J ^ (s - 2) ≤ (2 : ℝ) ^ s := by
                rcases le_or_gt (s - 2) 0 with hle | hgt
                · calc J ^ (s - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ_ge1 hle
                    _ ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) (by linarith)
                · calc J ^ (s - 2) ≤ (2 : ℝ) ^ (s - 2) := Real.rpow_le_rpow hJ0.le hJ2 hgt.le
                    _ ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ ≤ (8 * (d : ℝ)) ^ s := Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
        have hprod : J ^ (s - 2) * J ^ (2 - s) = 1 := by
          rw [← Real.rpow_add hJ0, show (s - 2) + (2 - s) = 0 by ring, Real.rpow_zero]
        linarith only [mul_le_mul_of_nonneg_right hJpow (Real.rpow_nonneg hJ0.le (2 - s)), hprod]
      exact h1.trans h2
    · push Not at hJ2
      -- Here `2 < J`, so `R^2 = β * (J - 1) ≥ β * J / 2`, and `d * (rhoZ y x)^2 ≥ R^2`:
      have hrho_sq : β * J / (2 * (d : ℝ)) ≤ rhoZ y x ^ 2 := by
        have hR2_eq : ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 = β * (J - 1) := by
          dsimp only [J]; field_simp; ring
        have hR2_le : ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 ≤ (d : ℝ) * rhoZ y x ^ 2 := by
          calc ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2
              ≤ ∑ _i : Fin d, rhoZ y x ^ 2 := by
                apply Finset.sum_le_sum; intro i _
                have hi := norm_le_pi_norm (fun c => (y c : ℝ) - (x c : ℝ)) i
                rw [Real.norm_eq_abs] at hi
                have habs : |(x i : ℝ) - (y i : ℝ)| ≤ rhoZ y x := by
                  rw [abs_sub_comm]; exact hi
                simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = (d : ℝ) * rhoZ y x ^ 2 := by simp
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
        nlinarith only [hR2_eq, hR2_le, hJ2, hβ0, hdR]
      have hterm_lo : ∀ j ∈ S_lo,
          (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d ≤
          (8 * (d : ℝ)) ^ s * J ^ (1 - s) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        have hjlt : (j : ℝ) < J := (Finset.mem_filter.mp hj).2
        have hwt_ge : (J / (8 * (d : ℝ) * (j : ℝ))) ^ s ≤ (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d := by
          have hbase : rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β)) ≤ 1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β)) := by linarith
          have hnn : 0 ≤ rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β)) := div_nonneg (rhoZ_nonneg y x) (by positivity)
          have hsq : J / (8 * (d : ℝ) * (j : ℝ)) ≤ (rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hrho_sq
            linarith only [mul_le_mul_of_nonneg_right h1 hj0.le]
          calc (J / (8 * (d : ℝ) * (j : ℝ))) ^ s
              ≤ ((rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ 2) ^ s :=
                Real.rpow_le_rpow (by positivity) hsq (by linarith)
            _ = (rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn,
                  show ((2 : ℕ) : ℝ) * s = (d : ℝ) by dsimp only [s]; push_cast; ring,
                  Real.rpow_natCast]
            _ ≤ (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d := pow_le_pow_left₀ hnn hbase d
        have hwt0 : 0 < (J / (8 * (d : ℝ) * (j : ℝ))) ^ s := by positivity
        calc (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d
            ≤ (j : ℝ) ^ (1 - s) / (J / (8 * (d : ℝ) * (j : ℝ))) ^ s :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hj0.le _) hwt0 hwt_ge
          _ = (8 * (d : ℝ)) ^ s * (j : ℝ) * J ^ (-s) := by
              rw [Real.div_rpow hJ0.le (by positivity), Real.mul_rpow (by positivity) hj0.le,
                div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hJ0.le]
              have hjp : (j : ℝ) ^ (1 - s) * (j : ℝ) ^ s = (j : ℝ) := by
                rw [← Real.rpow_add hj0, show 1 - s + s = 1 by ring, Real.rpow_one]
              calc (j : ℝ) ^ (1 - s) * ((8 * (d : ℝ)) ^ s * (j : ℝ) ^ s) * J ^ (-s)
                  = (8 * (d : ℝ)) ^ s * ((j : ℝ) ^ (1 - s) * (j : ℝ) ^ s) * J ^ (-s) := by ring
                _ = (8 * (d : ℝ)) ^ s * (j : ℝ) * J ^ (-s) := by rw [hjp]
          _ ≤ (8 * (d : ℝ)) ^ s * J * J ^ (-s) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hJ0.le _)
              exact mul_le_mul_of_nonneg_left hjlt.le (by positivity)
          _ = (8 * (d : ℝ)) ^ s * J ^ (1 - s) := by
              rw [mul_assoc]; congr 1
              rw [mul_comm J, ← Real.rpow_add_one hJ0.ne', show -s + 1 = 1 - s by ring]

      have hcard_lo : (S_lo.card : ℝ) ≤ J := by
        have hsub : S_lo ⊆ Finset.Icc 1 (Nat.floor J) := by
          intro j hj
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
          have h2 : (j : ℝ) ≤ J := (Finset.mem_filter.mp hj).2.le
          exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
        have hnat : S_lo.card ≤ Nat.floor J := (Finset.card_le_card hsub).trans (by simp)
        exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hJ0.le)
      calc ∑ j ∈ S_lo, (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d
          ≤ ∑ _j ∈ S_lo, ((8 * (d : ℝ)) ^ s * J ^ (1 - s)) := Finset.sum_le_sum hterm_lo
        _ = (S_lo.card : ℝ) * ((8 * (d : ℝ)) ^ s * J ^ (1 - s)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ J * ((8 * (d : ℝ)) ^ s * J ^ (1 - s)) := mul_le_mul_of_nonneg_right hcard_lo (by positivity)
        _ = (8 * (d : ℝ)) ^ s * J ^ (2 - s) := by
            rw [mul_left_comm]; congr 1
            rw [mul_comm J, ← Real.rpow_add_one hJ0.ne', show 1 - s + 1 = 2 - s by ring]

  -- Part B: `S_hi` (`J ≤ j ≤ 2 * n`), drop weight `≥ 1` and bound `(1 / D) * ∑_{S_hi} j^(1-s)` by `C_hi * J^(1-s) * err`:
  have hHi_drop : ∑ j ∈ S_hi, (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d ≤
      ∑ j ∈ S_hi, (j : ℝ) ^ (1 - s) := by
    apply Finset.sum_le_sum; intro j hj
    have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1; omega)
    have hge1 : 1 ≤ (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d :=
      one_le_pow₀ (by have := rhoZ_nonneg y x; linarith [div_nonneg this (by positivity : 0 ≤ 2 * Real.sqrt ((j : ℝ) * β))])
    exact div_le_self (Real.rpow_nonneg hj0.le _) hge1
  have hHi_scaled : (∑ j ∈ S_hi, (j : ℝ) ^ (1 - s)) / D ≤
      (4 + 2 / ((d : ℝ) / 2 - 2 + 1) + 4) * J ^ (1 - s) * err := by
    by_cases hd3eq : d = 3
    · -- `d = 3`, `s = 3/2`, `1 - s = -1/2`: telescope `1 / √j ≤ 2 * (√j - √(j-1))`!
      have hs32 : s = 3 / 2 := by dsimp only [s]; subst hd3eq; norm_num
      have hsub : ∑ j ∈ S_hi, (j : ℝ) ^ (1 - s) ≤ ∑ j ∈ Finset.Icc 1 (2 * n), (j : ℝ) ^ (1 - s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ => by
          have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
          exact Real.rpow_nonneg this.le _)
      have htel : ∑ j ∈ Finset.Icc 1 (2 * n), (j : ℝ) ^ (1 - s) ≤ 2 * Real.sqrt (2 * (n : ℝ)) := by
        have hstep : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * Real.sqrt (k : ℝ) := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp)]
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
            have hdiff : ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
              rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hk1_pos.le, ← Real.sqrt_eq_rpow]
              have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
                rw [Real.sq_sqrt hk1_pos.le]; push_cast; ring
              have hsq0 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
              have hprod : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by nlinarith only [hsq1, hsq0]
              have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
                have := Real.sqrt_le_sqrt (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith)
                linarith
              rw [inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.mpr hk1_pos)]
              have hsub_nn : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by
                have := Real.sqrt_le_sqrt (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith)
                linarith
              nlinarith only [hprod, hsum_le, hsub_nn]
            linarith
        have h1 := hstep (2 * n)
        rw [show 1 - s = -(1 : ℝ) / 2 by rw [hs32]; ring]
        simpa [Nat.cast_mul] using h1
      have hsqrt_le : 2 * Real.sqrt (2 * (n : ℝ)) ≤ 4 * Real.sqrt D := by
        have h1 : Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt (2 * D) := Real.sqrt_le_sqrt (by linarith)
        have h2 : Real.sqrt (2 * D) = Real.sqrt 2 * Real.sqrt D := Real.sqrt_mul (by norm_num) D
        have h3 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        linarith only [h1, h2, mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg D)]
      have hD_ratio : Real.sqrt D / D = J ^ (1 - s) * u ^ (s - 1) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one D, ← Real.rpow_add hD0,
          show (1 / 2 : ℝ) + -1 = 1 - s by rw [hs32]; ring]
        dsimp only [u]
        rw [Real.div_rpow hJ0.le hD0.le, mul_div_assoc', ← Real.rpow_add hJ0,
          show (1 - s) + (s - 1) = 0 by ring, Real.rpow_zero, one_div, ← Real.rpow_neg hD0.le]
        congr 1; ring
      have herr_nn : 0 ≤ J ^ (1 - s) * err := mul_nonneg (Real.rpow_nonneg hJ0.le _) (le_trans hu0.le hu_err.1)
      calc (∑ j ∈ S_hi, (j : ℝ) ^ (1 - s)) / D
          ≤ (4 * Real.sqrt D) / D := div_le_div_of_nonneg_right ((hsub.trans htel).trans hsqrt_le) hD0.le
        _ = 4 * (J ^ (1 - s) * u ^ (s - 1)) := by rw [mul_div_assoc, hD_ratio]
        _ ≤ 4 * (J ^ (1 - s) * err) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_err.2 (Real.rpow_nonneg hJ0.le _)) (by norm_num)
        _ ≤ (4 + 2 / ((d : ℝ) / 2 - 2 + 1) + 4) * J ^ (1 - s) * err := by
            have hpos_c : (0 : ℝ) ≤ 2 / ((d : ℝ) / 2 - 2 + 1) + 4 := by subst hd3eq; norm_num
            linarith only [mul_nonneg hpos_c herr_nn]
    · by_cases hd4eq : d = 4
      · -- `d = 4`, `s = 2`, `1 - s = -1`: telescope `1/j ≤ log j - log (j-1)`!
        have hs2 : s = 2 := by dsimp only [s]; subst hd4eq; norm_num
        let k₀ : ℕ := Nat.ceil J
        have hk0_ge1 : 1 ≤ k₀ := by exact_mod_cast hJ_ge1.trans (Nat.le_ceil J)
        have hsub : S_hi ⊆ Finset.Icc k₀ (2 * n) := by
          intro j hj
          have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
          have h2 : J ≤ (j : ℝ) := not_lt.mp (Finset.mem_filter.mp hj).2
          exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h2, h1.2⟩
        have hsum_hi : ∑ j ∈ S_hi, (j : ℝ) ^ (1 - s) ≤ 2 * (1 - Real.log u) := by
          have h1 : ∑ j ∈ S_hi, (j : ℝ) ^ (1 - s) ≤ ∑ j ∈ Finset.Icc k₀ (2 * n), ((j : ℝ)⁻¹) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => by
              have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
              exact Real.rpow_nonneg this.le _)).trans_eq ?_
            apply Finset.sum_congr rfl; intro j _
            rw [show (1 - s : ℝ) = -1 by rw [hs2]; ring, Real.rpow_neg_one]
          refine h1.trans ?_
          by_cases hkn : 2 * n < k₀
          · have hem : Finset.Icc k₀ (2 * n) = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hem, Finset.sum_empty]
            have : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
            linarith
          · push Not at hkn
            have htel_log : ∀ m : ℕ, k₀ ≤ m →
                ∑ j ∈ Finset.Icc k₀ m, ((j : ℝ)⁻¹) ≤ 1 + Real.log (m : ℝ) - Real.log (k₀ : ℝ) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base =>
                simp only [Finset.Icc_self, Finset.sum_singleton]
                have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk0_ge1
                have hinv : (k₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
                linarith
              | succ m hm ih =>
                rw [show Finset.Icc k₀ (m + 1) = insert (m + 1) (Finset.Icc k₀ m) by
                  ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
                rw [Finset.sum_insert (by simp)]
                have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
                have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
                have hlog_step : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
                  have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
                  rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h
                  have hrew : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ := by
                    push_cast; field_simp; ring
                  linarith
                linarith
            have h2 := htel_log (2 * n) hkn
            have hlog_m : Real.log ((2 * n : ℕ) : ℝ) ≤ Real.log (2 * D) :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by push_cast; linarith)
            have hlog_k : Real.log J ≤ Real.log (k₀ : ℝ) := Real.log_le_log hJ0 (Nat.le_ceil J)
            have hlog_2D : Real.log (2 * D) - Real.log J = Real.log 2 - Real.log u := by
              dsimp only [u]
              rw [Real.log_mul (by norm_num) hD0.ne', Real.log_div hJ0.ne' hD0.ne']; ring
            have hlog2 : Real.log 2 ≤ 1 := by
              have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
            have hlogu : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
            linarith
        have herr4 : err = u * (1 - Real.log u) := by
          dsimp only [err]; rw [if_neg (by rw [hs2]; norm_num), if_pos hs2]
        have hrew4 : J ^ (1 - s) * err = (1 - Real.log u) / D := by
          rw [herr4, show (1 - s : ℝ) = -1 by rw [hs2]; ring, Real.rpow_neg_one]
          dsimp only [u]; field_simp [hJ0.ne', hD0.ne']
        have hnn4 : 0 ≤ (1 - Real.log u) / D := div_nonneg (by linarith [Real.log_nonpos hu0.le hu1]) hD0.le
        calc (∑ j ∈ S_hi, (j : ℝ) ^ (1 - s)) / D
            ≤ 2 * (1 - Real.log u) / D := div_le_div_of_nonneg_right hsum_hi hD0.le
          _ = 2 * (J ^ (1 - s) * err) := by rw [hrew4]; ring
          _ ≤ (4 + 2 / ((d : ℝ) / 2 - 2 + 1) + 4) * J ^ (1 - s) * err := by
              have hc : (2 : ℝ) ≤ 4 + 2 / ((d : ℝ) / 2 - 2 + 1) + 4 := by subst hd4eq; norm_num
              have h1 : 0 ≤ J ^ (1 - s) * err := hrew4 ▸ hnn4
              linarith only [mul_le_mul_of_nonneg_right hc h1]
      · -- `d ≥ 5`, `s ≥ 5/2`, `s - 1 > 1`: apply `pseries_tail_from_le`!
        have hd5 : 5 ≤ d := by omega
        have hs52 : (5 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith only [show (5 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd5]
        have hspos : 0 < s - 2 := by linarith only [hs52]
        let k₀ : ℕ := Nat.ceil J
        have hk0_ge1 : 1 ≤ k₀ := by exact_mod_cast hJ_ge1.trans (Nat.le_ceil J)
        have hsub : S_hi ⊆ Finset.Icc k₀ (2 * n) := by
          intro j hj
          have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
          have h2 : J ≤ (j : ℝ) := not_lt.mp (Finset.mem_filter.mp hj).2
          exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h2, h1.2⟩
        obtain ⟨hsum_ps, hle_ps⟩ := pseries_tail_from_le (s := s - 1) (by linarith) hk0_ge1
        have hsum_hi : ∑ j ∈ S_hi, (j : ℝ) ^ (1 - s) ≤ (1 + 1 / (s - 2)) * J ^ (2 - s) := by
          have h1 : ∑ j ∈ S_hi, (j : ℝ) ^ (1 - s) ≤ ∑ m ∈ Finset.range (2 * n + 1), ((k₀ + m : ℕ) : ℝ) ^ (-(s - 1)) := by
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (j : ℝ) ^ (1 - s)) hsub (fun j hj _ => by
              have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
              exact Real.rpow_nonneg this.le _)
            refine h2.trans ?_
            have himg : Finset.Icc k₀ (2 * n) ⊆ (Finset.range (2 * n + 1)).image (fun m => k₀ + m) := by
              intro j hj; rw [Finset.mem_image]
              have h := Finset.mem_Icc.mp hj
              exact ⟨j - k₀, Finset.mem_range.mpr (by omega), by omega⟩
            refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (j : ℝ) ^ (1 - s)) himg (fun j _ _ => by
              exact Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
            apply Finset.sum_congr rfl; intro m _; congr 1; ring
          have h2 := hsum_ps.sum_le_tsum (Finset.range (2 * n + 1)) (fun m _ => by
            exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
          have h3 : (k₀ : ℝ) ^ (1 - (s - 1)) ≤ J ^ (2 - s) := by
            rw [show 1 - (s - 1) = 2 - s by ring]
            exact Real.rpow_le_rpow_of_nonpos hJ0 (Nat.le_ceil J) (by linarith)
          have h4 : 1 + 1 / (s - 1 - 1) = 1 + 1 / (s - 2) := by ring
          rw [h4] at hle_ps
          exact (h1.trans (h2.trans hle_ps)).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        have hrew5 : J ^ (2 - s) / D = J ^ (1 - s) * u := by
          dsimp only [u]
          rw [← mul_div_assoc]
          congr 1
          rw [← Real.rpow_add_one hJ0.ne', show 1 - s + 1 = 2 - s by ring]


        have hc5 : 1 + 1 / (s - 2) ≤ 4 + 2 / ((d : ℝ) / 2 - 2 + 1) + 4 := by
          have hs2_ge : (1 : ℝ) / 2 ≤ s - 2 := by linarith
          have h1 : 1 / (s - 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          have h2 : (0 : ℝ) ≤ 2 / ((d : ℝ) / 2 - 2 + 1) := by
            have : (0 : ℝ) < (d : ℝ) / 2 - 2 + 1 := by dsimp only [s] at hs52; linarith
            positivity
          linarith
        have herr5 : u ≤ err := hu_err.1
        have hJ5_nn : 0 ≤ J ^ (1 - s) := Real.rpow_nonneg hJ0.le _
        calc (∑ j ∈ S_hi, (j : ℝ) ^ (1 - s)) / D
            ≤ ((1 + 1 / (s - 2)) * J ^ (2 - s)) / D := div_le_div_of_nonneg_right hsum_hi hD0.le
          _ = (1 + 1 / (s - 2)) * (J ^ (1 - s) * u) := by rw [mul_div_assoc, hrew5]
          _ ≤ (1 + 1 / (s - 2)) * (J ^ (1 - s) * err) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr5 hJ5_nn) (by positivity)
          _ ≤ (4 + 2 / ((d : ℝ) / 2 - 2 + 1) + 4) * J ^ (1 - s) * err := by
              have hnn := mul_nonneg hJ5_nn (le_trans hu0.le herr5)
              linarith only [mul_le_mul_of_nonneg_right hc5 hnn]
  -- Combine Part A and Part B:
  have hLo_scaled : (∑ j ∈ S_lo, (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d) / D ≤
      (8 * (d : ℝ)) ^ s * J ^ (1 - s) * err := by
    have hrew : J ^ (2 - s) / D = J ^ (1 - s) * u := by
      dsimp only [u]
      rw [← mul_div_assoc]
      congr 1
      rw [← Real.rpow_add_one hJ0.ne', show 1 - s + 1 = 2 - s by ring]


    calc _ ≤ ((8 * (d : ℝ)) ^ s * J ^ (2 - s)) / D := div_le_div_of_nonneg_right hLo hD0.le
      _ = (8 * (d : ℝ)) ^ s * (J ^ (1 - s) * u) := by rw [mul_div_assoc, hrew]
      _ ≤ (8 * (d : ℝ)) ^ s * (J ^ (1 - s) * err) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_err.1 (Real.rpow_nonneg hJ0.le _)) (by positivity)
      _ = (8 * (d : ℝ)) ^ s * J ^ (1 - s) * err := by ring
  have hHi_total : (∑ j ∈ S_hi, (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d) / D ≤
      (4 + 2 / ((d : ℝ) / 2 - 2 + 1) + 4) * J ^ (1 - s) * err :=
    (div_le_div_of_nonneg_right hHi_drop hD0.le).trans hHi_scaled
  rw [hsplit, div_mul_eq_mul_div, mul_div_assoc]
  have hcomb : (∑ j ∈ S_lo, (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d +
      ∑ j ∈ S_hi, (j : ℝ) ^ (1 - s) / (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d) / D ≤
      ((8 * (d : ℝ)) ^ s + (4 + 2 / ((d : ℝ) / 2 - 2 + 1) + 4)) * J ^ (1 - s) * err := by
    rw [add_div]; linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hβ0.le (-s))
  refine hmul.trans_eq ?_; ring

end
end TothOCW
