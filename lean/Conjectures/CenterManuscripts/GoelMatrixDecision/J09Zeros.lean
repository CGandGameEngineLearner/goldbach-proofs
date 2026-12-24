import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.J06ClassForm
import Conjectures.CenterManuscripts.GoelMatrixDecision.J04Decision
import Conjectures.CenterManuscripts.GoelMatrixDecision.J08LargeIndex

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/PowerSum/Recurrence/Zeros.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Growth Polynomial Size
open GrowthScale (fixedTower)

namespace Recurrence

variable {τ : GrowthScale} {t H L N m n r : ℕ} {E : LinearRecurrence ℤ} {u : ℕ → ℤ}

theorem eq_zero_on_progression_of_large_zero (hu : IsBoundedSolution E H u) (hk : E.order ≤ τ.dim t)
    (hL : L ≤ τ t) (dvd : (2 * E.order ^ 4).factorial ∣ L) (hr : r < L)
    (hm : 2 ^ τ (t + 115) * (H + 1) ^ (2 * E.order * L) ≤ m) (zero : u (L * m + r) = 0)
    (hn : E.order ≤ n) : u (L * n + r) = 0 := by
  have ⟨solves, coeff_ne, _, _⟩ := hu
  obtain ⟨s, β, Q, form⟩ := exists_isClassForm L r solves coeff_ne
  set k := E.order
  have eq_sum : ∀ n, u (L * n + r) = expPolySum β Q n := form.right.right.right

  set B := (H + 1) ^ (2 * k * L)
  have B_pos : 0 < B := by positivity
  have bound (n) (hn : n < 2 * k) : (u (L * n + r)).natAbs ≤ B := natAbs_apply_le hu (by nlinarith)
  have large : k.factorial * B + 2 * k ≤ m :=
    calc _ ≤ (k.factorial + 2 * k) * B := by grw [add_mul, ← Nat.le_mul_of_pos_right (2 * k) B_pos]
      _ ≤ 2 ^ τ (t + 115) * B := Nat.mul_le_mul_right _ (by (focus open Size in ((with_reducible apply GrowthScale.add_le_two_pow); (with_reducible apply GrowthScale.factorial_le_two_pow); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (with_reducible apply GrowthScale.mul_le_two_pow); ((with_reducible show OfNat.ofNat _ ≤ _); apply GrowthScale.le_two_pow_of_le); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (apply GrowthScale.le_two_pow_of_le); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))
      _ ≤ m := hm

  have terms_le : (H + 1) ^ (k * L) ≤ m :=
    calc _ ≤ B := Nat.pow_le_pow_right H.succ_pos (by gcongr; omega)
      _ ≤ m := le_of_mul_le_of_one_le_right hm Nat.one_le_two_pow
  have h : IsSmallPowerSum τ (t + 35) β Q (integersUpTo m) :=
    isSmallPowerSum_of_isClassForm hu hk hL hr form
      (isNondegenerate_of_factorial_dvd solves coeff_ne form hr.pos dvd) fun z le =>
        mem_smallPolyValues_of_mem ⟨z, le.trans terms_le, rfl⟩

  have late : 2 ^ τ (t + 115) ≤ m := le_of_mul_le_of_one_le_left hm B_pos
  have root (i) : (Q i).IsRoot m := by
    by_contra ne
    have norm_lt : (∑ j, ‖(Q j).eval (m : ℂ)‖) * ‖β i‖ ^ m < Real.exp _ * ‖expPolySum β Q m‖ :=
      h.sum_norm_mul_lt_exp_mul_norm_sum late (mul_div_cancel₀ _ (τ.cast_pos _).ne').ge ne
    rw [← eq_sum, zero, Int.cast_zero, norm_zero, mul_zero] at norm_lt
    exact norm_lt.not_ge (by positivity)

  have integral (i) : IsIntegral ℤ (β i) := by
    obtain ⟨α, mem, pow_eq, -⟩ := exists_charRoot_pow_eq_natDegree_lt_count solves coeff_ne form i
    exact pow_eq ▸ (isIntegral_of_mem_charRoots mem).pow L
  exact powerSum_eq_zero_of_large_common_root (v := fun n => u (L * n + r))
    (sum_natDegree_add_one_le solves coeff_ne form) integral eq_sum root bound large hn

def zeroThreshold (N H : ℕ) : ℕ :=
  2 ^ fixedTower 0 (N + 119) * (H + 1) ^ (2 * N * (2 * N ^ 4).factorial) * (2 * N ^ 4).factorial

theorem zerosPeriodicFrom_of_isBoundedSolution (hu : IsBoundedSolution E H u) (le : E.order ≤ N) :
    ZerosPeriodicFrom u (2 * N ^ 4).factorial (zeroThreshold N H) := by
  let L := (2 * N ^ 4).factorial
  have L_pos : 0 < L := Nat.factorial_pos _
  have dvd : (2 * E.order ^ 4).factorial ∣ L := Nat.factorial_dvd_factorial (by grw [le])

  let τ := fixedTower 0
  have order_small : E.order ≤ τ.dim (N + 4) := τ.le_dim_of_le_add_two (by omega)
  have L_small : L ≤ τ (N + 4) := factorial_two_mul_pow_four_le N

  have late {n} (hn : zeroThreshold N H < n) :
      2 ^ τ (N + 119) * (H + 1) ^ (2 * E.order * L) ≤ n / L := by
    refine (Nat.le_div_iff_mul_le L_pos).2 (le_trans ?_ hn.le)
    unfold zeroThreshold
    gcongr
  have vanish {n n'} (hn : zeroThreshold N H < n) (hn' : zeroThreshold N H < n')
      (congruent : n % L = n' % L) (zero : u n = 0) : u n' = 0 := by
    rw [← Nat.div_add_mod n L] at zero
    rw [← Nat.div_add_mod n' L, ← congruent]
    have past : E.order ≤ n' / L :=
      (le_mul_of_le_of_one_le (by (focus open Size in ((apply GrowthScale.le_two_pow_of_le); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))) (Nat.one_le_pow' ..)).trans (late hn')
    exact eq_zero_on_progression_of_large_zero hu order_small L_small dvd (n.mod_lt L_pos)
      (late hn) zero past
  exact fun n n' hn hn' congruent => ⟨vanish hn hn' congruent, vanish hn' hn congruent.symm⟩

theorem zerosPeriodicFrom_of_isSolution (hu : E.IsSolution u) (le : E.order ≤ N)
    (coeffs_le : ∀ i, |E.coeffs i| ≤ H) (initial_le : ∀ i < E.order, |u i| ≤ H) :
    ZerosPeriodicFrom u (2 * N ^ 4).factorial (zeroThreshold N H + E.order) := by

  obtain ⟨k, a⟩ := E
  induction k generalizing u with
  | zero => simp [ZerosPeriodicFrom, show ∀ n, u n = 0 from hu]
  | succ k ih =>
    intro n n' (hn : _ + (k + 1) < n) (hn' : _ + (k + 1) < n') congruent
    by_cases coeff_zero : a 0 = 0
    ·
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn.pos
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one.2 hn'.pos
      have shifted : (LinearRecurrence.mk k fun i => a i.succ).IsSolution fun m => u (m + 1) :=
        fun m => by simpa [Fin.sum_univ_succ, coeff_zero, add_assoc] using hu m
      have periodic := ih _ shifted (k.le_succ.trans le) (fun i => coeffs_le i.succ)
        fun i hi => initial_le _ (Nat.succ_lt_succ hi)
      exact periodic n n' (Nat.lt_of_succ_lt_succ hn) (Nat.lt_of_succ_lt_succ hn')
        (Nat.ModEq.add_right_cancel' 1 congruent)
    · have coeff_ne : (LinearRecurrence.mk (k + 1) a).charPoly.coeff 0 ≠ 0 := by
        simpa [charPoly_eq, Fin.sum_univ_succ, coeff_zero_eq_eval_zero, eval_finsetSum]
      exact zerosPeriodicFrom_of_isBoundedSolution ⟨hu, coeff_ne, coeffs_le, initial_le⟩ le n n'
        (by omega) (by omega) congruent

end Recurrence
