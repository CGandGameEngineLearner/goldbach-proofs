import Conjectures.CenterManuscripts.FieldUnitEquation.U02Height

/-
SPDX-License-Identifier: Apache-2.0
Effective unit solutions via lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Luke Sernau after Alpöge et al.
with Claude, Copyright 2026 Anthropic, PBC. The shared height and radical
results are used through the verified Merel and Serre modules.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
The entry file contains the full Apache 2.0 license and notices.
-/

namespace EffectiveUnits

open Polynomial Module

variable {K : Type} [Field K] [NumberField K]

def capacity (n m : ℕ) : ℕ := n + coeffCost n m * coeffCost n m ^ (n + 1)

def HasEquation (x : K) (N : ℕ) : Prop :=
  ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ N ∧
    (∀ j, (f.coeff j).natAbs ≤ N) ∧ aeval x f = 0

set_option maxHeartbeats 1200000 in
theorem clear_denominators (x : K) (n B : ℕ) (P : ℚ[X]) (hnz : P ≠ 0)
    (hz : aeval x P = 0) (hd : P.natDegree ≤ n)
    (small : ∀ j, (P.coeff j).num.natAbs ≤ B ∧ (P.coeff j).den ≤ B) :
    HasEquation x (n + B * B ^ (n + 1)) := by
  let d := ∏ i ∈ Finset.range (n + 1), (P.coeff i).den
  have dp : 0 < d := Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  have db : d ≤ B ^ (n + 1) := by
    simpa using (Finset.prod_le_prod (s := Finset.range (n + 1)) fun i _ ↦ (small i).2)
  let z : ℕ → ℤ := fun i ↦ (P.coeff i).num * ((d / (P.coeff i).den : ℕ) : ℤ)
  let f : ℤ[X] := ∑ i ∈ Finset.range (n + 1), C (z i) * X ^ i
  have cf (i : ℕ) : f.coeff i = if i ≤ n then z i else 0 := by
    simp [f]
  have degree : f.natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by rw [cf, ite_eq_right (not_le.mpr hi)]
  have mapped : f.map (algebraMap ℤ ℚ) = P * C (d : ℚ) := by
    ext i
    rw [coeff_map, cf, coeff_mul_C]
    by_cases hi : i ≤ n
    · have div : (P.coeff i).den ∣ d :=
        Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      rw [ite_eq_left hi]
      change (z i : ℚ) = _
      unfold z
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero div,
          ← Rat.mul_den_eq_num, mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast (P.coeff i).den_ne_zero)]
    · rw [ite_eq_right hi, map_zero, coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp hi)), zero_mul]
  have mf : f ≠ 0 := by
    intro eq
    have hn : (d : ℚ) ≠ 0 := by exact_mod_cast dp.ne'
    have nz := mul_ne_zero hnz (C_ne_zero.mpr hn)
    exact nz (mapped.symm.trans (by simp [eq]))
  refine ⟨f, mf, degree.trans (Nat.le_add_right _ _), ?_, ?_⟩
  · intro j
    rw [cf]
    split
    · unfold z
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact (Nat.mul_le_mul (small _).1 ((Nat.div_le_self _ _).trans db)).trans (Nat.le_add_left _ _)
    · simp
  · rw [← aeval_map_algebraMap ℚ x, mapped, map_mul, hz, zero_mul]

theorem unit_equation {l : List ℚ} {a x b : K} {n m : ℕ}
    (ha : Generator a l) (hl : Small n l) (hm : 0 < m)
    (hb : b ≠ 0) (hi : IsIntegral ℤ ((m : K) / b))
    (hx : Localized b x) (hy : Localized b (1 - x)) : HasEquation x (capacity n m) := by
  have hh := unit_height ha hl hm (enlarge hb hi hx) (enlarge hb hi hy)
  exact clear_denominators x n (coeffCost n m) (minpoly ℚ x)
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)) (minpoly.aeval ℚ x)
    ((minpoly.natDegree_le (A := ℚ) x).trans (ha.rank hl)) (minpoly_box (ha.rank hl) hh)

end EffectiveUnits
