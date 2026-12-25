import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic
import Conjectures.Collatz.BasinUnitDensity.Density05

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Section6.Corollary63
section
namespace Erdos1135

namespace Tao

def taoSection6IntervalWeight (as : List ℕ+) (i j : ℕ) : ℕ :=
  (((as.drop i).take (j - i)).map fun a : ℕ+ => (a : ℕ)).sum

noncomputable def taoCor63StarQ (CA : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (Real.log 3 / Real.log 2) - CA ^ 2 * Real.log (n : ℝ)

noncomputable def taoCor63StarLRange (CA : ℝ) (n l : ℕ) : Prop :=
  taoCor63StarQ CA n < (l : ℝ) ∧
    (l : ℝ) ≤ taoCor63StarQ CA n + 2 * CA * Real.log (n : ℝ)

noncomputable def taoCor63StarInclusiveTypical
    (CA : ℝ) (n : ℕ) (as : List ℕ+) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ as.length →
    |((taoSection6IntervalWeight as i j : ℕ) : ℝ) -
        2 * (((j - i : ℕ) : ℝ))| ≤
      CA * (Real.sqrt ((((j - i : ℕ) : ℝ)) * Real.log (n : ℝ)) +
        Real.log (n : ℝ))

def taoCor63ClearedOffsetSumFrom
    (l idx pref : ℕ) : List ℕ+ → ℕ
  | [] => 0
  | a :: as =>
      3 ^ idx * 2 ^ (l - (pref + (a : ℕ))) +
        taoCor63ClearedOffsetSumFrom l (idx + 1) (pref + (a : ℕ)) as

def taoCor63ClearedOffsetSum (l : ℕ) (as : List ℕ+) : ℕ :=
  taoCor63ClearedOffsetSumFrom l 0 0 as

noncomputable def taoCor63PrefixError (CA : ℝ) (n j : ℕ) : ℝ :=
  CA * (Real.sqrt ((j : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ))

theorem taoCor63StarInclusiveTypical_prefix_abs
    {CA : ℝ} {n : ℕ} {as : List ℕ+}
    (htyp : taoCor63StarInclusiveTypical CA n as)
    {j : ℕ} (hj_pos : 0 < j) (hj_len : j ≤ as.length) :
    |((taoSection6IntervalWeight as 0 j : ℕ) : ℝ) - 2 * (j : ℝ)| ≤
      taoCor63PrefixError CA n j := by
  simpa [taoCor63PrefixError] using htyp 0 j hj_pos hj_len

theorem taoCor63StarInclusiveTypical_prefix_lower
    {CA : ℝ} {n : ℕ} {as : List ℕ+}
    (htyp : taoCor63StarInclusiveTypical CA n as)
    {j : ℕ} (hj_pos : 0 < j) (hj_len : j ≤ as.length) :
    2 * (j : ℝ) - taoCor63PrefixError CA n j ≤
      ((taoSection6IntervalWeight as 0 j : ℕ) : ℝ) := by
  have h :=
    taoCor63StarInclusiveTypical_prefix_abs
      (CA := CA) (n := n) (as := as) htyp hj_pos hj_len
  have hleft := (abs_le.mp h).1
  linarith

theorem taoSection6IntervalWeight_zero_length (as : List ℕ+) :
    taoSection6IntervalWeight as 0 as.length = taoTupleWeight as := by
  simp [taoSection6IntervalWeight, taoTupleWeight, List.map_eq_flatMap]

theorem taoCor63StarInclusiveTypical_total_lower
    {CA : ℝ} {n : ℕ} {as : List ℕ+}
    (htyp : taoCor63StarInclusiveTypical CA n as)
    (hlen_pos : 0 < as.length) :
    2 * (as.length : ℝ) - taoCor63PrefixError CA n as.length ≤
      ((taoTupleWeight as : ℕ) : ℝ) := by
  have h :=
    taoCor63StarInclusiveTypical_prefix_lower
      (CA := CA) (n := n) (as := as) htyp hlen_pos le_rfl
  simpa [taoSection6IntervalWeight_zero_length as] using h

theorem taoSection6IntervalWeight_zero_eq_tupleWeight_take
    (as : List ℕ+) (j : ℕ) :
    taoSection6IntervalWeight as 0 j = taoTupleWeight (as.take j) := by
  simp [taoSection6IntervalWeight, taoTupleWeight, Function.comp_def,
    ← List.map_eq_flatMap]

theorem taoTupleWeight_take_le (as : List ℕ+) (j : ℕ) :
    taoTupleWeight (as.take j) ≤ taoTupleWeight as := by
  induction as generalizing j with
  | nil =>
      simp [taoTupleWeight]
  | cons a as ih =>
      cases j with
      | zero =>
          simp [taoTupleWeight]
      | succ j =>
          exact Nat.add_le_add_left (ih j) (a : ℕ)

theorem taoSection6IntervalWeight_zero_le_tupleWeight
    (as : List ℕ+) (j : ℕ) :
    taoSection6IntervalWeight as 0 j ≤ taoTupleWeight as := by
  rw [taoSection6IntervalWeight_zero_eq_tupleWeight_take]
  exact taoTupleWeight_take_le as j

theorem taoSection6IntervalWeight_zero_le_of_weight
    {as : List ℕ+} {j l : ℕ}
    (hweight : taoTupleWeight as = l) :
    taoSection6IntervalWeight as 0 j ≤ l := by
  simpa [hweight] using taoSection6IntervalWeight_zero_le_tupleWeight as j

theorem taoCor63PrefixExponent_natCast_sub_of_weight
    {as : List ℕ+} {j l : ℕ}
    (hweight : taoTupleWeight as = l) :
    (((l - taoSection6IntervalWeight as 0 j : ℕ) : ℕ) : ℝ) =
      (l : ℝ) - ((taoSection6IntervalWeight as 0 j : ℕ) : ℝ) := by
  have hle :
      taoSection6IntervalWeight as 0 j ≤ l :=
    taoSection6IntervalWeight_zero_le_of_weight hweight
  simpa using
    (Nat.cast_sub hle :
      (((l - taoSection6IntervalWeight as 0 j : ℕ) : ℕ) : ℝ) =
        (l : ℝ) - ((taoSection6IntervalWeight as 0 j : ℕ) : ℝ))

theorem taoCor63StarPrefixExponent_upper
    {CA : ℝ} {n l : ℕ} {as : List ℕ+}
    (htyp : taoCor63StarInclusiveTypical CA n as)
    {j : ℕ} (hj_pos : 0 < j) (hj_len : j ≤ as.length) :
    (l : ℝ) - ((taoSection6IntervalWeight as 0 j : ℕ) : ℝ) ≤
      (l : ℝ) - (2 * (j : ℝ) - taoCor63PrefixError CA n j) := by
  have hprefix :=
    taoCor63StarInclusiveTypical_prefix_lower
      (CA := CA) (n := n) (as := as) htyp hj_pos hj_len
  exact sub_le_sub_left hprefix (l : ℝ)

theorem taoCor63StarNatPrefixExponent_upper
    {CA : ℝ} {n l : ℕ} {as : List ℕ+}
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as)
    {j : ℕ} (hj_pos : 0 < j) (hj_len : j ≤ as.length) :
    (((l - taoSection6IntervalWeight as 0 j : ℕ) : ℕ) : ℝ) ≤
      (l : ℝ) - (2 * (j : ℝ) - taoCor63PrefixError CA n j) := by
  rw [taoCor63PrefixExponent_natCast_sub_of_weight hweight]
  exact taoCor63StarPrefixExponent_upper
    (CA := CA) (n := n) (l := l) (as := as) htyp hj_pos hj_len

def taoCor63ClearedSummand
    (l idx : ℕ) (as : List ℕ+) : ℕ :=
  3 ^ idx * 2 ^ (l - taoSection6IntervalWeight as 0 (idx + 1))

theorem taoCor63ClearedSummand_real_cast
    (l idx : ℕ) (as : List ℕ+) :
    (taoCor63ClearedSummand l idx as : ℝ) =
      (3 : ℝ) ^ idx *
        (2 : ℝ) ^
          (((l - taoSection6IntervalWeight as 0 (idx + 1) : ℕ) : ℕ) : ℝ) := by
  simp [taoCor63ClearedSummand, Nat.cast_mul, Nat.cast_pow,
    Real.rpow_natCast]

theorem taoCor63ClearedSummand_real_le_prefixEnvelope
    {CA : ℝ} {n l : ℕ} {as : List ℕ+}
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as)
    {idx : ℕ} (hidx : idx < as.length) :
    (taoCor63ClearedSummand l idx as : ℝ) ≤
      (3 : ℝ) ^ idx *
        (2 : ℝ) ^ ((l : ℝ) -
          (2 * ((idx + 1 : ℕ) : ℝ) -
            taoCor63PrefixError CA n (idx + 1))) := by
  have hidx_pos : 0 < idx + 1 := Nat.succ_pos idx
  have hidx_len : idx + 1 ≤ as.length := Nat.succ_le_of_lt hidx
  have hexp :
      (((l - taoSection6IntervalWeight as 0 (idx + 1) : ℕ) : ℕ) : ℝ) ≤
        (l : ℝ) -
          (2 * ((idx + 1 : ℕ) : ℝ) -
            taoCor63PrefixError CA n (idx + 1)) :=
    taoCor63StarNatPrefixExponent_upper
      (CA := CA) (n := n) (l := l) (as := as) hweight htyp
      hidx_pos hidx_len
  have hpow :
      (2 : ℝ) ^
          (((l - taoSection6IntervalWeight as 0 (idx + 1) : ℕ) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((l : ℝ) -
          (2 * ((idx + 1 : ℕ) : ℝ) -
            taoCor63PrefixError CA n (idx + 1))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  rw [taoCor63ClearedSummand_real_cast]
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg (by norm_num) idx)

theorem taoCor63PrefixEnvelope_eq_geometric
    (l idx : ℕ) (E : ℝ) :
    (3 : ℝ) ^ idx *
        (2 : ℝ) ^ ((l : ℝ) -
          (2 * ((idx + 1 : ℕ) : ℝ) - E)) =
      (2 : ℝ) ^ ((l : ℝ) - 2 + E) * (3 / 4 : ℝ) ^ idx := by
  have h2pos : 0 < (2 : ℝ) := by norm_num
  have hratio :
      (3 / 4 : ℝ) ^ idx =
        (3 : ℝ) ^ idx / (2 : ℝ) ^ (((2 * idx : ℕ) : ℕ) : ℝ) := by
    have hden :
        (4 : ℝ) ^ idx =
          (2 : ℝ) ^ (((2 * idx : ℕ) : ℕ) : ℝ) := by
      calc
        (4 : ℝ) ^ idx = ((2 : ℝ) ^ 2) ^ idx := by norm_num
        _ = (2 : ℝ) ^ (2 * idx) := by rw [pow_mul]
        _ = (2 : ℝ) ^ (((2 * idx : ℕ) : ℕ) : ℝ) := by
          simpa using (Real.rpow_natCast (2 : ℝ) (2 * idx)).symm
    rw [div_pow]
    rw [hden]
  have hexp :
      (l : ℝ) - (2 * (((idx + 1 : ℕ) : ℕ) : ℝ) - E) =
        (l : ℝ) - 2 + E - (((2 * idx : ℕ) : ℕ) : ℝ) := by
    norm_num
    ring
  rw [hratio, hexp]
  rw [Real.rpow_sub h2pos]
  ring

theorem taoCor63ClearedSummand_real_le_geometricEnvelope
    {CA : ℝ} {n l : ℕ} {as : List ℕ+}
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as)
    {idx : ℕ} (hidx : idx < as.length) :
    (taoCor63ClearedSummand l idx as : ℝ) ≤
      (2 : ℝ) ^ ((l : ℝ) - 2 + taoCor63PrefixError CA n (idx + 1)) *
        (3 / 4 : ℝ) ^ idx := by
  have hprefix :=
    taoCor63ClearedSummand_real_le_prefixEnvelope
      (CA := CA) (n := n) (l := l) (as := as)
      hweight htyp hidx
  rw [taoCor63PrefixEnvelope_eq_geometric
    (l := l) (idx := idx) (E := taoCor63PrefixError CA n (idx + 1))] at hprefix
  exact hprefix

def taoCor63ClearedSummandFrom
    (l idx pref loc : ℕ) (as : List ℕ+) : ℕ :=
  3 ^ (idx + loc) *
    2 ^ (l - (pref + taoSection6IntervalWeight as 0 (loc + 1)))

theorem taoSection6IntervalWeight_cons_zero_one
    (a : ℕ+) (as : List ℕ+) :
    taoSection6IntervalWeight (a :: as) 0 1 = (a : ℕ) := by
  simp [taoSection6IntervalWeight]

theorem taoSection6IntervalWeight_cons_zero_succ_succ
    (a : ℕ+) (as : List ℕ+) (loc : ℕ) :
    taoSection6IntervalWeight (a :: as) 0 (loc + 2) =
      (a : ℕ) + taoSection6IntervalWeight as 0 (loc + 1) := by
  simp [taoSection6IntervalWeight, Nat.add_comm]

theorem taoCor63ClearedSummandFrom_cons_zero
    (l idx pref : ℕ) (a : ℕ+) (as : List ℕ+) :
    taoCor63ClearedSummandFrom l idx pref 0 (a :: as) =
      3 ^ idx * 2 ^ (l - (pref + (a : ℕ))) := by
  simp [taoCor63ClearedSummandFrom,
    taoSection6IntervalWeight_cons_zero_one]

theorem taoCor63ClearedSummandFrom_cons_succ
    (l idx pref loc : ℕ) (a : ℕ+) (as : List ℕ+) :
    taoCor63ClearedSummandFrom l idx pref (loc + 1) (a :: as) =
      taoCor63ClearedSummandFrom l (idx + 1) (pref + (a : ℕ)) loc as := by
  simp [taoCor63ClearedSummandFrom,
    taoSection6IntervalWeight_cons_zero_succ_succ,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem taoCor63ClearedOffsetSumFrom_eq_range_sumFrom
    (l idx pref : ℕ) (as : List ℕ+) :
    taoCor63ClearedOffsetSumFrom l idx pref as =
      ∑ loc ∈ Finset.range as.length,
        taoCor63ClearedSummandFrom l idx pref loc as := by
  induction as generalizing idx pref with
  | nil =>
      simp [taoCor63ClearedOffsetSumFrom]
  | cons a as ih =>
      rw [taoCor63ClearedOffsetSumFrom]
      rw [show (a :: as).length = 1 + as.length by
        simp [Nat.add_comm]]
      rw [Finset.sum_range_add]
      simp only [Finset.range_one, Finset.sum_singleton]
      rw [taoCor63ClearedSummandFrom_cons_zero]
      rw [ih (idx + 1) (pref + (a : ℕ))]
      congr 1
      apply Finset.sum_congr rfl
      intro loc hloc
      rw [show 1 + loc = loc + 1 by omega]
      rw [taoCor63ClearedSummandFrom_cons_succ]

theorem taoCor63ClearedSummandFrom_zero_eq_summand
    (l idx : ℕ) (as : List ℕ+) :
    taoCor63ClearedSummandFrom l 0 0 idx as =
      taoCor63ClearedSummand l idx as := by
  simp [taoCor63ClearedSummandFrom, taoCor63ClearedSummand]

theorem taoCor63ClearedOffsetSum_eq_range_sum
    (l : ℕ) (as : List ℕ+) :
    taoCor63ClearedOffsetSum l as =
      ∑ idx ∈ Finset.range as.length,
        taoCor63ClearedSummand l idx as := by
  rw [taoCor63ClearedOffsetSum,
    taoCor63ClearedOffsetSumFrom_eq_range_sumFrom]
  apply Finset.sum_congr rfl
  intro idx hidx
  rw [taoCor63ClearedSummandFrom_zero_eq_summand]

theorem taoCor63ClearedOffsetSum_real_le_geometricEnvelopeSum
    {CA : ℝ} {n l : ℕ} {as : List ℕ+}
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as) :
    (taoCor63ClearedOffsetSum l as : ℝ) ≤
      ∑ idx ∈ Finset.range as.length,
        (2 : ℝ) ^ ((l : ℝ) - 2 + taoCor63PrefixError CA n (idx + 1)) *
          (3 / 4 : ℝ) ^ idx := by
  rw [taoCor63ClearedOffsetSum_eq_range_sum]
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun idx hidx =>
    taoCor63ClearedSummand_real_le_geometricEnvelope
      (CA := CA) (n := n) (l := l) (as := as)
      hweight htyp (by simpa using hidx)

noncomputable def taoCor63GeometricEnvelopeSum
    (CA : ℝ) (n l : ℕ) (as : List ℕ+) : ℝ :=
  ∑ idx ∈ Finset.range as.length,
    (2 : ℝ) ^ ((l : ℝ) - 2 + taoCor63PrefixError CA n (idx + 1)) *
      (3 / 4 : ℝ) ^ idx

theorem taoCor63ClearedOffsetSum_real_le_geometricEnvelopeSum_def
    {CA : ℝ} {n l : ℕ} {as : List ℕ+}
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as) :
    (taoCor63ClearedOffsetSum l as : ℝ) ≤
      taoCor63GeometricEnvelopeSum CA n l as := by
  simpa [taoCor63GeometricEnvelopeSum] using
    taoCor63ClearedOffsetSum_real_le_geometricEnvelopeSum
      (CA := CA) (n := n) (l := l) (as := as) hweight htyp

theorem taoCor63ClearedOffsetSum_lt_of_geometricEnvelopeSum_lt
    {CA : ℝ} {n l : ℕ} {as : List ℕ+}
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as)
    (henv : taoCor63GeometricEnvelopeSum CA n l as < (3 ^ n : ℝ)) :
    taoCor63ClearedOffsetSum l as < 3 ^ n := by
  have hle :=
    taoCor63ClearedOffsetSum_real_le_geometricEnvelopeSum_def
      (CA := CA) (n := n) (l := l) (as := as) hweight htyp
  have hreal : (taoCor63ClearedOffsetSum l as : ℝ) < (3 ^ n : ℝ) :=
    lt_of_le_of_lt hle henv
  exact_mod_cast hreal

noncomputable def taoCor63PrefixErrorGeometricSum
    (CA : ℝ) (n : ℕ) (as : List ℕ+) : ℝ :=
  ∑ idx ∈ Finset.range as.length,
    (2 : ℝ) ^ (taoCor63PrefixError CA n (idx + 1)) *
      (3 / 4 : ℝ) ^ idx

theorem taoCor63GeometricEnvelopeSum_eq_pow_mul_prefixErrorGeometricSum
    (CA : ℝ) (n l : ℕ) (as : List ℕ+) :
    taoCor63GeometricEnvelopeSum CA n l as =
      (2 : ℝ) ^ ((l : ℝ) - 2) *
        taoCor63PrefixErrorGeometricSum CA n as := by
  rw [taoCor63GeometricEnvelopeSum, taoCor63PrefixErrorGeometricSum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro idx hidx
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  ring

theorem finite_geom_sum_le_inv_one_sub
    {r : ℝ} (hr_nonneg : 0 ≤ r) (hr_lt_one : r < 1) (m : ℕ) :
    (∑ idx ∈ Finset.range m, r ^ idx) ≤ (1 - r)⁻¹ := by
  have hden_pos : 0 < 1 - r := by linarith
  have hgeom :=
    geom_sum_mul_of_le_one (x := r) (n := m) (le_of_lt hr_lt_one)
  have hpow_nonneg : 0 ≤ r ^ m := pow_nonneg hr_nonneg m
  rw [inv_eq_one_div]
  rw [le_div_iff₀ hden_pos]
  rw [hgeom]
  linarith

theorem exp_neg_nat_mul_eq_pow (c : ℝ) (idx : ℕ) :
    Real.exp (-(c * (idx : ℝ))) = Real.exp (-c) ^ idx := by
  rw [show -(c * (idx : ℝ)) = (idx : ℝ) * (-c) by ring]
  rw [Real.exp_nat_mul]

theorem finite_exp_neg_mul_sum_le_inv_one_sub
    {c : ℝ} (hc_pos : 0 < c) (m : ℕ) :
    (∑ idx ∈ Finset.range m, Real.exp (-c * (idx : ℝ))) ≤
      (1 - Real.exp (-c))⁻¹ := by
  have hexp_nonneg : 0 ≤ Real.exp (-c) := le_of_lt (Real.exp_pos (-c))
  have hexp_lt_one : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  simpa [exp_neg_nat_mul_eq_pow] using
    finite_geom_sum_le_inv_one_sub
      (r := Real.exp (-c)) hexp_nonneg hexp_lt_one m

theorem two_rpow_mul_three_four_pow_le_exp_of_log_le
    {E K c : ℝ} {idx : ℕ}
    (hlog :
      Real.log 2 * E + (idx : ℝ) * Real.log (3 / 4 : ℝ) ≤
        K - c * (idx : ℝ)) :
    (2 : ℝ) ^ E * (3 / 4 : ℝ) ^ idx ≤
      Real.exp K * Real.exp (-c * (idx : ℝ)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show (3 / 4 : ℝ) ^ idx = (3 / 4 : ℝ) ^ ((idx : ℝ)) by
    exact (Real.rpow_natCast (3 / 4 : ℝ) idx).symm]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  rw [← Real.exp_add]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem taoCor63PrefixErrorGeometricSum_le_const_mul_exp_decay
    {CA C c : ℝ} {n : ℕ} {as : List ℕ+}
    (hC_nonneg : 0 ≤ C)
    (hc_pos : 0 < c)
    (hterm : ∀ idx : ℕ, idx < as.length →
      (2 : ℝ) ^ taoCor63PrefixError CA n (idx + 1) *
          (3 / 4 : ℝ) ^ idx ≤
        C * Real.exp (-c * (idx : ℝ))) :
    taoCor63PrefixErrorGeometricSum CA n as ≤
      C * (1 - Real.exp (-c))⁻¹ := by
  calc
    taoCor63PrefixErrorGeometricSum CA n as
        ≤ ∑ idx ∈ Finset.range as.length,
            C * Real.exp (-c * (idx : ℝ)) := by
          rw [taoCor63PrefixErrorGeometricSum]
          apply Finset.sum_le_sum
          intro idx hidx
          exact hterm idx (by simpa using hidx)
    _ = C * ∑ idx ∈ Finset.range as.length,
            Real.exp (-c * (idx : ℝ)) := by
          rw [Finset.mul_sum]
    _ ≤ C * (1 - Real.exp (-c))⁻¹ := by
          exact mul_le_mul_of_nonneg_left
            (finite_exp_neg_mul_sum_le_inv_one_sub
              (c := c) hc_pos as.length)
            hC_nonneg

theorem taoCor63PrefixErrorGeometricSum_le_exp_const_mul_exp_decay
    {CA K c : ℝ} {n : ℕ} {as : List ℕ+}
    (hc_pos : 0 < c)
    (hlog : ∀ idx : ℕ, idx < as.length →
      Real.log 2 * taoCor63PrefixError CA n (idx + 1) +
          (idx : ℝ) * Real.log (3 / 4 : ℝ) ≤
        K - c * (idx : ℝ)) :
    taoCor63PrefixErrorGeometricSum CA n as ≤
      Real.exp K * (1 - Real.exp (-c))⁻¹ := by
  exact taoCor63PrefixErrorGeometricSum_le_const_mul_exp_decay
    (CA := CA) (C := Real.exp K) (c := c) (n := n) (as := as)
    (le_of_lt (Real.exp_pos K)) hc_pos
    (fun idx hidx =>
      two_rpow_mul_three_four_pow_le_exp_of_log_le
        (E := taoCor63PrefixError CA n (idx + 1))
        (K := K) (c := c) (idx := idx) (hlog idx hidx))

theorem taoCor63GeometricEnvelopeSum_le_pow_mul_exp_const_decay
    {CA K c : ℝ} {n l : ℕ} {as : List ℕ+}
    (hc_pos : 0 < c)
    (hlog : ∀ idx : ℕ, idx < as.length →
      Real.log 2 * taoCor63PrefixError CA n (idx + 1) +
          (idx : ℝ) * Real.log (3 / 4 : ℝ) ≤
        K - c * (idx : ℝ)) :
    taoCor63GeometricEnvelopeSum CA n l as ≤
      (2 : ℝ) ^ ((l : ℝ) - 2) *
        (Real.exp K * (1 - Real.exp (-c))⁻¹) := by
  rw [taoCor63GeometricEnvelopeSum_eq_pow_mul_prefixErrorGeometricSum]
  exact mul_le_mul_of_nonneg_left
    (taoCor63PrefixErrorGeometricSum_le_exp_const_mul_exp_decay
      (CA := CA) (K := K) (c := c) (n := n) (as := as)
      hc_pos hlog)
    (by positivity)

theorem taoCor63ClearedOffsetSum_lt_of_exp_decay_log_bound
    {CA K c : ℝ} {n l : ℕ} {as : List ℕ+}
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as)
    (hc_pos : 0 < c)
    (hlog : ∀ idx : ℕ, idx < as.length →
      Real.log 2 * taoCor63PrefixError CA n (idx + 1) +
          (idx : ℝ) * Real.log (3 / 4 : ℝ) ≤
        K - c * (idx : ℝ))
    (hfinal :
      (2 : ℝ) ^ ((l : ℝ) - 2) *
          (Real.exp K * (1 - Real.exp (-c))⁻¹) <
        (3 ^ n : ℝ)) :
    taoCor63ClearedOffsetSum l as < 3 ^ n := by
  exact taoCor63ClearedOffsetSum_lt_of_geometricEnvelopeSum_lt
    (CA := CA) (n := n) (l := l) (as := as) hweight htyp
    (lt_of_le_of_lt
      (taoCor63GeometricEnvelopeSum_le_pow_mul_exp_const_decay
        (CA := CA) (K := K) (c := c) (n := n) (l := l) (as := as)
        hc_pos hlog)
      hfinal)

theorem young_sqrt_sub_mul_le_sq_div
    {A b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    A * Real.sqrt x - b * x ≤ A ^ 2 / (4 * b) := by
  have hb4 : 0 < 4 * b := by nlinarith
  rw [le_div_iff₀ hb4]
  have hsq : 0 ≤ (A - 2 * b * Real.sqrt x) ^ 2 := sq_nonneg _
  have hsx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  ring_nf at hsq ⊢
  nlinarith

theorem young_sqrt_le_epsilon
    {A ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    A * Real.sqrt x ≤ (ε / 2) * x + A ^ 2 / (2 * ε) := by
  have h :=
    young_sqrt_sub_mul_le_sq_div
      (A := A) (b := ε / 2) (x := x) (by positivity) hx
  have hdiv : A ^ 2 / (4 * (ε / 2)) = A ^ 2 / (2 * ε) := by
    field_simp [hε.ne']
    ring
  linarith

noncomputable def taoCor63DecayGamma : ℝ :=
  -Real.log (3 / 4 : ℝ)

noncomputable def taoCor63YoungFlexibleK (CA : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  ((Real.log 2 * CA) ^ 2 * Real.log (n : ℝ)) /
      (4 * (taoCor63DecayGamma - c)) +
    (Real.log 2 * CA) * Real.log (n : ℝ) +
    (taoCor63DecayGamma - c)

theorem taoCor63DecayGamma_pos : 0 < taoCor63DecayGamma := by
  have hlogneg : Real.log (3 / 4 : ℝ) < 0 :=
    (Real.log_neg_iff (by norm_num : (0 : ℝ) < 3 / 4)).mpr
      (by norm_num : (3 / 4 : ℝ) < 1)
  simpa [taoCor63DecayGamma] using neg_pos.mpr hlogneg

theorem taoCor63Young_generic_flexible_log_bound
    {A L gamma c : ℝ} {idx : ℕ}
    (hL : 0 < L) (hcgamma : c < gamma) :
    A * Real.sqrt (((idx + 1 : ℕ) : ℝ) * L) + A * L -
        gamma * (idx : ℝ) ≤
      A ^ 2 * L / (4 * (gamma - c)) + A * L + (gamma - c) -
        c * (idx : ℝ) := by
  have hbeta : 0 < gamma - c := by linarith
  have hx : 0 ≤ (((idx + 1 : ℕ) : ℝ) * L) := by positivity
  have hy :=
    young_sqrt_sub_mul_le_sq_div
      (A := A) (b := (gamma - c) / L)
      (x := (((idx + 1 : ℕ) : ℝ) * L))
      (by positivity) hx
  have hmain :
      A * Real.sqrt (((idx + 1 : ℕ) : ℝ) * L) -
          (gamma - c) * ((idx + 1 : ℕ) : ℝ) ≤
        A ^ 2 * L / (4 * (gamma - c)) := by
    calc
      A * Real.sqrt (((idx + 1 : ℕ) : ℝ) * L) -
          (gamma - c) * ((idx + 1 : ℕ) : ℝ)
          = A * Real.sqrt (((idx + 1 : ℕ) : ℝ) * L) -
              ((gamma - c) / L) *
                (((idx + 1 : ℕ) : ℝ) * L) := by
              field_simp [hL.ne']
      _ ≤ A ^ 2 / (4 * ((gamma - c) / L)) := hy
      _ = A ^ 2 * L / (4 * (gamma - c)) := by
              field_simp [hL.ne', hbeta.ne']
  have hidx : (((idx + 1 : ℕ) : ℝ)) = (idx : ℝ) + 1 := by
    norm_num
  nlinarith

theorem taoCor63PrefixError_log_bound_young_flexible
    {CA c : ℝ} {n idx : ℕ}
    (hlogn : 0 < Real.log (n : ℝ))
    (hc_lt : c < taoCor63DecayGamma) :
    Real.log 2 * taoCor63PrefixError CA n (idx + 1) +
        (idx : ℝ) * Real.log (3 / 4 : ℝ) ≤
      taoCor63YoungFlexibleK CA n c - c * (idx : ℝ) := by
  have hgeneric :=
    taoCor63Young_generic_flexible_log_bound
      (A := Real.log 2 * CA)
      (L := Real.log (n : ℝ))
      (gamma := taoCor63DecayGamma)
      (c := c)
      (idx := idx) hlogn hc_lt
  have hlog34 : Real.log (3 / 4 : ℝ) = -taoCor63DecayGamma := by
    simp [taoCor63DecayGamma]
  simpa [taoCor63PrefixError, taoCor63YoungFlexibleK, hlog34, mul_add,
    mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg] using hgeneric

theorem taoCor63ClearedOffsetSum_lt_of_young_flexible_decay_final
    {CA c : ℝ} {n l : ℕ} {as : List ℕ+}
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as)
    (hlogn : 0 < Real.log (n : ℝ))
    (hc_pos : 0 < c)
    (hc_lt : c < taoCor63DecayGamma)
    (hfinal :
      (2 : ℝ) ^ ((l : ℝ) - 2) *
          (Real.exp (taoCor63YoungFlexibleK CA n c) *
            (1 - Real.exp (-c))⁻¹) <
        (3 ^ n : ℝ)) :
    taoCor63ClearedOffsetSum l as < 3 ^ n := by
  exact taoCor63ClearedOffsetSum_lt_of_exp_decay_log_bound
    (CA := CA) (K := taoCor63YoungFlexibleK CA n c)
    (c := c) (n := n) (l := l) (as := as)
    hweight htyp hc_pos
    (fun idx hidx =>
      taoCor63PrefixError_log_bound_young_flexible
        (CA := CA) (c := c) (n := n) (idx := idx) hlogn hc_lt)
    hfinal

theorem taoCor63DecayGamma_quarter_pos :
    0 < taoCor63DecayGamma / 4 := by
  nlinarith [taoCor63DecayGamma_pos]

theorem taoCor63DecayGamma_quarter_lt :
    taoCor63DecayGamma / 4 < taoCor63DecayGamma := by
  nlinarith [taoCor63DecayGamma_pos]

theorem taoCor63_log_two_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num : (1 : ℝ) < 2)

theorem taoCor63_three_pow_eq_exp_log (n : ℕ) :
    (3 ^ n : ℝ) = Real.exp ((n : ℝ) * Real.log 3) := by
  calc
    (3 ^ n : ℝ) = (3 : ℝ) ^ ((n : ℝ)) := by
      exact (Real.rpow_natCast (3 : ℝ) n).symm
    _ = Real.exp (Real.log 3 * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ = Real.exp ((n : ℝ) * Real.log 3) := by
      ring_nf

theorem taoCor63_lrange_log_two_mul_sub_two_le
    {CA : ℝ} {n l : ℕ}
    (hrange : taoCor63StarLRange CA n l) :
    Real.log 2 * ((l : ℝ) - 2) ≤
      (n : ℝ) * Real.log 3 -
        CA ^ 2 * Real.log (n : ℝ) * Real.log 2 +
        2 * CA * Real.log (n : ℝ) * Real.log 2 -
        2 * Real.log 2 := by
  have hle := hrange.2
  have hmul :
      (l : ℝ) * Real.log 2 ≤
        (taoCor63StarQ CA n + 2 * CA * Real.log (n : ℝ)) *
          Real.log 2 :=
    mul_le_mul_of_nonneg_right hle (le_of_lt taoCor63_log_two_pos)
  have hrewrite :
      (taoCor63StarQ CA n + 2 * CA * Real.log (n : ℝ)) *
          Real.log 2 =
        (n : ℝ) * Real.log 3 -
          CA ^ 2 * Real.log (n : ℝ) * Real.log 2 +
          2 * CA * Real.log (n : ℝ) * Real.log 2 := by
    rw [taoCor63StarQ]
    field_simp [ne_of_gt taoCor63_log_two_pos]
  have hmul' :
      (l : ℝ) * Real.log 2 ≤
        (n : ℝ) * Real.log 3 -
          CA ^ 2 * Real.log (n : ℝ) * Real.log 2 +
          2 * CA * Real.log (n : ℝ) * Real.log 2 := by
    simpa [hrewrite] using hmul
  nlinarith

theorem taoCor63_final_product_lt_of_exponent_lt
    {K D c : ℝ} {n l : ℕ}
    (hconst : (1 - Real.exp (-c))⁻¹ ≤ Real.exp D)
    (hexp :
      Real.log 2 * ((l : ℝ) - 2) + K + D <
        (n : ℝ) * Real.log 3) :
    (2 : ℝ) ^ ((l : ℝ) - 2) *
        (Real.exp K * (1 - Real.exp (-c))⁻¹) <
      (3 ^ n : ℝ) := by
  have hpow :
      (2 : ℝ) ^ ((l : ℝ) - 2) =
        Real.exp (Real.log 2 * ((l : ℝ) - 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hinner :
      Real.exp K * (1 - Real.exp (-c))⁻¹ ≤
        Real.exp K * Real.exp D :=
    mul_le_mul_of_nonneg_left hconst (le_of_lt (Real.exp_pos K))
  have hprod :
      (2 : ℝ) ^ ((l : ℝ) - 2) *
          (Real.exp K * (1 - Real.exp (-c))⁻¹) ≤
        Real.exp (Real.log 2 * ((l : ℝ) - 2) + K + D) := by
    calc
      (2 : ℝ) ^ ((l : ℝ) - 2) *
          (Real.exp K * (1 - Real.exp (-c))⁻¹)
          = Real.exp (Real.log 2 * ((l : ℝ) - 2)) *
              (Real.exp K * (1 - Real.exp (-c))⁻¹) := by
            rw [hpow]
      _ ≤ Real.exp (Real.log 2 * ((l : ℝ) - 2)) *
            (Real.exp K * Real.exp D) := by
            exact mul_le_mul_of_nonneg_left hinner
              (le_of_lt (Real.exp_pos _))
      _ = Real.exp (Real.log 2 * ((l : ℝ) - 2) + K + D) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
  have htarget :
      Real.exp (Real.log 2 * ((l : ℝ) - 2) + K + D) <
        (3 ^ n : ℝ) := by
    rw [taoCor63_three_pow_eq_exp_log n]
    exact Real.exp_lt_exp.mpr hexp
  exact lt_of_le_of_lt hprod htarget

theorem taoCor63_final_product_lt_of_lrange_margin
    {CA K D c : ℝ} {n l : ℕ}
    (hrange : taoCor63StarLRange CA n l)
    (hconst : (1 - Real.exp (-c))⁻¹ ≤ Real.exp D)
    (hmargin :
      -CA ^ 2 * Real.log (n : ℝ) * Real.log 2 +
          2 * CA * Real.log (n : ℝ) * Real.log 2 -
          2 * Real.log 2 + K + D < 0) :
    (2 : ℝ) ^ ((l : ℝ) - 2) *
        (Real.exp K * (1 - Real.exp (-c))⁻¹) <
      (3 ^ n : ℝ) := by
  have hl :=
    taoCor63_lrange_log_two_mul_sub_two_le
      (CA := CA) (n := n) (l := l) hrange
  have hexp :
      Real.log 2 * ((l : ℝ) - 2) + K + D <
        (n : ℝ) * Real.log 3 := by
    nlinarith
  exact taoCor63_final_product_lt_of_exponent_lt
    (K := K) (D := D) (c := c) (n := n) (l := l) hconst hexp

theorem taoCor63ClearedOffsetSum_lt_of_young_flexible_lrange_margin
    {CA c D : ℝ} {n l : ℕ} {as : List ℕ+}
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as)
    (hlogn : 0 < Real.log (n : ℝ))
    (hc_pos : 0 < c)
    (hc_lt : c < taoCor63DecayGamma)
    (hrange : taoCor63StarLRange CA n l)
    (hconst : (1 - Real.exp (-c))⁻¹ ≤ Real.exp D)
    (hmargin :
      -CA ^ 2 * Real.log (n : ℝ) * Real.log 2 +
          2 * CA * Real.log (n : ℝ) * Real.log 2 -
          2 * Real.log 2 +
          taoCor63YoungFlexibleK CA n c + D < 0) :
    taoCor63ClearedOffsetSum l as < 3 ^ n := by
  exact taoCor63ClearedOffsetSum_lt_of_young_flexible_decay_final
    (CA := CA) (c := c) (n := n) (l := l) (as := as)
    hweight htyp hlogn hc_pos hc_lt
    (taoCor63_final_product_lt_of_lrange_margin
      (CA := CA) (K := taoCor63YoungFlexibleK CA n c) (D := D)
      (c := c) (n := n) (l := l) hrange hconst hmargin)

noncomputable def taoCor63YoungQuarterCoeff (CA : ℝ) : ℝ :=
  CA ^ 2 *
      (-Real.log 2 + (Real.log 2) ^ 2 / (3 * taoCor63DecayGamma)) +
    3 * Real.log 2 * CA

noncomputable def taoCor63YoungQuarterConst (D : ℝ) : ℝ :=
  -2 * Real.log 2 + (3 / 4) * taoCor63DecayGamma + D

theorem taoCor63_young_quarter_margin_eq
    (CA D : ℝ) (n : ℕ) :
    -CA ^ 2 * Real.log (n : ℝ) * Real.log 2 +
        2 * CA * Real.log (n : ℝ) * Real.log 2 -
        2 * Real.log 2 +
        taoCor63YoungFlexibleK CA n (taoCor63DecayGamma / 4) + D =
      Real.log (n : ℝ) * taoCor63YoungQuarterCoeff CA +
        taoCor63YoungQuarterConst D := by
  have hgamma : taoCor63DecayGamma ≠ 0 :=
    ne_of_gt taoCor63DecayGamma_pos
  unfold taoCor63YoungFlexibleK taoCor63YoungQuarterCoeff
    taoCor63YoungQuarterConst
  field_simp [hgamma]
  ring

theorem taoCor63_young_quarter_margin_lt_of_coeff_neg
    {CA D : ℝ} {n : ℕ}
    (hcoeff : taoCor63YoungQuarterCoeff CA < 0)
    (hlog :
      Real.log (n : ℝ) >
        taoCor63YoungQuarterConst D / (-taoCor63YoungQuarterCoeff CA)) :
    -CA ^ 2 * Real.log (n : ℝ) * Real.log 2 +
        2 * CA * Real.log (n : ℝ) * Real.log 2 -
        2 * Real.log 2 +
        taoCor63YoungFlexibleK CA n (taoCor63DecayGamma / 4) + D < 0 := by
  have hden_pos : 0 < -taoCor63YoungQuarterCoeff CA := by
    linarith
  have hmul :
      taoCor63YoungQuarterConst D <
        Real.log (n : ℝ) * (-taoCor63YoungQuarterCoeff CA) := by
    have hmul' :=
      (div_lt_iff₀ hden_pos).mp hlog
    nlinarith
  rw [taoCor63_young_quarter_margin_eq]
  nlinarith

theorem taoCor63ClearedOffsetSum_lt_of_young_quarter_lrange_log_bound
    {CA D : ℝ} {n l : ℕ} {as : List ℕ+}
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as)
    (hlogn : 0 < Real.log (n : ℝ))
    (hrange : taoCor63StarLRange CA n l)
    (hconst :
      (1 - Real.exp (-(taoCor63DecayGamma / 4)))⁻¹ ≤ Real.exp D)
    (hcoeff : taoCor63YoungQuarterCoeff CA < 0)
    (hlog :
      Real.log (n : ℝ) >
        taoCor63YoungQuarterConst D / (-taoCor63YoungQuarterCoeff CA)) :
    taoCor63ClearedOffsetSum l as < 3 ^ n := by
  exact
    taoCor63ClearedOffsetSum_lt_of_young_flexible_lrange_margin
      (CA := CA) (c := taoCor63DecayGamma / 4) (D := D)
      (n := n) (l := l) (as := as)
      hweight htyp hlogn taoCor63DecayGamma_quarter_pos
      taoCor63DecayGamma_quarter_lt hrange hconst
      (taoCor63_young_quarter_margin_lt_of_coeff_neg
        (CA := CA) (D := D) (n := n) hcoeff hlog)

theorem taoCor63DecayGamma_eq_log_four_thirds :
    taoCor63DecayGamma = Real.log (4 / 3 : ℝ) := by
  have hpos : (0 : ℝ) < 3 / 4 := by norm_num
  have hinv :
      Real.log ((3 / 4 : ℝ)⁻¹) = -Real.log (3 / 4 : ℝ) := by
    rw [Real.log_inv]
  have hval : ((3 / 4 : ℝ)⁻¹) = 4 / 3 := by norm_num
  rw [taoCor63DecayGamma, ← hinv, hval]

theorem taoCor63DecayGamma_gt_two_sevenths :
    (2 / 7 : ℝ) < taoCor63DecayGamma := by
  rw [taoCor63DecayGamma_eq_log_four_thirds]
  have h :=
    Real.lt_log_one_add_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)
  norm_num at h
  simpa [show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num] using h

theorem taoCor63_log_two_gt_693_div_1000 :
    (693 / 1000 : ℝ) < Real.log 2 := by
  exact (by norm_num : (693 / 1000 : ℝ) < 0.6931471803).trans
    Real.log_two_gt_d9

theorem taoCor63_log_two_lt_347_div_500 :
    Real.log 2 < (347 / 500 : ℝ) := by
  exact Real.log_two_lt_d9.trans
    (by norm_num : (0.6931471808 : ℝ) < 347 / 500)

theorem taoCor63_young_quarter_quadratic_coeff_lt :
    -Real.log 2 + (Real.log 2) ^ 2 / (3 * taoCor63DecayGamma) <
      -(196637 / 1500000 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := taoCor63_log_two_pos
  have hlog2_lt : Real.log 2 < (347 / 500 : ℝ) :=
    taoCor63_log_two_lt_347_div_500
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 :=
    taoCor63_log_two_gt_693_div_1000
  have hgamma_gt : (2 / 7 : ℝ) < taoCor63DecayGamma :=
    taoCor63DecayGamma_gt_two_sevenths
  have hden_pos : 0 < 3 * taoCor63DecayGamma := by
    nlinarith
  have hsq :
      (Real.log 2) ^ 2 < (347 / 500 : ℝ) ^ 2 := by
    nlinarith
  have hdiv :
      (Real.log 2) ^ 2 / (3 * taoCor63DecayGamma) <
        (842863 / 1500000 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]
    have hden_lower : (6 / 7 : ℝ) < 3 * taoCor63DecayGamma := by
      nlinarith
    have hscale_pos : (0 : ℝ) < 842863 / 1500000 := by norm_num
    have hscale :
        (347 / 500 : ℝ) ^ 2 =
          (842863 / 1500000 : ℝ) * (6 / 7) := by
      norm_num
    nlinarith
  nlinarith

theorem taoCor63YoungQuarterCoeff_neg_of_ge_seventeen
    {CA : ℝ} (hCA : 17 ≤ CA) :
    taoCor63YoungQuarterCoeff CA < 0 := by
  have hCA_pos : 0 < CA := by
    nlinarith
  have hCA_sq_pos : 0 < CA ^ 2 := by
    nlinarith
  have hq :
      -Real.log 2 + (Real.log 2) ^ 2 / (3 * taoCor63DecayGamma) <
        -(196637 / 1500000 : ℝ) :=
    taoCor63_young_quarter_quadratic_coeff_lt
  have hqmul :
      CA ^ 2 *
          (-Real.log 2 + (Real.log 2) ^ 2 /
            (3 * taoCor63DecayGamma)) <
        CA ^ 2 * (-(196637 / 1500000 : ℝ)) :=
    mul_lt_mul_of_pos_left hq hCA_sq_pos
  have hlog2mul :
      3 * Real.log 2 * CA <
        3 * (347 / 500 : ℝ) * CA := by
    have hleft :
        (3 * CA) * Real.log 2 <
          (3 * CA) * (347 / 500 : ℝ) :=
      mul_lt_mul_of_pos_left taoCor63_log_two_lt_347_div_500
        (by nlinarith)
    nlinarith
  have hsum :
      CA ^ 2 *
          (-Real.log 2 + (Real.log 2) ^ 2 /
            (3 * taoCor63DecayGamma)) +
        3 * Real.log 2 * CA <
      CA ^ 2 * (-(196637 / 1500000 : ℝ)) +
        3 * (347 / 500 : ℝ) * CA := add_lt_add hqmul hlog2mul
  have hquad : 17 * CA ≤ CA ^ 2 := by
    nlinarith
  have hrhs_neg :
      CA ^ 2 * (-(196637 / 1500000 : ℝ)) +
        3 * (347 / 500 : ℝ) * CA < 0 := by
    nlinarith
  unfold taoCor63YoungQuarterCoeff
  nlinarith

theorem taoCor63ClearedOffsetSum_lt_of_young_quarter_lrange_log_bound_CA17
    {CA D : ℝ} {n l : ℕ} {as : List ℕ+}
    (hCA : 17 ≤ CA)
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as)
    (hlogn : 0 < Real.log (n : ℝ))
    (hrange : taoCor63StarLRange CA n l)
    (hconst :
      (1 - Real.exp (-(taoCor63DecayGamma / 4)))⁻¹ ≤ Real.exp D)
    (hlog :
      Real.log (n : ℝ) >
        taoCor63YoungQuarterConst D / (-taoCor63YoungQuarterCoeff CA)) :
    taoCor63ClearedOffsetSum l as < 3 ^ n := by
  exact
    taoCor63ClearedOffsetSum_lt_of_young_quarter_lrange_log_bound
      (CA := CA) (D := D) (n := n) (l := l) (as := as)
      hweight htyp hlogn hrange hconst
      (taoCor63YoungQuarterCoeff_neg_of_ge_seventeen hCA)
      hlog

theorem taoCor63_exp_neg_one_fourteenth_le_fifteen_sixteen :
    Real.exp (-(1 / 14 : ℝ)) ≤ (15 / 16 : ℝ) := by
  have hlog :
      Real.log (16 / 15 : ℝ) ≤ (1 / 14 : ℝ) := by
    have h :=
      Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 16 / 15 by norm_num)
    nlinarith
  have hexp :
      (16 / 15 : ℝ) ≤ Real.exp (1 / 14 : ℝ) :=
    (Real.log_le_iff_le_exp
      (show (0 : ℝ) < 16 / 15 by norm_num)).mp hlog
  have hinv :
      (Real.exp (1 / 14 : ℝ))⁻¹ ≤ ((16 / 15 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (show (0 : ℝ) < 16 / 15 by norm_num)).mpr
      hexp
  simpa [Real.exp_neg] using hinv

theorem taoCor63_exp_neg_quarter_gamma_lt_fifteen_sixteen :
    Real.exp (-(taoCor63DecayGamma / 4)) < (15 / 16 : ℝ) := by
  have hgamma :
      (2 / 7 : ℝ) < taoCor63DecayGamma :=
    taoCor63DecayGamma_gt_two_sevenths
  have hexp :
      Real.exp (-(taoCor63DecayGamma / 4)) <
        Real.exp (-(1 / 14 : ℝ)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  exact lt_of_lt_of_le hexp
    taoCor63_exp_neg_one_fourteenth_le_fifteen_sixteen

theorem taoCor63_quarter_geometric_prefactor_le_sixteen :
    (1 - Real.exp (-(taoCor63DecayGamma / 4)))⁻¹ ≤ (16 : ℝ) := by
  have hexp :
      Real.exp (-(taoCor63DecayGamma / 4)) < (15 / 16 : ℝ) :=
    taoCor63_exp_neg_quarter_gamma_lt_fifteen_sixteen
  have hbase_pos :
      0 < 1 - Real.exp (-(taoCor63DecayGamma / 4)) := by
    nlinarith
  rw [inv_le_comm₀ hbase_pos (by norm_num : (0 : ℝ) < 16)]
  nlinarith

theorem taoCor63_sixteen_le_exp_sixteen :
    (16 : ℝ) ≤ Real.exp 16 := by
  have h15 : (16 : ℝ) ≤ Real.exp 15 := by
    have hadd := Real.add_one_le_exp (15 : ℝ)
    norm_num at hadd
    exact hadd
  exact h15.trans (Real.exp_le_exp.mpr (by norm_num : (15 : ℝ) ≤ 16))

theorem taoCor63_quarter_geometric_prefactor_le_exp_sixteen :
    (1 - Real.exp (-(taoCor63DecayGamma / 4)))⁻¹ ≤ Real.exp 16 :=
  taoCor63_quarter_geometric_prefactor_le_sixteen.trans
    taoCor63_sixteen_le_exp_sixteen

theorem taoCor63ClearedOffsetSum_lt_of_young_quarter_lrange_log_bound_CA17_D16
    {CA : ℝ} {n l : ℕ} {as : List ℕ+}
    (hCA : 17 ≤ CA)
    (hweight : taoTupleWeight as = l)
    (htyp : taoCor63StarInclusiveTypical CA n as)
    (hlogn : 0 < Real.log (n : ℝ))
    (hrange : taoCor63StarLRange CA n l)
    (hlog :
      Real.log (n : ℝ) >
        taoCor63YoungQuarterConst 16 / (-taoCor63YoungQuarterCoeff CA)) :
    taoCor63ClearedOffsetSum l as < 3 ^ n := by
  exact
    taoCor63ClearedOffsetSum_lt_of_young_quarter_lrange_log_bound_CA17
      (CA := CA) (D := 16) (n := n) (l := l) (as := as)
      hCA hweight htyp hlogn hrange
      taoCor63_quarter_geometric_prefactor_le_exp_sixteen
      hlog

theorem taoCor63ClearedOffsetSumFrom_eq_pow_mul_offset_reverse
    (l idx pref : ℕ) :
    ∀ as : List ℕ+, pref + taoTupleWeight as ≤ l →
      (taoCor63ClearedOffsetSumFrom l idx pref as : ℚ) =
        (3 : ℚ) ^ idx * (2 : ℚ) ^ (l - pref) * taoOffsetList as.reverse
  | [], _hbound => by
      simp [taoCor63ClearedOffsetSumFrom, taoOffsetList]
  | a :: as, hbound => by
      have htail : pref + (a : ℕ) + taoTupleWeight as ≤ l := by
        simpa [taoTupleWeight, Nat.add_assoc] using hbound
      have hprefa : pref + (a : ℕ) ≤ l := by
        omega
      have hsub : l - pref = l - (pref + (a : ℕ)) + (a : ℕ) := by
        omega
      rw [taoCor63ClearedOffsetSumFrom]
      rw [Nat.cast_add]
      push_cast
      rw [taoCor63ClearedOffsetSumFrom_eq_pow_mul_offset_reverse l (idx + 1)
        (pref + (a : ℕ)) as htail]
      rw [taoOffsetList_reverse_cons]
      rw [hsub, pow_add]
      field_simp [pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)]
      ring_nf

theorem taoCor63ClearedOffsetSum_eq_pow_mul_offset_reverse
    {l : ℕ} {as : List ℕ+} (hweight : taoTupleWeight as = l) :
    (taoCor63ClearedOffsetSum l as : ℚ) =
      (2 : ℚ) ^ l * taoOffsetList as.reverse := by
  unfold taoCor63ClearedOffsetSum
  rw [taoCor63ClearedOffsetSumFrom_eq_pow_mul_offset_reverse l 0 0 as]
  · simp
  · omega

theorem taoLemma62_offset_injective_reverse {as bs : List ℕ+}
    (hlen : as.length = bs.length)
    (h : taoOffsetList as.reverse = taoOffsetList bs.reverse) :
    as = bs := by
  have hlenr : as.reverse.length = bs.reverse.length := by
    simpa using hlen
  have hrev : as.reverse = bs.reverse :=
    taoLemma62_offset_injective hlenr h
  exact List.reverse_injective hrev

theorem taoNatModEq_eq_of_lt {m a b : ℕ}
    (hmod : Nat.ModEq m a b) (ha : a < m) (hb : b < m) :
    a = b := by
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod

theorem taoCor63Star_eq_of_clearedOffset_eq
    {l : ℕ} {as bs : List ℕ+}
    (hlen : as.length = bs.length)
    (has :
      (taoCor63ClearedOffsetSum l as : ℚ) =
        (2 : ℚ) ^ l * taoOffsetList as.reverse)
    (hbs :
      (taoCor63ClearedOffsetSum l bs : ℚ) =
        (2 : ℚ) ^ l * taoOffsetList bs.reverse)
    (hsum : taoCor63ClearedOffsetSum l as = taoCor63ClearedOffsetSum l bs) :
    as = bs := by
  have hcast :
      (taoCor63ClearedOffsetSum l as : ℚ) =
        (taoCor63ClearedOffsetSum l bs : ℚ) := by
    exact_mod_cast hsum
  have hmul :
      (2 : ℚ) ^ l * taoOffsetList as.reverse =
        (2 : ℚ) ^ l * taoOffsetList bs.reverse := by
    rw [← has, ← hbs]
    exact hcast
  have hpow : (2 : ℚ) ^ l ≠ 0 :=
    pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)
  exact taoLemma62_offset_injective_reverse hlen
    (mul_left_cancel₀ hpow hmul)

theorem taoCor63Star_eq_of_modEq_small_and_clearedOffset
    {n l : ℕ} {as bs : List ℕ+}
    (hlen : as.length = bs.length)
    (has :
      (taoCor63ClearedOffsetSum l as : ℚ) =
        (2 : ℚ) ^ l * taoOffsetList as.reverse)
    (hbs :
      (taoCor63ClearedOffsetSum l bs : ℚ) =
        (2 : ℚ) ^ l * taoOffsetList bs.reverse)
    (hmod : Nat.ModEq (3 ^ n)
      (taoCor63ClearedOffsetSum l as)
      (taoCor63ClearedOffsetSum l bs))
    (has_lt : taoCor63ClearedOffsetSum l as < 3 ^ n)
    (hbs_lt : taoCor63ClearedOffsetSum l bs < 3 ^ n) :
    as = bs := by
  exact taoCor63Star_eq_of_clearedOffset_eq hlen has hbs
    (taoNatModEq_eq_of_lt hmod has_lt hbs_lt)

theorem taoCor63Star_eq_of_modEq_small
    {n l : ℕ} {as bs : List ℕ+}
    (hlen : as.length = bs.length)
    (has_weight : taoTupleWeight as = l)
    (hbs_weight : taoTupleWeight bs = l)
    (hmod : Nat.ModEq (3 ^ n)
      (taoCor63ClearedOffsetSum l as)
      (taoCor63ClearedOffsetSum l bs))
    (has_lt : taoCor63ClearedOffsetSum l as < 3 ^ n)
    (hbs_lt : taoCor63ClearedOffsetSum l bs < 3 ^ n) :
    as = bs := by
  exact taoCor63Star_eq_of_modEq_small_and_clearedOffset
    hlen
    (taoCor63ClearedOffsetSum_eq_pow_mul_offset_reverse has_weight)
    (taoCor63ClearedOffsetSum_eq_pow_mul_offset_reverse hbs_weight)
    hmod has_lt hbs_lt

def taoCor63ClearedOffsetZMod (n l : ℕ) (as : List ℕ+) : ZMod (3 ^ n) :=
  taoCor63ClearedOffsetSum l as

theorem taoNatModEq_of_zmod_natCast_eq {m a b : ℕ}
    (h : (a : ZMod m) = (b : ZMod m)) :
    Nat.ModEq m a b := by
  exact (ZMod.natCast_eq_natCast_iff a b m).mp h

theorem taoCor63NatModEq_of_clearedOffsetZMod_eq
    {n l : ℕ} {as bs : List ℕ+}
    (h : taoCor63ClearedOffsetZMod n l as =
      taoCor63ClearedOffsetZMod n l bs) :
    Nat.ModEq (3 ^ n)
      (taoCor63ClearedOffsetSum l as)
      (taoCor63ClearedOffsetSum l bs) := by
  exact taoNatModEq_of_zmod_natCast_eq
    (m := 3 ^ n)
    (a := taoCor63ClearedOffsetSum l as)
    (b := taoCor63ClearedOffsetSum l bs)
    (by simpa [taoCor63ClearedOffsetZMod] using h)

theorem taoCor63Star_eq_of_zmod_eq_small
    {n l : ℕ} {as bs : List ℕ+}
    (hlen : as.length = bs.length)
    (has_weight : taoTupleWeight as = l)
    (hbs_weight : taoTupleWeight bs = l)
    (hzmod : taoCor63ClearedOffsetZMod n l as =
      taoCor63ClearedOffsetZMod n l bs)
    (has_lt : taoCor63ClearedOffsetSum l as < 3 ^ n)
    (hbs_lt : taoCor63ClearedOffsetSum l bs < 3 ^ n) :
    as = bs := by
  exact taoCor63Star_eq_of_modEq_small
    hlen has_weight hbs_weight
    (taoCor63NatModEq_of_clearedOffsetZMod_eq hzmod)
    has_lt hbs_lt

noncomputable def taoCor63TwoUnit (n : ℕ) : (ZMod (3 ^ n))ˣ :=
  ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right n (by decide : Nat.Coprime 2 3))

noncomputable def taoCor63TwoPowUnit (n l : ℕ) : (ZMod (3 ^ n))ˣ :=
  (taoCor63TwoUnit n) ^ l

theorem taoCor63TwoUnit_coe (n : ℕ) :
    (taoCor63TwoUnit n : ZMod (3 ^ n)) = 2 := by
  simp [taoCor63TwoUnit]

theorem taoCor63TwoPowUnit_coe (n l : ℕ) :
    (taoCor63TwoPowUnit n l : ZMod (3 ^ n)) = (2 : ZMod (3 ^ n)) ^ l := by
  simp [taoCor63TwoPowUnit, taoCor63TwoUnit_coe]

noncomputable def taoCor63SourceOffsetZMod
    (n l : ℕ) (as : List ℕ+) : ZMod (3 ^ n) :=
  ((taoCor63TwoPowUnit n l)⁻¹ : (ZMod (3 ^ n))ˣ) *
    taoCor63ClearedOffsetZMod n l as

theorem taoCor63TwoPow_mul_sourceOffsetZMod
    (n l : ℕ) (as : List ℕ+) :
    (taoCor63TwoPowUnit n l : ZMod (3 ^ n)) *
      taoCor63SourceOffsetZMod n l as =
    taoCor63ClearedOffsetZMod n l as := by
  simp [taoCor63SourceOffsetZMod]

theorem taoCor63ClearedOffsetZMod_eq_of_sourceOffsetZMod_eq
    {n l : ℕ} {as bs : List ℕ+}
    (h : taoCor63SourceOffsetZMod n l as =
      taoCor63SourceOffsetZMod n l bs) :
    taoCor63ClearedOffsetZMod n l as =
      taoCor63ClearedOffsetZMod n l bs := by
  calc
    taoCor63ClearedOffsetZMod n l as =
        (taoCor63TwoPowUnit n l : ZMod (3 ^ n)) *
          taoCor63SourceOffsetZMod n l as := by
          rw [taoCor63TwoPow_mul_sourceOffsetZMod]
    _ = (taoCor63TwoPowUnit n l : ZMod (3 ^ n)) *
          taoCor63SourceOffsetZMod n l bs := by
          rw [h]
    _ = taoCor63ClearedOffsetZMod n l bs := by
          rw [taoCor63TwoPow_mul_sourceOffsetZMod]

theorem taoCor63Star_eq_of_sourceOffsetZMod_eq_small
    {n l : ℕ} {as bs : List ℕ+}
    (hlen : as.length = bs.length)
    (has_weight : taoTupleWeight as = l)
    (hbs_weight : taoTupleWeight bs = l)
    (hsource : taoCor63SourceOffsetZMod n l as =
      taoCor63SourceOffsetZMod n l bs)
    (has_lt : taoCor63ClearedOffsetSum l as < 3 ^ n)
    (hbs_lt : taoCor63ClearedOffsetSum l bs < 3 ^ n) :
    as = bs := by
  exact taoCor63Star_eq_of_zmod_eq_small
    hlen has_weight hbs_weight
    (taoCor63ClearedOffsetZMod_eq_of_sourceOffsetZMod_eq hsource)
    has_lt hbs_lt

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.ConductorFrequency
section
namespace Erdos1135

namespace Tao

noncomputable section

def zmodThreePowMultiple (T q : ℕ) (omega : ZMod (3 ^ T)) : Prop :=
  ∃ eta : ZMod (3 ^ T),
    omega = (3 : ZMod (3 ^ T)) ^ q * eta

theorem zmodThreePowMultiple_iff_dvd_val
    {T q : ℕ} (hq : q ≤ T) (omega : ZMod (3 ^ T)) :
    zmodThreePowMultiple T q omega ↔ 3 ^ q ∣ omega.val := by
  constructor
  · rintro ⟨eta, homega⟩
    have hcast :
        (omega.val : ZMod (3 ^ T)) =
          ((3 ^ q * eta.val : ℕ) : ZMod (3 ^ T)) := by
      calc
        (omega.val : ZMod (3 ^ T)) = omega := ZMod.natCast_zmod_val omega
        _ = (3 : ZMod (3 ^ T)) ^ q * eta := homega
        _ = (3 : ZMod (3 ^ T)) ^ q *
            (eta.val : ZMod (3 ^ T)) := by
              rw [ZMod.natCast_zmod_val]
        _ = ((3 ^ q * eta.val : ℕ) : ZMod (3 ^ T)) := by
              simp only [Nat.cast_mul, Nat.cast_pow]
              norm_num
    have hmod : omega.val ≡ 3 ^ q * eta.val [MOD 3 ^ T] :=
      (ZMod.natCast_eq_natCast_iff
        omega.val (3 ^ q * eta.val) (3 ^ T)).mp hcast
    exact (hmod.dvd_iff (Nat.pow_dvd_pow 3 hq)).mpr
      (dvd_mul_right (3 ^ q) eta.val)
  · rintro ⟨eta, heta⟩
    refine ⟨(eta : ZMod (3 ^ T)), ?_⟩
    rw [← ZMod.natCast_zmod_val omega, heta]
    push_cast
    rfl

theorem zmodThreePowMultiple_unit_mul_iff
    {T q : ℕ} (u : (ZMod (3 ^ T))ˣ) (omega : ZMod (3 ^ T)) :
    zmodThreePowMultiple T q ((u : ZMod (3 ^ T)) * omega) ↔
      zmodThreePowMultiple T q omega := by
  constructor
  · rintro ⟨eta, heta⟩
    refine ⟨(u⁻¹ : ZMod (3 ^ T)) * eta, ?_⟩
    calc
      omega = (u⁻¹ : ZMod (3 ^ T)) *
          ((u : ZMod (3 ^ T)) * omega) := by simp
      _ = (u⁻¹ : ZMod (3 ^ T)) *
          ((3 : ZMod (3 ^ T)) ^ q * eta) := by rw [heta]
      _ = (3 : ZMod (3 ^ T)) ^ q *
          ((u⁻¹ : ZMod (3 ^ T)) * eta) := by ring
  · rintro ⟨eta, heta⟩
    refine ⟨(u : ZMod (3 ^ T)) * eta, ?_⟩
    rw [heta]
    ring

theorem taoZModThreeProjection_eq_natCast_val
    {r T : ℕ} (h : r ≤ T) (omega : ZMod (3 ^ T)) :
    taoZModThreeProjection h omega =
      (omega.val : ZMod (3 ^ r)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val omega]
  exact taoZModThreeProjection_natCast h omega.val

theorem zmodThreePowMultiple_projection_iff
    {q r T : ℕ} (hqr : q ≤ r) (hrT : r ≤ T)
    (omega : ZMod (3 ^ T)) :
    zmodThreePowMultiple T q omega ↔
      zmodThreePowMultiple r q (taoZModThreeProjection hrT omega) := by
  rw [zmodThreePowMultiple_iff_dvd_val (hqr.trans hrT)]
  rw [zmodThreePowMultiple_iff_dvd_val hqr]
  have hcast :
      (omega.val : ZMod (3 ^ r)) =
        ((taoZModThreeProjection hrT omega).val : ZMod (3 ^ r)) := by
    rw [← taoZModThreeProjection_eq_natCast_val hrT omega]
    rw [ZMod.natCast_zmod_val]
  have hmod :
      omega.val ≡ (taoZModThreeProjection hrT omega).val [MOD 3 ^ r] :=
    (ZMod.natCast_eq_natCast_iff
      omega.val (taoZModThreeProjection hrT omega).val (3 ^ r)).mp hcast
  exact hmod.dvd_iff (Nat.pow_dvd_pow 3 hqr)

theorem zmodThreePrimitive_natCast_of_not_dvd
    {r eta : ℕ} (hr : 1 ≤ r) (heta : ¬3 ∣ eta) :
    zmodThreePrimitive r (eta : ZMod (3 ^ r)) := by
  intro hmultiple
  rcases hmultiple with ⟨zeta, hzeta⟩
  have hcast :
      (eta : ZMod (3 ^ r)) =
        ((3 * zeta.val : ℕ) : ZMod (3 ^ r)) := by
    calc
      (eta : ZMod (3 ^ r)) = 3 * zeta := hzeta
      _ = 3 * (zeta.val : ZMod (3 ^ r)) := by
            rw [ZMod.natCast_zmod_val]
      _ = ((3 * zeta.val : ℕ) : ZMod (3 ^ r)) := by
            simp only [Nat.cast_mul]
            norm_num
  have hmod : eta ≡ 3 * zeta.val [MOD 3 ^ r] :=
    (ZMod.natCast_eq_natCast_iff eta (3 * zeta.val) (3 ^ r)).mp hcast
  apply heta
  exact (hmod.dvd_iff (by
    refine ⟨3 ^ (r - 1), ?_⟩
    rw [← pow_succ']
    congr
    omega)).mpr (dvd_mul_right 3 zeta.val)

theorem syracPMFPrimitivePolynomialDecayAt.dft_three_pow_mul_natCast_le_of_add_eq
    {A : ℕ} {C : ℝ} (hdecay : syracPMFPrimitivePolynomialDecayAt A C)
    {r j T eta : ℕ} (hadd : r + j = T) (hr : 1 ≤ r)
    (heta : ¬3 ∣ eta) :
    ‖ZMod.dft (pmfComplexMass (syracPMF T))
        ((3 : ZMod (3 ^ T)) ^ j * eta)‖ ≤
      C / (r : ℝ) ^ A := by
  subst T
  apply hdecay.dft_three_pow_mul_le hr
  simpa using zmodThreePrimitive_natCast_of_not_dvd hr heta

theorem exists_three_pow_mul_not_dvd_of_not_pow_multiple
    {T q : ℕ} {omega : ZMod (3 ^ T)}
    (homega : ¬zmodThreePowMultiple T q omega) :
    ∃ j eta : ℕ,
      j < q ∧ ¬3 ∣ eta ∧
        omega = (3 : ZMod (3 ^ T)) ^ j * eta := by
  have homega_ne : omega ≠ 0 := by
    intro hz
    apply homega
    exact ⟨0, by simp [hz]⟩
  have hval_ne : omega.val ≠ 0 :=
    (ZMod.val_ne_zero omega).mpr homega_ne
  obtain ⟨j, eta, heta, hval⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hval_ne 3 (by omega)
  have homega_factor :
      omega = (3 : ZMod (3 ^ T)) ^ j * eta := by
    calc
      omega = (omega.val : ZMod (3 ^ T)) :=
        (ZMod.natCast_zmod_val omega).symm
      _ = ((3 ^ j * eta : ℕ) : ZMod (3 ^ T)) := by rw [hval]
      _ = (3 : ZMod (3 ^ T)) ^ j * eta := by
            simp only [Nat.cast_mul, Nat.cast_pow]
            norm_num
  have hj : j < q := by
    by_contra hj_not
    have hqj : q ≤ j := Nat.le_of_not_gt hj_not
    apply homega
    refine ⟨(3 : ZMod (3 ^ T)) ^ (j - q) * eta, ?_⟩
    calc
      omega = (3 : ZMod (3 ^ T)) ^ j * eta := homega_factor
      _ = ((3 : ZMod (3 ^ T)) ^ q *
          (3 : ZMod (3 ^ T)) ^ (j - q)) * eta := by
            rw [← pow_add, Nat.add_sub_of_le hqj]
      _ = (3 : ZMod (3 ^ T)) ^ q *
          ((3 : ZMod (3 ^ T)) ^ (j - q) * eta) := by ring
  exact ⟨j, eta, hj, heta, homega_factor⟩

noncomputable def taoSection6TailScaledFrequency
    {T n : ℕ} (hTn : T ≤ n) (l : ℕ) (xi : ZMod (3 ^ n)) :
    ZMod (3 ^ T) :=
  ((taoCor63TwoPowUnit T l)⁻¹ : ZMod (3 ^ T)) *
    taoZModThreeProjection hTn xi

theorem taoSection6TailScaledFrequency_not_pow_multiple
    {q T n l : ℕ} (hqT : q ≤ T) (hTn : T ≤ n)
    {xi : ZMod (3 ^ n)} (hxi : ¬zmodThreePowMultiple n q xi) :
    ¬zmodThreePowMultiple T q
      (taoSection6TailScaledFrequency hTn l xi) := by
  intro hscaled
  apply hxi
  apply (zmodThreePowMultiple_projection_iff hqT hTn xi).mpr
  apply
    (zmodThreePowMultiple_unit_mul_iff
      ((taoCor63TwoPowUnit T l)⁻¹) (taoZModThreeProjection hTn xi)).mp
  simpa [taoSection6TailScaledFrequency] using hscaled

theorem syracPMFPrimitivePolynomialDecayAt.tail_scaled_frequency_le
    {A : ℕ} {C : ℝ} (hdecay : syracPMFPrimitivePolynomialDecayAt A C)
    {n m k T l : ℕ}
    (htail : k + 1 + T = n) (hhead : k + 1 ≤ m)
    (hm : 9 * n ≤ 10 * m) (hk : 20 * k ≤ 17 * n)
    {xi : ZMod (3 ^ n)}
    (hxi : ¬zmodThreePowMultiple n (n - m) xi) :
    ∃ r j : ℕ,
      j < n - m ∧
      r + j = T ∧
      k + j + 1 + r = n ∧
      1 ≤ r ∧
      m - k ≤ r ∧
      n ≤ 20 * r ∧
      ‖ZMod.dft (pmfComplexMass (syracPMF T))
          (taoSection6TailScaledFrequency (by omega : T ≤ n) l xi)‖ ≤
        C / (r : ℝ) ^ A := by
  have hqT : n - m ≤ T := by omega
  have hTn : T ≤ n := by omega
  have hscaled :
      ¬zmodThreePowMultiple T (n - m)
        (taoSection6TailScaledFrequency hTn l xi) :=
    taoSection6TailScaledFrequency_not_pow_multiple hqT hTn hxi
  obtain ⟨j, eta, hj, heta, hfactor⟩ :=
    exists_three_pow_mul_not_dvd_of_not_pow_multiple hscaled
  have hjT : j < T := hj.trans_le hqT
  let r := T - j
  have hjr : j + r = T := by
    dsimp [r]
    omega
  have hbounds := taoSection6_conductor_index_bounds
    htail hjr hhead hj hm hk
  rcases hbounds with ⟨hrj, hr, hmkr, _hnmk, hnr⟩
  have hfull :=
    taoSection6_head_add_frequency_add_conductor_eq htail hjr
  have hdecayTail :
      ‖ZMod.dft (pmfComplexMass (syracPMF T))
          ((3 : ZMod (3 ^ T)) ^ j * eta)‖ ≤
        C / (r : ℝ) ^ A := by
    exact hdecay.dft_three_pow_mul_natCast_le_of_add_eq hrj hr heta
  have htailDecay :
      ‖ZMod.dft (pmfComplexMass (syracPMF T))
          (taoSection6TailScaledFrequency hTn l xi)‖ ≤
        C / (r : ℝ) ^ A := by
    rw [hfactor]
    exact hdecayTail
  exact ⟨r, j, hj, hrj, hfull, hr, hmkr, hnr, htailDecay⟩

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.FiberAverageDFT
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

def zmodPowFiberSubgroup (m n : ℕ) : AddSubgroup (ZMod (3 ^ n)) :=
  AddSubgroup.zmultiples ((3 ^ m : ℕ) : ZMod (3 ^ n))

theorem zmodPowFiberSubgroup_card {m n : ℕ} (hmn : m ≤ n) :
    Nat.card (zmodPowFiberSubgroup m n) = 3 ^ (n - m) := by
  rw [zmodPowFiberSubgroup, Nat.card_zmultiples]
  rw [ZMod.addOrderOf_coe (3 ^ m) (pow_ne_zero _ (by norm_num : 3 ≠ 0))]
  rw [Nat.gcd_eq_right_iff_dvd.mpr (pow_dvd_pow 3 hmn)]
  rw [show 3 ^ n = 3 ^ m * 3 ^ (n - m) by
    rw [← pow_add, Nat.add_sub_of_le hmn]]
  rw [Nat.mul_comm, Nat.mul_div_left]
  positivity

theorem zmodPowFiberAverageScale_mul_card {m n : ℕ} (hmn : m ≤ n) :
    zmodPowFiberAverageScale m n * (3 ^ (n - m) : ℝ) = 1 := by
  unfold zmodPowFiberAverageScale
  have hpow : 3 ^ n = 3 ^ m * 3 ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow]
  field_simp
  norm_cast

theorem zmodPowFiberSubgroup_eq_projection_ker
    {m n : ℕ} (hmn : m ≤ n) :
    zmodPowFiberSubgroup m n =
      (taoZModThreeProjection hmn).toAddMonoidHom.ker := by
  ext x
  constructor
  · intro hx
    rw [zmodPowFiberSubgroup, AddSubgroup.mem_zmultiples_iff] at hx
    rcases hx with ⟨k, hk⟩
    rw [AddMonoidHom.mem_ker, ← hk, map_zsmul]
    change k • taoZModThreeProjection hmn
      ((3 ^ m : ℕ) : ZMod (3 ^ n)) = 0
    rw [taoZModThreeProjection_natCast]
    simp
  · intro hx
    rw [AddMonoidHom.mem_ker] at hx
    change taoZModThreeProjection hmn x = 0 at hx
    rw [taoZModThreeProjection_eq_natCast_val hmn] at hx
    have hdvd : 3 ^ m ∣ x.val :=
      (ZMod.natCast_eq_zero_iff x.val (3 ^ m)).mp hx
    rcases hdvd with ⟨k, hk⟩
    rw [zmodPowFiberSubgroup, AddSubgroup.mem_zmultiples_iff]
    refine ⟨(k : ℤ), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hk]
    push_cast
    simp [mul_comm]

theorem zmodSameResidueModPow_iff_projection_eq
    {m n : ℕ} (hmn : m ≤ n) (x y : ZMod (3 ^ n)) :
    zmodSameResidueModPow m n x y ↔
      taoZModThreeProjection hmn x = taoZModThreeProjection hmn y := by
  rw [taoZModThreeProjection_eq_natCast_val hmn,
    taoZModThreeProjection_eq_natCast_val hmn]
  rw [ZMod.natCast_eq_natCast_iff]
  rfl

theorem zmodPowFiberSum_eq_sum_projection_ker
    {m n : ℕ} (hmn : m ≤ n) (c : ZMod (3 ^ n) → ℝ)
    (y : ZMod (3 ^ n)) :
    zmodPowFiberSum m n c y =
      ∑ h : (taoZModThreeProjection hmn).toAddMonoidHom.ker,
        c (y + h.1) := by
  classical
  let f := (taoZModThreeProjection hmn).toAddMonoidHom
  have hsame (x : ZMod (3 ^ n)) :
      zmodSameResidueModPow m n x y ↔ f x = f y := by
    exact zmodSameResidueModPow_iff_projection_eq hmn x y
  calc
    zmodPowFiberSum m n c y =
        ∑ x : f ⁻¹' {f y}, c x.1 := by
          rw [zmodPowFiberSum]
          simp_rw [hsame]
          rw [← Finset.sum_filter]
          apply Finset.sum_subtype
          simp
    _ = ∑ h : f.ker, c (y + h.1) := by
          apply Fintype.sum_equiv (f.fiberEquivKer y)
          intro x
          change c x.1 = c (y + (f.fiberEquivKer y x).1)
          rw [AddMonoidHom.fiberEquivKer_apply]
          simp

theorem zmodPowProjectionKer_card
    {m n : ℕ} (hmn : m ≤ n) :
    Nat.card ((taoZModThreeProjection hmn).toAddMonoidHom.ker) =
      3 ^ (n - m) := by
  rw [← zmodPowFiberSubgroup_eq_projection_ker hmn]
  exact zmodPowFiberSubgroup_card hmn

private noncomputable def zmodPowKernelAddChar
    {m n : ℕ} (hmn : m ≤ n) (xi : ZMod (3 ^ n)) :
    AddChar ((taoZModThreeProjection hmn).toAddMonoidHom.ker) ℂ :=
  ((ZMod.stdAddChar (N := 3 ^ n)).mulShift xi).compAddMonoidHom
    (taoZModThreeProjection hmn).toAddMonoidHom.ker.subtype

private theorem zmodPowKernelAddChar_eq_one_iff
    {m n : ℕ} (hmn : m ≤ n) (xi : ZMod (3 ^ n)) :
    zmodPowKernelAddChar hmn xi = 1 ↔
      ((3 ^ m : ℕ) : ZMod (3 ^ n)) * xi = 0 := by
  let f := (taoZModThreeProjection hmn).toAddMonoidHom
  let g : ZMod (3 ^ n) := ((3 ^ m : ℕ) : ZMod (3 ^ n))
  constructor
  · intro hchar
    have hg_mem : g ∈ f.ker := by
      rw [← zmodPowFiberSubgroup_eq_projection_ker hmn]
      exact AddSubgroup.mem_zmultiples g
    have hvalue := DFunLike.congr_fun hchar (⟨g, hg_mem⟩ : f.ker)
    have hvalue' : ZMod.stdAddChar (g * xi) = 1 := by
      simpa [zmodPowKernelAddChar, AddChar.mulShift_apply, mul_comm]
        using hvalue
    exact ((ZMod.isPrimitive_stdAddChar (3 ^ n)).zmod_char_eq_one_iff
      (3 ^ n) (g * xi)).mp hvalue'
  · intro hret
    rw [AddChar.eq_one_iff]
    intro h
    have hh_mem : h.1 ∈ zmodPowFiberSubgroup m n := by
      rw [zmodPowFiberSubgroup_eq_projection_ker hmn]
      exact h.2
    rw [zmodPowFiberSubgroup, AddSubgroup.mem_zmultiples_iff] at hh_mem
    rcases hh_mem with ⟨k, hk⟩
    simp only [zmodPowKernelAddChar, AddChar.compAddMonoidHom_apply,
      AddChar.mulShift_apply, mul_comm xi]
    change ZMod.stdAddChar (h.1 * xi) = 1
    rw [← hk]
    rw [zsmul_eq_mul, mul_assoc, hret, mul_zero]
    exact AddChar.map_zero_eq_one _

theorem sum_stdAddChar_projection_ker
    {m n : ℕ} (hmn : m ≤ n) (xi : ZMod (3 ^ n)) :
    (∑ h : (taoZModThreeProjection hmn).toAddMonoidHom.ker,
        ZMod.stdAddChar (h.1 * xi)) =
      if ((3 ^ m : ℕ) : ZMod (3 ^ n)) * xi = 0 then
        (Fintype.card
          ((taoZModThreeProjection hmn).toAddMonoidHom.ker) : ℂ)
      else 0 := by
  classical
  split_ifs with hret
  · simpa [zmodPowKernelAddChar, AddChar.mulShift_apply, mul_comm] using
      (AddChar.sum_eq_card_of_eq_one
        ((zmodPowKernelAddChar_eq_one_iff hmn xi).mpr hret))
  · simpa [zmodPowKernelAddChar, AddChar.mulShift_apply, mul_comm] using
      (AddChar.sum_eq_zero_of_ne_one
        (mt (zmodPowKernelAddChar_eq_one_iff hmn xi).mp hret))

private theorem fiber_kernel_shift
    {N : ℕ} [NeZero N] (x h xi : ZMod N) :
    taoForwardDFTKernel (x - h) xi =
      ZMod.stdAddChar (h * xi) * taoForwardDFTKernel x xi := by
  unfold taoForwardDFTKernel
  rw [show -((x - h) * xi) = h * xi + -(x * xi) by ring]
  exact AddChar.map_add_eq_mul _ _ _

private theorem fiber_inner_reindex
    {m n : ℕ} (hmn : m ≤ n) (c : ZMod (3 ^ n) → ℝ)
    (xi : ZMod (3 ^ n))
    (h : (taoZModThreeProjection hmn).toAddMonoidHom.ker) :
    (∑ y : ZMod (3 ^ n),
        taoForwardDFTKernel y xi * ((c (y + h.1) : ℝ) : ℂ)) =
      ZMod.stdAddChar (h.1 * xi) *
        ZMod.dft (fun x => ((c x : ℝ) : ℂ)) xi := by
  calc
    (∑ y : ZMod (3 ^ n),
        taoForwardDFTKernel y xi * ((c (y + h.1) : ℝ) : ℂ)) =
      ∑ x : ZMod (3 ^ n),
        taoForwardDFTKernel (x - h.1) xi * ((c x : ℝ) : ℂ) := by
          apply Fintype.sum_equiv (Equiv.addRight h.1)
          intro y
          simp
    _ = ∑ x : ZMod (3 ^ n),
        ZMod.stdAddChar (h.1 * xi) *
          (taoForwardDFTKernel x xi * ((c x : ℝ) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [fiber_kernel_shift]
          ring
    _ = ZMod.stdAddChar (h.1 * xi) *
        ZMod.dft (fun x => ((c x : ℝ) : ℂ)) xi := by
          rw [tao_dft_apply]
          simp only [smul_eq_mul]
          rw [Finset.mul_sum]

theorem dft_zmodPowFiberSum
    {m n : ℕ} (hmn : m ≤ n) (c : ZMod (3 ^ n) → ℝ)
    (xi : ZMod (3 ^ n)) :
    ZMod.dft (fun y => ((zmodPowFiberSum m n c y : ℝ) : ℂ)) xi =
      (∑ h : (taoZModThreeProjection hmn).toAddMonoidHom.ker,
          ZMod.stdAddChar (h.1 * xi)) *
        ZMod.dft (fun y => ((c y : ℝ) : ℂ)) xi := by
  rw [tao_dft_apply]
  simp only [smul_eq_mul]
  simp_rw [zmodPowFiberSum_eq_sum_projection_ker hmn]
  simp only [Complex.ofReal_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ h : (taoZModThreeProjection hmn).toAddMonoidHom.ker,
        ∑ y : ZMod (3 ^ n),
          taoForwardDFTKernel y xi * ((c (y + h.1) : ℝ) : ℂ)) =
      ∑ h : (taoZModThreeProjection hmn).toAddMonoidHom.ker,
        ZMod.stdAddChar (h.1 * xi) *
          ZMod.dft (fun y => ((c y : ℝ) : ℂ)) xi := by
            apply Finset.sum_congr rfl
            intro h _hh
            exact fiber_inner_reindex hmn c xi h
    _ = (∑ h : (taoZModThreeProjection hmn).toAddMonoidHom.ker,
          ZMod.stdAddChar (h.1 * xi)) *
        ZMod.dft (fun y => ((c y : ℝ) : ℂ)) xi := by
          rw [Finset.sum_mul]

theorem dft_zmodPowFiberAverage
    {m n : ℕ} (hmn : m ≤ n) (c : ZMod (3 ^ n) → ℝ)
    (xi : ZMod (3 ^ n)) :
    ZMod.dft
        (fun y => ((zmodPowFiberAverageScale m n *
          zmodPowFiberSum m n c y : ℝ) : ℂ)) xi =
      if ((3 ^ m : ℕ) : ZMod (3 ^ n)) * xi = 0 then
        ZMod.dft (fun y => ((c y : ℝ) : ℂ)) xi
      else 0 := by
  have hscale :
      ((zmodPowFiberAverageScale m n : ℝ) : ℂ) *
          ((3 ^ (n - m) : ℕ) : ℂ) = 1 := by
    exact_mod_cast zmodPowFiberAverageScale_mul_card hmn
  have hcard :
      Fintype.card
          ((taoZModThreeProjection hmn).toAddMonoidHom.ker) =
        3 ^ (n - m) := by
    rw [← Nat.card_eq_fintype_card]
    exact zmodPowProjectionKer_card hmn
  calc
    ZMod.dft
        (fun y => ((zmodPowFiberAverageScale m n *
          zmodPowFiberSum m n c y : ℝ) : ℂ)) xi =
      ((zmodPowFiberAverageScale m n : ℝ) : ℂ) *
        ZMod.dft
          (fun y => ((zmodPowFiberSum m n c y : ℝ) : ℂ)) xi := by
            rw [tao_dft_apply, tao_dft_apply]
            simp only [smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _hy
            ring
    _ = ((zmodPowFiberAverageScale m n : ℝ) : ℂ) *
        ((∑ h : (taoZModThreeProjection hmn).toAddMonoidHom.ker,
            ZMod.stdAddChar (h.1 * xi)) *
          ZMod.dft (fun y => ((c y : ℝ) : ℂ)) xi) := by
            rw [dft_zmodPowFiberSum hmn]
    _ = if ((3 ^ m : ℕ) : ZMod (3 ^ n)) * xi = 0 then
        ZMod.dft (fun y => ((c y : ℝ) : ℂ)) xi
      else 0 := by
        rw [sum_stdAddChar_projection_ker hmn, hcard]
        split_ifs with hret
        · rw [← mul_assoc, hscale, one_mul]
        · simp

theorem dft_zmodPowFiberDifference
    {m n : ℕ} (hmn : m ≤ n) (c : ZMod (3 ^ n) → ℝ)
    (xi : ZMod (3 ^ n)) :
    ZMod.dft
        (fun y => ((c y - zmodPowFiberAverageScale m n *
          zmodPowFiberSum m n c y : ℝ) : ℂ)) xi =
      if ((3 ^ m : ℕ) : ZMod (3 ^ n)) * xi = 0 then 0
      else ZMod.dft (fun y => ((c y : ℝ) : ℂ)) xi := by
  calc
    ZMod.dft
        (fun y => ((c y - zmodPowFiberAverageScale m n *
          zmodPowFiberSum m n c y : ℝ) : ℂ)) xi =
      ZMod.dft (fun y => ((c y : ℝ) : ℂ)) xi -
        ZMod.dft
          (fun y => ((zmodPowFiberAverageScale m n *
            zmodPowFiberSum m n c y : ℝ) : ℂ)) xi := by
              rw [tao_dft_apply, tao_dft_apply, tao_dft_apply]
              simp only [smul_eq_mul, Complex.ofReal_sub, mul_sub]
              rw [Finset.sum_sub_distrib]
    _ = if ((3 ^ m : ℕ) : ZMod (3 ^ n)) * xi = 0 then 0
        else ZMod.dft (fun y => ((c y : ℝ) : ℂ)) xi := by
          rw [dft_zmodPowFiberAverage hmn]
          split_ifs <;> simp

theorem zmodPowFiberFrequency_retained_iff
    {m n : ℕ} (hmn : m ≤ n) (xi : ZMod (3 ^ n)) :
    ((3 ^ m : ℕ) : ZMod (3 ^ n)) * xi = 0 ↔
      zmodThreePowMultiple n (n - m) xi := by
  rw [zmodThreePowMultiple_iff_dvd_val (Nat.sub_le n m)]
  conv_lhs =>
    rw [← ZMod.natCast_zmod_val xi]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have hpow : 3 ^ n = 3 ^ m * 3 ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  generalize xi.val = k
  rw [hpow, Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) m)]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.FiniteFourierConvolution
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoZModRawConvolution
    {N : ℕ} [NeZero N] {R : Type*} [CommSemiring R]
    (h tau : ZMod N → R) (x : ZMod N) : R :=
  ∑ y : ZMod N, h y * tau (x - y)

theorem taoZModRawConvolution_eq_zero_of_left
    {N : ℕ} [NeZero N] {R : Type*} [CommSemiring R]
    (h tau : ZMod N → R) (hzero : ∀ y, h y = 0)
    (x : ZMod N) :
    taoZModRawConvolution h tau x = 0 := by
  simp [taoZModRawConvolution, hzero]

theorem taoZModRawConvolution_ofReal
    {N : ℕ} [NeZero N] (h tau : ZMod N → ℝ) (x : ZMod N) :
    ((taoZModRawConvolution h tau x : ℝ) : ℂ) =
      taoZModRawConvolution
        (fun y => ((h y : ℝ) : ℂ))
        (fun y => ((tau y : ℝ) : ℂ)) x := by
  simp [taoZModRawConvolution]

private theorem rawConvolution_kernel_add
    {N : ℕ} [NeZero N] (x y xi : ZMod N) :
    taoForwardDFTKernel (x + y) xi =
      taoForwardDFTKernel x xi * taoForwardDFTKernel y xi := by
  unfold taoForwardDFTKernel
  rw [show -((x + y) * xi) = -(x * xi) + -(y * xi) by ring]
  exact AddChar.map_add_eq_mul _ _ _

private theorem rawConvolution_inner_reindex
    {N : ℕ} [NeZero N] (h tau : ZMod N → ℂ)
    (xi y : ZMod N) :
    (∑ x : ZMod N,
        taoForwardDFTKernel x xi * (h y * tau (x - y))) =
      (h y * taoForwardDFTKernel y xi) *
        ∑ z : ZMod N, taoForwardDFTKernel z xi * tau z := by
  calc
    (∑ x : ZMod N,
        taoForwardDFTKernel x xi * (h y * tau (x - y))) =
      ∑ z : ZMod N,
        taoForwardDFTKernel (y + z) xi *
          (h y * tau ((y + z) - y)) := by
            rw [← (Equiv.addLeft y).sum_comp
              Finset.univ
              (fun x : ZMod N =>
                taoForwardDFTKernel x xi * (h y * tau (x - y)))]
            all_goals simp
    _ = ∑ z : ZMod N,
        (h y * taoForwardDFTKernel y xi) *
          (taoForwardDFTKernel z xi * tau z) := by
            apply Finset.sum_congr rfl
            intro z _hz
            rw [rawConvolution_kernel_add]
            ring
    _ = (h y * taoForwardDFTKernel y xi) *
        ∑ z : ZMod N, taoForwardDFTKernel z xi * tau z := by
            rw [Finset.mul_sum]

theorem tao_dft_rawConvolution
    {N : ℕ} [NeZero N] (h tau : ZMod N → ℂ) (xi : ZMod N) :
    ZMod.dft (taoZModRawConvolution h tau) xi =
      ZMod.dft h xi * ZMod.dft tau xi := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, taoZModRawConvolution, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ y : ZMod N, ∑ x : ZMod N,
        taoForwardDFTKernel x xi * (h y * tau (x - y))) =
      ∑ y : ZMod N,
        (h y * taoForwardDFTKernel y xi) *
          ∑ z : ZMod N, taoForwardDFTKernel z xi * tau z := by
            apply Finset.sum_congr rfl
            intro y _hy
            exact rawConvolution_inner_reindex h tau xi y
    _ = (∑ y : ZMod N,
          taoForwardDFTKernel y xi * h y) *
        (∑ z : ZMod N, taoForwardDFTKernel z xi * tau z) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro y _hy
            ring
    _ = ZMod.dft h xi * ZMod.dft tau xi := by
            rw [ZMod.dft_apply, ZMod.dft_apply]
            simp only [smul_eq_mul, taoForwardDFTKernel]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.FiniteFourierParseval
section
open scoped BigOperators

open scoped ComplexConjugate

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

theorem tao_dft_bilinear_parseval
    {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    (∑ k : ZMod N, ZMod.dft f k * ZMod.dft g (-k)) =
      (N : ℂ) * ∑ x : ZMod N, f x * g x := by
  calc
    (∑ k : ZMod N, ZMod.dft f k * ZMod.dft g (-k)) =
      ∑ k : ZMod N, ZMod.dft f k *
        (∑ x : ZMod N,
          ZMod.stdAddChar (-(x * (-k))) * g x) := by
            apply Finset.sum_congr rfl
            intro k _hk
            congr 1
    _ = ∑ k : ZMod N, ∑ x : ZMod N,
        ZMod.dft f k *
          (ZMod.stdAddChar (-(x * (-k))) * g x) := by
            simp only [Finset.mul_sum]
    _ = ∑ x : ZMod N, ∑ k : ZMod N,
        ZMod.dft f k *
          (ZMod.stdAddChar (-(x * (-k))) * g x) := by
            rw [Finset.sum_comm]
    _ = ∑ x : ZMod N,
        ZMod.dft (ZMod.dft f) (-x) * g x := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [ZMod.dft_apply]
            simp only [smul_eq_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _hk
            have hphase : -(x * (-k)) = -(k * (-x)) := by ring
            rw [hphase]
            ring
    _ = ∑ x : ZMod N, ((N : ℂ) * f x) * g x := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [congrFun (ZMod.dft_dft f) (-x)]
            simp [smul_eq_mul]
    _ = (N : ℂ) * ∑ x : ZMod N, f x * g x := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _hx
            ring

private theorem conj_stdAddChar_neg
    {N : ℕ} [NeZero N] (x : ZMod N) :
    conj (ZMod.stdAddChar (-x)) = ZMod.stdAddChar x := by
  change conj ((ZMod.toCircle (-x) : Circle) : ℂ) =
    ((ZMod.toCircle x : Circle) : ℂ)
  rw [show ZMod.toCircle (-x) = (ZMod.toCircle x)⁻¹ by
    exact AddChar.map_neg_eq_inv (ZMod.toCircle (N := N)) x]
  rw [Circle.coe_inv_eq_conj]
  simp

theorem tao_dft_conj_apply_neg
    {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun x => conj (f x)) (-k) =
      conj (ZMod.dft f k) := by
  rw [ZMod.dft_apply, ZMod.dft_apply]
  simp only [smul_eq_mul, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro x _hx
  have hphase : -(x * (-k)) = -(-(x * k)) := by ring
  rw [hphase, conj_stdAddChar_neg]
  ring

theorem tao_dft_norm_sq_parseval
    {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k : ZMod N, ‖ZMod.dft f k‖ ^ 2) =
      (N : ℝ) * ∑ x : ZMod N, ‖f x‖ ^ 2 := by
  have h := tao_dft_bilinear_parseval f (fun x => conj (f x))
  simp_rw [tao_dft_conj_apply_neg] at h
  have hcomplex :
      (((∑ k : ZMod N, ‖ZMod.dft f k‖ ^ 2) : ℝ) : ℂ) =
        (((N : ℝ) * ∑ x : ZMod N, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.mul_conj'] using h
  exact_mod_cast hcomplex

theorem tao_dft_normSq_parseval
    {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k : ZMod N, Complex.normSq (ZMod.dft f k)) =
      (N : ℝ) * ∑ x : ZMod N, Complex.normSq (f x) := by
  simpa [Complex.normSq_eq_norm_sq] using tao_dft_norm_sq_parseval f

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.FiniteFourierCollision
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

theorem tao_dft_rawConvolution_ofReal
    {N : ℕ} [NeZero N] (h tau : ZMod N → ℝ) (xi : ZMod N) :
    ZMod.dft
        (fun x => ((taoZModRawConvolution h tau x : ℝ) : ℂ)) xi =
      ZMod.dft (fun x => ((h x : ℝ) : ℂ)) xi *
        ZMod.dft (fun x => ((tau x : ℝ) : ℂ)) xi := by
  have hcast :
      (fun x => ((taoZModRawConvolution h tau x : ℝ) : ℂ)) =
        taoZModRawConvolution
          (fun x => ((h x : ℝ) : ℂ))
          (fun x => ((tau x : ℝ) : ℂ)) := by
    funext x
    exact taoZModRawConvolution_ofReal h tau x
  rw [hcast, tao_dft_rawConvolution]

noncomputable def taoZModDiscardedConvolutionEnergy
    (m n : ℕ) (h tau : ZMod (3 ^ n) → ℝ) : ℝ := by
  classical
  exact
    ∑ xi : ZMod (3 ^ n),
      if zmodThreePowMultiple n (n - m) xi then 0 else
        Complex.normSq
          (ZMod.dft (fun x => ((h x : ℝ) : ℂ)) xi *
            ZMod.dft (fun x => ((tau x : ℝ) : ℂ)) xi)

theorem tao_rawConvolution_fiberDifference_parseval
    {m n : ℕ} (hmn : m ≤ n)
    (h tau : ZMod (3 ^ n) → ℝ) :
    let c := taoZModRawConvolution h tau
    ((3 ^ n : ℕ) : ℝ) *
        ∑ y : ZMod (3 ^ n),
          (c y - zmodPowFiberAverageScale m n *
            zmodPowFiberSum m n c y) ^ 2 =
      taoZModDiscardedConvolutionEnergy m n h tau := by
  classical
  dsimp only
  let d : ZMod (3 ^ n) → ℝ := fun y =>
    taoZModRawConvolution h tau y -
      zmodPowFiberAverageScale m n *
        zmodPowFiberSum m n (taoZModRawConvolution h tau) y
  calc
    ((3 ^ n : ℕ) : ℝ) *
        ∑ y : ZMod (3 ^ n),
          (taoZModRawConvolution h tau y -
            zmodPowFiberAverageScale m n *
              zmodPowFiberSum m n (taoZModRawConvolution h tau) y) ^ 2 =
      ((3 ^ n : ℕ) : ℝ) *
        ∑ y : ZMod (3 ^ n), Complex.normSq ((d y : ℝ) : ℂ) := by
          apply congrArg (((3 ^ n : ℕ) : ℝ) * ·)
          apply Finset.sum_congr rfl
          intro y _hy
          change d y ^ 2 = Complex.normSq ((d y : ℝ) : ℂ)
          rw [Complex.normSq_ofReal]
          ring
    _ = ∑ xi : ZMod (3 ^ n),
        Complex.normSq
          (ZMod.dft (fun y => ((d y : ℝ) : ℂ)) xi) := by
          rw [tao_dft_normSq_parseval]
    _ = taoZModDiscardedConvolutionEnergy m n h tau := by
          unfold taoZModDiscardedConvolutionEnergy
          apply Finset.sum_congr rfl
          intro xi _hxi
          have hretained := zmodPowFiberFrequency_retained_iff hmn xi
          by_cases hret :
              ((3 ^ m : ℕ) : ZMod (3 ^ n)) * xi = 0
          · have hsource : zmodThreePowMultiple n (n - m) xi :=
              hretained.mp hret
            rw [ite_eq_left hsource]
            have hd := dft_zmodPowFiberDifference hmn
              (taoZModRawConvolution h tau) xi
            rw [ite_eq_left hret] at hd
            rw [show ZMod.dft (fun y => ((d y : ℝ) : ℂ)) xi = 0 by
              simpa [d] using hd]
            simp
          · have hsource : ¬zmodThreePowMultiple n (n - m) xi :=
              mt hretained.mpr hret
            rw [ite_eq_right hsource]
            have hd := dft_zmodPowFiberDifference hmn
              (taoZModRawConvolution h tau) xi
            rw [ite_eq_right hret] at hd
            have hdft :
                ZMod.dft (fun y => ((d y : ℝ) : ℂ)) xi =
                  ZMod.dft
                    (fun y => ((taoZModRawConvolution h tau y : ℝ) : ℂ)) xi := by
              simpa [d] using hd
            rw [hdft, tao_dft_rawConvolution_ofReal]

theorem taoZModDiscardedConvolutionEnergy_le
    {m n : ℕ} (h tau : ZMod (3 ^ n) → ℝ) {delta : ℝ}
    (hdelta : 0 ≤ delta)
    (htau : ∀ xi : ZMod (3 ^ n),
      ¬zmodThreePowMultiple n (n - m) xi →
        ‖ZMod.dft (fun x => ((tau x : ℝ) : ℂ)) xi‖ ≤ delta) :
    taoZModDiscardedConvolutionEnergy m n h tau ≤
      delta ^ 2 * ((3 ^ n : ℕ) : ℝ) *
        ∑ y : ZMod (3 ^ n), h y ^ 2 := by
  classical
  unfold taoZModDiscardedConvolutionEnergy
  calc
    (∑ xi : ZMod (3 ^ n),
        if zmodThreePowMultiple n (n - m) xi then 0 else
          Complex.normSq
            (ZMod.dft (fun x => ((h x : ℝ) : ℂ)) xi *
              ZMod.dft (fun x => ((tau x : ℝ) : ℂ)) xi)) ≤
      ∑ xi : ZMod (3 ^ n),
        delta ^ 2 * Complex.normSq
          (ZMod.dft (fun x => ((h x : ℝ) : ℂ)) xi) := by
            apply Finset.sum_le_sum
            intro xi _hxi
            by_cases hsource : zmodThreePowMultiple n (n - m) xi
            · rw [ite_eq_left hsource]
              exact mul_nonneg (sq_nonneg delta)
                (Complex.normSq_nonneg _)
            · rw [ite_eq_right hsource, Complex.normSq_mul]
              have hnorm := htau xi hsource
              have hsq :
                  Complex.normSq
                      (ZMod.dft (fun x => ((tau x : ℝ) : ℂ)) xi) ≤
                    delta ^ 2 := by
                rw [Complex.normSq_eq_norm_sq]
                exact (sq_le_sq₀ (norm_nonneg _) hdelta).2 hnorm
              calc
                Complex.normSq
                      (ZMod.dft (fun x => ((h x : ℝ) : ℂ)) xi) *
                    Complex.normSq
                      (ZMod.dft (fun x => ((tau x : ℝ) : ℂ)) xi) ≤
                  Complex.normSq
                      (ZMod.dft (fun x => ((h x : ℝ) : ℂ)) xi) *
                    delta ^ 2 :=
                      mul_le_mul_of_nonneg_left hsq
                        (Complex.normSq_nonneg _)
                _ = delta ^ 2 * Complex.normSq
                      (ZMod.dft (fun x => ((h x : ℝ) : ℂ)) xi) := by
                        ring
    _ = delta ^ 2 *
        ∑ xi : ZMod (3 ^ n),
          Complex.normSq
            (ZMod.dft (fun x => ((h x : ℝ) : ℂ)) xi) := by
          rw [Finset.mul_sum]
    _ = delta ^ 2 * (((3 ^ n : ℕ) : ℝ) *
        ∑ y : ZMod (3 ^ n),
          Complex.normSq ((h y : ℝ) : ℂ)) := by
            rw [tao_dft_normSq_parseval]
    _ = delta ^ 2 * ((3 ^ n : ℕ) : ℝ) *
        ∑ y : ZMod (3 ^ n), h y ^ 2 := by
          simp only [Complex.normSq_ofReal, pow_two]
          ring

theorem taoZModPowOscillation_rawConvolution_sq_le
    {m n : ℕ} (hmn : m ≤ n)
    (h tau : ZMod (3 ^ n) → ℝ) {delta : ℝ}
    (hdelta : 0 ≤ delta)
    (htau : ∀ xi : ZMod (3 ^ n),
      ¬zmodThreePowMultiple n (n - m) xi →
        ‖ZMod.dft (fun x => ((tau x : ℝ) : ℂ)) xi‖ ≤ delta) :
    taoZModPowOscillation m n (taoZModRawConvolution h tau) ^ 2 ≤
      delta ^ 2 * ((3 ^ n : ℕ) : ℝ) *
        ∑ y : ZMod (3 ^ n), h y ^ 2 := by
  let c : ZMod (3 ^ n) → ℝ := taoZModRawConvolution h tau
  let d : ZMod (3 ^ n) → ℝ := fun y =>
    c y - zmodPowFiberAverageScale m n * zmodPowFiberSum m n c y
  have hcauchy :
      (∑ y : ZMod (3 ^ n), |d y|) ^ 2 ≤
        ((3 ^ n : ℕ) : ℝ) * ∑ y : ZMod (3 ^ n), d y ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (ZMod (3 ^ n))))
      (f := fun y => |d y|)
    simpa [ZMod.card, sq_abs] using hcs
  calc
    taoZModPowOscillation m n (taoZModRawConvolution h tau) ^ 2 =
      (∑ y : ZMod (3 ^ n), |d y|) ^ 2 := by
        simp [taoZModPowOscillation, c, d]
    _ ≤ ((3 ^ n : ℕ) : ℝ) *
        ∑ y : ZMod (3 ^ n), d y ^ 2 := hcauchy
    _ = taoZModDiscardedConvolutionEnergy m n h tau := by
      simpa [c, d] using
        tao_rawConvolution_fiberDifference_parseval hmn h tau
    _ ≤ delta ^ 2 * ((3 ^ n : ℕ) : ℝ) *
        ∑ y : ZMod (3 ^ n), h y ^ 2 :=
      taoZModDiscardedConvolutionEnergy_le h tau hdelta htau

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.AmbientTailDFT
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection6AmbientTailEmbed
    (q T l : ℕ) (z : ZMod (3 ^ T)) : ZMod (3 ^ (T + q)) :=
  (3 : ZMod (3 ^ (T + q))) ^ q *
    (((taoCor63TwoPowUnit (T + q) l)⁻¹ :
      (ZMod (3 ^ (T + q)))ˣ) : ZMod (3 ^ (T + q))) *
    (z.val : ZMod (3 ^ (T + q)))

noncomputable def taoSection6AmbientTailPMF
    (q T l : ℕ) : PMF (ZMod (3 ^ (T + q))) :=
  (syracPMF T).map (taoSection6AmbientTailEmbed q T l)

theorem taoSection6AmbientTailLift_projection
    (q T : ℕ) (z : ZMod (3 ^ T)) :
    taoZModThreeProjection (Nat.le_add_right T q)
        (z.val : ZMod (3 ^ (T + q))) = z := by
  rw [taoZModThreeProjection_natCast]
  exact ZMod.natCast_zmod_val z

theorem taoSection6AmbientTailTwoPowInv_projection
    (q T l : ℕ) :
    taoZModThreeProjection (Nat.le_add_right T q)
        ((((taoCor63TwoPowUnit (T + q) l)⁻¹ :
          (ZMod (3 ^ (T + q)))ˣ) : ZMod (3 ^ (T + q)))) =
      (((taoCor63TwoPowUnit T l)⁻¹ :
        (ZMod (3 ^ T))ˣ) : ZMod (3 ^ T)) := by
  rw [← ZMod.inv_coe_unit, ← ZMod.inv_coe_unit]
  simp only [taoCor63TwoPowUnit_coe]
  exact taoZModThreeProjection_inv_two_pow (Nat.le_add_right T q) l

theorem taoForwardDFTKernel_ambientTailEmbed
    (q T l : ℕ) (z : ZMod (3 ^ T)) (xi : ZMod (3 ^ (T + q))) :
    taoForwardDFTKernel (taoSection6AmbientTailEmbed q T l z) xi =
      taoForwardDFTKernel z
        (taoSection6TailScaledFrequency
          (Nat.le_add_right T q) l xi) := by
  let uinv : ZMod (3 ^ (T + q)) :=
    (((taoCor63TwoPowUnit (T + q) l)⁻¹ :
      (ZMod (3 ^ (T + q)))ˣ) : ZMod (3 ^ (T + q)))
  let pi := taoZModThreeProjection (Nat.le_add_right T q)
  calc
    taoForwardDFTKernel (taoSection6AmbientTailEmbed q T l z) xi =
      taoForwardDFTKernel xi
        ((3 : ZMod (3 ^ (T + q))) ^ q *
          (uinv * (z.val : ZMod (3 ^ (T + q))))) := by
            unfold taoForwardDFTKernel taoSection6AmbientTailEmbed
            simp only [uinv]
            congr 1
            ring
    _ = taoForwardDFTKernel (pi xi)
        (pi (uinv * (z.val : ZMod (3 ^ (T + q))))) := by
          simpa [pi] using
            taoForwardDFTKernel_three_pow_mul_eq_projection
              T q xi (uinv * (z.val : ZMod (3 ^ (T + q))))
    _ = taoForwardDFTKernel (pi xi)
        ((((taoCor63TwoPowUnit T l)⁻¹ :
          (ZMod (3 ^ T))ˣ) : ZMod (3 ^ T)) * z) := by
            rw [map_mul]
            rw [show pi uinv =
                (((taoCor63TwoPowUnit T l)⁻¹ :
                  (ZMod (3 ^ T))ˣ) : ZMod (3 ^ T)) by
              exact taoSection6AmbientTailTwoPowInv_projection q T l]
            rw [show pi (z.val : ZMod (3 ^ (T + q))) = z by
              exact taoSection6AmbientTailLift_projection q T z]
    _ = taoForwardDFTKernel z
        (taoSection6TailScaledFrequency
          (Nat.le_add_right T q) l xi) := by
            unfold taoForwardDFTKernel taoSection6TailScaledFrequency
            simp only [pi]
            rw [ZMod.inv_coe_unit]
            congr 1
            ac_rfl

theorem dft_taoSection6AmbientTailPMF
    (q T l : ℕ) (xi : ZMod (3 ^ (T + q))) :
    ZMod.dft (pmfComplexMass (taoSection6AmbientTailPMF q T l)) xi =
      ZMod.dft (pmfComplexMass (syracPMF T))
        (taoSection6TailScaledFrequency
          (Nat.le_add_right T q) l xi) := by
  unfold taoSection6AmbientTailPMF
  rw [tao_dft_pmfComplexMass_map_apply]
  have htail := tao_dft_pmfComplexMass_map_apply
    (syracPMF T) (fun z => z)
    (taoSection6TailScaledFrequency (Nat.le_add_right T q) l xi)
  have hid : (syracPMF T).map (fun z => z) = syracPMF T := by
    exact PMF.map_id (syracPMF T)
  rw [hid] at htail
  rw [htail]
  apply tsum_congr
  intro z
  rw [taoForwardDFTKernel_ambientTailEmbed]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.AmbientOffsetAppend
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

private theorem taoSection6_inv_two_pow_add
    (N a b : ℕ) :
    (((2 : ZMod (3 ^ N)) ^ (a + b))⁻¹) =
      (((2 : ZMod (3 ^ N)) ^ a)⁻¹) *
        (((2 : ZMod (3 ^ N)) ^ b)⁻¹) := by
  calc
    (((2 : ZMod (3 ^ N)) ^ (a + b))⁻¹) =
        ((((taoCor63TwoPowUnit N (a + b))⁻¹ :
          (ZMod (3 ^ N))ˣ) : ZMod (3 ^ N))) := by
            rw [← ZMod.inv_coe_unit, taoCor63TwoPowUnit_coe]
    _ = ((((taoCor63TwoPowUnit N a)⁻¹ *
          (taoCor63TwoPowUnit N b)⁻¹ : (ZMod (3 ^ N))ˣ) :
          ZMod (3 ^ N))) := by
            congr 1
            simp [taoCor63TwoPowUnit, pow_add, mul_comm]
    _ = (((2 : ZMod (3 ^ N)) ^ a)⁻¹) *
          (((2 : ZMod (3 ^ N)) ^ b)⁻¹) := by
            rw [Units.val_mul, ← ZMod.inv_coe_unit, ← ZMod.inv_coe_unit]
            simp only [taoCor63TwoPowUnit_coe]

theorem taoSection7OffsetPrefix_append
    (N K T : ℕ) (head tail : List ℕ+)
    (hhead : head.length = K) :
    taoSection7OffsetPrefix N (K + T) (head ++ tail) =
      taoSection7OffsetPrefix N K head +
        ((3 : ZMod (3 ^ N)) ^ K *
          (((2 : ZMod (3 ^ N)) ^ taoTupleWeight head)⁻¹)) *
        taoSection7OffsetPrefix N T tail := by
  classical
  unfold taoSection7OffsetPrefix
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    unfold taoSection7OffsetSummand
    have hiK : i + 1 ≤ head.length := by
      rw [hhead]
      exact Nat.succ_le_iff.mpr (Finset.mem_range.mp hi)
    rw [List.take_append_of_le_length hiK]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    unfold taoSection7OffsetSummand
    have htake :
        (head ++ tail).take (K + j + 1) =
          head ++ tail.take (j + 1) := by
      rw [show K + j + 1 = head.length + (j + 1) by omega]
      rw [List.take_add]
      simp
    rw [htake, taoTupleWeight_append, taoSection6_inv_two_pow_add]
    rw [pow_add]
    ring

theorem taoSection7OffsetPrefix_projection_eq_offsetZMod
    (T K : ℕ) (tail : List ℕ+) :
    taoZModThreeProjection (Nat.le_add_right T K)
        (taoSection7OffsetPrefix (T + K) T tail) =
      taoSection7OffsetZMod T tail := by
  rw [taoSection7OffsetZMod_eq_offsetPrefix]
  unfold taoSection7OffsetPrefix
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  unfold taoSection7OffsetSummand
  rw [map_mul, taoZModThreeProjection_three_pow,
    taoZModThreeProjection_inv_two_pow]

theorem taoSection6_three_pow_mul_val_eq_three_pow_mul_of_projection_eq
    (T K : ℕ) (e : ZMod (3 ^ (T + K))) (z : ZMod (3 ^ T))
    (hproj : taoZModThreeProjection (Nat.le_add_right T K) e = z) :
    (3 : ZMod (3 ^ (T + K))) ^ K *
        (z.val : ZMod (3 ^ (T + K))) =
      (3 : ZMod (3 ^ (T + K))) ^ K * e := by
  have hlow : (e.val : ZMod (3 ^ T)) = z := by
    calc
      (e.val : ZMod (3 ^ T)) =
          taoZModThreeProjection (Nat.le_add_right T K) e := by
            symm
            exact taoZModThreeProjection_eq_natCast_val
              (Nat.le_add_right T K) e
      _ = z := hproj
  have hmod : e.val ≡ z.val [MOD 3 ^ T] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [hlow, ZMod.natCast_zmod_val]
  have hscaled :
      3 ^ K * e.val ≡ 3 ^ K * z.val [MOD 3 ^ (T + K)] := by
    simpa [pow_add, Nat.mul_comm] using
      Nat.ModEq.mul_left' (3 ^ K) hmod
  rw [← ZMod.natCast_zmod_val e]
  simpa [Nat.cast_mul] using
    (ZMod.natCast_eq_natCast_iff
      (3 ^ K * z.val) (3 ^ K * e.val) (3 ^ (T + K))).mpr
      hscaled.symm

theorem taoSection7OffsetTailBlock_eq_ambientTailEmbed
    (K T l : ℕ) (head tail : List ℕ+)
    (hweight : taoTupleWeight head = l) :
    ((3 : ZMod (3 ^ (T + K))) ^ K *
        (((2 : ZMod (3 ^ (T + K))) ^ taoTupleWeight head)⁻¹)) *
        taoSection7OffsetPrefix (T + K) T tail =
      taoSection6AmbientTailEmbed K T l
        (taoSection7OffsetZMod T tail) := by
  have hproj :=
    taoSection7OffsetPrefix_projection_eq_offsetZMod T K tail
  have hscaled :=
    taoSection6_three_pow_mul_val_eq_three_pow_mul_of_projection_eq
      T K (taoSection7OffsetPrefix (T + K) T tail)
        (taoSection7OffsetZMod T tail) hproj
  unfold taoSection6AmbientTailEmbed
  rw [← ZMod.inv_coe_unit, taoCor63TwoPowUnit_coe]
  rw [hweight]
  calc
    ((3 : ZMod (3 ^ (T + K))) ^ K *
        (((2 : ZMod (3 ^ (T + K))) ^ l)⁻¹)) *
        taoSection7OffsetPrefix (T + K) T tail =
      (((2 : ZMod (3 ^ (T + K))) ^ l)⁻¹) *
        ((3 : ZMod (3 ^ (T + K))) ^ K *
          taoSection7OffsetPrefix (T + K) T tail) := by ring
    _ = (((2 : ZMod (3 ^ (T + K))) ^ l)⁻¹) *
        ((3 : ZMod (3 ^ (T + K))) ^ K *
          ((taoSection7OffsetZMod T tail).val :
            ZMod (3 ^ (T + K)))) := by rw [← hscaled]
    _ = (3 : ZMod (3 ^ (T + K))) ^ K *
        (((2 : ZMod (3 ^ (T + K))) ^ l)⁻¹) *
        ((taoSection7OffsetZMod T tail).val :
          ZMod (3 ^ (T + K))) := by ring

theorem taoSection6OffsetZMod_append_eq_head_add_ambientTail
    (K T l : ℕ) (head tail : List ℕ+)
    (hhead : head.length = K)
    (hweight : taoTupleWeight head = l) :
    taoSection7OffsetZMod (T + K) (head ++ tail) =
      taoSection7OffsetPrefix (T + K) K head +
        taoSection6AmbientTailEmbed K T l
          (taoSection7OffsetZMod T tail) := by
  rw [taoSection7OffsetZMod_eq_offsetPrefix]
  calc
    taoSection7OffsetPrefix (T + K) (T + K) (head ++ tail) =
        taoSection7OffsetPrefix (T + K) (K + T) (head ++ tail) := by
          rw [Nat.add_comm]
    _ = taoSection7OffsetPrefix (T + K) K head +
        ((3 : ZMod (3 ^ (T + K))) ^ K *
          (((2 : ZMod (3 ^ (T + K))) ^ taoTupleWeight head)⁻¹)) *
          taoSection7OffsetPrefix (T + K) T tail :=
      taoSection7OffsetPrefix_append (T + K) K T head tail hhead
    _ = taoSection7OffsetPrefix (T + K) K head +
        taoSection6AmbientTailEmbed K T l
          (taoSection7OffsetZMod T tail) := by
      rw [taoSection7OffsetTailBlock_eq_ambientTailEmbed K T l head tail hweight]

end

end Tao

end Erdos1135
end
