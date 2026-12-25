import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Conjectures.Collatz.BasinUnitDensity.Density01

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Probability.PascalPrime
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable def taoSection7PascalMassOn (n : ℕ) : ℝ :=
  pascalGeom2PairMass (n + 2)

noncomputable def taoSection7PascalPrimeMassOn (n : ℕ) : ℝ :=
  if n = 1 then 0 else (4 / 3 : ℝ) * taoSection7PascalMassOn n

theorem taoSection7_arithGeom_half_tsum :
    (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n)) = 4 := by
  have h :=
    tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
      (r := (1 / 2 : ℝ)) (by norm_num)
  convert h using 1
  · apply tsum_congr
    intro n
    simp
  · norm_num

theorem taoSection7PascalMassOn_eq (n : ℕ) :
    taoSection7PascalMassOn n =
      (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 2)) := by
  unfold taoSection7PascalMassOn
  rw [pascalGeom2PairMass_eq (n + 2) (by omega)]
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub]

theorem taoSection7PascalMassOn_eq_quarter_mul (n : ℕ) :
    taoSection7PascalMassOn n =
      (1 / 4 : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by
  rw [taoSection7PascalMassOn_eq]
  rw [show (1 / 2 : ℝ) ^ (n + 2) =
      (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ 2 by
    rw [pow_add]]
  ring

theorem taoSection7PascalMassOn_nonneg (n : ℕ) :
    0 ≤ taoSection7PascalMassOn n := by
  rw [taoSection7PascalMassOn_eq_quarter_mul]
  positivity

theorem taoSection7PascalMassOn_zero :
    taoSection7PascalMassOn 0 = (1 / 4 : ℝ) := by
  norm_num [taoSection7PascalMassOn_eq]

theorem taoSection7PascalMassOn_one :
    taoSection7PascalMassOn 1 = (1 / 4 : ℝ) := by
  norm_num [taoSection7PascalMassOn_eq]

theorem summable_taoSection7PascalMassOn :
    Summable taoSection7PascalMassOn := by
  have hbase :
      Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by
    have h :=
      summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (r := (1 / 2 : ℝ)) (by norm_num)
    convert h using 1
    ext n
    simp
  convert hbase.mul_left (1 / 4 : ℝ) using 1
  ext n
  rw [taoSection7PascalMassOn_eq_quarter_mul]

theorem tsum_taoSection7PascalMassOn :
    (∑' n : ℕ, taoSection7PascalMassOn n) = 1 := by
  calc
    (∑' n : ℕ, taoSection7PascalMassOn n)
        = ∑' n : ℕ,
            (1 / 4 : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by
          apply tsum_congr
          intro n
          exact taoSection7PascalMassOn_eq_quarter_mul n
    _ = (1 / 4 : ℝ) *
          (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n)) := by
          rw [tsum_mul_left]
    _ = 1 := by
          rw [taoSection7_arithGeom_half_tsum]
          norm_num

theorem taoSection7PascalPrimeMassOn_zero :
    taoSection7PascalPrimeMassOn 0 = (1 / 3 : ℝ) := by
  norm_num [taoSection7PascalPrimeMassOn, taoSection7PascalMassOn_zero]

theorem taoSection7PascalPrimeMassOn_one :
    taoSection7PascalPrimeMassOn 1 = 0 := by
  simp [taoSection7PascalPrimeMassOn]

theorem taoSection7PascalPrimeMassOn_succ_succ (n : ℕ) :
    taoSection7PascalPrimeMassOn (n + 2) =
      (4 / 3 : ℝ) * taoSection7PascalMassOn (n + 2) := by
  simp [taoSection7PascalPrimeMassOn]

theorem taoSection7PascalPrimeMassOn_nonneg (n : ℕ) :
    0 ≤ taoSection7PascalPrimeMassOn n := by
  unfold taoSection7PascalPrimeMassOn
  split_ifs
  · norm_num
  · have hmass : 0 ≤ taoSection7PascalMassOn n :=
      taoSection7PascalMassOn_nonneg n
    positivity

theorem summable_taoSection7PascalPrimeMassOn :
    Summable taoSection7PascalPrimeMassOn := by
  apply (summable_nat_add_iff 2).1
  have htailMass : Summable fun n : ℕ => taoSection7PascalMassOn (n + 2) := by
    exact (summable_nat_add_iff 2).2 summable_taoSection7PascalMassOn
  refine (htailMass.mul_left (4 / 3 : ℝ)).congr ?_
  intro n
  rw [taoSection7PascalPrimeMassOn_succ_succ]

theorem tsum_taoSection7PascalPrimeMassOn :
    (∑' n : ℕ, taoSection7PascalPrimeMassOn n) = 1 := by
  have hsum := summable_taoSection7PascalPrimeMassOn
  have hmass := summable_taoSection7PascalMassOn
  have hsplitPrime :
      (∑' n : ℕ, taoSection7PascalPrimeMassOn n) =
        taoSection7PascalPrimeMassOn 0 + taoSection7PascalPrimeMassOn 1 +
          ∑' n : ℕ, taoSection7PascalPrimeMassOn (n + 2) := by
    rw [hsum.tsum_eq_zero_add]
    have htail : Summable fun n : ℕ => taoSection7PascalPrimeMassOn (n + 1) := by
      simpa using (summable_nat_add_iff 1).2 hsum
    rw [htail.tsum_eq_zero_add]
    ring
  have hsplitMass :
      (∑' n : ℕ, taoSection7PascalMassOn n) =
        taoSection7PascalMassOn 0 + taoSection7PascalMassOn 1 +
          ∑' n : ℕ, taoSection7PascalMassOn (n + 2) := by
    rw [hmass.tsum_eq_zero_add]
    have htail : Summable fun n : ℕ => taoSection7PascalMassOn (n + 1) := by
      simpa using (summable_nat_add_iff 1).2 hmass
    rw [htail.tsum_eq_zero_add]
    ring
  have htailEq :
      (∑' n : ℕ, taoSection7PascalPrimeMassOn (n + 2)) =
        (4 / 3 : ℝ) * ∑' n : ℕ, taoSection7PascalMassOn (n + 2) := by
    calc
      (∑' n : ℕ, taoSection7PascalPrimeMassOn (n + 2))
          = ∑' n : ℕ, (4 / 3 : ℝ) * taoSection7PascalMassOn (n + 2) := by
            apply tsum_congr
            intro n
            exact taoSection7PascalPrimeMassOn_succ_succ n
      _ = (4 / 3 : ℝ) * ∑' n : ℕ, taoSection7PascalMassOn (n + 2) := by
            rw [tsum_mul_left]
  have htailMass :
      (∑' n : ℕ, taoSection7PascalMassOn (n + 2)) = (1 / 2 : ℝ) := by
    have hmain := tsum_taoSection7PascalMassOn
    rw [hsplitMass, taoSection7PascalMassOn_zero, taoSection7PascalMassOn_one] at hmain
    linarith
  rw [hsplitPrime, taoSection7PascalPrimeMassOn_zero,
    taoSection7PascalPrimeMassOn_one, htailEq, htailMass]
  norm_num

noncomputable def taoSection7PascalPrimePMF : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (taoSection7PascalPrimeMassOn n), by
    apply ENNReal.hasSum_coe.mpr
    have hreal : HasSum taoSection7PascalPrimeMassOn 1 := by
      simpa [tsum_taoSection7PascalPrimeMassOn] using
        summable_taoSection7PascalPrimeMassOn.hasSum
    simpa [Real.toNNReal_one, ENNReal.toNNReal_one] using
      hreal.toNNReal taoSection7PascalPrimeMassOn_nonneg⟩

theorem taoSection7PascalPrimePMF_apply_toReal (n : ℕ) :
    (taoSection7PascalPrimePMF n).toReal =
      taoSection7PascalPrimeMassOn n := by
  change (ENNReal.ofReal (taoSection7PascalPrimeMassOn n)).toReal =
    taoSection7PascalPrimeMassOn n
  exact ENNReal.toReal_ofReal (taoSection7PascalPrimeMassOn_nonneg n)

theorem taoSection7PascalPrimePMF_one_toReal :
    (taoSection7PascalPrimePMF 1).toReal = 0 := by
  rw [taoSection7PascalPrimePMF_apply_toReal, taoSection7PascalPrimeMassOn_one]

noncomputable def taoSection7PascalPrimeSourceMass (b : ℕ) : ℝ :=
  if b = 3 then 0 else (4 / 3 : ℝ) * pascalGeom2PairMass b

theorem taoSection7PascalPrimeSourceMass_three :
    taoSection7PascalPrimeSourceMass 3 = 0 := by
  simp [taoSection7PascalPrimeSourceMass]

theorem taoSection7PascalPrimeSourceMass_of_ne_three
    {b : ℕ} (hb : b ≠ 3) :
    taoSection7PascalPrimeSourceMass b =
      (4 / 3 : ℝ) * pascalGeom2PairMass b := by
  simp [taoSection7PascalPrimeSourceMass, hb]

theorem taoSection7PascalPrimeMassOn_sub_two_eq_source
    {b : ℕ} (hb2 : 2 ≤ b) :
    taoSection7PascalPrimeMassOn (b - 2) =
      taoSection7PascalPrimeSourceMass b := by
  by_cases hb3 : b = 3
  · subst b
    simp [taoSection7PascalPrimeMassOn_one,
      taoSection7PascalPrimeSourceMass_three]
  · have hne : b - 2 ≠ 1 := by omega
    have hadd : b - 2 + 2 = b := by omega
    simp [taoSection7PascalPrimeMassOn, taoSection7PascalPrimeSourceMass,
      hb3, hne]
    simp [taoSection7PascalMassOn, hadd]

theorem taoSection7PascalPrimePMF_source_toReal
    {b : ℕ} (hb2 : 2 ≤ b) :
    (taoSection7PascalPrimePMF (b - 2)).toReal =
      taoSection7PascalPrimeSourceMass b := by
  rw [taoSection7PascalPrimePMF_apply_toReal]
  exact taoSection7PascalPrimeMassOn_sub_two_eq_source hb2

theorem taoSection7PascalPrimePMF_source_toReal_of_ne_three
    {b : ℕ} (hb2 : 2 ≤ b) (hb3 : b ≠ 3) :
    (taoSection7PascalPrimePMF (b - 2)).toReal =
      (4 / 3 : ℝ) * pascalGeom2PairMass b := by
  rw [taoSection7PascalPrimePMF_source_toReal hb2,
    taoSection7PascalPrimeSourceMass_of_ne_three hb3]

def taoSection7AllGeTwo (bs : List ℕ) : Prop :=
  ∀ b ∈ bs, 2 ≤ b

def taoSection7NoThree (bs : List ℕ) : Prop :=
  ∀ b ∈ bs, b ≠ 3

noncomputable def taoSection7PascalPrimePMFSourcePathMass
    (pre : List ℕ) : ℝ :=
  (pre.map fun b => (taoSection7PascalPrimePMF (b - 2)).toReal).prod

noncomputable def taoSection7PascalPrimeSourcePathMass
    (pre : List ℕ) : ℝ :=
  (pre.map taoSection7PascalPrimeSourceMass).prod

theorem taoSection7PascalPrimePMFSourcePathMass_nil :
    taoSection7PascalPrimePMFSourcePathMass [] = 1 := by
  simp [taoSection7PascalPrimePMFSourcePathMass]

theorem taoSection7PascalPrimePMFSourcePathMass_cons
    (b : ℕ) (pre : List ℕ) :
    taoSection7PascalPrimePMFSourcePathMass (b :: pre) =
      (taoSection7PascalPrimePMF (b - 2)).toReal *
        taoSection7PascalPrimePMFSourcePathMass pre := by
  simp [taoSection7PascalPrimePMFSourcePathMass]

theorem taoSection7PascalPrimePMFSourcePathMass_eq_source
    {pre : List ℕ} (h2 : taoSection7AllGeTwo pre) :
    taoSection7PascalPrimePMFSourcePathMass pre =
      taoSection7PascalPrimeSourcePathMass pre := by
  induction pre with
  | nil =>
      simp [taoSection7PascalPrimePMFSourcePathMass,
        taoSection7PascalPrimeSourcePathMass]
  | cons b pre ih =>
      have hb2 : 2 ≤ b := h2 b (by simp)
      have htail : taoSection7AllGeTwo pre := by
        intro x hx
        exact h2 x (by simp [hx])
      rw [taoSection7PascalPrimePMFSourcePathMass_cons]
      simp [taoSection7PascalPrimeSourcePathMass,
        taoSection7PascalPrimePMF_source_toReal hb2, ih htail]

private theorem taoSection7Geom4MissMass_succ_local (n : ℕ) :
    taoSection7Geom4MissMass (n + 1) =
      (3 / 4 : ℝ) * taoSection7Geom4MissMass n := by
  unfold taoSection7Geom4MissMass
  rw [pow_succ]
  ring

noncomputable def taoSection7FinitePreHitBlockPMFMass
    (pre : List ℕ) : ℝ :=
  taoSection7Geom4MissMass pre.length *
    taoSection7PascalPrimePMFSourcePathMass pre

noncomputable def taoSection7UnconditionedPreHitPathMass
    (pre : List ℕ) : ℝ :=
  (pre.map pascalGeom2PairMass).prod * pascalGeom2PairMass 3

theorem taoSection7UnconditionedPreHitPathMass_nil :
    taoSection7UnconditionedPreHitPathMass [] = (1 / 4 : ℝ) := by
  simp [taoSection7UnconditionedPreHitPathMass, pascalGeom2PairMass_three]

theorem taoSection7UnconditionedPreHitPathMass_cons
    (b : ℕ) (pre : List ℕ) :
    taoSection7UnconditionedPreHitPathMass (b :: pre) =
      pascalGeom2PairMass b *
        taoSection7UnconditionedPreHitPathMass pre := by
  simp [taoSection7UnconditionedPreHitPathMass, mul_assoc]

theorem taoSection7FinitePreHitBlockPMFMass_nil :
    taoSection7FinitePreHitBlockPMFMass [] = (1 / 4 : ℝ) := by
  simp [taoSection7FinitePreHitBlockPMFMass,
    taoSection7Geom4MissMass, taoSection7PascalPrimePMFSourcePathMass_nil]

theorem taoSection7FinitePreHitBlockPMFMass_cons_miss
    {b : ℕ} (hb2 : 2 ≤ b) (hb3 : b ≠ 3) (pre : List ℕ) :
    taoSection7FinitePreHitBlockPMFMass (b :: pre) =
      pascalGeom2PairMass b *
        taoSection7FinitePreHitBlockPMFMass pre := by
  rw [taoSection7FinitePreHitBlockPMFMass,
    taoSection7PascalPrimePMFSourcePathMass_cons]
  rw [show List.length (b :: pre) = pre.length + 1 by rfl]
  rw [taoSection7Geom4MissMass_succ_local]
  rw [taoSection7PascalPrimePMF_source_toReal_of_ne_three hb2 hb3]
  rw [taoSection7FinitePreHitBlockPMFMass]
  ring

theorem taoSection7FinitePreHitBlockPMFMass_eq_unconditioned
    {pre : List ℕ}
    (h2 : taoSection7AllGeTwo pre) (hpre : taoSection7NoThree pre) :
    taoSection7FinitePreHitBlockPMFMass pre =
      taoSection7UnconditionedPreHitPathMass pre := by
  induction pre with
  | nil =>
      rw [taoSection7FinitePreHitBlockPMFMass_nil,
        taoSection7UnconditionedPreHitPathMass_nil]
  | cons b pre ih =>
      have hb2 : 2 ≤ b := h2 b (by simp)
      have hb3 : b ≠ 3 := hpre b (by simp)
      have h2tail : taoSection7AllGeTwo pre := by
        intro x hx
        exact h2 x (by simp [hx])
      have htail : taoSection7NoThree pre := by
        intro x hx
        exact hpre x (by simp [hx])
      rw [taoSection7FinitePreHitBlockPMFMass_cons_miss hb2 hb3,
        taoSection7UnconditionedPreHitPathMass_cons, ih h2tail htail]

theorem taoSection7PascalPrimeSourceMass_zero :
    taoSection7PascalPrimeSourceMass 0 = 0 := by
  norm_num [taoSection7PascalPrimeSourceMass, pascalGeom2PairMass]

theorem taoSection7PascalPrimeSourceMass_one :
    taoSection7PascalPrimeSourceMass 1 = 0 := by
  norm_num [taoSection7PascalPrimeSourceMass, pascalGeom2PairMass]

theorem taoSection7PascalPrimeSourceMass_add_two (n : ℕ) :
    taoSection7PascalPrimeSourceMass (n + 2) =
      taoSection7PascalPrimeMassOn n := by
  have hb2 : 2 ≤ n + 2 := by omega
  rw [← taoSection7PascalPrimeMassOn_sub_two_eq_source hb2]
  congr 1

theorem taoSection7_arithGeom_three_tsum (r : ℝ) (hr : ‖r‖ < 1) :
    (∑' n : ℕ, (((n : ℕ) : ℝ) + 3) * r ^ n) =
      1 / (1 - r) ^ 2 + 2 * (1 / (1 - r)) := by
  have hn1 : Summable fun n : ℕ => (((n : ℕ) : ℝ) + 1) * r ^ n := by
    simpa using
      (summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r) hr)
  have hc : Summable fun n : ℕ => (2 : ℝ) * r ^ n :=
    (summable_geometric_of_norm_lt_one hr).mul_left 2
  have hchoose :
      (∑' n : ℕ, (((n : ℕ) : ℝ) + 1) * r ^ n) =
        1 / (1 - r) ^ 2 := by
    have h :=
      tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 (r := r) hr
    norm_num at h
    rw [h]
    ring
  calc
    (∑' n : ℕ, (((n : ℕ) : ℝ) + 3) * r ^ n)
        = ∑' n : ℕ,
            ((((n : ℕ) : ℝ) + 1) * r ^ n + (2 : ℝ) * r ^ n) := by
          apply tsum_congr
          intro n
          ring
    _ = (∑' n : ℕ, (((n : ℕ) : ℝ) + 1) * r ^ n) +
          ∑' n : ℕ, (2 : ℝ) * r ^ n := by
          rw [hn1.tsum_add hc]
    _ = 1 / (1 - r) ^ 2 + 2 * (1 / (1 - r)) := by
          rw [hchoose]
          rw [tsum_mul_left]
          rw [tsum_geometric_of_norm_lt_one hr]
          ring

theorem taoSection7PascalPrimeMassOn_tail_pow_21_div_20
    (n : ℕ) :
    taoSection7PascalPrimeMassOn (n + 2) * (21 / 20 : ℝ) ^ (n + 2 + 2) =
      (4 / 3 : ℝ) * (21 / 40 : ℝ) ^ 4 *
        ((((n : ℕ) : ℝ) + 3) * (21 / 40 : ℝ) ^ n) := by
  rw [taoSection7PascalPrimeMassOn_succ_succ]
  rw [taoSection7PascalMassOn_eq]
  rw [show n + 2 + 2 = n + 4 by omega]
  rw [show (1 / 2 : ℝ) ^ (n + 4) =
      (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ 4 by rw [pow_add]]
  rw [show (21 / 20 : ℝ) ^ (n + 4) =
      (21 / 20 : ℝ) ^ n * (21 / 20 : ℝ) ^ 4 by rw [pow_add]]
  have hpow :
      (1 / 2 : ℝ) ^ n * (21 / 20 : ℝ) ^ n =
        (21 / 40 : ℝ) ^ n := by
    rw [← mul_pow]
    norm_num
  have hpow4 :
      (1 / 2 : ℝ) ^ 4 * (21 / 20 : ℝ) ^ 4 =
        (21 / 40 : ℝ) ^ 4 := by
    rw [← mul_pow]
    norm_num
  calc
    (4 / 3 : ℝ) *
          (((n + 2 + 1 : ℕ) : ℝ) *
            ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ 4)) *
        ((21 / 20 : ℝ) ^ n * (21 / 20 : ℝ) ^ 4)
        = (4 / 3 : ℝ) * (((n : ℕ) : ℝ) + 3) *
          (((1 / 2 : ℝ) ^ n * (21 / 20 : ℝ) ^ n) *
            ((1 / 2 : ℝ) ^ 4 * (21 / 20 : ℝ) ^ 4)) := by
          norm_num
          ring
    _ = (4 / 3 : ℝ) * (((n : ℕ) : ℝ) + 3) *
          ((21 / 40 : ℝ) ^ n * (21 / 40 : ℝ) ^ 4) := by
          rw [hpow, hpow4]
    _ = (4 / 3 : ℝ) * (21 / 40 : ℝ) ^ 4 *
        ((((n : ℕ) : ℝ) + 3) * (21 / 40 : ℝ) ^ n) := by
          ring

theorem summable_taoSection7PascalPrimeSourceMass_pow_21_div_20 :
    Summable fun b : ℕ =>
      taoSection7PascalPrimeSourceMass b * (21 / 20 : ℝ) ^ b := by
  apply (summable_nat_add_iff 2).1
  have hr : ‖(21 / 40 : ℝ)‖ < 1 := by norm_num
  have hn1 :
      Summable fun n : ℕ =>
        (((n : ℕ) : ℝ) + 1) * (21 / 40 : ℝ) ^ n := by
    simpa using
      (summable_choose_mul_geometric_of_norm_lt_one
        (R := ℝ) 1 (r := (21 / 40 : ℝ)) hr)
  have hc : Summable fun n : ℕ => (2 : ℝ) * (21 / 40 : ℝ) ^ n :=
    (summable_geometric_of_norm_lt_one hr).mul_left 2
  have hbase :
      Summable fun n : ℕ =>
        (((n : ℕ) : ℝ) + 3) * (21 / 40 : ℝ) ^ n := by
    refine (hn1.add hc).congr ?_
    intro n
    ring
  have htail :
      Summable fun n : ℕ =>
        taoSection7PascalPrimeMassOn (n + 2) *
          (21 / 20 : ℝ) ^ (n + 2 + 2) := by
    refine (hbase.mul_left ((4 / 3 : ℝ) * (21 / 40 : ℝ) ^ 4)).congr ?_
    intro n
    exact (taoSection7PascalPrimeMassOn_tail_pow_21_div_20 n).symm
  have hprime :
      Summable fun n : ℕ =>
        taoSection7PascalPrimeMassOn n * (21 / 20 : ℝ) ^ (n + 2) := by
    apply (summable_nat_add_iff 2).1
    simpa using htail
  have hsource_tail :
      Summable fun n : ℕ =>
        taoSection7PascalPrimeSourceMass (n + 2) *
          (21 / 20 : ℝ) ^ (n + 2) := by
    refine hprime.congr ?_
    intro n
    rw [taoSection7PascalPrimeSourceMass_add_two]
  simpa using hsource_tail

theorem tsum_taoSection7PascalPrimeSourceMass_pow_21_div_20 :
    (∑' b : ℕ,
      taoSection7PascalPrimeSourceMass b * (21 / 20 : ℝ) ^ b) =
      3589593 / 2888000 := by
  let f : ℕ → ℝ :=
    fun b => taoSection7PascalPrimeSourceMass b * (21 / 20 : ℝ) ^ b
  have hsrc : Summable f :=
    summable_taoSection7PascalPrimeSourceMass_pow_21_div_20
  have htail_src : Summable fun n : ℕ => f (n + 1) := by
    simpa using (summable_nat_add_iff 1).2 hsrc
  have hsplit_src :
      (∑' b : ℕ, f b) = f 0 + f 1 + ∑' n : ℕ, f (n + 2) := by
    rw [hsrc.tsum_eq_zero_add]
    rw [htail_src.tsum_eq_zero_add]
    ring
  have hsource_to_prime :
      (∑' n : ℕ, f (n + 2)) =
        ∑' n : ℕ,
          taoSection7PascalPrimeMassOn n * (21 / 20 : ℝ) ^ (n + 2) := by
    apply tsum_congr
    intro n
    dsimp [f]
    rw [taoSection7PascalPrimeSourceMass_add_two]
  have hsource_tail_summ : Summable fun n : ℕ => f (n + 2) := by
    simpa using (summable_nat_add_iff 2).2 hsrc
  have hprime_summ :
      Summable fun n : ℕ =>
        taoSection7PascalPrimeMassOn n * (21 / 20 : ℝ) ^ (n + 2) := by
    refine hsource_tail_summ.congr ?_
    intro n
    dsimp [f]
    rw [taoSection7PascalPrimeSourceMass_add_two]
  have hprime_tail1 :
      Summable fun n : ℕ =>
        taoSection7PascalPrimeMassOn (n + 1) *
          (21 / 20 : ℝ) ^ (n + 1 + 2) := by
    simpa using (summable_nat_add_iff 1).2 hprime_summ
  have hsplit_prime :
      (∑' n : ℕ,
        taoSection7PascalPrimeMassOn n * (21 / 20 : ℝ) ^ (n + 2)) =
        taoSection7PascalPrimeMassOn 0 * (21 / 20 : ℝ) ^ (0 + 2) +
          taoSection7PascalPrimeMassOn 1 * (21 / 20 : ℝ) ^ (1 + 2) +
          ∑' n : ℕ,
            taoSection7PascalPrimeMassOn (n + 2) *
              (21 / 20 : ℝ) ^ (n + 2 + 2) := by
    rw [hprime_summ.tsum_eq_zero_add]
    rw [hprime_tail1.tsum_eq_zero_add]
    ring
  have hr : ‖(21 / 40 : ℝ)‖ < 1 := by norm_num
  have htail_exact :
      (∑' n : ℕ,
        taoSection7PascalPrimeMassOn (n + 2) *
          (21 / 20 : ℝ) ^ (n + 2 + 2)) =
        (4 / 3 : ℝ) * (21 / 40 : ℝ) ^ 4 *
          (1 / (1 - (21 / 40 : ℝ)) ^ 2 +
            2 * (1 / (1 - (21 / 40 : ℝ)))) := by
    calc
      (∑' n : ℕ,
        taoSection7PascalPrimeMassOn (n + 2) *
          (21 / 20 : ℝ) ^ (n + 2 + 2))
          = ∑' n : ℕ,
              (4 / 3 : ℝ) * (21 / 40 : ℝ) ^ 4 *
                ((((n : ℕ) : ℝ) + 3) * (21 / 40 : ℝ) ^ n) := by
            apply tsum_congr
            intro n
            exact taoSection7PascalPrimeMassOn_tail_pow_21_div_20 n
      _ = (4 / 3 : ℝ) * (21 / 40 : ℝ) ^ 4 *
            (∑' n : ℕ, (((n : ℕ) : ℝ) + 3) * (21 / 40 : ℝ) ^ n) := by
            rw [tsum_mul_left]
      _ = (4 / 3 : ℝ) * (21 / 40 : ℝ) ^ 4 *
          (1 / (1 - (21 / 40 : ℝ)) ^ 2 +
            2 * (1 / (1 - (21 / 40 : ℝ)))) := by
            rw [taoSection7_arithGeom_three_tsum (21 / 40 : ℝ) hr]
  rw [hsplit_src, hsource_to_prime, hsplit_prime, htail_exact]
  norm_num [f, taoSection7PascalPrimeSourceMass_zero,
    taoSection7PascalPrimeSourceMass_one,
    taoSection7PascalPrimeMassOn_zero, taoSection7PascalPrimeMassOn_one]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Section7WhiteHitSplit
section
namespace Erdos1135

namespace Tao

noncomputable def taoSection7WhiteHitIndicator
    (W : ℕ → ℤ → Prop) (j : ℕ) (l : ℤ) : ℕ := by
  classical
  exact if W j l then 1 else 0

theorem taoSection7WhiteHitCountFrom_append_noThree
    (W : ℕ → ℤ → Prop) (j s : ℕ) :
    ∀ (pre rest : List ℕ),
      taoSection7NoThree pre →
        taoSection7WhiteHitCountFrom W j s (pre ++ rest) =
          taoSection7WhiteHitCountFrom W (j + pre.length) (s + pre.sum) rest := by
  intro pre
  induction pre generalizing j s with
  | nil =>
      intro rest _hpre
      simp
  | cons b pre ih =>
      intro rest hpre
      have hb : b ≠ 3 := hpre b (by simp)
      have htail : taoSection7NoThree pre := by
        intro x hx
        exact hpre x (by simp [hx])
      simp [taoSection7WhiteHitCountFrom, hb]
      rw [ih (j + 1) (s + b) rest htail]
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem taoSection7WhiteHitCountFrom_cons_three
    (W : ℕ → ℤ → Prop) (j s : ℕ) (rest : List ℕ) :
    taoSection7WhiteHitCountFrom W j s (3 :: rest) =
      taoSection7WhiteHitIndicator W j (Int.ofNat (s + 3)) +
        taoSection7WhiteHitCountFrom W (j + 1) (s + 3) rest := by
  classical
  simp [taoSection7WhiteHitIndicator, taoSection7WhiteHitCountFrom]

theorem taoSection7WhiteHitCountFrom_split_first_three
    (W : ℕ → ℤ → Prop) (j s : ℕ)
    (pre rest : List ℕ) (hpre : taoSection7NoThree pre) :
    taoSection7WhiteHitCountFrom W j s (pre ++ 3 :: rest) =
      taoSection7WhiteHitIndicator W
        (j + pre.length) (Int.ofNat (s + pre.sum + 3)) +
        taoSection7WhiteHitCountFrom W
          (j + pre.length + 1) (s + pre.sum + 3) rest := by
  rw [taoSection7WhiteHitCountFrom_append_noThree W j s pre (3 :: rest) hpre]
  rw [taoSection7WhiteHitCountFrom_cons_three]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.HoldPoint
section
namespace Erdos1135

namespace Tao

structure TaoSection7RenewalPoint where
  j : ℕ+
  l : ℤ
deriving DecidableEq, Repr

namespace TaoSection7RenewalPoint

theorem ext {p q : TaoSection7RenewalPoint} (hj : p.j = q.j) (hl : p.l = q.l) : p = q := by
  cases p
  cases q
  simp_all

def add (p h : TaoSection7RenewalPoint) : TaoSection7RenewalPoint :=
  { j := p.j + h.j
    l := p.l + h.l }

instance : Add TaoSection7RenewalPoint where
  add := add

@[simp] theorem add_j (p h : TaoSection7RenewalPoint) :
    (p + h).j = p.j + h.j :=
  rfl

@[simp] theorem add_l (p h : TaoSection7RenewalPoint) :
    (p + h).l = p.l + h.l :=
  rfl

end TaoSection7RenewalPoint

namespace TaoSection7HoldPoint

end TaoSection7HoldPoint

def taoSection7ShiftIndex (j : ℕ+) (n : ℕ) : ℕ+ :=
  ⟨(j : ℕ) + n, Nat.add_pos_left j.2 n⟩

theorem shiftIndex_coe (j : ℕ+) (n : ℕ) :
    (taoSection7ShiftIndex j n : ℕ) = (j : ℕ) + n := rfl

@[simp] theorem taoSection7ShiftIndex_one_zero (n : ℕ) :
    taoSection7ShiftIndex (1 : ℕ+) n =
      ⟨n + 1, Nat.succ_pos n⟩ := by
  apply Subtype.ext
  simp [taoSection7ShiftIndex]
  omega

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QFinite
section
namespace Erdos1135

namespace Tao

noncomputable def taoSection7QWhiteIndicator
    (W : TaoSection7RenewalPoint → Prop) (p : TaoSection7RenewalPoint) : ℕ := by
  classical
  exact if W p then 1 else 0

noncomputable def taoSection7QWhiteFactor
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) : ℝ := by
  classical
  exact if W p then Real.exp (-(epsilon ^ 3)) else 1

theorem taoSection7QWhiteFactor_eq_exp_indicator
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    taoSection7QWhiteFactor epsilon W p =
      Real.exp (-(epsilon ^ 3) * (taoSection7QWhiteIndicator W p : ℝ)) := by
  classical
  by_cases hp : W p
  · simp [taoSection7QWhiteFactor, taoSection7QWhiteIndicator, hp]
  · simp [taoSection7QWhiteFactor, taoSection7QWhiteIndicator, hp]

theorem taoSection7QWhiteFactor_nonneg
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    0 ≤ taoSection7QWhiteFactor epsilon W p := by
  rw [taoSection7QWhiteFactor_eq_exp_indicator]
  exact Real.exp_nonneg _

theorem taoSection7QWhiteFactor_le_one
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop) (p : TaoSection7RenewalPoint) :
    taoSection7QWhiteFactor epsilon W p ≤ 1 := by
  rw [taoSection7QWhiteFactor_eq_exp_indicator]
  refine Real.exp_le_one_iff.mpr ?_
  have hpow : 0 ≤ epsilon ^ 3 := pow_nonneg hepsilon 3
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpow) (Nat.cast_nonneg _)

noncomputable def taoSection7QWhiteVisitCount
    (W : TaoSection7RenewalPoint → Prop) :
    TaoSection7RenewalPoint → List TaoSection7RenewalPoint → ℕ
  | p, [] => taoSection7QWhiteIndicator W p
  | p, h :: hs =>
      taoSection7QWhiteIndicator W p +
        taoSection7QWhiteVisitCount W (p + h) hs

noncomputable def taoSection7QFinite
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop) :
    TaoSection7RenewalPoint → List TaoSection7RenewalPoint → ℝ
  | p, [] => taoSection7QWhiteFactor epsilon W p
  | p, h :: hs =>
      taoSection7QWhiteFactor epsilon W p *
        taoSection7QFinite epsilon W (p + h) hs

theorem taoSection7QFinite_nil
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    taoSection7QFinite epsilon W p [] =
      taoSection7QWhiteFactor epsilon W p :=
  rfl

theorem taoSection7QFinite_cons
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p h : TaoSection7RenewalPoint) (hs : List TaoSection7RenewalPoint) :
    taoSection7QFinite epsilon W p (h :: hs) =
      taoSection7QWhiteFactor epsilon W p *
        taoSection7QFinite epsilon W (p + h) hs :=
  rfl

theorem taoSection7QFinite_eq_exp_count
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop) :
    ∀ p holds,
      taoSection7QFinite epsilon W p holds =
        Real.exp (-(epsilon ^ 3) *
          (taoSection7QWhiteVisitCount W p holds : ℝ)) := by
  intro p holds
  induction holds generalizing p with
  | nil =>
      simp [taoSection7QFinite, taoSection7QWhiteVisitCount,
        taoSection7QWhiteFactor_eq_exp_indicator]
  | cons h hs ih =>
      rw [taoSection7QFinite_cons, ih]
      rw [taoSection7QWhiteFactor_eq_exp_indicator, ← Real.exp_add]
      congr 1
      simp [taoSection7QWhiteVisitCount, Nat.cast_add]
      ring

theorem taoSection7QFinite_nonneg
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) (holds : List TaoSection7RenewalPoint) :
    0 ≤ taoSection7QFinite epsilon W p holds := by
  rw [taoSection7QFinite_eq_exp_count]
  exact Real.exp_nonneg _

theorem taoSection7QFinite_le_one
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) (holds : List TaoSection7RenewalPoint) :
    taoSection7QFinite epsilon W p holds ≤ 1 := by
  rw [taoSection7QFinite_eq_exp_count]
  refine Real.exp_le_one_iff.mpr ?_
  have hpow : 0 ≤ epsilon ^ 3 := pow_nonneg hepsilon 3
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpow) (Nat.cast_nonneg _)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.SourceListBridge
section
namespace Erdos1135

namespace Tao

def taoSection7SourceBlocks : List (List ℕ) → List ℕ
  | [] => []
  | pre :: pres => pre ++ 3 :: taoSection7SourceBlocks pres

def taoSection7SourceHitPoint
    (j : ℕ+) (s : ℕ) (pre : List ℕ) : TaoSection7RenewalPoint :=
  { j := taoSection7ShiftIndex j pre.length
    l := Int.ofNat (s + pre.sum + 3) }

def taoSection7HoldIncrementOfPrefix
    (pre : List ℕ) : TaoSection7RenewalPoint :=
  { j := taoSection7ShiftIndex (1 : ℕ+) pre.length
    l := Int.ofNat (pre.sum + 3) }

def taoSection7HoldIncrementsOfPrefixes
    (pres : List (List ℕ)) : List TaoSection7RenewalPoint :=
  pres.map taoSection7HoldIncrementOfPrefix

def taoSection7SourceWhiteRenewal
    (W : ℕ → ℤ → Prop) : TaoSection7RenewalPoint → Prop :=
  fun p => W (p.j : ℕ) p.l

@[simp] theorem taoSection7SourceHitPoint_tail_eq_add
    (j : ℕ+) (s : ℕ) (pre next : List ℕ) :
    taoSection7SourceHitPoint
        (taoSection7ShiftIndex j (pre.length + 1))
        (s + pre.sum + 3) next =
      taoSection7SourceHitPoint j s pre +
        taoSection7HoldIncrementOfPrefix next := by
  apply TaoSection7RenewalPoint.ext
  · apply Subtype.ext
    change
      ((taoSection7ShiftIndex
          (taoSection7ShiftIndex j (pre.length + 1)) next.length : ℕ+) : ℕ) =
        (((taoSection7ShiftIndex j pre.length : ℕ+) +
          (taoSection7ShiftIndex (1 : ℕ+) next.length : ℕ+)) : ℕ+)
    rw [PNat.add_coe]
    simp only [shiftIndex_coe, PNat.one_coe]
    omega
  · simp [taoSection7SourceHitPoint, taoSection7HoldIncrementOfPrefix]
    omega

theorem taoSection7WhiteHitCountFrom_blocks_eq_qvisit
    (W : ℕ → ℤ → Prop) :
    ∀ (j : ℕ+) (s : ℕ) (pre : List ℕ) (pres : List (List ℕ)),
      taoSection7NoThree pre →
        (∀ q ∈ pres, taoSection7NoThree q) →
          taoSection7WhiteHitCountFrom W (j : ℕ) s
              (taoSection7SourceBlocks (pre :: pres)) =
            taoSection7QWhiteVisitCount (taoSection7SourceWhiteRenewal W)
              (taoSection7SourceHitPoint j s pre)
              (taoSection7HoldIncrementsOfPrefixes pres) := by
  intro j s pre pres
  induction pres generalizing j s pre with
  | nil =>
      intro hpre _hpres
      simp only [taoSection7SourceBlocks, taoSection7HoldIncrementsOfPrefixes,
        List.map_nil]
      rw [taoSection7WhiteHitCountFrom_split_first_three W (j : ℕ) s pre [] hpre]
      simp [taoSection7QWhiteVisitCount, taoSection7QWhiteIndicator,
        taoSection7WhiteHitIndicator, taoSection7WhiteHitCountFrom,
        taoSection7SourceWhiteRenewal, taoSection7SourceHitPoint,
        shiftIndex_coe, Nat.cast_list_sum]
      rfl
  | cons next rest ih =>
      intro hpre hpres
      have hnext : taoSection7NoThree next := hpres next (by simp)
      have hrest : ∀ q ∈ rest, taoSection7NoThree q := by
        intro q hq
        exact hpres q (by simp [hq])
      rw [taoSection7SourceBlocks]
      rw [taoSection7WhiteHitCountFrom_split_first_three W (j : ℕ) s pre
        (taoSection7SourceBlocks (next :: rest)) hpre]
      have htail :
          taoSection7WhiteHitCountFrom W
              ((j : ℕ) + pre.length + 1) (s + pre.sum + 3)
              (taoSection7SourceBlocks (next :: rest)) =
            taoSection7QWhiteVisitCount (taoSection7SourceWhiteRenewal W)
              (taoSection7SourceHitPoint
                (taoSection7ShiftIndex j (pre.length + 1))
                (s + pre.sum + 3) next)
              (taoSection7HoldIncrementsOfPrefixes rest) := by
        simpa [shiftIndex_coe, Nat.add_assoc] using
          ih (taoSection7ShiftIndex j (pre.length + 1))
            (s + pre.sum + 3) next hnext hrest
      rw [htail]
      rw [taoSection7SourceHitPoint_tail_eq_add]
      simp [taoSection7HoldIncrementsOfPrefixes, taoSection7QWhiteVisitCount,
        taoSection7QWhiteIndicator, taoSection7WhiteHitIndicator,
        taoSection7SourceWhiteRenewal, taoSection7SourceHitPoint,
        shiftIndex_coe, Nat.cast_list_sum]
      have harg :
          (↑s + ↑pre.sum + 3 : ℤ) =
            (↑s + (List.map Nat.cast pre).sum + 3 : ℤ) := by
        rw [Nat.cast_list_sum]
      by_cases hw :
          W ((j : ℕ) + pre.length) (↑s + ↑pre.sum + 3 : ℤ)
      · have hw' :
            W ((j : ℕ) + pre.length)
              (↑s + (List.map Nat.cast pre).sum + 3 : ℤ) := by
          simpa [← harg] using hw
        simp [hw']
      · have hw' :
            ¬ W ((j : ℕ) + pre.length)
              (↑s + (List.map Nat.cast pre).sum + 3 : ℤ) := by
          intro h
          exact hw (by simpa [harg] using h)
        simp [hw']

theorem taoSection7WhiteHitCount_blocks_eq_qvisit
    (W : ℕ → ℤ → Prop)
    (pre : List ℕ) (pres : List (List ℕ))
    (hpre : taoSection7NoThree pre)
    (hpres : ∀ q ∈ pres, taoSection7NoThree q) :
    taoSection7WhiteHitCount W (taoSection7SourceBlocks (pre :: pres)) =
      taoSection7QWhiteVisitCount (taoSection7SourceWhiteRenewal W)
        (taoSection7SourceHitPoint (1 : ℕ+) 0 pre)
        (taoSection7HoldIncrementsOfPrefixes pres) := by
  simpa [taoSection7WhiteHitCount] using
    taoSection7WhiteHitCountFrom_blocks_eq_qvisit W
      (1 : ℕ+) 0 pre pres hpre hpres

theorem taoSection7WhiteHitPenalty_blocks_eq_qfinite
    (epsilon : ℝ) (W : ℕ → ℤ → Prop)
    (pre : List ℕ) (pres : List (List ℕ))
    (hpre : taoSection7NoThree pre)
    (hpres : ∀ q ∈ pres, taoSection7NoThree q) :
    taoSection7WhiteHitPenalty epsilon W (taoSection7SourceBlocks (pre :: pres)) =
      taoSection7QFinite epsilon (taoSection7SourceWhiteRenewal W)
        (taoSection7SourceHitPoint (1 : ℕ+) 0 pre)
        (taoSection7HoldIncrementsOfPrefixes pres) := by
  rw [taoSection7WhiteHitPenalty, taoSection7WhiteHitPenaltyFrom]
  rw [taoSection7QFinite_eq_exp_count]
  have hcount :
      taoSection7WhiteHitCountFrom W 1 0
          (taoSection7SourceBlocks (pre :: pres)) =
        taoSection7QWhiteVisitCount (taoSection7SourceWhiteRenewal W)
          (taoSection7SourceHitPoint (1 : ℕ+) 0 pre)
          (taoSection7HoldIncrementsOfPrefixes pres) := by
    simpa [taoSection7WhiteHitCount] using
      taoSection7WhiteHitCount_blocks_eq_qvisit W pre pres hpre hpres
  rw [hcount]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Section7SourceFThreeQFinite
section
namespace Erdos1135

namespace Tao

def taoSection7SourceWhiteW
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) :
    ℕ → ℤ → Prop :=
  fun j l =>
    ∃ hj : 0 < j,
      taoSection7White epsilon
        (taoSection7ThetaResidue n xi ⟨j, hj⟩ l)

theorem norm_taoForwardDFTKernel_eq_one
    {N : ℕ} [NeZero N] (x xi : ZMod N) :
    ‖taoForwardDFTKernel x xi‖ = 1 := by
  simp [taoForwardDFTKernel, ZMod.stdAddChar]
  exact Circle.norm_coe _

theorem norm_taoSection7PairAverage_le_one
    (n : ℕ) (xi x : ZMod (3 ^ n)) :
    ‖taoSection7PairAverage n xi x‖ ≤ 1 := by
  unfold taoSection7PairAverage
  calc
    ‖(1 / 2 : ℂ) * taoForwardDFTKernel ((5 : ZMod (3 ^ n)) * x) xi +
        (1 / 2 : ℂ) * taoForwardDFTKernel ((7 : ZMod (3 ^ n)) * x) xi‖
        ≤ ‖(1 / 2 : ℂ) * taoForwardDFTKernel ((5 : ZMod (3 ^ n)) * x) xi‖ +
            ‖(1 / 2 : ℂ) * taoForwardDFTKernel ((7 : ZMod (3 ^ n)) * x) xi‖ := by
          exact norm_add_le _ _
    _ = 1 := by
          rw [norm_mul, norm_mul]
          rw [norm_taoForwardDFTKernel_eq_one, norm_taoForwardDFTKernel_eq_one]
          norm_num

theorem norm_taoSection7FThree_le_one
    (n : ℕ) (xi x : ZMod (3 ^ n)) :
    ‖taoSection7FThree n xi x‖ ≤ 1 := by
  rw [norm_taoSection7FThree_eq_pairAverage]
  exact norm_taoSection7PairAverage_le_one n xi x

noncomputable def taoSection7SourceFThreeFactor
    (n : ℕ) (xi : ZMod (3 ^ n)) :
    ℕ → ℕ → ℕ → ℝ :=
  fun j s b =>
    if h : b = 3 ∧ 0 < j then
      ‖taoSection7FThree n xi
          (taoSection7PairX n ⟨j, h.2⟩ (Int.ofNat (s + b)))‖
    else
      1

theorem taoSection7SourceFThreeFactor_nonneg
    (n : ℕ) (xi : ZMod (3 ^ n)) :
    ∀ j s b, 0 ≤ taoSection7SourceFThreeFactor n xi j s b := by
  intro j s b
  unfold taoSection7SourceFThreeFactor
  split
  · exact norm_nonneg _
  · norm_num

theorem taoSection7SourceFThreeFactor_le_one
    (n : ℕ) (xi : ZMod (3 ^ n)) :
    ∀ j s b, taoSection7SourceFThreeFactor n xi j s b ≤ 1 := by
  intro j s b
  by_cases h : b = 3 ∧ 0 < j
  · rw [taoSection7SourceFThreeFactor, dite_eq_left h]
    exact norm_taoSection7FThree_le_one
      n xi (taoSection7PairX n ⟨j, h.2⟩ (Int.ofNat (s + b)))
  · rw [taoSection7SourceFThreeFactor, dite_eq_right h]

theorem taoSection7SourceFThreeFactor_hit_bound
    (n : ℕ) (xi : ZMod (3 ^ n)) {epsilon : ℝ}
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1) :
    ∀ j s b,
      b = 3 ∧ taoSection7SourceWhiteW n xi epsilon j (Int.ofNat (s + b)) →
        taoSection7SourceFThreeFactor n xi j s b ≤
          Real.exp (-(epsilon ^ 3)) := by
  intro j s b hhit
  rcases hhit with ⟨hb, hj, hwhite⟩
  unfold taoSection7SourceFThreeFactor
  rw [dite_eq_left ⟨hb, hj⟩]
  exact norm_taoSection7FThree_point_le_exp_neg_cube_of_white
    n xi ⟨j, hj⟩ (Int.ofNat (s + b)) hepsilon0 hepsilon1 hwhite

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Section7SourceLaw
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

theorem syracPMF_zero_eq_geom2PNatListPMF_map_taoSection7OffsetZMod :
    syracPMF 0 =
      (geom2PNatListPMF 0).map (fun as => taoSection7OffsetZMod 0 as) := by
  rw [syracPMF, geom2PNatListPMF, PMF.pure_map]
  simp [taoSection7OffsetZMod]

theorem syracPMF_succ_eq_geom2PNatListPMF_map_taoSection7OffsetZMod
    (n : ℕ)
    (h : syracPMF n =
      (geom2PNatListPMF n).map (fun as => taoSection7OffsetZMod n as)) :
    syracPMF (n + 1) =
      (geom2PNatListPMF (n + 1)).map
        (fun as => taoSection7OffsetZMod (n + 1) as) := by
  rw [syracPMF, h, PMF.bind_map]
  change
    (geom2PNatListPMF n).bind (fun as =>
      geom2PNat.bind (fun a =>
        PMF.pure (syracStep n (taoSection7OffsetZMod n as) a))) =
    (geom2PNatListPMF (n + 1)).map
      (fun as => taoSection7OffsetZMod (n + 1) as)
  rw [PMF.bind_comm]
  rw [geom2PNatListPMF, PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp]
  simp only [PMF.map]
  congr 1
  funext as
  simp [Function.comp_apply, taoSection7OffsetZMod_cons]

theorem syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod (n : ℕ) :
    syracPMF n =
      (geom2PNatListPMF n).map (fun as => taoSection7OffsetZMod n as) := by
  induction n with
  | zero =>
      exact syracPMF_zero_eq_geom2PNatListPMF_map_taoSection7OffsetZMod
  | succ n ih =>
      exact syracPMF_succ_eq_geom2PNatListPMF_map_taoSection7OffsetZMod n ih

theorem pmf_summable_toReal {α : Type*} (p : PMF α) :
    Summable fun a : α => (p a).toReal := by
  refine ENNReal.summable_toReal ?_
  rw [PMF.tsum_coe p]
  norm_num

theorem pmf_map_apply_toReal_tsum {α β : Type*} [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    ((p.map f) b).toReal =
      ∑' a : α, if b = f a then (p a).toReal else 0 := by
  classical
  calc
    ((p.map f) b).toReal
        = ∑' a : α,
            @ite ℝ (b = f a) (Classical.propDecidable (b = f a)) (p a).toReal 0 := by
            rw [PMF.map_apply]
            rw [ENNReal.tsum_toReal_eq]
            · apply tsum_congr
              intro a
              by_cases h : b = f a <;> simp [h]
            · intro a
              by_cases h : b = f a <;> simp [h, PMF.apply_ne_top p a]
    _ = ∑' a : α, if b = f a then (p a).toReal else 0 := by
            apply tsum_congr
            intro a
            by_cases h : b = f a <;> simp [h]

private theorem source_kernel_indicator_summable {α β : Type*} [DecidableEq β]
    (p : PMF α) (f : α → β) (w : β → ℂ) (b : β) :
    Summable fun a : α =>
      w b * ((if b = f a then (p a).toReal else 0 : ℝ) : ℂ) := by
  classical
  have htop_classical :
      (∑' a : α,
        @ite ENNReal (b = f a) (Classical.propDecidable (b = f a)) (p a) 0) ≠ ⊤ := by
    simpa [PMF.map_apply] using PMF.apply_ne_top (p.map f) b
  have htop : (∑' a : α, if b = f a then p a else 0) ≠ ⊤ := by
    have heq : (∑' a : α, if b = f a then p a else 0) =
        ∑' a : α,
          @ite ENNReal (b = f a) (Classical.propDecidable (b = f a)) (p a) 0 := by
      apply tsum_congr
      intro a
      by_cases h : b = f a <;> simp [h]
    rw [heq]
    exact htop_classical
  have hreal : Summable fun a : α =>
      (if b = f a then p a else 0 : ENNReal).toReal :=
    ENNReal.summable_toReal htop
  have hreal' : Summable fun a : α =>
      if b = f a then (p a).toReal else 0 := by
    refine hreal.congr ?_
    intro a
    by_cases h : b = f a <;> simp [h]
  have hcomplex : Summable fun a : α =>
      ((if b = f a then (p a).toReal else 0 : ℝ) : ℂ) := by
    simpa using Complex.ofRealCLM.summable hreal'
  exact Summable.mul_left (w b) hcomplex

theorem finite_kernel_indicator_sum {α β : Type*} [Fintype β] [DecidableEq β]
    (p : PMF α) (f : α → β) (w : β → ℂ) :
    (∑ b : β, w b * (((p.map f) b).toReal : ℂ)) =
      ∑' a : α, w (f a) * (((p a).toReal : ℝ) : ℂ) := by
  classical
  calc
    (∑ b : β, w b * (((p.map f) b).toReal : ℂ))
        = ∑ b : β, w b * (∑' a : α,
              ((if b = f a then (p a).toReal else 0 : ℝ) : ℂ)) := by
            apply Finset.sum_congr rfl
            intro b _hb
            rw [pmf_map_apply_toReal_tsum p f b]
            rw [Complex.ofReal_tsum]
    _ = ∑ b : β, ∑' a : α,
            w b * ((if b = f a then (p a).toReal else 0 : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro b _hb
            rw [tsum_mul_left]
    _ = ∑' a : α, ∑ b : β,
            w b * ((if b = f a then (p a).toReal else 0 : ℝ) : ℂ) := by
            simpa using
              (Summable.tsum_finsetSum (s := (Finset.univ : Finset β))
                (f := fun b a =>
                  w b * ((if b = f a then (p a).toReal else 0 : ℝ) : ℂ))
                (fun b _hb => source_kernel_indicator_summable p f w b)).symm
    _ = ∑' a : α, w (f a) * (((p a).toReal : ℝ) : ℂ) := by
            apply tsum_congr
            intro a
            rw [Finset.sum_eq_single_of_mem (f a) (Finset.mem_univ (f a))]
            · simp
            · intro b _hb hb
              simp [hb]

theorem dft_map_source_sum_core {α : Type*} {N : ℕ} [NeZero N]
    (p : PMF α) (f : α → ZMod N) (ξ : ZMod N) :
    (∑ x : ZMod N,
        taoForwardDFTKernel x ξ * (((p.map f) x).toReal : ℂ)) =
      ∑' a : α,
        taoForwardDFTKernel (f a) ξ * (((p a).toReal : ℝ) : ℂ) := by
  exact finite_kernel_indicator_sum p f (fun x => taoForwardDFTKernel x ξ)

theorem tao_dft_pmfComplexMass_map_apply {α : Type*} {N : ℕ} [NeZero N]
    (p : PMF α) (f : α → ZMod N) (ξ : ZMod N) :
    ZMod.dft (pmfComplexMass (p.map f)) ξ =
      ∑' a : α,
        taoForwardDFTKernel (f a) ξ * (((p a).toReal : ℝ) : ℂ) := by
  rw [tao_dft_pmfComplexMass_apply]
  exact dft_map_source_sum_core p f ξ

theorem dft_geom2PNatListPMF_map_taoSection7OffsetZMod_eq_schi
    (n : ℕ) (ξ : ZMod (3 ^ n)) :
    ZMod.dft
        (pmfComplexMass
          ((geom2PNatListPMF n).map (fun as => taoSection7OffsetZMod n as))) ξ =
      taoSection7SChi n ξ := by
  rw [tao_dft_pmfComplexMass_map_apply]
  unfold taoSection7SChi taoSection7CharacterTerm
  apply tsum_congr
  intro as
  ring

theorem TaoSection7CharacterBridgeStatement.source_law :
    TaoSection7CharacterBridgeStatement := by
  intro n _ xi _
  rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod n]
  exact dft_geom2PNatListPMF_map_taoSection7OffsetZMod_eq_schi n xi

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Section7SourcePairing
section
namespace Erdos1135

namespace Tao

noncomputable def taoSection7PascalSourcePMF : PMF ℕ :=
  geom2PNat.bind fun a =>
    geom2PNat.map fun b => (a : ℕ) + (b : ℕ)

noncomputable def taoSection7PascalSourceListPMF : ℕ → PMF (List ℕ)
  | 0 => PMF.pure []
  | m + 1 => taoSection7PascalSourcePMF.bind fun b =>
      (taoSection7PascalSourceListPMF m).map fun bs => b :: bs

theorem taoSection7PascalSourceListPMF_succ_apply_cons
    (m b : ℕ) (bs : List ℕ) :
    taoSection7PascalSourceListPMF (m + 1) (b :: bs) =
      taoSection7PascalSourcePMF b *
        taoSection7PascalSourceListPMF m bs := by
  classical
  rw [taoSection7PascalSourceListPMF, PMF.bind_apply]
  have hmap : ∀ b' : ℕ,
      ((taoSection7PascalSourceListPMF m).map fun cs => b' :: cs)
          (b :: bs) =
        if b = b' then taoSection7PascalSourceListPMF m bs else 0 := by
    intro b'
    rw [PMF.map_apply]
    by_cases h : b = b'
    · subst b'
      rw [tsum_eq_single bs]
      · simp
      · intro cs hcs
        have hc : ¬ b :: bs = b :: cs := by
          intro hcons
          exact hcs (List.cons.inj hcons).2.symm
        simp [hc]
    · have hnone : ∀ cs : List ℕ, ¬ b :: bs = b' :: cs := by
        intro cs hcons
        exact h (List.cons.inj hcons).1
      simp [h, hnone]
  calc
    (∑' b' : ℕ,
        taoSection7PascalSourcePMF b' *
          ((taoSection7PascalSourceListPMF m).map fun cs => b' :: cs)
            (b :: bs)) =
        ∑' b' : ℕ,
          taoSection7PascalSourcePMF b' *
            (if b = b' then taoSection7PascalSourceListPMF m bs else 0) := by
      apply tsum_congr
      intro b'
      rw [hmap b']
    _ = taoSection7PascalSourcePMF b *
          taoSection7PascalSourceListPMF m bs := by
      rw [tsum_eq_single b]
      · simp
      · intro b' hb'
        simp [hb'.symm]

theorem taoSection7PascalSourceListPMF_succ_apply_nil (m : ℕ) :
    taoSection7PascalSourceListPMF (m + 1) [] = 0 := by
  rw [taoSection7PascalSourceListPMF, PMF.bind_apply]
  rw [tsum_eq_zero_iff]
  intro b
  have hmap :
      ((taoSection7PascalSourceListPMF m).map fun bs => b :: bs) [] = 0 := by
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro bs
    simp
  rw [hmap, mul_zero]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Section7PairFiber
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable def taoSection7Geom2PairPMF : PMF (ℕ+ × ℕ+) :=
  geom2PNat.bind fun a₁ => geom2PNat.map fun a₂ => (a₁, a₂)

theorem taoSection7Geom2PairPMF_map_sum_eq_pascalSourcePMF :
    taoSection7Geom2PairPMF.map
        (fun a => (a.1 : ℕ) + (a.2 : ℕ)) =
      taoSection7PascalSourcePMF := by
  unfold taoSection7Geom2PairPMF taoSection7PascalSourcePMF
  rw [PMF.map_bind]
  apply congrArg (fun f : ℕ+ → PMF ℕ => geom2PNat.bind f)
  funext a₁
  rw [PMF.map_comp]
  change
    geom2PNat.map (fun a₂ : ℕ+ => (a₁ : ℕ) + (a₂ : ℕ)) =
      (geom2PNat.map fun a₂ : ℕ+ => (a₂ : ℕ)).map
        (fun b => (a₁ : ℕ) + b)
  rw [PMF.map_comp]
  rfl

theorem taoSection7Geom2PairPMF_apply_toReal (a₁ a₂ : ℕ+) :
    (taoSection7Geom2PairPMF (a₁, a₂)).toReal =
      geom2PNatPairMass a₁ a₂ := by
  classical
  rw [taoSection7Geom2PairPMF, PMF.bind_apply]
  rw [tsum_eq_single a₁]
  · rw [PMF.map_apply]
    rw [tsum_eq_single a₂]
    · simp [geom2PNatPairMass, ENNReal.toReal_mul]
    · intro b hb
      have hpair : ¬(a₁, a₂) = (a₁, b) := by
        intro h
        exact hb (Prod.ext_iff.mp h).2.symm
      simp [hpair]
  · intro a ha
    have hmap_zero :
        (geom2PNat.map fun b => (a, b)) (a₁, a₂) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro b
      have hpair : ¬(a₁, a₂) = (a, b) := by
        intro h
        exact ha (Prod.ext_iff.mp h).1.symm
      simp [hpair]
    simp [hmap_zero]

private def taoSection7FixedSumPairToIndex (b : ℕ) :
    {p : ℕ+ × ℕ+ // b = (p.1 : ℕ) + (p.2 : ℕ)} →
      {a : ℕ // a ∈ Finset.Icc 1 (b - 1)} :=
  fun p => ⟨(p.1.1 : ℕ), by
    rw [Finset.mem_Icc]
    constructor
    · exact p.1.1.2
    · have hp₂ : 0 < (p.1.2 : ℕ) := p.1.2.2
      omega⟩

private theorem taoSection7FixedSumPairToIndex_injective (b : ℕ) :
    Function.Injective (taoSection7FixedSumPairToIndex b) := by
  rintro ⟨⟨a₁, a₂⟩, ha⟩ ⟨⟨c₁, c₂⟩, hc⟩ h
  have h₁ : (a₁ : ℕ) = (c₁ : ℕ) :=
    congrArg (fun a : {a : ℕ // a ∈ Finset.Icc 1 (b - 1)} => (a : ℕ)) h
  have ha' : b = (a₁ : ℕ) + (a₂ : ℕ) := ha
  have hc' : b = (c₁ : ℕ) + (c₂ : ℕ) := hc
  have h₂ : (a₂ : ℕ) = (c₂ : ℕ) := by omega
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext h₁
  · exact Subtype.ext h₂

private theorem taoSection7FixedSumPairToIndex_surjective (b : ℕ) :
    Function.Surjective (taoSection7FixedSumPairToIndex b) := by
  rintro ⟨a, ha⟩
  rcases Finset.mem_Icc.mp ha with ⟨ha₁, hab⟩
  have hab' : a ≤ b := le_trans hab (Nat.sub_le b 1)
  have hba : 0 < b - a := by omega
  refine ⟨⟨(⟨a, ha₁⟩, ⟨b - a, hba⟩), ?_⟩, ?_⟩
  · exact (Nat.add_sub_of_le hab').symm
  · apply Subtype.ext
    rfl

private noncomputable def taoSection7FixedSumPairEquiv (b : ℕ) :
    {p : ℕ+ × ℕ+ // b = (p.1 : ℕ) + (p.2 : ℕ)} ≃
      {a : ℕ // a ∈ Finset.Icc 1 (b - 1)} :=
  Equiv.ofBijective (taoSection7FixedSumPairToIndex b)
    ⟨taoSection7FixedSumPairToIndex_injective b,
      taoSection7FixedSumPairToIndex_surjective b⟩

private theorem taoSection7FixedSumPair_mass
    (b : ℕ) (p : {p : ℕ+ × ℕ+ //
      b = (p.1 : ℕ) + (p.2 : ℕ)}) :
    (taoSection7Geom2PairPMF p.1).toReal =
      (1 / 2 : ℝ) ^ (p.1.1 : ℕ) *
        (1 / 2 : ℝ) ^ (b - (p.1.1 : ℕ)) := by
  rw [taoSection7Geom2PairPMF_apply_toReal]
  unfold geom2PNatPairMass
  rw [geom2PNat_apply_toReal, geom2PNat_apply_toReal]
  have hsub : b - (p.1.1 : ℕ) = (p.1.2 : ℕ) := by omega
  rw [hsub]

theorem taoSection7PascalSourcePMF_apply_toReal (b : ℕ) :
    (taoSection7PascalSourcePMF b).toReal =
      pascalGeom2PairMass b := by
  classical
  rw [← taoSection7Geom2PairPMF_map_sum_eq_pascalSourcePMF,
    pmf_map_apply_toReal_tsum]
  calc
    (∑' p : ℕ+ × ℕ+,
        if b = (p.1 : ℕ) + (p.2 : ℕ)
        then (taoSection7Geom2PairPMF p).toReal else 0) =
        ∑' p : {p : ℕ+ × ℕ+ //
          b = (p.1 : ℕ) + (p.2 : ℕ)},
          (taoSection7Geom2PairPMF p.1).toReal := by
      simpa only [Set.indicator, Set.mem_ofPred_eq] using!
        (tsum_subtype
          {p : ℕ+ × ℕ+ | b = (p.1 : ℕ) + (p.2 : ℕ)}
          (fun p => (taoSection7Geom2PairPMF p).toReal)).symm
    _ = ∑' a : {a : ℕ // a ∈ Finset.Icc 1 (b - 1)},
          (1 / 2 : ℝ) ^ a.1 * (1 / 2 : ℝ) ^ (b - a.1) := by
      rw [← (taoSection7FixedSumPairEquiv b).tsum_eq]
      exact tsum_congr (taoSection7FixedSumPair_mass b)
    _ = ∑ a ∈ Finset.Icc 1 (b - 1),
          (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - a) := by
      rw [tsum_fintype, ← Finset.attach_eq_univ]
      exact Finset.sum_attach (Finset.Icc 1 (b - 1))
        (fun a => (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - a))
    _ = pascalGeom2PairMass b := by
      rfl

noncomputable def taoSection7PairPhase
    (n : ℕ) (xi x : ZMod (3 ^ n)) (a₂ : ℕ+) : ℂ :=
  taoForwardDFTKernel
    ((((2 : ZMod (3 ^ n)) ^ (a₂ : ℕ) + 3) * x)) xi

@[simp] theorem taoSection7PairPhase_one
    (n : ℕ) (xi x : ZMod (3 ^ n)) :
    taoSection7PairPhase n xi x (1 : ℕ+) =
      taoForwardDFTKernel ((5 : ZMod (3 ^ n)) * x) xi := by
  unfold taoSection7PairPhase
  congr 2
  norm_num

@[simp] theorem taoSection7PairPhase_two
    (n : ℕ) (xi x : ZMod (3 ^ n)) :
    taoSection7PairPhase n xi x (2 : ℕ+) =
      taoForwardDFTKernel ((7 : ZMod (3 ^ n)) * x) xi := by
  simp [taoSection7PairPhase, pow_two]
  congr 2
  ring

noncomputable def taoSection7PairFiberCharacterMass
    (n : ℕ) (xi x : ZMod (3 ^ n)) (b : ℕ) : ℂ :=
  ∑' a : ℕ+ × ℕ+,
    if (a.1 : ℕ) + (a.2 : ℕ) = b then
      ((taoSection7Geom2PairPMF a).toReal : ℂ) *
        taoSection7PairPhase n xi x a.2
    else
      0

private theorem pnat_pair_eq_one_two_or_two_one_of_sum_eq_three
    (a₁ a₂ : ℕ+) (h : (a₁ : ℕ) + (a₂ : ℕ) = 3) :
    (a₁ = 1 ∧ a₂ = 2) ∨ (a₁ = 2 ∧ a₂ = 1) := by
  have ha₁pos : 0 < (a₁ : ℕ) := a₁.2
  have ha₂pos : 0 < (a₂ : ℕ) := a₂.2
  have ha₁ : (a₁ : ℕ) = 1 ∨ (a₁ : ℕ) = 2 := by omega
  rcases ha₁ with ha₁ | ha₁
  · left
    constructor
    · apply Subtype.ext
      change (a₁ : ℕ) = 1
      exact ha₁
    · apply Subtype.ext
      change (a₂ : ℕ) = 2
      omega
  · right
    constructor
    · apply Subtype.ext
      change (a₁ : ℕ) = 2
      exact ha₁
    · apply Subtype.ext
      change (a₂ : ℕ) = 1
      omega

private theorem taoSection7PairFiberCharacterMass_three_explicit
    (n : ℕ) (xi x : ZMod (3 ^ n)) :
    taoSection7PairFiberCharacterMass n xi x 3 =
      ((1 / 8 : ℝ) : ℂ) *
          taoForwardDFTKernel ((7 : ZMod (3 ^ n)) * x) xi +
        ((1 / 8 : ℝ) : ℂ) *
          taoForwardDFTKernel ((5 : ZMod (3 ^ n)) * x) xi := by
  classical
  unfold taoSection7PairFiberCharacterMass
  rw [tsum_eq_sum
    (s := ({((1 : ℕ+), (2 : ℕ+)), ((2 : ℕ+), (1 : ℕ+))} :
      Finset (ℕ+ × ℕ+)))]
  · simp [taoSection7Geom2PairPMF_apply_toReal,
      geom2PNatPairMass_one_two, geom2PNatPairMass_two_one, add_comm]
  · intro a ha
    by_cases hsum : (a.1 : ℕ) + (a.2 : ℕ) = 3
    · rcases pnat_pair_eq_one_two_or_two_one_of_sum_eq_three
          a.1 a.2 hsum with h | h
      · exfalso
        apply ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl (Prod.ext h.1 h.2)
      · exfalso
        apply ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Prod.ext h.1 h.2)
    · simp [hsum]

theorem taoSection7PascalSourcePMF_three_toReal :
    (taoSection7PascalSourcePMF 3).toReal = (1 / 4 : ℝ) := by
  rw [← taoSection7Geom2PairPMF_map_sum_eq_pascalSourcePMF]
  rw [pmf_map_apply_toReal_tsum]
  classical
  rw [tsum_eq_sum
    (s := ({((1 : ℕ+), (2 : ℕ+)), ((2 : ℕ+), (1 : ℕ+))} :
      Finset (ℕ+ × ℕ+)))]
  · simp [taoSection7Geom2PairPMF_apply_toReal,
      geom2PNatPairMass_one_two, geom2PNatPairMass_two_one]
    norm_num
  · intro a ha
    by_cases hsum : (a.1 : ℕ) + (a.2 : ℕ) = 3
    · rcases pnat_pair_eq_one_two_or_two_one_of_sum_eq_three
          a.1 a.2 hsum with h | h
      · exfalso
        apply ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl (Prod.ext h.1 h.2)
      · exfalso
        apply ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Prod.ext h.1 h.2)
    · have hsum' : ¬3 = (a.1 : ℕ) + (a.2 : ℕ) := by omega
      simp [hsum']

theorem taoSection7PairFiberCharacterMass_three_eq
    (n : ℕ) (xi x : ZMod (3 ^ n)) :
    taoSection7PairFiberCharacterMass n xi x 3 =
      ((taoSection7PascalSourcePMF 3).toReal : ℂ) *
        taoSection7FThree n xi x := by
  rw [taoSection7PairFiberCharacterMass_three_explicit,
    taoSection7PascalSourcePMF_three_toReal]
  unfold taoSection7FThree
  rw [geom2PNatPairMass_one_two_div_pascal_three,
    geom2PNatPairMass_two_one_div_pascal_three]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private theorem taoSection7PairFiberCharacterMass_summable
    (n : ℕ) (xi x : ZMod (3 ^ n)) (b : ℕ) :
    Summable fun a : ℕ+ × ℕ+ =>
      if (a.1 : ℕ) + (a.2 : ℕ) = b then
        ((taoSection7Geom2PairPMF a).toReal : ℂ) *
          taoSection7PairPhase n xi x a.2
      else
        0 := by
  refine Summable.of_norm_bounded
    (pmf_summable_toReal taoSection7Geom2PairPMF) ?_
  intro a
  by_cases hsum : (a.1 : ℕ) + (a.2 : ℕ) = b
  · have hphase : ‖taoSection7PairPhase n xi x a.2‖ = 1 := by
      unfold taoSection7PairPhase
      exact norm_taoForwardDFTKernel_eq_one _ _
    simp only [hsum, ite_true, norm_mul, Complex.norm_real, hphase, mul_one]
    simp [abs_of_nonneg ENNReal.toReal_nonneg]
  · simp [hsum, ENNReal.toReal_nonneg]

theorem norm_taoSection7PairFiberCharacterMass_le_sourceMass
    (n : ℕ) (xi x : ZMod (3 ^ n)) (b : ℕ) :
    ‖taoSection7PairFiberCharacterMass n xi x b‖ ≤
      (taoSection7PascalSourcePMF b).toReal := by
  rw [taoSection7PairFiberCharacterMass]
  calc
    ‖∑' a : ℕ+ × ℕ+,
        if (a.1 : ℕ) + (a.2 : ℕ) = b then
          ((taoSection7Geom2PairPMF a).toReal : ℂ) *
            taoSection7PairPhase n xi x a.2
        else 0‖ ≤
        ∑' a : ℕ+ × ℕ+,
          ‖if (a.1 : ℕ) + (a.2 : ℕ) = b then
            ((taoSection7Geom2PairPMF a).toReal : ℂ) *
              taoSection7PairPhase n xi x a.2
          else 0‖ :=
      norm_tsum_le_tsum_norm
        (taoSection7PairFiberCharacterMass_summable n xi x b).norm
    _ = ∑' a : ℕ+ × ℕ+,
          if b = (a.1 : ℕ) + (a.2 : ℕ) then
            (taoSection7Geom2PairPMF a).toReal
          else 0 := by
      apply tsum_congr
      intro a
      by_cases hsum : (a.1 : ℕ) + (a.2 : ℕ) = b
      · have hphase : ‖taoSection7PairPhase n xi x a.2‖ = 1 := by
          unfold taoSection7PairPhase
          exact norm_taoForwardDFTKernel_eq_one _ _
        simp [hsum, hphase]
      · have hsum' : ¬b = (a.1 : ℕ) + (a.2 : ℕ) := by omega
        simp [hsum, hsum']
    _ = (taoSection7PascalSourcePMF b).toReal := by
      rw [← taoSection7Geom2PairPMF_map_sum_eq_pascalSourcePMF]
      exact (pmf_map_apply_toReal_tsum taoSection7Geom2PairPMF
        (fun a => (a.1 : ℕ) + (a.2 : ℕ)) b).symm

theorem norm_taoSection7PairFiberCharacterMass_le_sourceFactor
    (n : ℕ) (xi : ZMod (3 ^ n)) (j : ℕ+) (s b : ℕ) :
    ‖taoSection7PairFiberCharacterMass n xi
        (taoSection7PairX n j (Int.ofNat (s + b))) b‖ ≤
      (taoSection7PascalSourcePMF b).toReal *
        taoSection7SourceFThreeFactor n xi (j : ℕ) s b := by
  by_cases hb : b = 3
  · subst b
    rw [taoSection7PairFiberCharacterMass_three_eq]
    have hcond : (3 : ℕ) = 3 ∧ 0 < (j : ℕ) := ⟨rfl, j.2⟩
    rw [taoSection7SourceFThreeFactor, dite_eq_left hcond]
    rw [norm_mul, Complex.norm_real]
    have hj : (⟨(j : ℕ), hcond.2⟩ : ℕ+) = j := Subtype.ext rfl
    rw [hj]
    simp
  · rw [taoSection7SourceFThreeFactor, dite_eq_right (by tauto)]
    simpa using norm_taoSection7PairFiberCharacterMass_le_sourceMass n xi
      (taoSection7PairX n j (Int.ofNat (s + b))) b

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Section7PairExpansion
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable def taoSection7PairExpansionTerm
    (N : ℕ) (as : List ℕ+) (r : ℕ) : ZMod (3 ^ N) :=
  let a₂ := as.getD (2 * r + 1) 1
  (((2 : ZMod (3 ^ N)) ^ (a₂ : ℕ) + 3) *
    taoSection7PairX N ⟨r + 1, by omega⟩
      (Int.ofNat (taoTupleWeight (as.take (2 * r + 2)))))

noncomputable def taoSection7PairExpansionSum
    (N m : ℕ) (as : List ℕ+) : ZMod (3 ^ N) :=
  ∑ r ∈ Finset.range m, taoSection7PairExpansionTerm N as r

noncomputable def taoSection7OddTerminalOffset
    (N m : ℕ) (as : List ℕ+) : ZMod (3 ^ N) :=
  (3 : ZMod (3 ^ N)) ^ (2 * m) *
    taoSection7TwoZPow N (-(taoTupleWeight as : ℤ))

theorem taoSection7TwoZPow_neg_nat_eq_inv_pow
    (N k : ℕ) :
    taoSection7TwoZPow N (-(k : ℤ)) =
      (((2 : ZMod (3 ^ N)) ^ k)⁻¹) := by
  unfold taoSection7TwoZPow
  rw [zpow_neg, zpow_natCast]
  rw [← ZMod.inv_coe_unit]
  simp [taoSection7TwoUnit_coe]

theorem taoSection7TwoZPow_neg_add_mul_pow
    (N s a : ℕ) :
    taoSection7TwoZPow N (-((s + a : ℕ) : ℤ)) *
        (2 : ZMod (3 ^ N)) ^ a =
      taoSection7TwoZPow N (-(s : ℤ)) := by
  unfold taoSection7TwoZPow
  rw [← taoSection7TwoUnit_coe N]
  change
    ((taoSection7TwoUnit N ^ (-((s + a : ℕ) : ℤ)) :
        (ZMod (3 ^ N))ˣ) : ZMod (3 ^ N)) *
      ((taoSection7TwoUnit N ^ a : (ZMod (3 ^ N))ˣ) : ZMod (3 ^ N)) =
        ((taoSection7TwoUnit N ^ (-(s : ℤ)) :
          (ZMod (3 ^ N))ˣ) : ZMod (3 ^ N))
  rw [← Units.val_mul]
  congr 1
  rw [← zpow_natCast]
  rw [← zpow_add]
  congr 1
  omega

theorem taoTupleWeight_take_succ_getD
    (as : List ℕ+) (i : ℕ) (hi : i < as.length) :
    taoTupleWeight (as.take (i + 1)) =
      taoTupleWeight (as.take i) + (as.getD i 1 : ℕ+) := by
  rw [List.getD_eq_getElem as (1 : ℕ+) hi]
  have hsum := List.sum_take_succ
    (as.map fun a : ℕ+ => (a : ℕ)) i (by simp [hi])
  simpa [taoTupleWeight, ← List.map_eq_flatMap, List.map_take,Function.comp_def] using hsum

private theorem sum_range_two_mul
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), f i) =
      ∑ r ∈ Finset.range m, (f (2 * r) + f (2 * r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rw [Finset.sum_range_succ]
      simp [add_assoc]

theorem taoSection7OffsetSummand_pair
    (N : ℕ) (as : List ℕ+) (r : ℕ)
    (hr : 2 * r + 2 ≤ as.length) :
    taoSection7OffsetSummand N as (2 * r) +
        taoSection7OffsetSummand N as (2 * r + 1) =
      taoSection7PairExpansionTerm N as r := by
  have hi : 2 * r + 1 < as.length := by omega
  have hweight := taoTupleWeight_take_succ_getD as (2 * r + 1) hi
  let S₁ := taoTupleWeight (as.take (2 * r + 1))
  let S₂ := taoTupleWeight (as.take (2 * r + 2))
  let a₂ : ℕ := (as.getD (2 * r + 1) 1 : ℕ+)
  have hS₂ : S₂ = S₁ + a₂ := by
    simpa [S₁, S₂, a₂] using hweight
  unfold taoSection7OffsetSummand taoSection7PairExpansionTerm
  unfold taoSection7PairX
  dsimp only
  rw [← taoSection7TwoZPow_neg_nat_eq_inv_pow N
      (taoTupleWeight (as.take (2 * r + 1))),
    ← taoSection7TwoZPow_neg_nat_eq_inv_pow N
      (taoTupleWeight (as.take (2 * r + 1 + 1)))]
  change
    (3 : ZMod (3 ^ N)) ^ (2 * r) * taoSection7TwoZPow N (-(S₁ : ℤ)) +
        3 ^ (2 * r + 1) * taoSection7TwoZPow N (-(S₂ : ℤ)) =
      (2 ^ a₂ + 3) *
        (3 ^ (2 * r) * taoSection7TwoZPow N (-(S₂ : ℤ)))
  rw [hS₂]
  have hcancel := taoSection7TwoZPow_neg_add_mul_pow N S₁ a₂
  rw [pow_succ']
  rw [← hcancel]
  ring

theorem taoSection7OffsetPrefix_even_eq_pairExpansionSum
    (N m : ℕ) (as : List ℕ+) (hlen : 2 * m ≤ as.length) :
    taoSection7OffsetPrefix N (2 * m) as =
      taoSection7PairExpansionSum N m as := by
  unfold taoSection7OffsetPrefix taoSection7PairExpansionSum
  rw [sum_range_two_mul]
  apply Finset.sum_congr rfl
  intro r hr
  exact taoSection7OffsetSummand_pair N as r (by
    have hrm := Finset.mem_range.mp hr
    omega)

theorem taoSection7OddTerminalOffset_eq_summand
    (N m : ℕ) (as : List ℕ+) (hlen : as.length = 2 * m + 1) :
    taoSection7OddTerminalOffset N m as =
      taoSection7OffsetSummand N as (2 * m) := by
  unfold taoSection7OddTerminalOffset taoSection7OffsetSummand
  rw [show as.take (2 * m + 1) = as by simp [hlen]]
  rw [taoSection7TwoZPow_neg_nat_eq_inv_pow]

theorem taoSection7OffsetZMod_even_eq_pairExpansionSum
    (m : ℕ) (as : List ℕ+) (hlen : as.length = 2 * m) :
    taoSection7OffsetZMod (2 * m) as =
      taoSection7PairExpansionSum (2 * m) m as := by
  rw [taoSection7OffsetZMod_eq_offsetPrefix]
  exact taoSection7OffsetPrefix_even_eq_pairExpansionSum
    (2 * m) m as (by omega)

theorem taoSection7OffsetZMod_odd_eq_pairExpansionSum_add_terminal
    (m : ℕ) (as : List ℕ+) (hlen : as.length = 2 * m + 1) :
    taoSection7OffsetZMod (2 * m + 1) as =
      taoSection7PairExpansionSum (2 * m + 1) m as +
        taoSection7OddTerminalOffset (2 * m + 1) m as := by
  rw [taoSection7OffsetZMod_eq_offsetPrefix]
  rw [show taoSection7OffsetPrefix (2 * m + 1) (2 * m + 1) as =
      taoSection7OffsetPrefix (2 * m + 1) (2 * m) as +
        taoSection7OffsetSummand (2 * m + 1) as (2 * m) by
    unfold taoSection7OffsetPrefix
    rw [Finset.sum_range_succ]]
  rw [taoSection7OffsetPrefix_even_eq_pairExpansionSum
    (2 * m + 1) m as (by omega)]
  rw [← taoSection7OddTerminalOffset_eq_summand
    (2 * m + 1) m as hlen]

theorem taoForwardDFTKernel_add
    {N : ℕ} [NeZero N] (xi x y : ZMod N) :
    taoForwardDFTKernel (x + y) xi =
      taoForwardDFTKernel x xi * taoForwardDFTKernel y xi := by
  unfold taoForwardDFTKernel
  rw [show -((x + y) * xi) = -(x * xi) + -(y * xi) by ring]
  exact AddChar.map_add_eq_mul _ _ _

theorem taoForwardDFTKernel_sum_eq_prod
    {N : ℕ} [NeZero N] (xi : ZMod N)
    (s : Finset ℕ) (f : ℕ → ZMod N) :
    taoForwardDFTKernel (∑ i ∈ s, f i) xi =
      ∏ i ∈ s, taoForwardDFTKernel (f i) xi := by
  classical
  induction s using Finset.induction with
  | empty => simp [taoForwardDFTKernel]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.prod_insert ha]
      rw [taoForwardDFTKernel_add]
      rw [ih]

theorem taoSection7CharacterTerm_even_eq_pairPhaseProduct
    (m : ℕ) (xi : ZMod (3 ^ (2 * m)))
    (as : List ℕ+) (hlen : as.length = 2 * m) :
    taoSection7CharacterTerm (2 * m) xi as =
      ∏ r ∈ Finset.range m,
        taoSection7PairPhase (2 * m) xi
          (taoSection7PairX (2 * m) ⟨r + 1, by omega⟩
            (Int.ofNat (taoTupleWeight (as.take (2 * r + 2)))))
          (as.getD (2 * r + 1) 1) := by
  unfold taoSection7CharacterTerm
  rw [taoSection7OffsetZMod_even_eq_pairExpansionSum m as hlen]
  unfold taoSection7PairExpansionSum
  rw [taoForwardDFTKernel_sum_eq_prod]
  apply Finset.prod_congr rfl
  intro r _hr
  rfl

theorem taoSection7CharacterTerm_odd_eq_pairPhaseProduct_mul_terminal
    (m : ℕ) (xi : ZMod (3 ^ (2 * m + 1)))
    (as : List ℕ+) (hlen : as.length = 2 * m + 1) :
    taoSection7CharacterTerm (2 * m + 1) xi as =
      (∏ r ∈ Finset.range m,
        taoSection7PairPhase (2 * m + 1) xi
          (taoSection7PairX (2 * m + 1) ⟨r + 1, by omega⟩
            (Int.ofNat (taoTupleWeight (as.take (2 * r + 2)))))
          (as.getD (2 * r + 1) 1)) *
        taoForwardDFTKernel
          (taoSection7OddTerminalOffset (2 * m + 1) m as) xi := by
  unfold taoSection7CharacterTerm
  rw [taoSection7OffsetZMod_odd_eq_pairExpansionSum_add_terminal m as hlen]
  rw [taoForwardDFTKernel_add]
  unfold taoSection7PairExpansionSum
  rw [taoForwardDFTKernel_sum_eq_prod]
  apply congrArg (fun z : ℂ => z *
    taoForwardDFTKernel
      (taoSection7OddTerminalOffset (2 * m + 1) m as) xi)
  apply Finset.prod_congr rfl
  intro r _hr
  rfl

noncomputable def taoSection7PairExpansionFrom
    (N : ℕ) (xi : ZMod (3 ^ N)) : ℕ+ → ℕ → List ℕ+ → ℂ
  | _j, _s, [] => 1
  | j, s, [a] =>
      taoForwardDFTKernel
        (taoSection7PairX N j (Int.ofNat (s + (a : ℕ)))) xi
  | j, s, a₁ :: a₂ :: as =>
      taoSection7PairPhase N xi
          (taoSection7PairX N j
            (Int.ofNat (s + (a₁ : ℕ) + (a₂ : ℕ)))) a₂ *
        taoSection7PairExpansionFrom N xi
          ⟨(j : ℕ) + 1, by omega⟩
          (s + (a₁ : ℕ) + (a₂ : ℕ)) as

theorem norm_taoSection7PairExpansionFrom_eq_one
    (N : ℕ) (xi : ZMod (3 ^ N)) :
    ∀ (j : ℕ+) (s : ℕ) (as : List ℕ+),
      ‖taoSection7PairExpansionFrom N xi j s as‖ = 1 := by
  intro j s as
  induction as using List.twoStepInduction generalizing j s with
  | nil => simp [taoSection7PairExpansionFrom]
  | singleton a =>
      simp [taoSection7PairExpansionFrom,
        norm_taoForwardDFTKernel_eq_one]
  | cons_cons a₁ a₂ as ih =>
      rw [taoSection7PairExpansionFrom, norm_mul]
      rw [show ‖taoSection7PairPhase N xi
          (taoSection7PairX N j
            (Int.ofNat (s + (a₁ : ℕ) + (a₂ : ℕ)))) a₂‖ = 1 by
        unfold taoSection7PairPhase
        exact norm_taoForwardDFTKernel_eq_one _ _]
      erw [ih]
      norm_num

private theorem taoSection7PairExpansionFrom_even_eq_product :
    ∀ (m : ℕ) (N : ℕ) (xi : ZMod (3 ^ N))
      (j : ℕ+) (s : ℕ) (as : List ℕ+),
      as.length = 2 * m →
      taoSection7PairExpansionFrom N xi j s as =
        ∏ r ∈ Finset.range m,
          taoSection7PairPhase N xi
            (taoSection7PairX N
              ⟨(j : ℕ) + r, Nat.add_pos_left j.2 r⟩
              (Int.ofNat
                (s + taoTupleWeight (as.take (2 * r + 2)))))
            (as.getD (2 * r + 1) 1) := by
  intro m
  induction m with
  | zero =>
      intro N xi j s as hlen
      cases as with
      | nil => simp [taoSection7PairExpansionFrom]
      | cons a as => simp at hlen
  | succ m ih =>
      intro N xi j s as hlen
      cases as with
      | nil => simp at hlen
      | cons a₁ as =>
          cases as with
          | nil =>
              simp only [List.length_cons, List.length_nil] at hlen
              omega
          | cons a₂ tail =>
              rw [taoSection7PairExpansionFrom, Finset.prod_range_succ']
              conv_lhs => rw [mul_comm]
              apply congrArg₂ (· * ·)
              · have htail : tail.length = 2 * m := by
                  simp only [List.length_cons] at hlen
                  omega
                rw [ih N xi ⟨(j : ℕ) + 1, by omega⟩
                  (s + (a₁ : ℕ) + (a₂ : ℕ)) tail htail]
                apply Finset.prod_congr rfl
                intro r hr
                have hrm : r < m := Finset.mem_range.mp hr
                have hweight :
                    s + (a₁ : ℕ) + (a₂ : ℕ) +
                        taoTupleWeight (tail.take (2 * r + 2)) =
                      s + taoTupleWeight
                        ((a₁ :: a₂ :: tail).take (2 * (r + 1) + 2)) := by
                  rw [show 2 * (r + 1) + 2 = (2 * r + 2) + 2 by omega]
                  simp [taoTupleWeight, List.take, add_assoc]
                have hgetD :
                    tail.getD (2 * r + 1) 1 =
                      (a₁ :: a₂ :: tail).getD (2 * (r + 1) + 1) 1 := by
                  rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega]
                  simp [List.getD]
                apply congrArg₂ (taoSection7PairPhase N xi)
                · apply congrArg₂ (taoSection7PairX N)
                  · apply Subtype.ext
                    simp
                    omega
                  · exact congrArg Int.ofNat hweight
                · exact hgetD
              · congr 3; simp [taoTupleWeight, add_assoc]

private theorem taoSection7PairExpansionFrom_odd_eq_product_mul_terminal :
    ∀ (m : ℕ) (N : ℕ) (xi : ZMod (3 ^ N))
      (j : ℕ+) (s : ℕ) (as : List ℕ+),
      as.length = 2 * m + 1 →
      taoSection7PairExpansionFrom N xi j s as =
        (∏ r ∈ Finset.range m,
          taoSection7PairPhase N xi
            (taoSection7PairX N
              ⟨(j : ℕ) + r, Nat.add_pos_left j.2 r⟩
              (Int.ofNat
                (s + taoTupleWeight (as.take (2 * r + 2)))))
            (as.getD (2 * r + 1) 1)) *
          taoForwardDFTKernel
            (taoSection7PairX N
              ⟨(j : ℕ) + m, Nat.add_pos_left j.2 m⟩
              (Int.ofNat (s + taoTupleWeight as))) xi := by
  intro m
  induction m with
  | zero =>
      intro N xi j s as hlen
      cases as with
      | nil => simp at hlen
      | cons a tail =>
          have htail : tail = [] := by
            cases tail with
            | nil => rfl
            | cons b bs => simp at hlen
          subst tail
          simp [taoSection7PairExpansionFrom, taoTupleWeight]
          apply congrArg
            (fun x : ZMod (3 ^ N) => taoForwardDFTKernel x xi)
          apply congrArg₂ (taoSection7PairX N)
          · apply Subtype.ext
            rfl
          · rfl
  | succ m ih =>
      intro N xi j s as hlen
      cases as with
      | nil => simp at hlen
      | cons a₁ rest =>
          cases rest with
          | nil => simp at hlen
          | cons a₂ tail =>
              have htail : tail.length = 2 * m + 1 := by
                simp only [List.length_cons] at hlen
                omega
              rw [taoSection7PairExpansionFrom]
              rw [ih N xi ⟨(j : ℕ) + 1, by omega⟩
                (s + (a₁ : ℕ) + (a₂ : ℕ)) tail htail]
              rw [Finset.prod_range_succ']
              have hprod :
                  (∏ r ∈ Finset.range m,
                    taoSection7PairPhase N xi
                      (taoSection7PairX N
                        ⟨((⟨(j : ℕ) + 1, by omega⟩ : ℕ+) : ℕ) + r,
                          by positivity⟩
                        (Int.ofNat
                          (s + (a₁ : ℕ) + (a₂ : ℕ) +
                            taoTupleWeight (tail.take (2 * r + 2)))))
                      (tail.getD (2 * r + 1) 1)) =
                    ∏ r ∈ Finset.range m,
                      taoSection7PairPhase N xi
                        (taoSection7PairX N
                          ⟨(j : ℕ) + (r + 1), by omega⟩
                          (Int.ofNat
                            (s + taoTupleWeight
                              ((a₁ :: a₂ :: tail).take
                                (2 * (r + 1) + 2)))))
                        ((a₁ :: a₂ :: tail).getD
                          (2 * (r + 1) + 1) 1) := by
                apply Finset.prod_congr rfl
                intro r hr
                have hweight :
                    s + (a₁ : ℕ) + (a₂ : ℕ) +
                        taoTupleWeight (tail.take (2 * r + 2)) =
                      s + taoTupleWeight
                        ((a₁ :: a₂ :: tail).take (2 * (r + 1) + 2)) := by
                  rw [show 2 * (r + 1) + 2 = (2 * r + 2) + 2 by omega]
                  simp [taoTupleWeight, List.take, add_assoc]
                have hgetD :
                    tail.getD (2 * r + 1) 1 =
                      (a₁ :: a₂ :: tail).getD (2 * (r + 1) + 1) 1 := by
                  rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega]
                  simp [List.getD]
                apply congrArg₂ (taoSection7PairPhase N xi)
                · apply congrArg₂ (taoSection7PairX N)
                  · apply Subtype.ext
                    simp
                    omega
                  · exact congrArg Int.ofNat hweight
                · exact hgetD
              have hterm :
                  taoForwardDFTKernel
                      (taoSection7PairX N
                        ⟨((⟨(j : ℕ) + 1, by omega⟩ : ℕ+) : ℕ) + m,
                          by positivity⟩
                        (Int.ofNat
                          (s + (a₁ : ℕ) + (a₂ : ℕ) +
                            taoTupleWeight tail))) xi =
                    taoForwardDFTKernel
                      (taoSection7PairX N
                        ⟨(j : ℕ) + (m + 1), by omega⟩
                        (Int.ofNat
                          (s + taoTupleWeight (a₁ :: a₂ :: tail)))) xi := by
                apply congrArg
                  (fun x : ZMod (3 ^ N) => taoForwardDFTKernel x xi)
                apply congrArg₂ (taoSection7PairX N)
                · apply Subtype.ext
                  simp
                  omega
                · congr 1
                  simp [taoTupleWeight, add_assoc]
              have hhead :
                  taoSection7PairPhase N xi
                      (taoSection7PairX N j
                        (Int.ofNat (s + (a₁ : ℕ) + (a₂ : ℕ)))) a₂ =
                    taoSection7PairPhase N xi
                      (taoSection7PairX N
                        ⟨(j : ℕ) + 0, Nat.add_pos_left j.2 0⟩
                        (Int.ofNat
                          (s + taoTupleWeight
                            ((a₁ :: a₂ :: tail).take 2))))
                      ((a₁ :: a₂ :: tail).getD 1 1) := by
                congr 3; simp [taoTupleWeight, add_assoc]
              exact
                (congrArg₂ (· * ·) hhead
                  (congrArg₂ (· * ·) hprod hterm)).trans (by ring)

theorem taoSection7CharacterTerm_eq_pairExpansionFrom
    (N : ℕ) (xi : ZMod (3 ^ N)) (as : List ℕ+)
    (hlen : as.length = N) :
    taoSection7CharacterTerm N xi as =
      taoSection7PairExpansionFrom N xi 1 0 as := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rw [taoSection7CharacterTerm_even_eq_pairPhaseProduct m xi as hlen]
    rw [taoSection7PairExpansionFrom_even_eq_product
      m (2 * m) xi 1 0 as hlen]
    apply Finset.prod_congr rfl
    intro r _hr
    congr 2
    · apply Subtype.ext
      simp
      omega
    · congr 1
      simp
  · rw [taoSection7CharacterTerm_odd_eq_pairPhaseProduct_mul_terminal
      m xi as hlen]
    rw [taoSection7PairExpansionFrom_odd_eq_product_mul_terminal
      m (2 * m + 1) xi 1 0 as hlen]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro r _hr
      congr 2
      · apply Subtype.ext
        simp
        omega
      · congr 1
        simp
    · apply congrArg
        (fun x : ZMod (3 ^ (2 * m + 1)) => taoForwardDFTKernel x xi)
      unfold taoSection7OddTerminalOffset taoSection7PairX
      simp

end Tao

end Erdos1135
end
