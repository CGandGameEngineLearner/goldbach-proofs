import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenAssembled
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/- SPDX-License-Identifier: Apache-2.0
Goldbach-Proofs community results by Tazocin and gfhdhytghd.
Count first primes outside the projection of the excluded triples. -/

open Finset Filter

private lemma relativePower {r q : ℕ} (h : (r : ℝ) ≤ (q : ℝ) ^ (93241 / 125000 : ℝ)) :
    r ^ 125000 ≤ q ^ 93241 := by
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg r : (0 : ℝ) ≤ r) h 125000
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg q),
    show (93241 / 125000 : ℝ) * (↑(125000 : ℕ) : ℝ) = ↑(93241 : ℕ) by norm_num,
    Real.rpow_natCast] at hp
  exact_mod_cast hp

private lemma log_ratio_lt : Real.log (1 / (93241 / 125000 : ℝ)) < 297 / 1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (297 / 1000 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum ⊢
  linarith

private lemma fewerExcluded {u v : ℕ} {H : ℝ} (hH : 0 < H)
    (lo : (2027 / 1000 : ℝ) * H ≤ v)
    (hi : (u : ℝ) / H ≤
      (678273257 / 100000000 : ℝ) * Real.log (1 / (93241 / 125000 : ℝ)) + 1 / 100) :
    u < v := by
  have hlog := log_ratio_lt
  have gap : (678273257 / 100000000 : ℝ) * Real.log (1 / (93241 / 125000 : ℝ)) + 1 / 100 < 2027 / 1000 := by
    nlinarith
  exact Nat.cast_lt.mp (((div_lt_iff₀ hH).mp (hi.trans_lt gap)).trans_le lo)

theorem Conjectures.CenterManuscripts.ChenRelativeRepresentation : (by
  classical
  exact ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ (r = 1 ∨ r.Prime) ∧ n = p + r*q ∧ r^125000 ≤ q^93241) := by
  classical
  obtain ⟨a, ha⟩ := eventually_atTop.mp ChenMass.ordinary_lower
  obtain ⟨b, hb⟩ := Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper
    (1 / 100) (by norm_num)
  refine ⟨max 2 (max a b), ?_⟩
  intro n hn he
  have hc : (EX.excluded n).card < (ChenMass.ordinary n).card :=
    fewerExcluded (ChenMass.scale_pos (N := n) (by omega))
      (ha n (by omega) he) (hb n (by omega) he)
  have hs : ((EX.excluded n).image Prod.fst).card < (ChenMass.ordinary n).card :=
    card_image_le.trans_lt hc
  obtain ⟨p, hp, hout⟩ := exists_mem_notMem_of_card_lt_card hs
  obtain ⟨_, hprime, r, q, hr, hq, hrq, eq⟩ := mem_filter.mp hp
  refine ⟨p, q, r, hprime, hq, hr, eq, ?_⟩
  rcases hr with rfl | hr
  · rw [one_pow]
    exact Nat.succ_le_of_lt (pow_pos hq.pos _)
  apply relativePower
  by_contra! hbad
  have hp' : p < n := by rw [eq]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hr.pos hq.pos)
  have hm : r * q < n := by rw [eq]; exact Nat.lt_add_of_pos_left hprime.pos
  have hr' := (Nat.le_mul_of_pos_right r hq.pos).trans_lt hm
  have hq' := (Nat.le_mul_of_pos_left q hr.pos).trans_lt hm
  apply hout
  refine mem_image.mpr ⟨(p, r, q), mem_filter.mpr ⟨?_, hprime, hr, hq, eq.symm, hbad, hrq⟩, rfl⟩
  exact mem_product.mpr ⟨mem_range.mpr hp', mem_product.mpr ⟨mem_range.mpr hr', mem_range.mpr hq'⟩⟩
