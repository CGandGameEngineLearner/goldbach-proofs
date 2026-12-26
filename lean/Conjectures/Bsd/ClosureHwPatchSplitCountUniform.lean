import Mathlib
import Conjectures.Bsd.ClosureHwPatchMassLogFactor

/- Patch mass split by shift type, and the exact prime-count
input for a uniform `C`: splitting the patch into `shift =
logp` and `shift = 2 logp` parts improves the arbitrary-`S`
bound to `7 (d+1) exp (d/2)`.  Moreover a uniform patch bound
`sum <= C exp (d/2)` for `d >= 2` is equivalent, up to explicit
constants, to the patch prime count bound
`card <= A exp d / d`: the count bound gives
`sum <= 3 A exp (d/2)`, and the uniform sum bound gives
`card <= 8 C exp d / d`.  A uniform `C` itself is not proved;
it is exactly this prime-density input. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open ClosureHwPatchMassLogFactorAux

namespace ClosureHwPatchSplitCountUniformAux

lemma exp_one_le : Real.exp 1 ≤ 14 / 5 := by
  linarith only [Real.exp_one_lt_d9]

lemma exp_three_half_le : Real.exp (3 / 2 : ℝ) ≤ 449 / 100 := by
  have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have hexp1 : Real.exp 1 ≤ 2719 / 1000 := by
    linarith only [Real.exp_one_lt_d9]
  have hpow : (Real.exp 1) ^ 3 ≤ (2719 / 1000 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 3
  have hpos : (0 : ℝ) < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
  nlinarith only [hsq, hpow, hpos,
    sq_nonneg (Real.exp (3 / 2 : ℝ) - 449 / 100)]

lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith only [hsq, exp_one_le, hpos,
    sq_nonneg (Real.exp (1 / 2 : ℝ) - 2)]

lemma exp_neg_half_ge : (3 : ℝ) / 5 ≤ Real.exp (-1 / 2) := by
  have hhalf_le : Real.exp (1 / 2 : ℝ) ≤ 5 / 3 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hexp1 : Real.exp 1 < 25 / 9 := by
      linarith only [Real.exp_one_lt_d9]
    nlinarith only [hsq, hexp1, hpos,
      sq_nonneg (Real.exp (1 / 2 : ℝ) - 5 / 3)]
  have hmul : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have ha_pos : (0 : ℝ) < Real.exp (-1 / 2) := Real.exp_pos _
  have hb_pos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  by_contra hlt
  push_neg at hlt
  have h1 : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2) <
      (3 / 5) * Real.exp (1 / 2) :=
    mul_lt_mul_of_pos_right hlt hb_pos
  have h2 : (3 / 5 : ℝ) * Real.exp (1 / 2) ≤ (3 / 5) * (5 / 3) :=
    mul_le_mul_of_nonneg_left hhalf_le (by norm_num)
  linarith only [hmul, h1, h2]

lemma shift_bounds {S : Set Nat.Primes} {d : ℝ} {q : PPIdx}
    (hq : q ∈ patch S d) :
    d - 1 ≤ shift q ∧ shift q ≤ d + 1 := by
  rw [mem_patch S] at hq
  have h1 := (abs_le.mp hq.2).1
  have h2 := (abs_le.mp hq.2).2
  constructor <;> linarith only [h1, h2]

lemma weight_le_general {S : Set Nat.Primes} {d : ℝ}
    (hd : -1 ≤ d) {q : PPIdx} (hq : q ∈ patch S d) :
    weight q ≤ (d + 1) * Real.exp (-(d - 1) / 2) := by
  obtain ⟨hlo, hhi⟩ := shift_bounds hq
  have hlogp_pos : (0 : ℝ) < logp q.1 := logp_pos q.1
  have hlogp_le : logp q.1 ≤ d + 1 := by
    rcases shift_cases q with h | h
    · linarith only [hhi, h]
    · linarith only [hhi, h, hlogp_pos]
  rw [weight_eq]
  have hexp_le : Real.exp (-shift q / 2) ≤
      Real.exp (-(d - 1) / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hlo])
  exact mul_le_mul hlogp_le hexp_le (Real.exp_pos _).le
    (by linarith only [hd])

lemma weight_ge_general {S : Set Nat.Primes} {d : ℝ}
    (hd : 2 ≤ d) {q : PPIdx} (hq : q ∈ patch S d) :
    ((d - 1) / 2) * Real.exp (-(d + 1) / 2) ≤ weight q := by
  obtain ⟨hlo, hhi⟩ := shift_bounds hq
  have hlogp_ge : (d - 1) / 2 ≤ logp q.1 := by
    rcases shift_cases q with h | h
    · linarith only [hlo, h, hd]
    · linarith only [hlo, h]
  rw [weight_eq]
  have hexp_ge : Real.exp (-(d + 1) / 2) ≤
      Real.exp (-shift q / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hhi])
  exact mul_le_mul hlogp_ge hexp_ge (Real.exp_pos _).le
    (logp_pos q.1).le

lemma count_le_exp {S : Set Nat.Primes} {d B : ℝ}
    (T : Finset PPIdx) (hT : T ⊆ patch S d)
    (hb : ∀ q ∈ T, q.2 = false ∨ q.2 = true)
    (hbool : ∀ q ∈ T, ∀ q' ∈ T, q.2 = q'.2)
    (hp_le : ∀ q ∈ T, (q.1.val : ℝ) ≤ Real.exp B) :
    ((T.card : ℝ)) ≤ Real.exp B := by
  have hinj : T.card ≤
      (Finset.Icc 2 ⌊Real.exp B⌋₊).card := by
    refine Finset.card_le_card_of_injOn
      (fun q : PPIdx => q.1.val) ?_ ?_
    · intro q hq
      rw [Finset.mem_coe] at hq
      show q.1.val ∈ Finset.Icc 2 ⌊Real.exp B⌋₊
      rw [Finset.mem_Icc]
      exact ⟨q.1.property.two_le,
        Nat.le_floor (hp_le q hq)⟩
    · intro q hq q' hq' heq
      rw [Finset.mem_coe] at hq hq'
      have hp_eq : q.1 = q'.1 := Subtype.ext heq
      have hb_eq : q.2 = q'.2 := hbool q hq q' hq'
      cases q with
      | mk p b =>
        cases q' with
        | mk p' b' =>
          simp only [] at hp_eq hb_eq
          rw [hp_eq, hb_eq]
  have hcard_Icc : (Finset.Icc 2 ⌊Real.exp B⌋₊).card ≤
      ⌊Real.exp B⌋₊ := by
    rw [Nat.card_Icc]
    omega
  have hcast : ((T.card : ℝ)) ≤ (⌊Real.exp B⌋₊ : ℝ) := by
    exact_mod_cast le_trans hinj hcard_Icc
  exact le_trans hcast (Nat.floor_le (Real.exp_pos _).le)

lemma patch_split_bound (S : Set Nat.Primes) (d : ℝ)
    (hd : -1 ≤ d) :
    (∑ q ∈ patch S d, weight q) ≤
      7 * (d + 1) * Real.exp (d / 2) := by
  have hd1 : (0 : ℝ) ≤ d + 1 := by linarith only [hd]
  set Tf := (patch S d).filter (fun q => q.2 = false) with hTf
  set Tt := (patch S d).filter (fun q => ¬ q.2 = false) with hTt
  have hsum_split : (∑ q ∈ patch S d, weight q) =
      (∑ q ∈ Tf, weight q) + (∑ q ∈ Tt, weight q) := by
    rw [hTf, hTt]
    exact (Finset.sum_filter_add_sum_filter_not (patch S d)
      (fun q => q.2 = false) weight).symm
  -- false part: shift = logp
  have hfalse_bound : (∑ q ∈ Tf, weight q) ≤
      (449 / 100) * (d + 1) * Real.exp (d / 2) := by
    have hweight : ∀ q ∈ Tf,
        weight q ≤ (d + 1) * Real.exp (-(d - 1) / 2) := by
      intro q hq
      rw [hTf, Finset.mem_filter] at hq
      exact weight_le_general hd hq.1
    have hcard : ((Tf.card : ℝ)) ≤ Real.exp (d + 1) := by
      refine @count_le_exp S d (d + 1) Tf ?_ ?_ ?_ ?_
      · intro q hq
        rw [hTf, Finset.mem_filter] at hq
        exact hq.1
      · intro q hq
        rw [hTf, Finset.mem_filter] at hq
        exact Or.inl hq.2
      · intro q hq q' hq'
        rw [hTf, Finset.mem_filter] at hq hq'
        rw [hq.2, hq'.2]
      · intro q hq
        rw [hTf, Finset.mem_filter] at hq
        obtain ⟨-, hhi⟩ := shift_bounds hq.1
        have hshift : shift q = logp q.1 := by
          have h := ClosureHwPatchMassCLower2357Aux.shift_false q.1
          have heta : (q.1, false) = q := by
            rw [← hq.2]
          rw [heta] at h
          exact h
        have heq : (q.1.val : ℝ) = Real.exp (shift q) := by
          rw [hshift]
          exact (exp_logp q.1).symm
        rw [heq]
        exact Real.exp_le_exp.mpr hhi
    have hsum : (∑ q ∈ Tf, weight q) ≤
        ((Tf.card : ℝ)) * ((d + 1) * Real.exp (-(d - 1) / 2)) := by
      have h := Finset.sum_le_card_nsmul Tf weight
        ((d + 1) * Real.exp (-(d - 1) / 2)) hweight
      rwa [nsmul_eq_mul] at h
    have hmax_nonneg : (0 : ℝ) ≤
        (d + 1) * Real.exp (-(d - 1) / 2) :=
      mul_nonneg hd1 (Real.exp_pos _).le
    have hprod : ((Tf.card : ℝ)) *
          ((d + 1) * Real.exp (-(d - 1) / 2)) ≤
        Real.exp (d + 1) * ((d + 1) * Real.exp (-(d - 1) / 2)) :=
      mul_le_mul_of_nonneg_right hcard hmax_nonneg
    have hexp_prod : Real.exp (d + 1) * Real.exp (-(d - 1) / 2) =
        Real.exp (d / 2) * Real.exp (3 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hfinal : Real.exp (d + 1) *
          ((d + 1) * Real.exp (-(d - 1) / 2)) ≤
        (449 / 100) * (d + 1) * Real.exp (d / 2) := by
      have heq : Real.exp (d + 1) *
            ((d + 1) * Real.exp (-(d - 1) / 2)) =
          ((d + 1) * Real.exp (3 / 2)) * Real.exp (d / 2) := by
        linear_combination (d + 1) * hexp_prod
      rw [heq]
      have hcoef : (d + 1) * Real.exp (3 / 2) ≤
          (d + 1) * (449 / 100) :=
        mul_le_mul_of_nonneg_left exp_three_half_le hd1
      have heq2 : (449 / 100 : ℝ) * (d + 1) * Real.exp (d / 2) =
          ((d + 1) * (449 / 100)) * Real.exp (d / 2) := by ring
      rw [heq2]
      exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    exact le_trans hsum (le_trans hprod hfinal)
  -- true part: shift = 2 logp
  have htrue_bound : (∑ q ∈ Tt, weight q) ≤
      (117 / 50) * (d + 1) * Real.exp (d / 2) := by
    have hweight : ∀ q ∈ Tt,
        weight q ≤ ((d + 1) / 2) * Real.exp (-(d - 1) / 2) := by
      intro q hq
      rw [hTt, Finset.mem_filter] at hq
      obtain ⟨hlo, hhi⟩ := shift_bounds hq.1
      have hq2 : q.2 = true := by
        cases hb : q.2 with
        | false => exact absurd hb hq.2
        | true => rfl
      have hshift : shift q = 2 * logp q.1 := by
        have h := ClosureHwPatchMassCLower2357Aux.shift_true q.1
        have heta : (q.1, true) = q := by
          rw [← hq2]
        rw [heta] at h
        exact h
      have hlogp_le : logp q.1 ≤ (d + 1) / 2 := by
        linarith only [hhi, hshift]
      rw [weight_eq]
      have hexp_le : Real.exp (-shift q / 2) ≤
          Real.exp (-(d - 1) / 2) :=
        Real.exp_le_exp.mpr (by linarith only [hlo])
      exact mul_le_mul hlogp_le hexp_le (Real.exp_pos _).le
        (by linarith only [hd])
    have hcard : ((Tt.card : ℝ)) ≤ Real.exp ((d + 1) / 2) := by
      refine @count_le_exp S d ((d + 1) / 2) Tt ?_ ?_ ?_ ?_
      · intro q hq
        rw [hTt, Finset.mem_filter] at hq
        exact hq.1
      · intro q hq
        rw [hTt, Finset.mem_filter] at hq
        cases hb : q.2 with
        | false => exact absurd hb hq.2
        | true => exact Or.inr rfl
      · intro q hq q' hq'
        rw [hTt, Finset.mem_filter] at hq hq'
        have hq2 : q.2 = true := by
          cases hb : q.2 with
          | false => exact absurd hb hq.2
          | true => rfl
        have hq2' : q'.2 = true := by
          cases hb : q'.2 with
          | false => exact absurd hb hq'.2
          | true => rfl
        rw [hq2, hq2']
      · intro q hq
        rw [hTt, Finset.mem_filter] at hq
        obtain ⟨-, hhi⟩ := shift_bounds hq.1
        have hq2 : q.2 = true := by
          cases hb : q.2 with
          | false => exact absurd hb hq.2
          | true => rfl
        have hshift : shift q = 2 * logp q.1 := by
          have h := ClosureHwPatchMassCLower2357Aux.shift_true q.1
          have heta : (q.1, true) = q := by
            rw [← hq2]
          rw [heta] at h
          exact h
        have hlogp_le : logp q.1 ≤ (d + 1) / 2 := by
          linarith only [hhi, hshift]
        have heq : (q.1.val : ℝ) = Real.exp (logp q.1) :=
          (exp_logp q.1).symm
        rw [heq]
        exact Real.exp_le_exp.mpr hlogp_le
    have hsum : (∑ q ∈ Tt, weight q) ≤
        ((Tt.card : ℝ)) *
          (((d + 1) / 2) * Real.exp (-(d - 1) / 2)) := by
      have h := Finset.sum_le_card_nsmul Tt weight
        (((d + 1) / 2) * Real.exp (-(d - 1) / 2)) hweight
      rwa [nsmul_eq_mul] at h
    have hmax_nonneg : (0 : ℝ) ≤
        ((d + 1) / 2) * Real.exp (-(d - 1) / 2) :=
      mul_nonneg (by linarith only [hd]) (Real.exp_pos _).le
    have hprod : ((Tt.card : ℝ)) *
          (((d + 1) / 2) * Real.exp (-(d - 1) / 2)) ≤
        Real.exp ((d + 1) / 2) *
          (((d + 1) / 2) * Real.exp (-(d - 1) / 2)) :=
      mul_le_mul_of_nonneg_right hcard hmax_nonneg
    have hexp_prod : Real.exp ((d + 1) / 2) *
          Real.exp (-(d - 1) / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hconst : Real.exp ((d + 1) / 2) *
          (((d + 1) / 2) * Real.exp (-(d - 1) / 2)) ≤
        (7 / 5) * (d + 1) := by
      have heq : Real.exp ((d + 1) / 2) *
            (((d + 1) / 2) * Real.exp (-(d - 1) / 2)) =
          ((d + 1) / 2) * Real.exp 1 := by
        linear_combination ((d + 1) / 2) * hexp_prod
      rw [heq]
      nlinarith only [exp_one_le, hd1,
        mul_nonneg hd1 (sub_nonneg.mpr exp_one_le)]
    have hexp_d_ge : (3 : ℝ) / 5 ≤ Real.exp (d / 2) := by
      have h := Real.exp_le_exp.mpr
        (show (-1 / 2 : ℝ) ≤ d / 2 by linarith only [hd])
      linarith only [exp_neg_half_ge, h]
    have hfinal : (7 / 5 : ℝ) * (d + 1) ≤
        (117 / 50) * (d + 1) * Real.exp (d / 2) := by
      have hcoef : (7 / 5 : ℝ) ≤ (117 / 50) * Real.exp (d / 2) := by
        nlinarith only [hexp_d_ge]
      have heq : (117 / 50 : ℝ) * (d + 1) * Real.exp (d / 2) =
          ((117 / 50) * Real.exp (d / 2)) * (d + 1) := by ring
      rw [heq]
      have heq2 : (7 / 5 : ℝ) * (d + 1) = (7 / 5) * (d + 1) := rfl
      exact mul_le_mul_of_nonneg_right hcoef hd1
    exact le_trans hsum (le_trans hprod (le_trans hconst hfinal))
  rw [hsum_split]
  have hnonneg : (0 : ℝ) ≤ (d + 1) * Real.exp (d / 2) :=
    mul_nonneg hd1 (Real.exp_pos _).le
  linarith only [hfalse_bound, htrue_bound, hnonneg]

lemma uniform_of_count (S : Set Nat.Primes) (A : ℝ) (hA : 0 ≤ A)
    (hcount : ∀ d : ℝ, 2 ≤ d →
      ((patch S d).card : ℝ) ≤ A * Real.exp d / d)
    (d : ℝ) (hd : 2 ≤ d) :
    (∑ q ∈ patch S d, weight q) ≤ 3 * A * Real.exp (d / 2) := by
  have hweight : ∀ q ∈ patch S d,
      weight q ≤ (d + 1) * Real.exp (-(d - 1) / 2) :=
    fun q hq => weight_le_general (by linarith only [hd]) hq
  have hsum : (∑ q ∈ patch S d, weight q) ≤
      ((patch S d).card : ℝ) *
        ((d + 1) * Real.exp (-(d - 1) / 2)) := by
    have h := Finset.sum_le_card_nsmul (patch S d) weight
      ((d + 1) * Real.exp (-(d - 1) / 2)) hweight
    rwa [nsmul_eq_mul] at h
  have hmax_nonneg : (0 : ℝ) ≤
      (d + 1) * Real.exp (-(d - 1) / 2) :=
    mul_nonneg (by linarith only [hd]) (Real.exp_pos _).le
  have hprod : ((patch S d).card : ℝ) *
        ((d + 1) * Real.exp (-(d - 1) / 2)) ≤
      (A * Real.exp d / d) *
        ((d + 1) * Real.exp (-(d - 1) / 2)) :=
    mul_le_mul_of_nonneg_right (hcount d hd) hmax_nonneg
  have hexp_prod : Real.exp d * Real.exp (-(d - 1) / 2) =
      Real.exp (d / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hfinal : (A * Real.exp d / d) *
        ((d + 1) * Real.exp (-(d - 1) / 2)) ≤
      3 * A * Real.exp (d / 2) := by
    have hd_pos : (0 : ℝ) < d := by linarith only [hd]
    have heq : (A * Real.exp d / d) *
          ((d + 1) * Real.exp (-(d - 1) / 2)) =
        (A * ((d + 1) / d) * Real.exp (1 / 2)) *
          Real.exp (d / 2) := by
      have hstep : (A * Real.exp d / d) *
            ((d + 1) * Real.exp (-(d - 1) / 2)) =
          (A * ((d + 1) / d)) *
            (Real.exp d * Real.exp (-(d - 1) / 2)) := by ring
      rw [hstep, hexp_prod]
      ring
    rw [heq]
    have hfrac : (d + 1) / d ≤ 3 / 2 := by
      rw [div_le_iff₀ hd_pos]
      linarith only [hd]
    have hcoef : A * ((d + 1) / d) * Real.exp (1 / 2) ≤ 3 * A := by
      have h1 : (0 : ℝ) ≤ (d + 1) / d :=
        div_nonneg (by linarith only [hd]) hd_pos.le
      nlinarith only [hA, hfrac, exp_half_le_two, h1,
        mul_nonneg hA (sub_nonneg.mpr hfrac),
        mul_nonneg (mul_nonneg hA h1)
          (sub_nonneg.mpr exp_half_le_two)]
    have heq2 : 3 * A * Real.exp (d / 2) =
        (3 * A) * Real.exp (d / 2) := by ring
    rw [heq2]
    exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
  exact le_trans hsum (le_trans hprod hfinal)

lemma count_of_uniform (S : Set Nat.Primes) (C : ℝ) (hC : 0 ≤ C)
    (hsum_bound : ∀ d : ℝ, 2 ≤ d →
      (∑ q ∈ patch S d, weight q) ≤ C * Real.exp (d / 2))
    (d : ℝ) (hd : 2 ≤ d) :
    ((patch S d).card : ℝ) ≤ 8 * C * Real.exp d / d := by
  have hweight_ge : ∀ q ∈ patch S d,
      ((d - 1) / 2) * Real.exp (-(d + 1) / 2) ≤ weight q :=
    fun q hq => weight_ge_general hd hq
  have hsum_ge : ((patch S d).card : ℝ) *
        (((d - 1) / 2) * Real.exp (-(d + 1) / 2)) ≤
      ∑ q ∈ patch S d, weight q := by
    have h := Finset.card_nsmul_le_sum (patch S d) weight
      (((d - 1) / 2) * Real.exp (-(d + 1) / 2)) hweight_ge
    rwa [nsmul_eq_mul] at h
  have hle : ((patch S d).card : ℝ) *
        (((d - 1) / 2) * Real.exp (-(d + 1) / 2)) ≤
      C * Real.exp (d / 2) :=
    le_trans hsum_ge (hsum_bound d hd)
  have hd_pos : (0 : ℝ) < d := by linarith only [hd]
  have hfactor_pos : (0 : ℝ) <
      ((d - 1) / 2) * Real.exp (-(d + 1) / 2) :=
    mul_pos (by linarith only [hd]) (Real.exp_pos _)
  have hcard_le : ((patch S d).card : ℝ) ≤
      (C * Real.exp (d / 2)) /
        (((d - 1) / 2) * Real.exp (-(d + 1) / 2)) := by
    rw [le_div_iff₀ hfactor_pos]
    exact hle
  have hexp_ratio : Real.exp (d / 2) / Real.exp (-(d + 1) / 2) =
      Real.exp d * Real.exp (1 / 2) := by
    rw [← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  have heq : (C * Real.exp (d / 2)) /
        (((d - 1) / 2) * Real.exp (-(d + 1) / 2)) =
      (2 * C / (d - 1)) * (Real.exp d * Real.exp (1 / 2)) := by
    have hd1_ne : d - 1 ≠ 0 := by
      have h : (0 : ℝ) < d - 1 := by linarith only [hd]
      exact ne_of_gt h
    have hexp_ne : Real.exp (-(d + 1) / 2) ≠ 0 :=
      Real.exp_ne_zero _
    have hstep : (C * Real.exp (d / 2)) /
          (((d - 1) / 2) * Real.exp (-(d + 1) / 2)) =
        (2 * C / (d - 1)) *
          (Real.exp (d / 2) / Real.exp (-(d + 1) / 2)) := by
      field_simp
    rw [hstep, hexp_ratio]
  rw [heq] at hcard_le
  have hcoef : (2 * C / (d - 1)) * (Real.exp d * Real.exp (1 / 2)) ≤
      8 * C * Real.exp d / d := by
    have hfrac : 2 / (d - 1) ≤ 4 / d := by
      rw [div_le_div_iff₀ (by linarith only [hd]) hd_pos]
      linarith only [hd]
    have hexp_d_pos : (0 : ℝ) < Real.exp d := Real.exp_pos _
    have h1 : (2 * C / (d - 1)) * (Real.exp d * Real.exp (1 / 2)) =
        C * Real.exp d * ((2 / (d - 1)) * Real.exp (1 / 2)) := by
      ring
    have h2 : 8 * C * Real.exp d / d =
        C * Real.exp d * (8 / d) := by
      field_simp
    rw [h1, h2]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hexp_d_pos.le)
    have hfrac_nonneg : (0 : ℝ) ≤ 2 / (d - 1) :=
      div_nonneg (by norm_num) (by linarith only [hd])
    have h4d : (0 : ℝ) ≤ 4 / d :=
      div_nonneg (by norm_num) hd_pos.le
    calc (2 / (d - 1)) * Real.exp (1 / 2)
        ≤ (4 / d) * Real.exp (1 / 2) :=
          mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
      _ ≤ (4 / d) * 2 :=
          mul_le_mul_of_nonneg_left exp_half_le_two h4d
      _ = 8 / d := by ring
  exact le_trans hcard_le hcoef

end ClosureHwPatchSplitCountUniformAux

open ClosureHwPatchSplitCountUniformAux in
theorem Conjectures.Bsd.ClosureHwPatchSplitCountUniform : (∀ (S : Set Nat.Primes) (d : ℝ), -1 ≤ d → (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ 7 * (d + 1) * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes) (A : ℝ), 0 ≤ A → (∀ d : ℝ, 2 ≤ d → ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ≤ A * Real.exp d / d) → ∀ d : ℝ, 2 ≤ d → (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ 3 * A * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes) (C : ℝ), 0 ≤ C → (∀ d : ℝ, 2 ≤ d → (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) → ∀ d : ℝ, 2 ≤ d → ((Conjectures.Bsd.SeedTests.Window.patch S d).card : ℝ) ≤ 8 * C * Real.exp d / d) := by
  refine ⟨fun S d hd => patch_split_bound S d hd, ?_, ?_⟩
  · intro S A hA hcount d hd
    exact uniform_of_count S A hA hcount d hd
  · intro S C hC hsum_bound d hd
    exact count_of_uniform S C hC hsum_bound d hd
