import Mathlib
import Conjectures.Bsd.ClosureHwPatchMassCUpperFinite

/- Patch-mass log factor for arbitrary `S`: each patch weight is
at most `(d+1) exp (-(d-1)/2)` and the patch has at most
`4 exp (d+1)` elements by the trivial prime count, so the patch
sum is at most `20 (d+2) exp (d/2)`.  A uniform `C` for
unbounded `S` still needs prime density. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwPatchMassLogFactorAux

lemma shift_cases (q : PPIdx) :
    shift q = logp q.1 ∨ shift q = 2 * logp q.1 := by
  cases hb : q.2 with
  | false =>
    left
    have hq : q = (q.1, false) := by
      have h := (Prod.eta q).symm
      rw [hb] at h
      exact h
    rw [hq]
    exact ClosureHwPatchMassCLower2357Aux.shift_false q.1
  | true =>
    right
    have hq : q = (q.1, true) := by
      have h := (Prod.eta q).symm
      rw [hb] at h
      exact h
    rw [hq]
    exact ClosureHwPatchMassCLower2357Aux.shift_true q.1

lemma weight_eq (q : PPIdx) :
    weight q = logp q.1 * Real.exp (-shift q / 2) := rfl

lemma exp_logp (p : Nat.Primes) :
    Real.exp (logp p) = (p.val : ℝ) := by
  unfold logp
  exact Real.exp_log (by exact_mod_cast p.property.pos)

lemma exp_three_half_le : Real.exp (3 / 2 : ℝ) ≤ 5 := by
  have h1 : Real.exp 1 ≤ 14 / 5 := by
    linarith only [Real.exp_one_lt_d9]
  have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have hpow : (Real.exp 1) ^ 3 ≤ (14 / 5 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
  have hpos : (0 : ℝ) < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
  nlinarith only [hsq, hpow, hpos,
    sq_nonneg (Real.exp (3 / 2 : ℝ) - 5)]

lemma patch_bound (S : Set Nat.Primes) (d : ℝ) (hd : -1 ≤ d) :
    (∑ q ∈ patch S d, weight q) ≤
      20 * (d + 2) * Real.exp (d / 2) := by
  have hd1 : (0 : ℝ) ≤ d + 1 := by linarith only [hd]
  have hd2 : (0 : ℝ) < d + 2 := by linarith only [hd]
  -- per-element weight bound
  have hweight : ∀ q ∈ patch S d,
      weight q ≤ (d + 1) * Real.exp (-(d - 1) / 2) := by
    intro q hq
    rw [mem_patch S] at hq
    have hshift_lo : d - 1 ≤ shift q := by
      have h := (abs_le.mp hq.2).2
      linarith only [h]
    have hshift_hi : shift q ≤ d + 1 := by
      have h := (abs_le.mp hq.2).1
      linarith only [h]
    have hlogp_pos : (0 : ℝ) < logp q.1 := logp_pos q.1
    have hlogp_le : logp q.1 ≤ d + 1 := by
      rcases shift_cases q with h | h
      · linarith only [hshift_hi, h]
      · linarith only [hshift_hi, h, hlogp_pos]
    rw [weight_eq]
    have hexp_le : Real.exp (-shift q / 2) ≤
        Real.exp (-(d - 1) / 2) :=
      Real.exp_le_exp.mpr (by linarith only [hshift_lo])
    exact mul_le_mul hlogp_le hexp_le (Real.exp_pos _).le hd1
  -- cardinality bound by trivial prime count
  have hcard : ((patch S d).card : ℝ) ≤ 4 * Real.exp (d + 1) := by
    have hinj : (patch S d).card ≤
        (Finset.range (⌊Real.exp (d + 1)⌋₊ + 1) ×ˢ
          (Finset.univ : Finset Bool)).card := by
      refine Finset.card_le_card_of_injOn
        (fun q : PPIdx => (q.1.val, q.2)) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, mem_patch S] at hq
        have hshift_hi : shift q ≤ d + 1 := by
          have h := (abs_le.mp hq.2).1
          linarith only [h]
        have hp_le : (q.1.val : ℝ) ≤ Real.exp (d + 1) := by
          rcases shift_cases q with h | h
          · have heq : (q.1.val : ℝ) = Real.exp (shift q) := by
              rw [h]
              exact (exp_logp q.1).symm
            rw [heq]
            exact Real.exp_le_exp.mpr hshift_hi
          · have hlogp_le : logp q.1 ≤ d + 1 := by
              have hlogp_pos : (0 : ℝ) < logp q.1 := logp_pos q.1
              linarith only [hshift_hi, h, hlogp_pos]
            have heq : (q.1.val : ℝ) = Real.exp (logp q.1) :=
              (exp_logp q.1).symm
            rw [heq]
            exact Real.exp_le_exp.mpr hlogp_le
        have hp_nat : q.1.val ≤ ⌊Real.exp (d + 1)⌋₊ :=
          Nat.le_floor hp_le
        show (q.1.val, q.2) ∈
          Finset.range (⌊Real.exp (d + 1)⌋₊ + 1) ×ˢ
            (Finset.univ : Finset Bool)
        simp only [Finset.mem_product, Finset.mem_range,
          Finset.mem_univ, and_true]
        omega
      · intro q _ q' _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hval, hb⟩ := heq
        have hp_eq : q.1 = q'.1 := Subtype.ext hval
        cases q with
        | mk p b =>
          cases q' with
          | mk p' b' =>
            simp only [] at hp_eq hb
            rw [hp_eq, hb]
    have hcard_eq : (Finset.range (⌊Real.exp (d + 1)⌋₊ + 1) ×ˢ
          (Finset.univ : Finset Bool)).card =
        2 * (⌊Real.exp (d + 1)⌋₊ + 1) := by
      rw [Finset.card_product, Finset.card_range]
      simp
      ring
    have hfloor_le : (⌊Real.exp (d + 1)⌋₊ : ℝ) ≤
        Real.exp (d + 1) :=
      Nat.floor_le (Real.exp_pos _).le
    have hexp_ge : (1 : ℝ) ≤ Real.exp (d + 1) := by
      have h := Real.exp_le_exp.mpr hd1
      rwa [Real.exp_zero] at h
    have hcard_real : ((patch S d).card : ℝ) ≤
        2 * (Real.exp (d + 1) + 1) := by
      have h := hinj
      rw [hcard_eq] at h
      have hcast : ((patch S d).card : ℝ) ≤
          ((2 * (⌊Real.exp (d + 1)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hcast
      linarith only [hcast, hfloor_le]
    linarith only [hcard_real, hexp_ge]
  -- combine
  have hsum : (∑ q ∈ patch S d, weight q) ≤
      ((patch S d).card : ℝ) *
        ((d + 1) * Real.exp (-(d - 1) / 2)) := by
    have h := Finset.sum_le_card_nsmul (patch S d) weight
      ((d + 1) * Real.exp (-(d - 1) / 2)) hweight
    rwa [nsmul_eq_mul] at h
  have hmax_nonneg : (0 : ℝ) ≤
      (d + 1) * Real.exp (-(d - 1) / 2) :=
    mul_nonneg hd1 (Real.exp_pos _).le
  have hprod : ((patch S d).card : ℝ) *
        ((d + 1) * Real.exp (-(d - 1) / 2)) ≤
      4 * Real.exp (d + 1) *
        ((d + 1) * Real.exp (-(d - 1) / 2)) :=
    mul_le_mul_of_nonneg_right hcard hmax_nonneg
  have hexp_prod : Real.exp (d + 1) * Real.exp (-(d - 1) / 2) =
      Real.exp (d / 2) * Real.exp (3 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hfinal : 4 * Real.exp (d + 1) *
        ((d + 1) * Real.exp (-(d - 1) / 2)) ≤
      20 * (d + 2) * Real.exp (d / 2) := by
    have heq : 4 * Real.exp (d + 1) *
          ((d + 1) * Real.exp (-(d - 1) / 2)) =
        (4 * (d + 1) * Real.exp (3 / 2)) * Real.exp (d / 2) := by
      linear_combination 4 * (d + 1) * hexp_prod
    rw [heq]
    have hcoef : 4 * (d + 1) * Real.exp (3 / 2) ≤
        20 * (d + 2) := by
      have h1 := exp_three_half_le
      have h2 : (0 : ℝ) ≤ d + 1 := hd1
      nlinarith only [h1, h2, hd]
    have heq2 : 20 * (d + 2) * Real.exp (d / 2) =
        (20 * (d + 2)) * Real.exp (d / 2) := by ring
    rw [heq2]
    exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
  exact le_trans hsum (le_trans hprod hfinal)

end ClosureHwPatchMassLogFactorAux

open ClosureHwPatchMassLogFactorAux in
theorem Conjectures.Bsd.ClosureHwPatchMassLogFactor : (∀ (S : Set Nat.Primes) (d : ℝ), -1 ≤ d → (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ 20 * (d + 2) * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes) (D d : ℝ), d ≤ D → (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ 20 * (max D 0 + 2) * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes) (d : ℝ), -1 ≤ d → (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) / Real.exp (d / 2) ≤ 20 * (d + 2)) := by
  refine ⟨fun S d hd => patch_bound S d hd, ?_, ?_⟩
  · intro S D d hdD
    by_cases hd : -1 ≤ d
    · have h := patch_bound S d hd
      have hcoef : 20 * (d + 2) ≤ 20 * (max D 0 + 2) := by
        have h1 : d ≤ max D 0 := le_trans hdD (le_max_left D 0)
        linarith only [h1]
      have heq : 20 * (d + 2) * Real.exp (d / 2) =
          (20 * (d + 2)) * Real.exp (d / 2) := by ring
      have heq2 : 20 * (max D 0 + 2) * Real.exp (d / 2) =
          (20 * (max D 0 + 2)) * Real.exp (d / 2) := by ring
      rw [heq] at h
      rw [heq2]
      exact le_trans h
        (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
    · have hempty : patch S d = ∅ := by
        by_contra hne
        obtain ⟨q, hq⟩ := Finset.nonempty_of_ne_empty hne
        rw [mem_patch S] at hq
        have hshift_pos : (0 : ℝ) < shift q := by
          rcases shift_cases q with h | h
          · rw [h]; exact logp_pos q.1
          · rw [h]
            have := logp_pos q.1
            linarith only [this]
        have h1 := (abs_le.mp hq.2).1
        have hd' : ¬ -1 ≤ d := hd
        linarith only [h1, hshift_pos, hd']
      rw [hempty]
      simp only [Finset.sum_empty]
      have hmax : (0 : ℝ) ≤ max D 0 := le_max_right D 0
      positivity
  · intro S d hd
    have h := patch_bound S d hd
    rw [div_le_iff₀ (Real.exp_pos (d / 2))]
    have heq : 20 * (d + 2) * Real.exp (d / 2) =
        20 * (d + 2) * Real.exp (d / 2) := rfl
    linarith only [h]
