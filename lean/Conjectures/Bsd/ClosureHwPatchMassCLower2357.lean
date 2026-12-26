import Mathlib
import Conjectures.Bsd.ClosureHwPairCoeffThresholds

/- Strong lower bound for the patch-mass constant `C` behind
`KernelFacts.patch_mass`: when the primes `2, 3, 5, 7` lie in `S`,
the patch at `d = log 3` contains `(2,false)`, `(3,false)`,
`(5,false)`, `(7,false)` and `(2,true)`, forcing `3 / 2 <= C`.
Hence the `error = 0` cover frontier condition can never hold for a
patch-sourced `C` in this case, with a large margin. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwPatchMassCLower2357Aux

lemma logp_val (p : Nat.Primes) (n : ℕ) (hp : p.val = n) :
    logp p = Real.log (n : ℝ) := by
  unfold logp
  rw [hp]

lemma shift_false (p : Nat.Primes) : shift (p, false) = logp p := by
  unfold shift ppow
  simp

lemma shift_true (p : Nat.Primes) : shift (p, true) = 2 * logp p := by
  unfold shift ppow
  simp

lemma exp_log_div_two_sq (n : ℝ) (hn : 0 < n) :
    (Real.exp (Real.log n / 2)) ^ 2 = n := by
  rw [← Real.exp_nat_mul]
  have heq : ((2 : ℕ) : ℝ) * (Real.log n / 2) = Real.log n := by
    push_cast
    ring
  rw [heq, Real.exp_log hn]

lemma exp_log_div_two_le (n c : ℝ) (hn : 0 < n) (hc : 0 ≤ c)
    (h : n ≤ c ^ 2) : Real.exp (Real.log n / 2) ≤ c := by
  have hsq := exp_log_div_two_sq n hn
  nlinarith only [exp_pos (Real.log n / 2), hsq, h, hc,
    sq_nonneg (Real.exp (Real.log n / 2) - c)]

lemma log_two_ge : (2 : ℝ) / 3 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  by_contra h
  push_neg at h
  have h1 : Real.exp 1 ≤ 14 / 5 := by
    linarith only [Real.exp_one_lt_d9]
  have hcube : (Real.exp (2 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have hgt : (2 : ℝ) ^ 3 < (Real.exp (2 / 3 : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have hle : (Real.exp 1) ^ 2 ≤ (14 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (exp_pos 1).le h1 2
  norm_num at hgt
  have hle' : (Real.exp 1) ^ 2 ≤ 196 / 25 :=
    le_trans hle (by norm_num)
  linarith only [hcube, hgt, hle']

lemma log_three_ge : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.log (Real.exp 1) ≤ Real.log 3 :=
    Real.log_le_log (exp_pos 1)
      (by linarith only [Real.exp_one_lt_d9])
  rw [Real.log_exp] at h
  exact h

lemma log_five_ge : (3 : ℝ) / 2 ≤ Real.log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  by_contra h
  push_neg at h
  have h1 : Real.exp 1 ≤ 14 / 5 := by
    linarith only [Real.exp_one_lt_d9]
  have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have hgt : (5 : ℝ) ^ 2 < (Real.exp (3 / 2 : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have hle : (Real.exp 1) ^ 3 ≤ (14 / 5 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (exp_pos 1).le h1 3
  norm_num at hgt
  have hle' : (Real.exp 1) ^ 3 ≤ 2744 / 125 :=
    le_trans hle (by norm_num)
  linarith only [hsq, hgt, hle']

lemma log_seven_ge : (9 : ℝ) / 5 ≤ Real.log 7 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  by_contra h
  push_neg at h
  have h1 : Real.exp 1 ≤ 14 / 5 := by
    linarith only [Real.exp_one_lt_d9]
  have hpow : (Real.exp (9 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have hgt : (7 : ℝ) ^ 5 < (Real.exp (9 / 5 : ℝ)) ^ 5 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have hle : (Real.exp 1) ^ 9 ≤ (14 / 5 : ℝ) ^ 9 :=
    pow_le_pow_left₀ (exp_pos 1).le h1 9
  norm_num at hgt
  have hle' : (Real.exp 1) ^ 9 ≤ 20661046784 / 1953125 :=
    le_trans hle (by norm_num)
  linarith only [hpow, hgt, hle']

lemma weight_false_ge (p : Nat.Primes) (n a c : ℝ)
    (hlogp : logp p = Real.log n) (hn : 0 < n)
    (hlog : a ≤ Real.log n) (ha : 0 ≤ a)
    (hexp : Real.exp (Real.log n / 2) ≤ c) (hc : 0 < c) :
    a / c ≤ weight (p, false) := by
  unfold weight
  rw [shift_false, hlogp]
  have hinv : c⁻¹ ≤ Real.exp (-Real.log n / 2) := by
    have hneg : -Real.log n / 2 = -(Real.log n / 2) := by ring
    rw [hneg, Real.exp_neg]
    exact inv_anti₀ (exp_pos _) hexp
  have h := mul_le_mul hlog hinv (inv_nonneg.mpr hc.le)
    (le_trans ha hlog)
  rwa [div_eq_mul_inv]

end ClosureHwPatchMassCLower2357Aux

open ClosureHwPatchMassCLower2357Aux in
theorem Conjectures.Bsd.ClosureHwPatchMassCLower2357 : (∀ (S : Set Nat.Primes) (C : ℝ), (∀ d : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) → ∀ (p2 p3 p5 p7 : Nat.Primes), p2.val = 2 → p3.val = 3 → p5.val = 5 → p7.val = 7 → p2 ∈ S → p3 ∈ S → p5 ∈ S → p7 ∈ S → 3 / 2 ≤ C ∧ 3 ≤ 2 * C ∧ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 2 → 3 < 4 * C / δ ∧ ¬ (4 * C / δ + 2 * ε ≤ 1) ∧ ¬ (2 * C < 1 - 2 * ε)) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∀ (p2 p3 p5 p7 : Nat.Primes), p2.val = 2 → p3.val = 3 → p5.val = 5 → p7.val = 7 → p2 ∈ S → p3 ∈ S → p5 ∈ S → p7 ∈ S → ∃ C : ℝ, 0 < C ∧ (∀ d : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch S d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) ∧ 3 / 2 ≤ C) := by
  have hmain : ∀ (S : Set Nat.Primes) (C : ℝ),
      (∀ d : ℝ, (∑ q ∈ patch S d, weight q) ≤
        C * Real.exp (d / 2)) →
      ∀ (p2 p3 p5 p7 : Nat.Primes), p2.val = 2 → p3.val = 3 →
      p5.val = 5 → p7.val = 7 →
      p2 ∈ S → p3 ∈ S → p5 ∈ S → p7 ∈ S →
      3 / 2 ≤ C ∧ 3 ≤ 2 * C ∧
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 2 →
      3 < 4 * C / δ ∧ ¬ (4 * C / δ + 2 * ε ≤ 1) ∧
      ¬ (2 * C < 1 - 2 * ε) := by
    intro S C hpatch p2 p3 p5 p7 hp2 hp3 hp5 hp7
      hp2S hp3S hp5S hp7S
    have hlogp2 : logp p2 = Real.log 2 := by
      have h := logp_val p2 2 hp2
      norm_num at h
      exact h
    have hlogp3 : logp p3 = Real.log 3 := by
      have h := logp_val p3 3 hp3
      norm_num at h
      exact h
    have hlogp5 : logp p5 = Real.log 5 := by
      have h := logp_val p5 5 hp5
      norm_num at h
      exact h
    have hlogp7 : logp p7 = Real.log 7 := by
      have h := logp_val p7 7 hp7
      norm_num at h
      exact h
    have hw2 : (4 : ℝ) / 9 ≤ weight (p2, false) := by
      have h := weight_false_ge p2 2 (2 / 3) (3 / 2) hlogp2
        (by norm_num) log_two_ge (by norm_num)
        (exp_log_div_two_le 2 (3 / 2) (by norm_num) (by norm_num)
          (by norm_num)) (by norm_num)
      norm_num at h
      exact h
    have hw3 : (4 : ℝ) / 7 ≤ weight (p3, false) := by
      have h := weight_false_ge p3 3 1 (7 / 4) hlogp3
        (by norm_num) log_three_ge (by norm_num)
        (exp_log_div_two_le 3 (7 / 4) (by norm_num) (by norm_num)
          (by norm_num)) (by norm_num)
      norm_num at h
      exact h
    have hw5 : (2 : ℝ) / 3 ≤ weight (p5, false) := by
      have h := weight_false_ge p5 5 (3 / 2) (9 / 4) hlogp5
        (by norm_num) log_five_ge (by norm_num)
        (exp_log_div_two_le 5 (9 / 4) (by norm_num) (by norm_num)
          (by norm_num)) (by norm_num)
      norm_num at h
      exact h
    have hw7 : (2 : ℝ) / 3 ≤ weight (p7, false) := by
      have h := weight_false_ge p7 7 (9 / 5) (27 / 10) hlogp7
        (by norm_num) log_seven_ge (by norm_num)
        (exp_log_div_two_le 7 (27 / 10) (by norm_num) (by norm_num)
          (by norm_num)) (by norm_num)
      norm_num at h
      exact h
    have hw2t : (1 : ℝ) / 3 ≤ weight (p2, true) := by
      unfold weight
      rw [shift_true, hlogp2]
      have heq : Real.exp (-(2 * Real.log 2) / 2) = 1 / 2 := by
        have h1 : -(2 * Real.log 2) / 2 = -Real.log 2 := by ring
        rw [h1, Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      rw [heq]
      linarith only [log_two_ge]
    -- membership in the patch at d = log 3
    have hlog23 : Real.log 2 ≤ Real.log 3 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hlog35 : Real.log 3 ≤ Real.log 5 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hlog37 : Real.log 3 ≤ Real.log 7 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h32 : Real.log 3 - Real.log 2 ≤ 1 := by
      have h1 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
        have h := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 3 / 2 by norm_num)
        norm_num at h
        linarith only [h]
      rw [Real.log_div (by norm_num) (by norm_num)] at h1
      linarith only [h1]
    have h53 : Real.log 5 - Real.log 3 ≤ 1 := by
      have h1 : Real.log (5 / 3 : ℝ) ≤ 2 / 3 := by
        have h := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 5 / 3 by norm_num)
        norm_num at h
        linarith only [h]
      rw [Real.log_div (by norm_num) (by norm_num)] at h1
      linarith only [h1]
    have h73 : Real.log 7 - Real.log 3 ≤ 1 := by
      have h1 : Real.log (7 / 3 : ℝ) ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith only [Real.exp_one_gt_d9]
      rw [Real.log_div (by norm_num) (by norm_num)] at h1
      linarith only [h1]
    have h2t : |Real.log 3 - 2 * Real.log 2| ≤ 1 := by
      have hle : Real.log 3 ≤ 2 * Real.log 2 := by
        have h1 : Real.log 3 ≤ Real.log 4 :=
          Real.log_le_log (by norm_num) (by norm_num)
        have h2 : Real.log 4 = 2 * Real.log 2 := by
          have h3 : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [h3, Real.log_pow]
          norm_num
        linarith only [h1, h2]
      have hge : 2 * Real.log 2 - Real.log 3 ≤ 1 := by
        have h1 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
          have h := Real.log_le_sub_one_of_pos
            (show (0 : ℝ) < 4 / 3 by norm_num)
          norm_num at h
          linarith only [h]
        have h2 : Real.log 4 = 2 * Real.log 2 := by
          have h3 : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [h3, Real.log_pow]
          norm_num
        rw [Real.log_div (by norm_num) (by norm_num), h2] at h1
        linarith only [h1]
      rw [abs_le]
      constructor <;> linarith only [hle, hge]
    have hmem : ∀ q : Nat.Primes × Bool, q.1 ∈ S →
        |Real.log 3 - shift q| ≤ 1 → q ∈ patch S (Real.log 3) := by
      intro q hqS hq
      unfold patch
      rw [Set.Finite.mem_toFinset]
      exact ⟨hqS, hq⟩
    have hmem2 : (p2, false) ∈ patch S (Real.log 3) := by
      refine hmem _ hp2S ?_
      rw [shift_false, hlogp2, abs_le]
      constructor <;> linarith only [hlog23, h32]
    have hmem3 : (p3, false) ∈ patch S (Real.log 3) := by
      refine hmem _ hp3S ?_
      rw [shift_false, hlogp3]
      simp
    have hmem5 : (p5, false) ∈ patch S (Real.log 3) := by
      refine hmem _ hp5S ?_
      rw [shift_false, hlogp5, abs_le]
      constructor <;> linarith only [hlog35, h53]
    have hmem7 : (p7, false) ∈ patch S (Real.log 3) := by
      refine hmem _ hp7S ?_
      rw [shift_false, hlogp7, abs_le]
      constructor <;> linarith only [hlog37, h73]
    have hmem2t : (p2, true) ∈ patch S (Real.log 3) := by
      refine hmem _ hp2S ?_
      rw [shift_true, hlogp2]
      exact h2t
    have hne : ∀ (a b : Nat.Primes) (x y : Bool),
        a.val ≠ b.val → (a, x) ≠ (b, y) := by
      intro a b x y hab h
      have hfst : a = b := congrArg Prod.fst h
      exact hab (by rw [hfst])
    have hsum_ge : weight (p2, false) + weight (p3, false) +
        weight (p5, false) + weight (p7, false) +
        weight (p2, true) ≤
        ∑ q ∈ patch S (Real.log 3), weight q := by
      have hsub : ({(p2, false), (p3, false), (p5, false),
          (p7, false), (p2, true)} : Finset (Nat.Primes × Bool)) ⊆
          patch S (Real.log 3) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact hmem2
        · exact hmem3
        · exact hmem5
        · exact hmem7
        · exact hmem2t
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun q _ _ => (weight_pos q).le)
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_insert, Finset.sum_singleton] at h
      · linarith only [h]
      · simp only [Finset.mem_singleton]
        exact fun hh => by
          have := congrArg Prod.snd hh
          simp at this
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        push_neg
        refine ⟨hne p5 p7 false false (by rw [hp5, hp7]; norm_num),
          hne p5 p2 false true (by rw [hp5, hp2]; norm_num)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        push_neg
        refine ⟨hne p3 p5 false false (by rw [hp3, hp5]; norm_num),
          hne p3 p7 false false (by rw [hp3, hp7]; norm_num),
          hne p3 p2 false true (by rw [hp3, hp2]; norm_num)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        push_neg
        refine ⟨hne p2 p3 false false (by rw [hp2, hp3]; norm_num),
          hne p2 p5 false false (by rw [hp2, hp5]; norm_num),
          hne p2 p7 false false (by rw [hp2, hp7]; norm_num),
          fun hh => by
            have := congrArg Prod.snd hh
            simp at this⟩
    have hpatch3 := hpatch (Real.log 3)
    have hexp3 : Real.exp (Real.log 3 / 2) ≤ 7 / 4 :=
      exp_log_div_two_le 3 (7 / 4) (by norm_num) (by norm_num)
        (by norm_num)
    have hCpos : 0 < C := by
      have hpos : (0 : ℝ) < C * Real.exp (Real.log 3 / 2) := by
        linarith only [hsum_ge, hw2, hw3, hw5, hw7, hw2t, hpatch3]
      exact pos_of_mul_pos_left hpos (exp_pos _).le
    have hC_ge : (3 : ℝ) / 2 ≤ C := by
      have h1 : (3 / 2 : ℝ) * Real.exp (Real.log 3 / 2) ≤
          C * Real.exp (Real.log 3 / 2) := by
        have h2 : (3 / 2 : ℝ) * (7 / 4) ≤
            C * Real.exp (Real.log 3 / 2) := by
          linarith only [hsum_ge, hw2, hw3, hw5, hw7, hw2t, hpatch3]
        have h3 : (3 / 2 : ℝ) * Real.exp (Real.log 3 / 2) ≤
            (3 / 2) * (7 / 4) :=
          mul_le_mul_of_nonneg_left hexp3 (by norm_num)
        linarith only [h2, h3]
      exact le_of_mul_le_mul_right h1 (exp_pos _)
    refine ⟨hC_ge, by linarith only [hC_ge], fun ε hε δ hδ hδ2 => ?_⟩
    have h4C : (3 : ℝ) < 4 * C / δ := by
      rw [lt_div_iff₀ hδ]
      nlinarith only [hC_ge, hδ, hδ2]
    refine ⟨h4C, fun h => by linarith only [h4C, h, hε],
      fun h => by linarith only [hC_ge, h, hε]⟩
  refine ⟨hmain, fun S hKF p2 p3 p5 p7 hp2 hp3 hp5 hp7
    hp2S hp3S hp5S hp7S => ?_⟩
  obtain ⟨C, hC, hpatch⟩ := hKF.patch_mass
  exact ⟨C, hC, hpatch,
    (hmain S C hpatch p2 p3 p5 p7 hp2 hp3 hp5 hp7
      hp2S hp3S hp5S hp7S).1⟩
