import Conjectures.TriangleLogSaving.Dy14.Transfer
import Conjectures.TriangleLogSaving.Dy16.SignedSieve

/-! The parity of the total number of prime factors is stable because
    each multiplier has an even number of prime factors. -/

namespace TriangleDensity
open Finset Filter KcSieveInterior SignedSieve
variable {N : ℕ} {s : ℝ} {P : Finset ℕ} {w : ℕ → ℝ}

theorem factorSign_abs (n : ℕ) : |factorSign n| = 1 := by
  rw [factorSign, abs_pow, abs_neg, abs_one, one_pow]

theorem factorSign_mark {a n : ℕ} (ha : Squarefree a) (hcard : a.primeFactors.card = bands)
    (hn : 1 ≤ n) : factorSign (a * n) = factorSign n := by
  have hlen : a.primeFactorsList.length = bands := by
    rw [← ArithmeticFunction.cardFactors_apply,
      ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree ha.ne_zero).mpr ha,
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hcard]
  have hmul := (Nat.perm_primeFactorsList_mul ha.ne_zero (Nat.ne_of_gt hn)).length_eq
  rw [List.length_append, hlen] at hmul
  unfold factorSign
  rw [hmul, pow_add, show (-1 : ℝ) ^ bands = 1 by norm_num [bands], one_mul]

theorem signed_stable (hP : PrimeBand s N P) (w : ℕ → ℝ)
    (hz : zz zeta N ≤ (N : ℝ) ^ (1 / 2 : ℝ)) : Stable N (signedScore N P w) := by
  intro a n ha hn hle hsq hcard hpf
  have hnN : n ≤ N := (Nat.le_mul_of_pos_left n ha).trans hle
  rw [signedScore, ite_eq_left ⟨Nat.mul_pos ha hn, hle⟩,
    signedScore, ite_eq_left ⟨hn, hnN⟩, score_mul_small hP hz ha hpf]
  exact congrArg (· * score P w n) (factorSign_mark hsq hcard hn)

theorem signed_bound (hP : PrimeBand s N P) (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) (n : ℕ) :
    |signedScore N P w n| ≤ 1 := by
  rw [signedScore]
  split_ifs with h
  · change |factorSign n * score P w n| ≤ 1
    have h0 := score_nonneg (w := w) (P := P) (fun p hp => (hw p hp).1) n
    rw [abs_mul, factorSign_abs, one_mul, abs_of_nonneg h0]
    exact score_le_one hP (fun p hp => (hw p hp).2) h.1 h.2
  simp

theorem signed_transfer (hAP : ∃ C : ℝ, 0 < C ∧ APBound C)
    (hc : Comparison) (hs : 0 < s) (hs' : s ≤ 1 / 4000)
    (P : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (h : ∀ᶠ N : ℕ in atTop, Dyadic N → PrimeBand s N (P N) ∧
      (∀ p ∈ P N, 0 ≤ w N p ∧ w N p ≤ 1) ∧ mass (P N) (w N) ≤ 1) :
    SmallMean (fun N n => factorSign n * score (P N) (w N) n) := by
  have hm : SmallMean (fun N => signedScore N (P N) (w N)) := by
    apply hc hs hs'
    filter_upwards [h, local_signed hAP hs hs', rough_small (show (0 : ℝ) < 1 / 2 by norm_num)]
      with N hN hlocal hz
    intro hd
    obtain ⟨hp, hw, hm⟩ := hN hd
    exact ⟨signed_bound hp hw, signed_stable hp _ hz, hlocal hd _ _ hp hw hm⟩
  intro t ht
  filter_upwards [hm t ht] with N hn
  intro hd
  have he : mean N (fun n => factorSign n * score (P N) (w N) n) =
      mean N (signedScore N (P N) (w N)) := by
    apply mean_congr hd
    intro n hmem
    obtain ⟨h1, h2⟩ := central_range hd hmem
    rw [signedScore, ite_eq_left ⟨h1, h2.le⟩]
    rfl
  rw [he]
  exact hn hd

end TriangleDensity
