import Conjectures.TriangleLogSaving.Dy15.PairComparison
import Conjectures.TriangleLogSaving.Dy15.PairIntegral
import Conjectures.TriangleLogSaving.Dy14.TailAverage
import Conjectures.TriangleLogSaving.Dy14.Normalize

/-! The omitted large pairs are controlled by the prime mass in the
    last interval below the square root. That mass is bounded by the
    first-moment remainder for the two disjoint prime ranges. -/

namespace TriangleDensity
open Finset Filter KcSieveInterior
noncomputable section

variable {N n : ℕ} {s : ℝ}

theorem pair_tail_bound (hN : Dyadic N) (hs : 0 < s) (hn : 1 ≤ n) (hnN : n ≤ N) :
    |pairScore N (1 / 2) n - pairScore N (pairCut s) n| ≤ remaining s (4 * s) N n := by
  have hb : pairCut s ≤ 1 / 2 := by unfold pairCut; linarith
  apply (pair_score_tail hN hb hn hnN).trans
  let T := upto N (1 / 2) \ upto N (pairCut s)
  have hd : Disjoint (lowerBand (4 * s) N) T :=
    Finset.disjoint_left.mpr fun _ hp hq => (Finset.mem_sdiff.mp hq).2 (Finset.mem_sdiff.mp hp).1
  have hu : lowerBand (4 * s) N ∪ T ⊆ upto N (1 / 2) :=
    union_subset (lower_le_first hN (by positivity)) Finset.sdiff_subset
  have hle := score_mono hu N n
  rw [score_union hd] at hle
  change score T (tp N) n ≤ 1 - score (lowerBand (4 * s) N) (tp N) n -
    score (upperBand s N) (tp N) n
  linarith only [hle, upto_first_budget hN hn hnN, upper_le_big hN hs.le hn hnN]

theorem pair_mass_small (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → |pairMass N (pairCut s)| ≤ 6 * s := by
  have hb : pairCut s ≤ 1 / 2 := by unfold pairCut; linarith
  have hb0 : 0 ≤ pairCut s := by unfold pairCut; linarith
  filter_upwards [pair_integral moment_bound hs, half_mass_le_one,
    slice_first hb0 hb (by norm_num) hs] with N hI hM hT
  intro hd
  have ht : mass (upto N (1 / 2) \ upto N (pairCut s)) (tp N) ≤ 5 * s := by
    have h := (abs_le.mp (hT hd)).2
    unfold slice pairCut at h
    unfold pairCut
    linarith only [h]
  have h0 : 0 ≤ mass (upto N (1 / 2) \ upto N (pairCut s)) (tp N) :=
    mass_nonneg (fun _ _ => tp_nonneg _ _)
  have he := (pair_mass_tail hd hb).trans ((mul_le_of_le_one_left h0 hM).trans ht)
  have hi := hI hd
  rw [abs_le] at he hi ⊢
  constructor <;> linarith only [he.1, he.2, hi.1, hi.2]

theorem pair_mean (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C) (hc : Comparison)
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → |mean N (pairScore N (1 / 2))| ≤ 1026 * s := by
  filter_upwards [pair_mass_small hs hs', pair_transfer hc hs hs', density_bounds hap,
    remaining_mean hap hc hs hs' (show 0 < 4 * s by positivity) (by linarith)]
    with N hm ht hρ htail
  intro hd
  have htail' : |mean N (pairScore N (1 / 2)) - mean N (pairScore N (pairCut s))| ≤
      1002 * s + 4 * (4 * s) := by
    rw [← mean_sub]
    refine (abs_mean_le hd ?_).trans (htail hd)
    intro n hn
    obtain ⟨hn0,hn1⟩ := central_range hd hn
    exact pair_tail_bound hd hs hn0 hn1.le
  have hmain : |pairMass N (pairCut s) * density N| ≤ 6 * s := by
    rw [abs_mul, abs_of_nonneg (by linarith [(hρ hd).1] : 0 ≤ density N)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hρ hd).2).trans (hm hd)
  have h := ht hd
  rw [abs_le] at hmain htail' h ⊢
  constructor <;> linarith only [hmain.1, hmain.2, htail'.1, htail'.2, h.1, h.2]

def pairTarget (N n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors,
    if p < q ∧ q ^ 2 ≤ N ∧ N < (p * q) ^ 2 then
      tp N p * tp N q * ((tp N p - tp N q) ^ 2 - (1 - tp N p - tp N q) ^ 2 / 3) else 0

theorem pair_average (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C)
    (hc : Comparison) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let N := 2 ^ k
      let I := ResidueTable.window N
      let W := ∑ n ∈ I, primeLog (N - n)
      0 < W ∧ |∑ n ∈ I, primeLog (N - n) * pairTarget N n| ≤ ε * W := by
  obtain ⟨s, hs, hs', heps⟩ := choose_scale (show (0 : ℝ) < 1026 by norm_num) he
  have h : ∀ᶠ N : ℕ in atTop, Dyadic N →
      let I := ResidueTable.window N
      let W := ∑ n ∈ I, primeLog (N - n)
      0 < W ∧ |∑ n ∈ I, primeLog (N - n) * pairTarget N n| ≤ ε * W := by
    filter_upwards [density_bounds hap, pair_mean hap hc hs hs'] with N hρ hmean
    intro hd
    have hl := (hρ hd).1
    have heq : mean N (pairScore N (1 / 2)) = mean N (pairTarget N) := by
      apply mean_congr hd
      intro n hn
      exact pair_exact N (central_range hd hn).1
    apply restore_zero hd (by linarith) (pairTarget N)
    rw [← heq]
    exact (hmean hd).trans (heps.trans (mul_le_mul_of_nonneg_left hl he.le))
  exact dyadic_eventually h

end
end TriangleDensity
