import Conjectures.TriangleLogSaving.Dy14.Normalize
import Conjectures.TriangleLogSaving.Dy14.TailAverage
import Conjectures.TriangleLogSaving.Dy16.SignedTransfer

namespace TriangleDensity
open Filter KcSieveInterior SignedSieve

theorem signed_square_mean (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C)
    (hAP : ∃ C : ℝ, 0 < C ∧ APBound C)
    (hc : Comparison) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (fun n => factorSign n * bigSum N n ^ 2)| ≤ 2013 * s := by
  have hq := upper_second hs hs'
  have ht := signed_transfer hAP hc hs hs' (upperBand s) (fun N p => tp N p ^ 2)
    (hq.mono fun N hm hd => ⟨upper_primeBand s N, fun _ hp => band_square_weight hd hs.le hp,
      (hm hd).2⟩) s hs
  filter_upwards [ht, square_tail hap hc hs hs'] with N h1 h2
  intro hd
  have he := h2 hd factorSign (fun n => (factorSign_abs n).le)
  have hl : |mean N (fun n => factorSign n * squareScore s N n)| ≤ s := h1 hd
  rw [abs_le] at he hl ⊢
  constructor <;> linarith

theorem signed_moment (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C)
    (hAP : ∃ C : ℝ, 0 < C ∧ APBound C)
    (hc : Comparison) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let N := 2 ^ k
      let I := ResidueTable.window N
      let W := ∑ n ∈ I, primeLog (N - n)
      0 < W ∧ |∑ n ∈ I, primeLog (N - n) * factorSign n * bigSum N n ^ 2| ≤ ε * W := by
  obtain ⟨s, hs, hs', heps⟩ := choose_scale (show (0 : ℝ) < 2013 by norm_num) he
  have h : ∀ᶠ N : ℕ in atTop, Dyadic N →
      let I := ResidueTable.window N
      let W := ∑ n ∈ I, primeLog (N - n)
      0 < W ∧ |∑ n ∈ I, primeLog (N - n) * factorSign n * bigSum N n ^ 2| ≤ ε * W := by
    filter_upwards [density_bounds hap, signed_square_mean hap hAP hc hs hs'] with N hρ hmean
    intro hd
    have hl := (hρ hd).1
    have h := restore_zero (ε := ε) hd (by linarith) (fun n => factorSign n * bigSum N n ^ 2)
      ((hmean hd).trans (heps.trans (mul_le_mul_of_nonneg_left hl he.le)))
    simpa only [mul_assoc] using h
  exact dyadic_eventually h

end TriangleDensity
