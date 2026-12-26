import Conjectures.TriangleLogSaving.Dy14.BandMass
import Conjectures.TriangleLogSaving.Dy14.Transfer

/-! All cutoffs are fixed before N increases. The first moments pay for
    the two omitted regions. The same bound works in absolute value for
    a bounded twist of the second moment. -/

namespace TriangleDensity
open Finset Filter KcSieveInterior

variable {s d t : ℝ}

theorem upper_mean_lower (hc : Comparison) (hs : 0 < s) (hs' : s ≤ 1 / 4000)
    (hρ : ∀ᶠ N : ℕ in atTop, Dyadic N → 1 / 8 ≤ density N ∧ density N ≤ 1) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      (1 / 2 - 1001 * s) * density N - s ≤ mean N (score (upperBand s N) (tp N)) := by
  have hb := upper_first hs hs'
  have h := band_transfer hc hs hs' (upperBand s) tp
    (hb.mono fun N hm hd => ⟨upper_primeBand s N, fun _ hp => band_weight hd hs.le hp,
      (hm hd).2⟩) s hs
  filter_upwards [hb, h, hρ] with N hN hmean hr
  intro hd
  have hmul := mul_le_mul_of_nonneg_right (hN hd).1 (by linarith [(hr hd).1] : 0 ≤ density N)
  linarith only [hmul, (abs_le.mp (hmean hd)).1]

theorem remaining_mean (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C) (hc : Comparison)
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) (hd : 0 < d) (hd' : d ≤ 1 / 4) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      mean N (remaining s d N) ≤ 1002 * s + 4 * d := by
  have hρ := density_bounds hap
  filter_upwards [hρ, lower_band_estimate hap hd hd',
    upper_mean_lower hc hs hs' hρ] with N hw hl hu
  intro hN
  have hmul := mul_le_mul_of_nonneg_left (hw hN).2 (show 0 ≤ 1001 * s + 3 * d by positivity)
  change mean N (fun n => 1 - score (lowerBand d N) (tp N) n -
    score (upperBand s N) (tp N) n) ≤ _
  rw [mean_sub, mean_sub, ← density]
  linarith only [hmul, hl hN, hu hN]

theorem square_tail (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C) (hc : Comparison)
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      |mean N (fun n => g n * bigSum N n ^ 2) -
        mean N (fun n => g n * squareScore s N n)| ≤ 2012 * s := by
  filter_upwards [remaining_mean hap hc hs hs' hs (by linarith)] with N h
  intro hN g hg
  rw [← mean_sub]
  calc
    _ ≤ mean N (fun n => 2 * remaining s s N n) := by
      apply abs_mean_le hN
      intro n hn
      obtain ⟨hn1, hn2⟩ := central_range hN hn
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg n)).trans
        (square_tail_point hN hs.le hs.le hn1 hn2.le)
    _ ≤ _ := by
      rw [mean_mul]
      linarith only [h hN]

theorem square_band_mean (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C) (hc : Comparison)
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (squareScore s N) - 3 / 8 * density N| ≤ 1002 * s := by
  have hq := upper_second hs hs'
  have h := band_transfer hc hs hs' (upperBand s) (fun N p => tp N p ^ 2)
    (hq.mono fun N hm hd => ⟨upper_primeBand s N, fun _ hp => band_square_weight hd hs.le hp,
      (hm hd).2⟩) s hs
  filter_upwards [hq, h, density_bounds hap] with N hN hmean hr
  intro hd
  let M := mass (upperBand s N) (fun p => tp N p ^ 2)
  have he : |M * density N - 3 / 8 * density N| ≤ 1001 * s := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (by linarith [(hr hd).1] : 0 ≤ density N)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hr hd).2).trans (hN hd).1
  exact (abs_sub_le _ (M * density N) _).trans
    ((add_le_add (hmean hd) he).trans_eq (by ring))

theorem square_mean (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C) (hc : Comparison)
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (fun n => bigSum N n ^ 2) - 3 / 8 * density N| ≤ 3014 * s := by
  filter_upwards [square_tail hap hc hs hs', square_band_mean hap hc hs hs'] with N h1 h2
  intro hd
  have h : |mean N (fun n => bigSum N n ^ 2) - mean N (squareScore s N)| ≤ 2012 * s := by
    simpa only [one_mul] using h1 hd (fun _ => 1) (by intro n; simp)
  exact (abs_sub_le _ (mean N (squareScore s N)) _).trans
    ((add_le_add h (h2 hd)).trans_eq (by ring))

end TriangleDensity
