import Conjectures.TriangleLogSaving.Dy14.MarkedLink
import Conjectures.TriangleLogSaving.Dy14.TypeOne
import Conjectures.TriangleLogSaving.Dy14.MarkFacts
import Conjectures.TriangleLogSaving.Dy14.Unmark
import Conjectures.TriangleLogSaving.Dy14.LargeFactor
import Conjectures.TriangleLogSaving.Dy14.SieveProduct

/-! Reusable comparison principle for bounded statistics. The hypotheses
    here are uniform interval control and exact invariance under the
    multiplier sets. -/

namespace TriangleDensity
open Finset Filter KcSieveInterior

def BilinearInput : Prop :=
  ∀ {s e : ℝ}, 0 < s → s ≤ 1 / 4000 → 0 < e → e < 1 / 10 →
    ∀ {t : ℝ}, 0 < t → ∀ᶠ N : ℕ in atTop, Dyadic N →
    ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) → lg N ^ 3 * ‖third s N (testWeight e N f)‖ ≤ t * (N : ℝ)

def Comparison : Prop :=
  ∀ {s : ℝ}, 0 < s → s ≤ 1 / 4000 → ∀ (f : ℕ → ℕ → ℝ),
    (∀ᶠ N : ℕ in atTop, Dyadic N →
      (∀ n, |f N n| ≤ 1) ∧ Stable N (f N) ∧ LocalControl s N (f N)) →
    SmallMean f

theorem marked_comparison_cube (hII : BilinearInput) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) (f : ℕ → ℕ → ℝ)
    (hf : ∀ᶠ N : ℕ in atTop, Dyadic N →
      (∀ n, |f N n| ≤ 1) ∧ Stable N (f N) ∧ LocalControl s N (f N)) :
    MarkedSmall (fun N n => lg N ^ 3 * f N n) := by
  intro e he he' t ht
  have ht' : 0 < t / 3 := by positivity
  have hC : 0 < 4 * (2 : ℝ) ^ bands := by positivity
  have hpow := scale_budget (show (1 : ℝ) / 2 + 1 / 100 < 1 by norm_num) 4 hC ht'
  filter_upwards [hf, mark_good e he he', mark_size hs he', root_lt_window,
    rough_small (show (0 : ℝ) < 1 / 2 by norm_num), hpow, type_one hs hs' ht',
    hII hs hs' he he' ht'] with N hN hA hsmall hsize hz hpow h1 h2
  intro hd
  obtain ⟨hb, hstable, hlocal⟩ := hN hd
  have hI := h1 hd e (f N) (hA hd) hsmall.1 hsmall.2 hlocal
  have hII' := h2 hd (f N) hb
  have hl := pow_nonneg hd.log_pos.le 3
  have hphi : lg N ^ 3 * ‖Phi zeta N (testWeight e N (f N))‖ ≤
      t / 3 * (N : ℝ) + t / 3 * (N : ℝ) := by
    rw [test_vaughan hd hs' hsize]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hl).trans ?_
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) hl).trans hI) hII'
  rw [Real.rpow_one] at hpow
  have hid : (fun n => marks e N n * (lg N ^ 3 * f N n)) =
      fun n => lg N ^ 3 * (marks e N n * f N n) := funext fun n => mul_left_comm _ _ _
  rw [hid, mean_mul, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left (marked_link hd (hA hd) hstable hb (hz.trans_lt hsize)) hl).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hd.pos, mul_add]
  linarith only [hphi, hpow]

theorem marked_comparison (hII : BilinearInput) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) (f : ℕ → ℕ → ℝ)
    (hf : ∀ᶠ N : ℕ in atTop, Dyadic N →
      (∀ n, |f N n| ≤ 1) ∧ Stable N (f N) ∧ LocalControl s N (f N)) :
    MarkedSmall f := by
  intro e he he' t ht
  have hL : Tendsto lg atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [marked_comparison_cube hII hs hs' f hf e he he' t ht,
    hL.eventually_ge_atTop 1] with N h h1
  intro hd
  have h' := h hd
  have hid : (fun n => marks e N n * (lg N ^ 3 * f N n)) =
      fun n => lg N ^ 3 * (marks e N n * f N n) := funext fun n => mul_left_comm _ _ _
  rw [hid, mean_mul, abs_mul, abs_of_nonneg (pow_nonneg hd.log_pos.le 3)] at h'
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h1)).trans h'

theorem comparison_of_inputs (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C)
    (hII : BilinearInput) : Comparison := by
  intro s hs hs' f hf
  exact unmark hap mark_good (hf.mono fun _ h hd => (h hd).1)
    (marked_comparison hII hs hs' f hf)

theorem band_transfer (hcomp : Comparison) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) (P : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (h : ∀ᶠ N : ℕ in atTop, Dyadic N → PrimeBand s N (P N) ∧
      (∀ p ∈ P N, 0 ≤ w N p ∧ w N p ≤ 1) ∧ mass (P N) (w N) ≤ 1) :
    ∀ t : ℝ, 0 < t → ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (score (P N) (w N)) - mass (P N) (w N) * density N| ≤ t := by
  have hm : SmallMean (fun N => centered N (P N) (w N)) := by
    apply hcomp hs hs'
    filter_upwards [h, local_centered hs hs', rough_small (show (0 : ℝ) < 1 / 2 by norm_num)]
      with N hN hlocal hz
    intro hd
    obtain ⟨hp, hw, hm⟩ := hN hd
    exact ⟨centered_bound hp hw hm, centered_stable hp hz _, hlocal hd _ _ hp hw hm⟩
  intro t ht
  filter_upwards [hm t ht] with N hn
  intro hd
  rw [← mean_centered hd]
  exact hn hd

end TriangleDensity
