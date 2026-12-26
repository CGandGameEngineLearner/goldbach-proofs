import Conjectures.TriangleLogSaving.Dy14.FactorBudget
import Conjectures.TriangleLogSaving.Dy14.PrimeMoments
import Conjectures.TriangleLogSaving.Dy14.Progressions

/-! Logarithmic mass between two powers of N, and a lower bound at
    the short-modulus end of the central prime sample. -/

namespace TriangleDensity
open Finset Filter KcSieveInterior

variable {N : ℕ} {a b d s t : ℝ}

theorem mass_slice (hN : Dyadic N) (hab : a ≤ b) (w : ℕ → ℝ) :
    mass (slice N a b) w = mass (upto N b) w - mass (upto N a) w :=
  sum_sdiff_eq_sub (upto_mono hN hab)

theorem mass_first (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      |mass (upto N b) (tp N) - b| ≤ t := by
  simpa only [Nat.cast_zero, zero_add, pow_one, div_one] using moment_close 0 ht

theorem mass_second (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      |mass (upto N b) (fun p => tp N p ^ 2) - b ^ 2 / 2| ≤ t := by
  simpa only [Nat.cast_one, one_add_one_eq_two] using moment_close 1 ht

theorem slice_first (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mass (slice N a b) (tp N) - (b - a)| ≤ t := by
  filter_upwards [mass_first (half_pos ht)] with N h
  intro hN
  have hl := abs_le.mp (h a ha (hab.trans hb))
  have hu := abs_le.mp (h b (ha.trans hab) hb)
  rw [mass_slice hN hab, abs_le]
  constructor <;> linarith

theorem slice_second (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mass (slice N a b) (fun p => tp N p ^ 2) - (b ^ 2 - a ^ 2) / 2| ≤ t := by
  filter_upwards [mass_second (half_pos ht)] with N h
  intro hN
  have hl := abs_le.mp (h a ha (hab.trans hb))
  have hu := abs_le.mp (h b (ha.trans hab) hb)
  rw [mass_slice hN hab, abs_le]
  constructor <;> linarith

theorem upper_first (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      (1 / 2 - 1001 * s ≤ mass (upperBand s N) (tp N)) ∧
      mass (upperBand s N) (tp N) ≤ 1 := by
  have hab : 1 / 2 ≤ 1 - 1000 * s := by linarith
  filter_upwards [slice_first (by norm_num) hab (by linarith) hs] with N h
  intro hN
  have he := abs_le.mp (h hN)
  unfold upperBand
  constructor <;> linarith

theorem upper_second (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mass (upperBand s N) (fun p => tp N p ^ 2) - 3 / 8| ≤ 1001 * s ∧
      mass (upperBand s N) (fun p => tp N p ^ 2) ≤ 1 := by
  have hab : 1 / 2 ≤ 1 - 1000 * s := by linarith
  filter_upwards [slice_second (by norm_num) hab (by linarith) hs] with N h
  intro hN
  have he := abs_le.mp (h hN)
  have hhi : (1 - 1000 * s) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hlo : 1 - 2000 * s ≤ (1 - 1000 * s) ^ 2 := by nlinarith [sq_nonneg (1000 * s)]
  unfold upperBand
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

theorem lower_band_estimate (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C)
    (hd : 0 < d) (hd' : d ≤ 1 / 4) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      (1 / 2 - 3 * d) * density N - d ≤ mean N (score (lowerBand d N) (tp N)) := by
  have h2 : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ d :=
    ((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hdab : d ≤ 1 / 2 - d := by linarith
  filter_upwards [slice_first hd.le hdab (by linarith) hd, h2,
    small_prime_lower hap hd hd, density_bounds hap] with N h hN2 hAP hW
  intro hN
  have hP : ∀ p ∈ lowerBand d N, p.Prime ∧ 2 < p ∧ p ≤ N ∧
      (p : ℝ) ≤ (N : ℝ) ^ (1 / 2 - d) := by
    intro p hp
    obtain ⟨hprime, hlow, hhigh⟩ := mem_slice.mp hp
    have hpN : p ≤ N := upto_le_N hN (by linarith : 1 / 2 - d ≤ 1)
      (Finset.mem_sdiff.mp hp).1
    exact ⟨hprime, by exact_mod_cast (hN2.trans_lt hlow), hpN, hhigh⟩
  have hw : ∀ p ∈ lowerBand d N, 0 ≤ tp N p ∧ tp N p ≤ 1 := fun p hp =>
    ⟨tp_nonneg _ _, tp_le_one hN (hP p hp).1.pos (hP p hp).2.2.1⟩
  apply le_trans _ (hAP hN _ _ hP hw)
  refine sub_le_sub ?_ le_rfl
  apply mul_le_mul_of_nonneg_right _ (by linarith [(hW hN).1] : 0 ≤ density N)
  have hl := (abs_le.mp (h hN)).1
  unfold lowerBand
  linarith

end TriangleDensity
