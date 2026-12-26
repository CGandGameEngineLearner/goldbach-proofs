import Conjectures.TriangleLogSaving.Dy14.WindowMean
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorAFacts
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/-! The reciprocal-prime estimate in BinaryShiftShortMixedEnergy gives
    the Mertens input for the KcSieveInterior multiplier sets. -/

namespace TriangleDensity
open Finset Filter KcSieveInterior ErdosStraus.PrimeEstimates.Mertens

theorem multiplier_mertens : MertensBand := by
  obtain ⟨C, hC, h⟩ := mertensSecond
  intro t ht
  refine ⟨max 3 (Real.exp (2 * C / t)), le_max_left _ _, fun y hy => ?_⟩
  have h3 : 3 ≤ y := (le_max_left _ _).trans hy
  have hpos : 0 < y := by linarith
  have hy' : y ≤ y ^ 2 := by nlinarith
  have hlog : 2 * C / t ≤ Real.log y := (Real.le_log_iff_exp_le hpos).mpr
    ((le_max_right _ _).trans hy)
  have herr (x : ℝ) (hx : y ≤ x) :
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ t / 2 := by
    refine (h x (by linarith)).trans ?_
    apply (div_le_iff₀ (Real.log_pos (show 1 < x by linarith))).mpr
    have hc := (div_le_iff₀ ht).mp (hlog.trans (Real.log_le_log hpos hx))
    linarith
  have hsub : primesUpTo ⌊y⌋₊ ⊆ primesUpTo ⌊y ^ 2⌋₊ := by
    intro p hp
    obtain ⟨hp, hle⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨hp, hle.trans (Nat.floor_mono hy')⟩
  have heq : (Icc 1 ⌊y ^ 2⌋₊).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)) =
      primesUpTo ⌊y ^ 2⌋₊ \ primesUpTo ⌊y⌋₊ := by
    ext p
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff,
      mem_primesUpTo, mem_primesUpTo, Nat.le_floor_iff hpos.le]
    constructor
    · rintro ⟨⟨_, hp⟩, hprime, hgt⟩
      exact ⟨⟨hprime, hp⟩, fun h' => hgt.not_ge h'.2⟩
    · rintro ⟨⟨hprime, hp⟩, h'⟩
      exact ⟨⟨hprime.one_le, hp⟩, hprime, lt_of_not_ge fun hle => h' ⟨hprime, hle⟩⟩
  rw [heq, sum_sdiff_eq_sub hsub]
  change |primeReciprocalSum ⌊y ^ 2⌋₊ - primeReciprocalSum ⌊y⌋₊ - Real.log 2| ≤ t
  have hhi := herr (y ^ 2) hy'
  have hlo := herr y le_rfl
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num)
    (Real.log_pos (show 1 < y by linarith)).ne'] at hhi
  rw [abs_le] at hhi hlo ⊢
  constructor <;> linarith

theorem mark_good (e : ℝ) (he : 0 < e) (he' : e < 1 / 10) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → AGood zeta e N bands := by
  obtain ⟨M, hM⟩ := aGood_eventually (ζ := zeta) multiplier_mertens e he (by linarith)
    (by unfold zeta; linarith) bands (by decide)
  exact (eventually_ge_atTop M).mono fun N hN hd => hM N hN hd.even_scale

end TriangleDensity
