import Conjectures.TriangleLogSaving.Dy14.WindowMean
import Conjectures.TriangleLogSaving.Dy14.ColumnLattice
import Conjectures.TriangleLogSaving.Dy14.Scale
import Conjectures.TriangleLogSaving.Dy14.SieveProductPure
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorPrimeAP

/-! Congruence columns for the central prime sample. Their total mass
    and the lower bound for small prime divisors use the same interval
    estimate. -/

namespace ResidueTable

def column (m d j : ℕ) : ℤ := count {m} d j

theorem column_apply (m d j : ℕ) :
    column m d j = if m % d = j then 1 else 0 :=
  count_singleton m d j

theorem column_dvd (m d : ℕ) :
    (column m d 0 : ℝ) = if d ∣ m then 1 else 0 := by
  simp only [column_apply, ← Nat.dvd_iff_mod_eq_zero]
  split <;> simp

end ResidueTable

namespace TriangleDensity
open Finset Filter KcSieveInterior
noncomputable section

def width (N : ℕ) : ℝ := ((central N).card : ℝ) / (N : ℝ)

def columnMean (N d : ℕ) : ℝ := mean N (fun m => (ResidueTable.column m d 0 : ℝ))

def apError (C : ℝ) (N : ℕ) : ℝ := C * Real.sqrt (N : ℝ) * lg N ^ 2 / (N : ℝ)

variable {N d : ℕ} {C : ℝ}

theorem columnMean_eq (hN : Dyadic N) (d : ℕ) :
    columnMean N d =
    (∑ v ∈ (central N).filter (fun v => v.Prime ∧ v % d = N % d), Real.log (v : ℝ)) /
       (N : ℝ) := by
  rw [columnMean, mean, sum_filter]
  congr 1
  refine sum_congr rfl fun v hv => ?_
  have h : d ∣ N - v ↔ v % d = N % d := (Nat.modEq_iff_dvd' (central_range hN hv).2.le).symm
  simp only [ResidueTable.column_dvd, h]
  by_cases hp : v.Prime <;> by_cases hd : v % d = N % d <;> simp [primeLog, hp, hd]

theorem width_bounds (hN : Dyadic N) : 1 / 4 ≤ width N ∧ width N ≤ 1 / 2 := by
  rw [width, central_eq hN, ResidueTable.window_card hN.eight,
    le_div_iff₀ hN.pos, div_le_iff₀ hN.pos]
  have h := hN.large
  have hl : (N : ℝ) ≤ 4 * ((N / 4 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ 4 * (N / 4 + 1) by omega)
  have hr : 2 * ((N / 4 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 2 * (N / 4 + 1) ≤ N by omega)
  constructor <;> linarith

theorem columnMean_estimate (hAP : ProgressionEstimate C) (hN : Dyadic N)
    (hd : 1 ≤ d) (hdN : d ≤ N) (hc : N.Coprime d) :
    |columnMean N d - width N / (Nat.totient d : ℝ)| ≤ apError C N := by
  have hn := hN.large
  have hU := hN.endpoints.1
  have hV := hN.endpoints.2
  have h := hAP d N (u0 eta N) (v0 eta N) N hd hc (by omega) (by omega) hdN (by omega)
  rw [columnMean_eq hN, width, central, Nat.card_Icc, div_right_comm _ (N : ℝ), ← sub_div,
    abs_div, abs_of_pos hN.pos]
  exact div_le_div_of_nonneg_right h hN.pos.le

theorem density_estimate (hAP : ProgressionEstimate C) (hN : Dyadic N) :
    |density N - width N| ≤ apError C N := by
  have hn := hN.large
  have h := columnMean_estimate hAP hN (d := 1) le_rfl (by omega) (Nat.coprime_one_right N)
  simpa only [columnMean, ResidueTable.column_dvd, one_dvd, ite_true, Nat.totient_one,
    Nat.cast_one, div_one, density] using h

theorem apError_nonneg (hC : 0 < C) : 0 ≤ apError C N := by
  unfold apError
  positivity

theorem density_bounds (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → 1 / 8 ≤ density N ∧ density N ≤ 1 := by
  obtain ⟨C, hC, hAP⟩ := hap
  filter_upwards [scale_budget (show (1 / 2 : ℝ) < 1 by norm_num) 2 hC
    (show (0 : ℝ) < 1 / 8 by norm_num)] with N h
  intro hN
  rw [Real.rpow_one] at h
  have he : apError C N ≤ 1 / 8 := by
    rw [apError, div_le_iff₀ hN.pos, Real.sqrt_eq_rpow]
    exact h
  have ha := abs_le.mp ((density_estimate hAP hN).trans he)
  obtain ⟨hl, hu⟩ := width_bounds hN
  constructor <;> linarith

theorem columnMean_lower (hC : 0 < C) (hAP : ProgressionEstimate C) (hN : Dyadic N)
    (hd : 1 ≤ d) (hdN : d ≤ N) (hc : N.Coprime d) :
    density N / (d : ℝ) - 2 * apError C N ≤ columnMean N d := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hpm : 0 < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hpd : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hw : 0 ≤ width N := by unfold width; positivity
  have h1 := div_le_div_of_nonneg_left hw hpm hpd
  have h2 := (abs_le.mp (columnMean_estimate hAP hN hd hdN hc)).1
  have h3 := (abs_le.mp (density_estimate hAP hN)).2
  have h4 : density N / (d : ℝ) - width N / d ≤ apError C N := by
    rw [← sub_div]
    exact (div_le_div_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ d)).trans
      (div_le_self (apError_nonneg hC) hd')
  linarith

theorem mean_score_eq (N : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    mean N (score P w) = ∑ p ∈ P, w p * columnMean N p := by
  rw [show score P w = (fun m => ∑ p ∈ P, w p * (ResidueTable.column m p 0 : ℝ)) by
    funext m
    simp only [score, ResidueTable.column_dvd, mul_ite, mul_one, mul_zero]]
  rw [mean_finset P (fun p m => w p * (ResidueTable.column m p 0 : ℝ))]
  exact sum_congr rfl fun p _ => mean_mul N (w p) _

theorem small_prime_ap (hC : 0 < C) (hAP : ProgressionEstimate C) (hN : Dyadic N)
    {P : Finset ℕ} {w : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ N)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) :
    mass P w * density N - (P.card : ℝ) * (2 * apError C N) ≤ mean N (score P w) := by
  rw [mean_score_eq, mass, sum_mul, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp', h2, hle⟩ := hP p hp
  obtain ⟨hw0, hw1⟩ := hw p hp
  have hc : N.Coprime p := (hp'.coprime_iff_not_dvd.mpr
    fun hd => h2.ne (sieve_product_dyadic_factor hN hp' hd).symm).symm
  have h := columnMean_lower hC hAP hN hp'.one_le hle hc
  have he : 0 ≤ apError C N := apError_nonneg hC
  calc
    _ ≤ w p * (density N / p - 2 * apError C N) := by
      rw [mul_sub, div_mul_eq_mul_div, ← mul_div_assoc]
      exact sub_le_sub_left (mul_le_of_le_one_left (by positivity) hw1) _
    _ ≤ _ := mul_le_mul_of_nonneg_left h hw0

theorem small_prime_lower (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C)
    {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → ∀ (P : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ N ∧ (p : ℝ) ≤ (N : ℝ) ^ (1 / 2 - s)) →
      (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) →
      mass P w * density N - t ≤ mean N (score P w) := by
  obtain ⟨C, hC, hAP⟩ := hap
  filter_upwards [scale_budget (show 1 - s < 1 by linarith) 2
    (show 0 < 2 * C by positivity) ht] with N h
  intro hN P w hP hw
  apply le_trans _ (small_prime_ap hC hAP hN (fun p hp =>
    ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩) hw)
  apply sub_le_sub_left
  have hcard : (P.card : ℝ) ≤ (N : ℝ) ^ (1 / 2 - s) :=
    scale_card (by positivity) fun p hp => ⟨(hP p hp).1.one_le, (hP p hp).2.2.2⟩
  have h0 := apError_nonneg (N := N) hC
  refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * apError C N)).trans ?_
  rw [apError, Real.sqrt_eq_rpow, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hN.pos]
  rw [Real.rpow_one] at h
  calc
    _ = 2 * C * ((N : ℝ) ^ (1 / 2 - s) * (N : ℝ) ^ (1 / 2 : ℝ)) * lg N ^ 2 := by ring
    _ = 2 * C * (N : ℝ) ^ (1 - s) * lg N ^ 2 := by
      rw [← Real.rpow_add hN.pos, show 1 / 2 - s + 1 / 2 = 1 - s by ring]
    _ ≤ _ := h

end
end TriangleDensity
