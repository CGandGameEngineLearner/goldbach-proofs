import Conjectures.TriangleLogSaving.Dy14.Defs
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorAFacts

/-! Bounds with a free exponent for the common Vaughan cutoff. -/

namespace TriangleDensity
open Filter KcSieveInterior

theorem scale_budget {a b : ℝ} (hab : a < b) (d : ℕ)
    {C t : ℝ} (hC : 0 < C) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ a * lg N ^ d ≤ t * (N : ℝ) ^ b := by
  have h : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ) ^ (d : ℝ)‖ ≤ t / C * ‖(N : ℝ) ^ (b - a)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop (d : ℝ) (sub_pos.mpr hab)).def (div_pos ht hC))
  filter_upwards [h, eventually_ge_atTop 1] with N hN hm
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (N : ℝ) := by linarith
  have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hn
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at hN
  calc
    _ ≤ C * (N : ℝ) ^ a * (t / C * (N : ℝ) ^ (b - a)) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = t * ((N : ℝ) ^ a * (N : ℝ) ^ (b - a)) := by field_simp
    _ = t * (N : ℝ) ^ b := by rw [← Real.rpow_add hpos, show a + (b - a) = b by ring]

theorem rough_small {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, zz zeta N ≤ (N : ℝ) ^ s := by
  obtain ⟨M, hM⟩ := aFacts_eventually_const_rpow_le (1 / s) zeta 1 (by norm_num [zeta])
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1] with N hm hn
  have hr : 0 < (N : ℝ) := by exact_mod_cast hn
  have h := hM N hm
  rw [Real.rpow_one, div_mul_eq_mul_div, one_mul] at h
  unfold zz KcSieveParameters.cutoff
  rw [Real.rpow_def_of_pos hr, Real.exp_le_exp]
  exact (div_le_iff₀ hs).mp h

theorem root_lt_window :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 2 : ℝ) < eta * (N : ℝ) := by
  have h := scale_budget (show (1 / 2 : ℝ) < 1 by norm_num) 0 (by norm_num : (0 : ℝ) < 1)
    (show 0 < eta / 2 by norm_num [eta])
  filter_upwards [h, eventually_ge_atTop 1] with N hN hn
  rw [pow_zero, one_mul, mul_one, Real.rpow_one] at hN
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  unfold eta at *
  linarith

theorem scale_card {S : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ (a : ℝ) ≤ x) : (S.card : ℝ) ≤ x := by
  have hsub : S ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨(hS a ha).1, Nat.le_floor (hS a ha).2⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have hcard : S.card ≤ ⌊x⌋₊ := by omega
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx)

theorem mark_size {s e : ℝ} (hs : 0 < s) (he' : e < 1 / 10) :
    ∀ᶠ N : ℕ in atTop, (∀ a ∈ Aset e N bands, (a : ℝ) ≤ (N : ℝ) ^ s) ∧
      ((Aset e N bands).card : ℝ) ≤ (N : ℝ) ^ s := by
  let K := 2 * (bands : ℝ) * 7 ^ (bands - 1)
  obtain ⟨M,hM⟩ := aFacts_eventually_const_rpow_le (K / s) (e / 2) 1 (by linarith)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 2] with N hm hn
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (N : ℝ) := by linarith
  have hl := Real.log_pos hNr
  have h := hM N hm
  rw [Real.rpow_one, div_mul_eq_mul_div] at h
  have htop : Real.exp (2 * lam e N bands) ^ bands ≤ (N : ℝ) ^ s := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hpos, Real.exp_le_exp, aFacts_lam_eq]
    calc
      _ = K * Real.log (N : ℝ) ^ (e / 2) := by unfold K; ring
      _ ≤ _ := (div_le_iff₀ hs).mp h
  have ha : ∀ a ∈ Aset e N bands, (a : ℝ) ≤ (N : ℝ) ^ s := fun _ ha =>
    (aFacts_small hl (aFacts_Pset_disjoint e N bands hl) ha).trans htop
  exact ⟨ha, scale_card (by positivity) (fun _ h => ⟨Aset_pos h, ha _ h⟩)⟩

end TriangleDensity
