import TwinObstruction
import TwinFrequency

/-!
Each frozen one-sided twin–Chen window implies a logarithmic lower bound on the
number of lower members of twin-prime pairs up to every sufficiently large N.
Take k = N / 48 and X = 36k. Each window contains an arithmetic progression
of k eligible targets. Its power-saving exception bound is eventually ≤ k/2.
-/

namespace Conjectures.TwinPrimeObstruction

open Finset Filter GoldbachResearch.TwinFrequency
open scoped Classical

abbrev LogarithmicallyManyTwins : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * Real.log N ≤ (twinPrimesLE N).card

private theorem exceptions_le_half (δ C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, C * ((36 * k : ℕ) : ℝ) ^ (1 - δ) ≤ (k : ℝ) / 2 := by
  have ht : Tendsto (fun k : ℕ => (36 * (k : ℝ)) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [ht.eventually_ge_atTop (72 * C), eventually_gt_atTop 0] with k hk hkpos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hx : 0 < 36 * (k : ℝ) := by positivity
  push_cast
  rw [Real.rpow_sub hx, Real.rpow_one, ← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
  nlinarith [mul_le_mul_of_nonneg_right hk hk'.le]

/-- A window at 36k containing a block of k eligible targets up to 48k
supplies a positive proportion of represented targets below every large N. -/
theorem positive_density_of_window {window : ℕ → Finset ℕ} (base : ℕ → ℕ)
    (hblock : ∀ k j : ℕ, j < k →
      6 * (base k + j) + 4 ∈ window (36 * k) ∧ 6 * (base k + j) + 4 ≤ 48 * k)
    (h : PowerSaving window) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ n ∈ S, n ≤ N ∧ ∃ p q : ℕ, p.Prime ∧ (p+2).Prime ∧ q.Prime ∧ p+q = n) ∧
      (N : ℝ) / 192 ≤ S.card := by
  classical
  obtain ⟨δ, C, hδ, _, _, T, hT⟩ := h
  obtain ⟨K, hK⟩ := eventually_atTop.mp (exceptions_le_half δ C hδ)
  filter_upwards [eventually_ge_atTop (48 * (T + K + 2))] with N hN
  let k := N / 48
  have hscale : T ≤ 36 * k := by dsimp [k]; omega
  have hk : K ≤ k := by dsimp [k]; omega
  let f (j : ℕ) := 6 * (base k + j) + 4
  let A := (range k).image f
  have hinj : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    omega
  have hcard : A.card = k := by simp [A, card_image_of_injective _ hinj]
  have hA (n : ℕ) (hn : n ∈ A) : n ∈ window (36 * k) ∧ n ≤ N ∧ n % 6 = 4 := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    obtain ⟨hw, hu⟩ := hblock k j (mem_range.mp hj)
    have h48 : 48 * k ≤ N := by dsimp [k]; omega
    exact ⟨hw, hu.trans h48, by dsimp [f]; omega⟩
  have hbad : A.filter (fun n => ¬ Represented n) ⊆
      (window (36 * k)).filter (fun n => n % 6 = 4 ∧ ¬ Represented n) := by
    intro n hn
    obtain ⟨hnA, hnot⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(hA n hnA).1, (hA n hnA).2.2, hnot⟩
  refine ⟨A.filter Represented, ?_, ?_⟩
  · intro n hn
    obtain ⟨hnA, p, hp, hpt, hq, hp₂⟩ := mem_filter.mp hn
    have hpn := mem_range.mp hp
    exact ⟨(hA n hnA).2.1, p, n - p, hpt.1, hp₂, hq.1, by omega⟩
  · have hsmall : ((A.filter (fun n => ¬ Represented n)).card : ℝ) ≤ (k : ℝ) / 2 :=
      (Nat.cast_le.mpr (card_le_card hbad)).trans ((hT _ hscale).trans (hK _ hk))
    have hpartition := card_filter_add_card_filter_not (s := A) Represented
    rw [hcard] at hpartition
    have hsum : ((A.filter Represented).card : ℝ) +
        ((A.filter (fun n => ¬ Represented n)).card : ℝ) = k := by exact_mod_cast hpartition
    have hNk : N ≤ 96 * k := by dsimp [k]; omega
    have hNr : (N : ℝ) ≤ 96 * (k : ℝ) := by exact_mod_cast hNk
    linarith

theorem log_frequency_of_window {window : ℕ → Finset ℕ} (base : ℕ → ℕ)
    (hblock : ∀ k j : ℕ, j < k →
      6 * (base k + j) + 4 ∈ window (36 * k) ∧ 6 * (base k + j) + 4 ≤ 48 * k)
    (h : PowerSaving window) : LogarithmicallyManyTwins := by
  obtain ⟨K, hK, hfreq⟩ := many_twins_of_positive_density
  refine ⟨(1 / 192) / K, by positivity, ?_⟩
  filter_upwards [positive_density_of_window base hblock h, hfreq] with N hpos hcount
  obtain ⟨S, hS, hmass⟩ := hpos
  have hf := hcount S (1 / 192) hS (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  linarith

/-- Frozen goal 934cc9cc285f18b3e60c773a. -/
theorem left_third_implies_log_frequency
    (h : PowerSaving (fun X => Icc X (X + X / 3))) : LogarithmicallyManyTwins :=
  log_frequency_of_window (fun k => 6 * k) (by
    intro k j hj
    simp only [mem_Icc]
    omega) h

/-- Frozen goal 8be98c1999ef2e915efe322b. -/
theorem left_sixth_implies_log_frequency
    (h : PowerSaving (fun X => Icc X (X + X / 6))) : LogarithmicallyManyTwins :=
  log_frequency_of_window (fun k => 6 * k) (by
    intro k j hj
    simp only [mem_Icc]
    omega) h

/-- Frozen goal 3fa8c592feaa3a040b699e60. -/
theorem middle_sixth_implies_log_frequency
    (h : PowerSaving (fun X => Icc (X + X / 6 + 1) (X + X / 3))) :
    LogarithmicallyManyTwins :=
  log_frequency_of_window (fun k => 7 * k) (by
    intro k j hj
    simp only [mem_Icc]
    omega) h

end Conjectures.TwinPrimeObstruction
