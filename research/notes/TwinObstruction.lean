import Mathlib

/-!
A summand required to be the lower member of a twin pair creates an elementary
obstruction. If all such summands are at most B, take n + 2 divisible by
6 (B+2)!. Then p + 2 divides the other prime n - p, forcing n = 2p + 2.
The progression n = -2 mod 6 (B+2)! supplies linearly many exceptions.

The three applications concern the two children of Cut6901854c123924487d8da14c
and the left-hand child of Cut5879c23bd639775f2efff0cd.
-/

namespace Conjectures.TwinPrimeObstruction

open Finset Filter
open scoped Classical

abbrev TwinPair (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

/-- The representation predicate in the three frozen windows. -/
abbrev Represented (n : ℕ) : Prop :=
  ∃ p ∈ range (n + 1), (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
    ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧ (p + 2).Prime

abbrev PowerSaving (window : ℕ → Finset ℕ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
    (((window X).filter (fun n => n % 6 = 4 ∧ ¬ Represented n)).card : ℝ) ≤
      C * (X : ℝ) ^ (1 - δ)

/-- For a represented target in this progression, the twin summand must exceed B. -/
theorem large_twin_of_factorial_dvd {B n : ℕ} (hn : 2 * B + 2 < n)
    (hd : (B + 2).factorial ∣ n + 2) (hr : Represented n) :
    ∃ p, TwinPair p ∧ B < p := by
  obtain ⟨p, _, hp, hq, hp₂⟩ := hr
  refine ⟨p, ⟨hp.1, hp₂⟩, ?_⟩
  by_contra! h
  have hd' : p + 2 ∣ n + 2 :=
    (Nat.dvd_factorial (by omega) (by omega : p + 2 ≤ B + 2)).trans hd
  have hdiff : p + 2 ∣ n - p := by
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hd' (dvd_refl (p + 2))
  rcases hq.1.eq_one_or_self_of_dvd _ hdiff with ha | ha <;> omega

private theorem power_eventually_sublinear {δ C : ℝ} (hδ : 0 < δ) {D : ℕ}
    (hD : 0 < D) : ∀ᶠ k : ℕ in atTop, C * ((D * k : ℕ) : ℝ) ^ (1 - δ) < k := by
  have hlim : Tendsto (fun k : ℕ => ((D : ℝ) * k) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by exact_mod_cast hD))
  filter_upwards [hlim.eventually_gt_atTop (C * D), eventually_gt_atTop 0] with k hlarge hk
  have hx : 0 < (D : ℝ) * k := by positivity
  push_cast
  rw [Real.rpow_sub hx, Real.rpow_one, ← mul_div_assoc, div_lt_iff₀ (Real.rpow_pos_of_pos hx _)]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith [mul_lt_mul_of_pos_right hlarge hk']

/-- On the scale X = 6L the window may be any set containing one full
block (aL,(a+1)L] for a fixed positive a. -/
theorem infinite_twin_of_window {window : ℕ → Finset ℕ} {a : ℕ} (ha : 0 < a)
    (hwindow : ∀ L : ℕ, Ioc (a * L) ((a + 1) * L) ⊆ window (6 * L))
    (h : PowerSaving window) : Set.Infinite {p : ℕ | TwinPair p} := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro B
  by_contra! hbounded
  obtain ⟨δ, C, hδ, _, _, T, hT⟩ := h
  let M := 6 * (B + 2).factorial
  have hF : 0 < (B + 2).factorial := Nat.factorial_pos _
  have hM : 6 ≤ M := by dsimp [M]; omega
  obtain ⟨k, hkpow, hk⟩ := ((power_eventually_sublinear (C := C) hδ
      (D := 6 * M) (by omega)).and (eventually_ge_atTop (T + 2 * B + 3))).exists
  have hkL : k ≤ M * k := Nat.le_mul_of_pos_left _ (by omega)
  have hkbase : M * k ≤ a * (M * k) := Nat.le_mul_of_pos_left _ ha
  have hscale : T ≤ 6 * (M * k) := by omega
  let f (i : ℕ) := a * (M * k) + M * i + (M - 2)
  have hfi (i : ℕ) : f i + 2 = M * (a * k + i + 1) := by
    dsimp [f]
    rw [Nat.add_assoc, Nat.sub_add_cancel (by omega : 2 ≤ M)]
    ring
  have hinj : Function.Injective f := by
    intro i j he
    dsimp [f] at he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) (by omega)
  have hsub : (range k).image f ⊆
      (window (6 * (M * k))).filter (fun n => n % 6 = 4 ∧ ¬ Represented n) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    have hi' := mem_range.mp hi
    have hd : M ∣ f i + 2 := ⟨_, hfi i⟩
    have h6 : 6 ∣ f i + 2 := (dvd_mul_right 6 _).trans hd
    have hB : 2 * B + 2 < f i := by dsimp [f]; omega
    refine mem_filter.mpr ⟨hwindow _ ?_, by omega, ?_⟩
    · apply mem_Ioc.mpr
      constructor
      · dsimp [f]; omega
      · have hij := Nat.mul_le_mul_left M (show i + 1 ≤ k by omega)
        simp only [Nat.mul_add, Nat.mul_one] at hij
        dsimp [f]
        rw [Nat.add_mul, Nat.one_mul]
        omega
    · intro hr
      obtain ⟨p, hp, hBp⟩ := large_twin_of_factorial_dvd hB
        ((dvd_mul_left (B+2).factorial 6).trans hd) hr
      exact (not_le_of_gt hBp) (hbounded p hp)
  have hcount := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_range] at hcount
  have hupper := hT _ hscale
  rw [Nat.mul_assoc] at hkpow
  exact (not_lt_of_ge ((Nat.cast_le.mpr hcount).trans hupper)) hkpow

/-- Leaf 8be98c1999ef2e915efe322b, the first premise of Cut6901854c123924487d8da14c. -/
theorem left_sixth_implies_infinite_twins
    (h : PowerSaving (fun X => Icc X (X + X / 6))) : Set.Infinite {p : ℕ | TwinPair p} :=
  infinite_twin_of_window (a := 6) (by decide) (by
    intro L n hn
    obtain ⟨_, _⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩) h

/-- Leaf 3fa8c592feaa3a040b699e60, the second premise of Cut6901854c123924487d8da14c. -/
theorem middle_sixth_implies_infinite_twins
    (h : PowerSaving (fun X => Icc (X + X / 6 + 1) (X + X / 3))) :
    Set.Infinite {p : ℕ | TwinPair p} :=
  infinite_twin_of_window (a := 7) (by decide) (by
    intro L n hn
    obtain ⟨_, _⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩) h

/-- Leaf 934cc9cc285f18b3e60c773a, the first premise of Cut5879c23bd639775f2efff0cd. -/
theorem left_third_implies_infinite_twins
    (h : PowerSaving (fun X => Icc X (X + X / 3))) :
    Set.Infinite {p : ℕ | TwinPair p} :=
  infinite_twin_of_window (a := 6) (by decide) (by
    intro L n hn
    obtain ⟨_, _⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩) h

end Conjectures.TwinPrimeObstruction
