import Mathlib

open scoped BigOperators

namespace Conjectures.Goldbach.Type2NonzeroLatticeMass_aux

noncomputable def window (x : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌊x⌋) ⌊x⌋).erase 0

theorem mem_window {x : ℝ} {j : ℤ} :
    j ∈ window x ↔ j ≠ 0 ∧ |(j : ℝ)| ≤ x := by
  simp only [window, Finset.mem_erase, Finset.mem_Icc, abs_le]
  have hfloor : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  constructor
  · rintro ⟨hj, hlo, hhi⟩
    have hlo' : -((⌊x⌋ : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlo
    have hhi' : (j : ℝ) ≤ ((⌊x⌋ : ℤ) : ℝ) := by exact_mod_cast hhi
    exact ⟨hj, by linarith, hhi'.trans hfloor⟩
  · rintro ⟨hj, hlo, hhi⟩
    have hneg : ((-j : ℤ) : ℝ) ≤ x := by simp only [Int.cast_neg]; linarith
    exact ⟨hj, by linarith [Int.le_floor.mpr hneg], Int.le_floor.mpr hhi⟩

theorem window_card_le (x : ℝ) (hx : 0 ≤ x) : ((window x).card : ℝ) ≤ 2 * x := by
  have hfloor : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have hzero : (0 : ℤ) ∈ Finset.Icc (-⌊x⌋) ⌊x⌋ :=
    Finset.mem_Icc.mpr ⟨by linarith, hfloor⟩
  have hcard : ((Finset.Icc (-⌊x⌋) ⌊x⌋).card : ℤ) = ⌊x⌋ + 1 - (-⌊x⌋) :=
    Int.card_Icc_of_le _ _ (by linarith)
  have herase := Finset.card_erase_add_one hzero
  have herase' : ((window x).card : ℤ) + 1 = ((Finset.Icc (-⌊x⌋) ⌊x⌋).card : ℤ) := by
    unfold window
    exact_mod_cast herase
  have hcount : ((window x).card : ℤ) = 2 * ⌊x⌋ := by linarith
  have hcount' : ((window x).card : ℝ) = 2 * ((⌊x⌋ : ℤ) : ℝ) := by exact_mod_cast hcount
  rw [hcount']
  linarith [Int.floor_le x]

theorem sum_norm_le (J : Finset ℤ) (F : ℤ → ℂ) {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M)
    (hJ : ∀ j ∈ J, j ≠ 0 ∧ |(j : ℝ)| ≤ x) (hF : ∀ j ∈ J, ‖F j‖ ≤ M) :
    ‖∑ j ∈ J, F j‖ ≤ (2 * x) * M := by
  have hsubset : J ⊆ window x := fun j hj => mem_window.mpr (hJ j hj)
  have hcard : (J.card : ℝ) ≤ 2 * x :=
    (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans (window_card_le x hx)
  calc
    _ ≤ ∑ j ∈ J, ‖F j‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ J, M := Finset.sum_le_sum hF
    _ = (J.card : ℝ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hM

end Conjectures.Goldbach.Type2NonzeroLatticeMass_aux

namespace Conjectures.Goldbach

open Type2NonzeroLatticeMass_aux

/-- Summing a stationary-phase envelope on nonzero lattice modes loses no endpoint term. -/
theorem Type2NonzeroLatticeMass (J : Finset ℤ) (F : ℤ → ℂ) {q M T C : ℝ}
    (hq : 0 < q) (hM : 0 < M) (hT : 0 < T) (hC : 0 ≤ C)
    (hJ : ∀ j ∈ J, j ≠ 0 ∧ |(j : ℝ)| * M ≤ q * T)
    (hF : ∀ j ∈ J, ‖F j‖ ≤ C / Real.sqrt T) :
    (M / Real.sqrt q) * ‖∑ j ∈ J, F j‖ ≤ 2 * C * Real.sqrt (q * T) := by
  have hlocal (j : ℤ) (hj : j ∈ J) : j ≠ 0 ∧ |(j : ℝ)| ≤ q * T / M :=
    ⟨(hJ j hj).1, (le_div_iff₀ hM).mpr (hJ j hj).2⟩
  have hsum := sum_norm_le J F (by positivity) (by positivity) hlocal hF
  have hqroot : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hTroot : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  calc
    _ ≤ (M / Real.sqrt q) * ((2 * (q * T / M)) * (C / Real.sqrt T)) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg hM.le hqroot.le)
    _ = 2 * C * (Real.sqrt q * Real.sqrt T) := by
      field_simp [hM.ne', hqroot.ne', hTroot.ne']
      ring_nf
      rw [Real.sq_sqrt hq.le, Real.sq_sqrt hT.le]
      ring
    _ = _ := by rw [Real.sqrt_mul hq.le]

end Conjectures.Goldbach
