import Conjectures.Goldbach.PoleLong.EvenEnergy
import Conjectures.Goldbach.PoleLong.EvenCounts

/-! Only even frequencies 4, 6, …, 2M occur in the remaining hypothesis. -/
noncomputable section
namespace HeckeShadow.EvenKernel
open Finset Filter HeckeSparseMoments

def width (n : ℕ) := 4096 * deg n

theorem width_ok : ∀ᶠ n : ℕ in atTop,
    0 < width n ∧ 256*((width n:ℝ))^2 ≤ cutoff n := by
  have ht : Tendsto (fun n : ℕ => (Real.log n)^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop 1000000000000)] with n hn
  let t := (Real.log n)^(1/8:ℝ)
  change 1000000000000 ≤ t at hn
  have ht₁ : 1 ≤ t := by linarith
  have ht₀ : 0 ≤ t := by linarith
  have hw : (width n:ℝ) ≤ 8192 * t := by
    unfold width deg
    push_cast
    linarith [Nat.floor_le ht₀]
  have he : t^7 = (Real.log n)^(7/8:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
    norm_num
  have h₅ : 32 * 256 * (8192:ℝ)^2 ≤ t^5 := by
    have he' : t^1 ≤ t^5 := pow_le_pow_right₀ ht₁ (by decide)
    rw [pow_one] at he'
    linarith
  constructor
  · have hh : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht₁)
    change 0 < 4096 * (2 * ⌊t⌋₊)
    omega
  · unfold cutoff
    rw [← he]
    calc
      _ ≤ 256 * (8192*t)^2 := by gcongr
      _ ≤ t^7/32 := by linarith only [mul_le_mul_of_nonneg_right h₅ (sq_nonneg t)]
      _ ≤ _ := by linarith [Real.add_one_le_exp (t^7/32)]

theorem failure_modes : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    1 < ∑ k ∈ Icc 2 (width n), (mode n k / (central n).card)^2 := by
  filter_upwards [failure_ratio, width_ok, eventually_ge_atTop 4032] with n hf hw hn
  intro he hfail
  obtain ⟨hp,hc⟩ := hf he hfail
  apply lt_of_not_ge
  intro ht
  have h := close_bound hn hw.2 hw.1 ht
  rw [width, Nat.cast_mul, Nat.cast_ofNat] at h
  have hp' : 0 < ((central n).card:ℝ) := by exact_mod_cast hp
  linarith only [hc,h,sq_pos_of_pos hp']

def Remaining : Prop := ∀ᶠ n : ℕ in atTop, Even n → Test n (width n)

theorem from_even (h : Remaining) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [failure_modes, h] with n hf ht
  intro he
  exact of_not_not fun hfail => (not_lt_of_ge (ht he)) (hf he hfail)

end HeckeShadow.EvenKernel

theorem HeckeShadow.frozen_of_even (h : HeckeShadow.EvenKernel.Remaining) : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p%30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  exact HeckeShadow.EvenKernel.from_even h
