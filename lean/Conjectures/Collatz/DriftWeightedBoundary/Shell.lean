import Conjectures.Collatz.DriftPairs
import Conjectures.Collatz.DriftWeightedBoundary.Geom
import Conjectures.Collatz.DriftWeightedBoundary.Flow

noncomputable section
open Finset
namespace DWB
open CollatzDriftPairs

variable {S : Finset ℕ} {f : ℕ → ℝ}

theorem shell_sq_sum (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) (j : ℕ) :
    (∑ x ∈ shell S j, ‖(f x : ℂ)‖^2) ≤
      (R+6) * ((r^j)^38 + (boundary S f / r^j)^2) := by
  let t := r^j
  let B := boundary S f
  have ht : 0 < t := rj_pos j
  have ht1 : 1 ≤ t := r_one_pow j
  have hB : 0 ≤ B := boundary_nonneg _ _
  have he : 2 * ((j : ℝ) + 1) * B ≤ R * (t^38 + (B/t)^2) := by
    calc
      _ ≤ 2 * (R*t) * B := by gcongr; exact index_bound _
      _ = R * (2 * t^2 * (B / t)) := by field_simp
      _ ≤ R * (t^38 + (B/t)^2) := by
        refine mul_le_mul_of_nonneg_left ?_ R_pos.le
        have h4 : t^4 ≤ t^38 := pow_le_pow_right₀ ht1 (by decide)
        nlinarith [sq_nonneg (t^2 - B/t)]
  calc
    _ ≤ ∑ x ∈ shell S j, f x := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨_,h0,h1⟩ := hf x (mem_filter.mp hx).1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      nlinarith
    _ ≤ _ := shell_bound hf j
    _ ≤ 2 * ((j:ℝ) + 1) * B + 6 * t^38 := by
      exact add_le_add_right (exception_bound j) _
    _ ≤ (R+6) * (t^38 + (B/t)^2) := by nlinarith [sq_nonneg (B/t)]

private theorem factor_bound (H Y : ℝ) (hH : 0 < H) (hY : 0 < Y) :
    (H+Y) * (min 1 (H/Y))^2 ≤ 2 * H * min 1 (H/Y) := by
  let v := min 1 (H/Y)
  have hv : 0 ≤ v := le_min zero_le_one (div_nonneg hH.le hY.le)
  have h1 : H * v ≤ H := mul_le_of_le_one_right hH.le (min_le_left _ _)
  have h2 : v * Y ≤ H := (le_div_iff₀ hY).mp (min_le_right _ _)
  rw [sq, ←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold v at *; nlinarith) hv

private theorem budget_sq (H j : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    min 1 ((H:ℝ) / (2:ℝ)^j) * ((r^j)^38 + (B/r^j)^2) ≤ (budget H B j)^2 := by
  let t := r^j
  let v := min 1 ((H:ℝ)/(2:ℝ)^j)
  have ht : 0 < t := rj_pos j
  have h1 : v * t^38 ≤ (min (t^19) (Real.sqrt H / t))^2 := by
    rcases le_total (t^19) (Real.sqrt H / t) with h|h
    · rw [min_eq_left h, ← pow_mul t 19 2, show 19*2=38 from rfl]
      exact mul_le_of_le_one_left (show 0 ≤ t^38 by positivity) (show v ≤ 1 from min_le_left _ _)
    · rw [min_eq_right h, div_pow, Real.sq_sqrt (by positivity)]
      refine (mul_le_mul_of_nonneg_right (show v ≤ (H:ℝ)/(2:ℝ)^j from min_le_right _ _) (show 0 ≤ t^38 by positivity)).trans ?_
      rw [← r_scale]
      change ((H:ℝ) / t^40) * t^38 ≤ H / t^2
      field_simp
      exact le_rfl
  have h2 : v * (B/t)^2 ≤ (B/t)^2 := mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  have h3 : 0 ≤ min (t^19) (Real.sqrt H / t) * (B/t) := by positivity
  change v * (t^38 + (B/t)^2) ≤ (min (t^19) (Real.sqrt H / t) + B/t)^2
  nlinarith only [h1,h2,h3]

def pair (S : Finset ℕ) (f : ℕ → ℝ) (j h : ℕ) : ℂ :=
  ∑ x ∈ shell S j, (f x : ℂ) * ((atom (3*x+1))^h - (atom (3*x))^h)

def scale : ℝ := Real.sqrt (2 * (48 + 12 * (4 * Real.pi)^2) * (R+6))

theorem scale_nonneg : 0 ≤ scale := Real.sqrt_nonneg _

theorem shell_energy (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    {H : ℕ} (hH : 0 < H) (j : ℕ) :
    (∑ h ∈ Icc 1 (2*H), ‖pair S f j h‖ ^ 2) ≤
      (scale * Real.sqrt H * budget H (boundary S f) j)^2 := by
  have hs : ∀ y ∈ shell S j, 2^j ≤ y ∧ y < 2 * 2^j := by
    intro y hy
    obtain ⟨_,_,hl,hu⟩ := mem_filter.mp hy
    exact ⟨hl,by simpa [pow_succ,mul_comm] using hu⟩
  let C := 48 + 12 * (4 * Real.pi)^2
  let v := min 1 ((H:ℝ) / (2:ℝ)^j)
  let z := (r^j)^38 + (boundary S f / r^j)^2
  have hc : 0 ≤ C := by unfold C; positivity
  have hr := R_pos
  have hr0 := r_pos
  have hh := estimate (Y:=2^j) hH (Nat.one_le_pow _ _ (by decide)) hs (fun x => (f x:ℂ))
  push_cast at hh
  refine hh.trans ?_
  calc
    _ ≤ C * (2 * H * v) * ((R + 6) * z) := by
      rw [mul_assoc C]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (factor_bound (H:ℝ) ((2:ℝ)^j) (by positivity) (by positivity)) hc)
        (shell_sq_sum hf j) (by positivity) (by unfold v; positivity)
    _ = (2 * C * (R+6)) * H * (v*z) := by ring
    _ ≤ (2 * C * (R+6)) * H * (budget H (boundary S f) j)^2 :=
      mul_le_mul_of_nonneg_left (budget_sq H j (boundary_nonneg _ _)) (by positivity)
    _ = _ := by
      change _ = (Real.sqrt (2 * C * (R + 6)) * Real.sqrt H * budget H (boundary S f) j)^2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

end DWB
end
