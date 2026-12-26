import Conjectures.Collatz.DriftWeightedArcs.Modes
import Conjectures.Collatz.DriftWeightedArcs.Cut

noncomputable section
open Finset Filter
open scoped Topology
namespace DWA
open DWB CollatzDriftPairs

theorem final_estimate {C : ℝ} (hc : 0 < C) (et : UnitEstimate C)
    {S : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    (a u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    let B := boundary S f
    let O := S.filter (fun x => x % 2 = 1)
    let A := ∑ x ∈ O, f x
    |(∑ x ∈ O.filter (fun x => Int.fract (phase x - a) < u), f x) - u * A| *
      Real.log (2 + A / (1+B)) ≤ (13 + 2 * Real.log 12 * C * (1+K)) * A := by
  intro B O A
  have hg : ∀ x ∈ O, 0 ≤ f x := fun x hx => (hf x (mem_filter.mp hx).1).2.1
  have ha : 0 ≤ A := sum_nonneg hg
  have hb : 0 ≤ B := boundary_nonneg _ _
  refine absorb ha hb (abs_nonneg _) ?_ hc K_nonneg ?_
  · let J := O.filter (fun x => Int.fract (phase x - a) < u)
    have hj : J ⊆ O := filter_subset _ _
    have h0 : 0 ≤ ∑ x ∈ J, f x := sum_nonneg (fun x hx => hg x (hj hx))
    have h1 : (∑ x ∈ J, f x) ≤ A :=
      sum_le_sum_of_subset_of_nonneg hj (fun x hx _ => hg x hx)
    change |(∑ x ∈ J, f x) - u * A| ≤ A
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  · intro H hH
    refine (weighted_sum et hH O (fun x => phase x - a) hu hu1 f hg).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add_right (fourier hf a H) _) hc.le

end DWA
end

theorem Conjectures.Collatz.DriftWeightedArcs : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let L : ℕ → ℝ := fun x => Real.log (x : ℝ) / Real.log 2; ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) → (let B : ℝ := ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x => T x = y), f x); let O : Finset ℕ := S.filter (fun x => x % 2 = 1); let A : ℝ := ∑ x ∈ O, f x; ∀ a u : ℝ, 0 ≤ u → u ≤ 1 → |(∑ x ∈ O.filter (fun x => Int.fract (L x - a) < u), f x) - u * A| * Real.log (2 + A / (1 + B)) ≤ C * A))) := by
  classical
  obtain ⟨C,hc,et⟩ := DWA.unit_estimate
  have hK := DWA.K_nonneg
  have hl : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  exact ⟨13 + 2 * Real.log 12 * C * (1 + DWA.K), by positivity,
    fun _ _ hf a u hu hu1 => DWA.final_estimate hc et hf a u hu hu1⟩
