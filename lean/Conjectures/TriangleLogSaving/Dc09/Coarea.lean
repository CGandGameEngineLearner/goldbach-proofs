import Mathlib

noncomputable section
namespace Dike
open Finset Real Filter MeasureTheory
open scoped Classical Topology

private theorem edgeVal (a c w t : ℝ) :
    w * max ((if t ≤ a then (1 : ℝ) else 0) - (if t ≤ c then 1 else 0)) 0 =
      (Set.Ioc c a).indicator (fun _ => w) t := by
  by_cases ha : t ≤ a <;> by_cases hc : t ≤ c <;>
    simp [Set.indicator, Set.mem_Ioc, ha, hc, ← not_le]

theorem coarea {ι : Type} (s : Finset ι) (n : ℕ) (f : ℕ → ℕ → ℝ) (x y : ι → ℕ × ℕ)
    (w : ι → ℝ) (b : ℝ)
    (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    (h0 : ∀ j, f 0 j = 1) (hn : ∀ j, f n j = 0)
    (h : ∀ g : ℕ → ℕ → ℝ, (∀ i j, g i j = 0 ∨ g i j = 1) → (∀ j, g 0 j = 1) → (∀ j, g n j = 0) →
      b ≤ ∑ e ∈ s, w e * max (g (x e).1 (x e).2 - g (y e).1 (y e).2) 0) :
    b ≤ ∑ e ∈ s, w e * max (f (x e).1 (x e).2 - f (y e).1 (y e).2) 0 := by
  let I := Set.Ioc (0 : ℝ) 1
  let J (e : ι) := Set.Ioc (f (y e).1 (y e).2) (f (x e).1 (x e).2)
  let F (e : ι) := (J e).indicator (fun _ => w e)
  have hi : ∀ e ∈ s, Integrable (F e) (volume.restrict I) := by
    intro e _
    exact (integrable_const (w e)).indicator measurableSet_Ioc
  calc
    b = ∫ _ in I, b := by simp [I, Real.volume_real_Ioc]
    _ ≤ ∫ t in I, ∑ e ∈ s, F e t := by
      refine setIntegral_mono_on (integrable_const b) (integrable_finsetSum s hi)
        measurableSet_Ioc ?_
      intro t ht
      have hb := h (fun i j => if t ≤ f i j then 1 else 0)
        (by intro i j; split <;> simp)
        (by intro j; simp [h0, ht.2])
        (by intro j; simp [hn, not_le.mpr ht.1])
      simp only [edgeVal] at hb
      exact hb
    _ = _ := by
      rw [integral_finsetSum s hi]
      refine sum_congr rfl fun e _ => ?_
      have hs : J e ⊆ I := Set.Ioc_subset_Ioc (hf _ _).1 (hf _ _).2
      unfold F
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hs,
        setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_comm]
end Dike
