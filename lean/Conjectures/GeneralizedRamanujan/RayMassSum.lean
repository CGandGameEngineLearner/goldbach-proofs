import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

theorem Conjectures.GeneralizedRamanujan.RayMassSum : (by
  classical
  exact ∀ (X : Type) [DecidableEq X] (p : ℕ → X) (w : X → ℝ) (k : ℕ), (∀ x, 0 ≤ w x) → Summable w → (∀ (s : Finset ℕ) (x : X), (s.filter fun i => p i=x).card ≤ k) → Summable (fun n => w (p n))) := by
  intro X _ p w k hn hw hk
  refine summable_of_sum_le (c := (k:ℝ) * ∑' x, w x) (fun n => hn (p n)) ?_
  intro s
  calc
    _ = ∑ x ∈ s.image p, ∑ i ∈ s.filter (fun i => p i = x), w (p i) :=
      (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem p hi)
        (fun i => w (p i))).symm
    _ ≤ ∑ x ∈ s.image p, (k:ℝ) * w x := by
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        _ = ∑ _i ∈ s.filter (fun i => p i = x), w x :=
          Finset.sum_congr rfl fun i hi => congrArg w (Finset.mem_filter.mp hi).2
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk s x)) (hn x)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ fun i _ => hn i) (Nat.cast_nonneg _)
