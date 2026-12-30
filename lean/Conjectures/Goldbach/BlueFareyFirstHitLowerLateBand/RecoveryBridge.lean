import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.RecoveryFramework

open Finset

namespace Conjectures.Goldbach.BlueFareyRecoveryBridge

theorem sum_le_recoveryVolume
    {ι : Type*} (s : Finset ι) (value : ι → ℕ) (η : ℝ) (N : ℕ)
    (hmem : ∀ i ∈ s, value i ∈ Recov.V η N)
    (hinj : Set.InjOn value (s : Set ι))
    (hw : ∀ i ∈ s, Recov.w (N - value i) = 1) :
    (∑ i ∈ s, Recov.W (value i)) ≤
      ∑ n ∈ Recov.V η N, Recov.W n * Recov.w (N - n) := by
  classical
  have hnonneg :
      ∀ n ∈ Recov.V η N,
        0 ≤ Recov.W n * Recov.w (N - n) := by
    intro n _
    exact mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hsub : s.image value ⊆ Recov.V η N := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    exact hmem i hi
  calc
    (∑ i ∈ s, Recov.W (value i))
        = ∑ i ∈ s,
            Recov.W (value i) * Recov.w (N - value i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hw i hi, mul_one]
    _ = ∑ n ∈ s.image value,
          Recov.W n * Recov.w (N - n) := by
          exact
            (Finset.sum_image (s := s) (g := value)
              (f := fun n => Recov.W n * Recov.w (N - n))
              (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ ∑ n ∈ Recov.V η N,
          Recov.W n * Recov.w (N - n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n hnV _ => hnonneg n hnV)

end Conjectures.Goldbach.BlueFareyRecoveryBridge
