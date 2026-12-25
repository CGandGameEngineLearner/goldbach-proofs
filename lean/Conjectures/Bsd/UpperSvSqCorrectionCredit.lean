import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1

theorem Conjectures.Bsd.UpperSvSqCorrectionCredit :
    (Conjectures.Bsd.UpperAirSqVfV1.SqCore.SvSqCorrectionCredit) := by
  refine ⟨?_, ?_⟩
  · intro P I _ _ _ pays remote f rf hinj hmem hsurj hdisj hnn
    have hsum : (∑ i : I, rf (f i)) = ∑ p ∈ remote, rf p :=
      Finset.sum_bij (fun i _ => f i) (fun i _ => hmem i)
        (fun a _ b _ h => hinj h) (fun p hp => by
          obtain ⟨i, hi⟩ := hsurj p hp; exact ⟨i, Finset.mem_univ i, hi⟩)
        (fun _ _ => rfl)
    have hunion : (∑ p ∈ pays, rf p) + (∑ i : I, rf (f i)) = ∑ p ∈ pays ∪ remote, rf p := by
      rw [hsum, ← Finset.sum_union hdisj]
    have hle : (∑ i : I, rf (f i)) ≤ ∑ p ∈ pays ∪ remote, rf p := by
      rw [← hunion]
      linarith [Finset.sum_nonneg (s := pays) fun p _ => hnn p]
    exact ⟨hsum, hunion, hle⟩
  · intro I _ c u v _ hle
    exact Finset.sum_le_sum fun i _ => hle i
