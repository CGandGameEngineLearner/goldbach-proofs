import Mathlib
import Conjectures.Bsd.ClosureTransHwSweetSpotV1

namespace Conjectures.Bsd.TransHwSsSpectralKernelAux

open PowerSeries
open Conjectures.Bsd.TransHwSweetSpotV1.Fermion

theorem forwardKernel_succ_nat (k n : ℕ) :
    forwardKernel (k+1) n = ((k+n).choose k : ℤ) := by
  simp [forwardKernel, invOneSubPow_val_succ_eq_mk_add_choose]

theorem annihilate (k : ℕ) : (1 - (X : PowerSeries ℤ)) * (invOneSubPow ℤ (k+1)).val =
    (invOneSubPow ℤ k).val := by
  simpa using one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ k 1

theorem difference_forwardKernel (k : ℕ) :
    kernelDifference (forwardKernel (k+1)) = forwardKernel k := by
  funext s
  cases s with
  | negSucc n =>
    have he : Int.negSucc n - 1 = .negSucc (n+1) := by omega
    simp [kernelDifference, forwardKernel, he]
  | ofNat n =>
    have h := congrArg (coeff n) (annihilate k)
    cases n with
    | zero =>
      change coeff 0 (invOneSubPow ℤ (k+1)).val - 0 = coeff 0 (invOneSubPow ℤ k).val
      simpa [sub_mul] using h
    | succ n =>
      unfold kernelDifference
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by simp [Int.ofNat_eq_natCast]]
      change coeff (n+1) (invOneSubPow ℤ (k+1)).val - coeff n (invOneSubPow ℤ (k+1)).val =
        coeff (n+1) (invOneSubPow ℤ k).val
      simpa [sub_mul] using h

theorem difference_reverseKernel (k : ℕ) :
    kernelDifference (reverseKernel (k+1)) = reverseKernel k := by
  funext s
  have h := congrFun (difference_forwardKernel k) (-s-k)
  unfold kernelDifference at h
  simp only [kernelDifference, reverseKernel, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [show -s - ((k : ℤ)+1) = -s-k-1 by ring,
    show -(s-1) - ((k : ℤ)+1) = -s-k by ring, ← h]
  ring

theorem iterate_forwardKernel (n k : ℕ) :
    kernelDifference^[n] (forwardKernel (k+n)) = forwardKernel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change kernelDifference^[n] (kernelDifference (forwardKernel ((k+n)+1))) = _
    rw [difference_forwardKernel, ih]

theorem iterate_reverseKernel (n k : ℕ) :
    kernelDifference^[n] (reverseKernel (k+n)) = reverseKernel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change kernelDifference^[n] (kernelDifference (reverseKernel ((k+n)+1))) = _
    rw [difference_reverseKernel, ih]

theorem kernel_zero_equal : forwardKernel 0 = reverseKernel 0 := by
  funext s
  unfold reverseKernel
  simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
  rcases s with (_ | n) | n
  · rfl
  · rw [show -Int.ofNat (n+1) = Int.negSucc n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow_zero]
  · rw [show -Int.negSucc n = Int.ofNat (n+1) by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow_zero]

theorem kernel_partial_cancellation (L k : ℕ) (h : k ≤ L) :
    kernelDifference^[L] (forwardKernel k) = kernelDifference^[L] (reverseKernel k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm k n, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [show kernelDifference^[k] (forwardKernel k) = forwardKernel 0 by
        simpa using iterate_forwardKernel k 0,
      show kernelDifference^[k] (reverseKernel k) = reverseKernel 0 by
        simpa using iterate_reverseKernel k 0, kernel_zero_equal]

end Conjectures.Bsd.TransHwSsSpectralKernelAux

open Conjectures.Bsd.TransHwSsSpectralKernelAux in
theorem Conjectures.Bsd.TransHwSsSpectralKernel : (Conjectures.Bsd.TransHwSweetSpotV1.SpectralKernelCancelProp) := by
  exact ⟨forwardKernel_succ_nat, difference_forwardKernel, difference_reverseKernel,
    kernel_zero_equal, kernel_partial_cancellation⟩
