import Mathlib

/-! Exact finite reindexing for the moving residue class N = s*K + r.
This file proves no prime-distribution estimate. -/
namespace MobiusMovingAPRound4

open scoped BigOperators

def shiftedOutput (s K r b : ℕ) : ℕ := s * (K - b) + r

/-- The original complementary variable N - s*b is exactly the shifted AP value. -/
theorem subtract_mul_eq_shiftedOutput
    (N s K r b : ℕ) (hN : N = s * K + r) (_hr : r < s) (hb : b ≤ K) :
    N - s * b = shiftedOutput s K r b := by
  have hk : K - b + b = K := Nat.sub_add_cancel hb
  have hmul : s * K = s * (K - b) + s * b := by
    calc
      s * K = s * (K - b + b) := congrArg (fun x => s * x) hk.symm
      _ = s * (K - b) + s * b := Nat.mul_add s (K - b) b
  dsimp [shiftedOutput]
  calc
    N - s * b = (s * K + r) - s * b := by rw [hN]
    _ = (s * (K - b) + s * b + r) - s * b := by rw [hmul]
    _ = s * (K - b) + r := by omega

/-- On indices b ≤ K, the map to the moving AP is injective when s is positive. -/
theorem shiftedOutput_injective_on
    (s K r : ℕ) (hs : 0 < s) (B : Finset ℕ)
    (hB : ∀ b ∈ B, b ≤ K) :
    Set.InjOn (shiftedOutput s K r) (B : Set ℕ) := by
  intro a ha b hb hab
  have haB : a ∈ B := Finset.mem_coe.mp ha
  have hbB : b ∈ B := Finset.mem_coe.mp hb
  have haK : a ≤ K := hB a haB
  have hbK : b ≤ K := hB b hbB
  change s * (K - a) + r = s * (K - b) + r at hab
  have hmul : s * (K - a) = s * (K - b) := Nat.add_right_cancel hab
  have hsub : K - a = K - b := mul_left_cancel₀ (by omega : (s : ℕ) ≠ 0) hmul
  omega

/-- Reindex a finite sum over quotient indices by their corresponding AP values.
The hypotheses ensure the shifted values are distinct and agree with N - s*b. -/
theorem sum_sub_mul_eq_sum_shiftedOutput_image
    (N s K r : ℕ) (hN : N = s * K + r) (hr : r < s)
    (B : Finset ℕ) (hB : ∀ b ∈ B, b ≤ K) (f : ℕ → ℝ) :
    (∑ p ∈ B.image (shiftedOutput s K r), f p) =
      ∑ b ∈ B, f (N - s * b) := by
  classical
  have hs : 0 < s := by omega
  have hinj := shiftedOutput_injective_on s K r hs B hB
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro b hb
  rw [subtract_mul_eq_shiftedOutput N s K r b hN hr (hB b hb)]


end MobiusMovingAPRound4
