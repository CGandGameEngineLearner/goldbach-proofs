import Conjectures.Collatz.InverseOffsetComparison.Base

/-! A uniform estimate for the largest atom of a sum of fair bits.
Squaring the central coefficient makes the induction rational. -/
namespace IOC
open Finset

private theorem middle (m : ℕ) :
    ((Nat.centralBinom m : ℝ))^2 * ((m:ℝ)+1) ≤ ((4:ℝ)^m)^2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h : ((m:ℝ)+1) * (Nat.centralBinom (m+1) : ℝ) =
        2 * (2 * (m:ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have a : 4 * (2*(m:ℝ)+1)^2 * (m+2) ≤ 16 * (m+1)^3 := by
      nlinarith only [show 0 ≤ (m:ℝ) from by positivity]
    rw [Nat.cast_succ,pow_succ (4:ℝ)]
    apply (mul_le_mul_iff_right₀ (show 0 < ((m:ℝ)+1)^2 by positivity)).mp
    calc
      _ = (((m:ℝ)+1) * (Nat.centralBinom (m+1) : ℝ))^2 * (m+2) := by ring
      _ = (4 * (2*(m:ℝ)+1)^2 * (m+2)) * (Nat.centralBinom m : ℝ)^2 := by rw [h]; ring
      _ ≤ (16 * ((m:ℝ)+1)^3) * (Nat.centralBinom m : ℝ)^2 :=
          mul_le_mul_of_nonneg_right a (sq_nonneg _)
      _ = (16*((m:ℝ)+1)^2) * ((Nat.centralBinom m : ℝ)^2 * (m+1)) := by ring
      _ ≤ 16*((m:ℝ)+1)^2 * ((4:ℝ)^m)^2 := by gcongr
      _ = _ := by ring

private theorem major (k r : ℕ) :
    (Nat.choose k r : ℝ) ^ 2 * ((k/2 : ℕ) + 1 : ℝ) ≤ ((2:ℝ)^k)^2 := by
  let m := k/2
  have hd : k = 2*m ∨ k = 2*m + 1 := by dsimp [m];omega
  have he : (2:ℝ)^(2*m) = (4:ℝ)^m := by rw [pow_mul];norm_num
  change (Nat.choose k r : ℝ) ^ 2 * ((m:ℝ)+1) ≤ _
  rcases hd with eq|eq
  · rw [eq,he]
    apply le_trans _ (middle m)
    gcongr
    exact Nat.choose_le_centralBinom r m
  · have hu : (2*m+1).choose r ≤ 2 * Nat.centralBinom m := by
      rw [two_mul (Nat.centralBinom m)]
      cases r with
      | zero => rw [Nat.choose_zero_right];have := Nat.centralBinom_pos m;omega
      | succ r =>
        rw [Nat.choose_succ_succ]
        exact Nat.add_le_add (Nat.choose_le_centralBinom _ _) (Nat.choose_le_centralBinom _ _)
    rw [eq,pow_succ 2 (2*m),he]
    calc
      _ ≤ ((2:ℝ) * Nat.centralBinom m)^2 * (m+1 : ℝ) := by gcongr;exact_mod_cast hu
      _ = 4 * ((Nat.centralBinom m : ℝ)^2 * (m+1)) := by ring
      _ ≤ 4 * ((4:ℝ)^m)^2 := by gcongr;exact middle m
      _ = _ := by ring

theorem choose_mass (k r : ℕ) :
    (Nat.choose k r : ℝ) * Real.sqrt ((k:ℝ)+1) ≤ 2 * (2:ℝ)^k := by
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have a : (k:ℝ)+1 ≤ 4 * (((k/2:ℕ):ℝ)+1) := by exact_mod_cast (show k+1 ≤ 4*(k/2+1) by omega)
  calc
    _ ≤ (Nat.choose k r : ℝ)^2 * (4 * (((k/2:ℕ):ℝ)+1)) := by gcongr
    _ = 4 * ((Nat.choose k r : ℝ)^2 * (((k/2:ℕ):ℝ)+1)) := by ring
    _ ≤ 4 * ((2:ℝ)^k)^2 := by gcongr;exact major k r
    _ = _ := by ring

end IOC
