import Mathlib

namespace CapCollapse

/-- A squared central binomial estimate, obtained from the ratio of successive terms. -/
private theorem central_bound (d : ℕ) :
    (d + 1) * d.centralBinom ^ 2 ≤ 16 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (d + 1)^2 by positivity)
    calc
      (d + 1)^2 * ((d + 1 + 1) * (d + 1).centralBinom ^ 2)
          = (d + 2) * ((d + 1) * (d + 1).centralBinom)^2 := by ring
      _ = ((d + 2) * (2 * (2*d + 1))^2) * d.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ, mul_pow, mul_assoc]
      _ ≤ (16 * (d + 1)^3) * d.centralBinom^2 := by
        apply Nat.mul_le_mul_right
        linarith only [Nat.zero_le d]
      _ = (d + 1)^2 * (16 * ((d + 1) * d.centralBinom^2)) := by ring
      _ ≤ (d + 1)^2 * (16 * 16^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = (d + 1)^2 * 16^(d + 1) := by rw [pow_succ' 16]

/-- Vandermonde bounds the square of any one entry by the sum of the squares. -/
private theorem row_bound (T d i : ℕ) (hd : (2*T)^4 ≤ d) (hi : i ≤ d) :
    2*T * d.choose i ≤ 2^d := by
  have hi' : (d.choose i)^2 ≤ d.centralBinom := by
    rw [Nat.centralBinom, ← Nat.sum_range_choose_sq]
    exact Finset.single_le_sum (f := fun j => (d.choose j)^2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range_succ_iff.mpr hi)
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    (2*T * d.choose i)^4 = (2*T)^4 * ((d.choose i)^2)^2 := by ring
    _ ≤ (d + 1) * d.centralBinom^2 :=
      Nat.mul_le_mul (hd.trans (Nat.le_succ _)) (Nat.pow_le_pow_left hi' 2)
    _ ≤ 16^d := central_bound d
    _ = (2^d)^4 := by rw [← pow_mul, Nat.mul_comm d, pow_mul, show (2 : ℕ)^4 = 16 by decide]

/-- A first-order bound for the difference of two powers. -/
private theorem power_error (b c k : ℕ) :
    (b+c)^k * (b+c) ≤ b^k * (b+c) + k*c*(b+c)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (b+c)^(k+1) * (b+c) ≤ (b^k * (b+c) + k*c*(b+c)^k) * (b+c) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ ih
      _ = b^(k+1)*(b+c) + k*c*(b+c)^(k+1) + c*(b+c)*b^k := by ring
      _ ≤ b^(k+1)*(b+c) + k*c*(b+c)^(k+1) + c*(b+c)*(b+c)^k :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right b c) k)) _
      _ = b^(k+1)*(b+c) + (k+1)*c*(b+c)^(k+1) := by ring

private theorem power_bound (n d : ℕ) (hn : 10*d^2 + 2*d + 1 ≤ n) :
    (n + 3*d)^d ≤ 2 * (n - 2*d)^d := by
  have h := power_error (n - 2*d) (5*d) d
  rw [show n - 2*d + 5*d = n + 3*d by omega] at h
  have h' : 2*(d*(5*d)) ≤ n + 3*d := by linarith only [hn, Nat.zero_le d]
  have h'' := Nat.mul_le_mul_right ((n + 3*d)^d) h'
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < n + 3*d by omega)
  linarith only [h, h'']

/-- The same large-n threshold works simultaneously for every split of d. -/
theorem ratios (T : ℕ) : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ i : ℕ, i ≤ d → T * Nat.choose (n+3*i) i * Nat.choose (n+3*(d-i)) (d-i) ≤
      Nat.choose (2*n+2-3*d) d := by
  refine ⟨(2*T)^4, fun d hd => ⟨10*d^2 + 2*d + 1, ?_⟩⟩
  intro n hn i hi
  have hsub (j : ℕ) (hj : j ≤ d) :
      j.factorial * (n+3*j).choose j ≤ (n+3*d)^j := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact ((n+3*j).descFactorial_le_pow j).trans (Nat.pow_le_pow_left (by omega) j)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos d)
  calc
    d.factorial * (T * (n+3*i).choose i * (n+3*(d-i)).choose (d-i))
        = T * d.choose i * ((i.factorial * (n+3*i).choose i) *
          ((d-i).factorial * (n+3*(d-i)).choose (d-i))) := by
      rw [← Nat.choose_mul_factorial_mul_factorial hi]
      ring
    _ ≤ T * d.choose i * ((n+3*d)^i * (n+3*d)^(d-i)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (hsub i hi) (hsub _ (Nat.sub_le d i)))
    _ = T * d.choose i * (n+3*d)^d := by rw [← pow_add, Nat.add_sub_of_le hi]
    _ ≤ T * d.choose i * (2 * (n-2*d)^d) := Nat.mul_le_mul_left _ (power_bound n d hn)
    _ = (2*T * d.choose i) * (n-2*d)^d := by ring
    _ ≤ 2^d * (n-2*d)^d := Nat.mul_le_mul_right _ (row_bound T d i hd hi)
    _ = (2 * (n-2*d))^d := (mul_pow _ _ _).symm
    _ ≤ (2*n+2-3*d+1-d)^d := Nat.pow_le_pow_left (by omega) d
    _ ≤ (2*n+2-3*d).descFactorial d := Nat.pow_sub_le_descFactorial _ _
    _ = d.factorial * (2*n+2-3*d).choose d := Nat.descFactorial_eq_factorial_mul_choose _ _

end CapCollapse
