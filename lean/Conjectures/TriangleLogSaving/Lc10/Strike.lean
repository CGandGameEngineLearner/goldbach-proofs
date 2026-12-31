import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Mask
import Conjectures.TriangleLogSaving.Lc10.Wheel

namespace LCTen


def holes (u v w x y z : ℕ) : ℕ :=
  (1 <<< u) ||| (1 <<< v) ||| (1 <<< w) ||| (1 <<< x) ||| (1 <<< y) ||| (1 <<< z)

def strike (p b u v w x y z k r : ℕ) : ℕ :=
  periodic p (holes u v w x y z) ((b*r) % p) k

def strikeOK (p b u v w x y z k : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 4361 ∧ (1155*b) % p = 1 ∧ 184000 + p ≤ p*2^k ∧
    u < p ∧ v < p ∧ w < p ∧ x < p ∧ y < p ∧ z < p ∧
    X (1155*u) 0 % p = 0 ∧ X (1155*v) 1 % p = 0 ∧ X (1155*w) 2 % p = 0 ∧
    X (1155*x) 0 % p = N % p ∧ X (1155*y) 1 % p = N % p ∧ X (1155*z) 2 % p = N % p)

private theorem match_row {p b r t a : ℕ} (hb : (1155*b) % p = 1)
    (ha : a = (t + b*r % p) % p) (i : ℕ) :
    X (r+1155*t) i % p = X (1155*a) i % p := by
  have h₁ : (1155*b*r) % p = r % p := by
    rw [← Nat.mod_mul_mod (1155*b) r p, hb, one_mul]
  have h₂ : (r+1155*t) % p = (1155*a) % p := by
    rw [ha, Nat.add_mod_mod, Nat.mul_mod_mod, Nat.mul_add, ← Nat.mul_assoc,
      Nat.add_comm r, ← Nat.add_mod_mod (1155*t) (1155*b*r) p, h₁, Nat.add_mod_mod]
  unfold X
  apply Nat.add_mod_eq_add_mod_left
  rw [Nat.mul_mod, Nat.mul_mod 2 (1155*a+LCTen.k*i), Nat.add_mod_eq_add_mod_right _ h₂]

theorem strike_bit {p b u v w x y z k r t : ℕ} (hok : strikeOK p b u v w x y z k = true)
    (hj : r + 1155*t ∈ A) (ht : t < 184000) :
    (strike p b u v w x y z k r).testBit t = false := by
  unfold strikeOK at hok
  rw [decide_eq_true_eq] at hok
  obtain ⟨hp, hu, hb, hk, h₀, h₁, h₂, h₃, h₄, h₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ := hok
  have hp' : 0 < p := by omega
  have hh : holes u v w x y z < 2^p := by
    simp only [holes, Nat.shiftLeft_eq, one_mul]
    repeat' apply Nat.or_lt_two_pow
    all_goals apply Nat.pow_lt_pow_right (by decide); assumption
  have hi : t + b*r % p < p*2^k := by
    have := Nat.mod_lt (b*r) hp'
    omega
  have hL {i a : ℕ} (hi' : i < 3) (ha : X (1155*a) i % p = 0) :
      a ≠ (t + b*r % p) % p := by
    intro h
    exact left_avoid hj hi' hp hu (Nat.dvd_of_mod_eq_zero ((match_row hb h i).trans ha))
  have hR {i a : ℕ} (hi' : i < 3) (ha : X (1155*a) i % p = N % p) :
      a ≠ (t + b*r % p) % p := by
    intro h
    exact right_avoid hj hi' hp (by omega) (Nat.dvd_of_mod_eq_zero
      (Nat.sub_mod_eq_zero_of_mod_eq ((match_row hb h i).trans ha).symm))
  rw [strike, periodic_bit hp' hh hi]
  simp only [holes, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    hL (by decide) e₀, hL (by decide) e₁, hL (by decide) e₂,
    hR (by decide) e₃, hR (by decide) e₄, hR (by decide) e₅,
    decide_false, Bool.or_false]

end LCTen
