import Mathlib

/-! The two integer coordinates of powers of \(b + \sqrt{-d}\). -/

namespace RamanujanTauMissesPrimes

private def quadraticPower (b d : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let xy := quadraticPower b d n
    (b * xy.1 - d * xy.2, xy.1 + b * xy.2)

/-- The real coordinate of the quadratic power. -/
def quadraticReal (b d : ℤ) (n : ℕ) : ℤ := (quadraticPower b d n).1

/-- The coefficient of the square root in the quadratic power. -/
def quadraticImag (b d : ℤ) (n : ℕ) : ℤ := (quadraticPower b d n).2

@[simp] theorem quadraticReal_zero (b d : ℤ) : quadraticReal b d 0 = 1 := rfl
@[simp] theorem quadraticImag_zero (b d : ℤ) : quadraticImag b d 0 = 0 := rfl
@[simp] theorem quadraticReal_one (b d : ℤ) : quadraticReal b d 1 = b := by
  simp [quadraticReal, quadraticPower]
@[simp] theorem quadraticImag_one (b d : ℤ) : quadraticImag b d 1 = 1 := by
  simp [quadraticImag, quadraticPower]

theorem quadraticReal_succ (b d : ℤ) (n : ℕ) :
    quadraticReal b d (n + 1) = b * quadraticReal b d n - d * quadraticImag b d n := rfl

theorem quadraticImag_succ (b d : ℤ) (n : ℕ) :
    quadraticImag b d (n + 1) = quadraticReal b d n + b * quadraticImag b d n := rfl

theorem quadraticNorm (b d : ℤ) (n : ℕ) :
    quadraticReal b d n ^ 2 + d * quadraticImag b d n ^ 2 = (b ^ 2 + d) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [quadraticReal_succ, quadraticImag_succ, pow_succ (b ^ 2 + d) n, ← ih]
    ring

theorem quadraticImag_add_two (b d : ℤ) (n : ℕ) :
    quadraticImag b d (n + 2) =
      (2 * b) * quadraticImag b d (n + 1) - (b ^ 2 + d) * quadraticImag b d n := by
  rw [quadraticImag_succ b d (n + 1), quadraticReal_succ, quadraticImag_succ]
  ring

theorem quadraticPower_mod {p : ℕ} {b d : ℤ}
    (hd : (d : ZMod p) = -(b : ZMod p) ^ 2) (n : ℕ) :
    ((quadraticReal b d (n + 1) : ℤ) : ZMod p) = (b : ZMod p) * (2 * (b : ZMod p)) ^ n ∧
    ((quadraticImag b d (n + 1) : ℤ) : ZMod p) = (2 * (b : ZMod p)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hReal, hImag⟩ := ih
    constructor
    · rw [quadraticReal_succ]
      push_cast
      rw [hReal, hImag, hd, pow_succ]
      ring
    · rw [quadraticImag_succ]
      push_cast
      rw [hReal, hImag, pow_succ]
      ring

end RamanujanTauMissesPrimes
