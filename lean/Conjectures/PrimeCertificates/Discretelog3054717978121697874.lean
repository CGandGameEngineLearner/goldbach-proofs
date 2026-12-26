import Mathlib

theorem Conjectures.PrimeCertificates.Discretelog3054717978121697874 : ∃ x : ℕ, x < 6068156023761591359 ∧ (2 : ZMod 6068156023761591359) ^ x = (3054717978121697874 : ZMod 6068156023761591359) :=
  ⟨719953537288169820, by norm_num, by
    have s0 : (2 : ZMod 6068156023761591359) ^ (2 ^ 0) = 2 := by norm_num
    have s1 : (2 : ZMod 6068156023761591359) ^ (2 ^ 4) = 65536 := by rw [show (2 : ℕ) ^ 4 = 2 ^ 0 * 16 by norm_num, pow_mul, s0]; decide
    have s2 : (2 : ZMod 6068156023761591359) ^ (2 ^ 8) = 4172296139731025607 := by rw [show (2 : ℕ) ^ 8 = 2 ^ 4 * 16 by norm_num, pow_mul, s1]; decide
    have s3 : (2 : ZMod 6068156023761591359) ^ (2 ^ 12) = 283754864504091910 := by rw [show (2 : ℕ) ^ 12 = 2 ^ 8 * 16 by norm_num, pow_mul, s2]; decide
    have s4 : (2 : ZMod 6068156023761591359) ^ (2 ^ 16) = 669991668105441539 := by rw [show (2 : ℕ) ^ 16 = 2 ^ 12 * 16 by norm_num, pow_mul, s3]; decide
    have s5 : (2 : ZMod 6068156023761591359) ^ (2 ^ 20) = 3973929191950350311 := by rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, pow_mul, s4]; decide
    have s6 : (2 : ZMod 6068156023761591359) ^ (2 ^ 24) = 5405683566812776345 := by rw [show (2 : ℕ) ^ 24 = 2 ^ 20 * 16 by norm_num, pow_mul, s5]; decide
    have s7 : (2 : ZMod 6068156023761591359) ^ (2 ^ 28) = 1679405217032303589 := by rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 16 by norm_num, pow_mul, s6]; decide
    have s8 : (2 : ZMod 6068156023761591359) ^ (2 ^ 32) = 4328721747621336286 := by rw [show (2 : ℕ) ^ 32 = 2 ^ 28 * 16 by norm_num, pow_mul, s7]; decide
    have s9 : (2 : ZMod 6068156023761591359) ^ (2 ^ 36) = 3087399044029991504 := by rw [show (2 : ℕ) ^ 36 = 2 ^ 32 * 16 by norm_num, pow_mul, s8]; decide
    have s10 : (2 : ZMod 6068156023761591359) ^ (2 ^ 40) = 4241112448936538380 := by rw [show (2 : ℕ) ^ 40 = 2 ^ 36 * 16 by norm_num, pow_mul, s9]; decide
    have s11 : (2 : ZMod 6068156023761591359) ^ (2 ^ 44) = 600389078068220655 := by rw [show (2 : ℕ) ^ 44 = 2 ^ 40 * 16 by norm_num, pow_mul, s10]; decide
    have s12 : (2 : ZMod 6068156023761591359) ^ (2 ^ 48) = 5010804931116537352 := by rw [show (2 : ℕ) ^ 48 = 2 ^ 44 * 16 by norm_num, pow_mul, s11]; decide
    have s13 : (2 : ZMod 6068156023761591359) ^ (2 ^ 52) = 1254895886987433410 := by rw [show (2 : ℕ) ^ 52 = 2 ^ 48 * 16 by norm_num, pow_mul, s12]; decide
    have s14 : (2 : ZMod 6068156023761591359) ^ (2 ^ 56) = 625761818500991721 := by rw [show (2 : ℕ) ^ 56 = 2 ^ 52 * 16 by norm_num, pow_mul, s13]; decide
    rw [show 719953537288169820 = 9*2^56+15*2^52+13*2^48+12*2^44+9*2^40+14*2^36+13*2^32+7*2^28+12*2^24+13*2^20+8*2^16+14*2^12+9*2^8+5*2^4+12*2^0 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]; decide⟩
