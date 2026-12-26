import Mathlib

theorem Conjectures.PrimeCertificates.Discretelog5234394898743358068 : ∃ x : ℕ, x < 6797305775830256783 ∧ (2 : ZMod 6797305775830256783) ^ x = (5234394898743358068 : ZMod 6797305775830256783) :=
  ⟨893075092493840672, by norm_num, by
    have s0 : (2 : ZMod 6797305775830256783) ^ (2 ^ 0) = 2 := by norm_num
    have s1 : (2 : ZMod 6797305775830256783) ^ (2 ^ 4) = 65536 := by rw [show (2 : ℕ) ^ 4 = 2 ^ 0 * 16 by norm_num, pow_mul, s0]; decide
    have s2 : (2 : ZMod 6797305775830256783) ^ (2 ^ 8) = 2288916192395656471 := by rw [show (2 : ℕ) ^ 8 = 2 ^ 4 * 16 by norm_num, pow_mul, s1]; decide
    have s3 : (2 : ZMod 6797305775830256783) ^ (2 ^ 12) = 710544241797625600 := by rw [show (2 : ℕ) ^ 12 = 2 ^ 8 * 16 by norm_num, pow_mul, s2]; decide
    have s4 : (2 : ZMod 6797305775830256783) ^ (2 ^ 16) = 4292690603820548186 := by rw [show (2 : ℕ) ^ 16 = 2 ^ 12 * 16 by norm_num, pow_mul, s3]; decide
    have s5 : (2 : ZMod 6797305775830256783) ^ (2 ^ 20) = 1413712295336390634 := by rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, pow_mul, s4]; decide
    have s6 : (2 : ZMod 6797305775830256783) ^ (2 ^ 24) = 4885353530052412302 := by rw [show (2 : ℕ) ^ 24 = 2 ^ 20 * 16 by norm_num, pow_mul, s5]; decide
    have s7 : (2 : ZMod 6797305775830256783) ^ (2 ^ 28) = 263086203915030938 := by rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 16 by norm_num, pow_mul, s6]; decide
    have s8 : (2 : ZMod 6797305775830256783) ^ (2 ^ 32) = 1845815558879405578 := by rw [show (2 : ℕ) ^ 32 = 2 ^ 28 * 16 by norm_num, pow_mul, s7]; decide
    have s9 : (2 : ZMod 6797305775830256783) ^ (2 ^ 36) = 90845437783199359 := by rw [show (2 : ℕ) ^ 36 = 2 ^ 32 * 16 by norm_num, pow_mul, s8]; decide
    have s10 : (2 : ZMod 6797305775830256783) ^ (2 ^ 40) = 3741350649705685385 := by rw [show (2 : ℕ) ^ 40 = 2 ^ 36 * 16 by norm_num, pow_mul, s9]; decide
    have s11 : (2 : ZMod 6797305775830256783) ^ (2 ^ 44) = 3991668355527851203 := by rw [show (2 : ℕ) ^ 44 = 2 ^ 40 * 16 by norm_num, pow_mul, s10]; decide
    have s12 : (2 : ZMod 6797305775830256783) ^ (2 ^ 48) = 4886489619166627938 := by rw [show (2 : ℕ) ^ 48 = 2 ^ 44 * 16 by norm_num, pow_mul, s11]; decide
    have s13 : (2 : ZMod 6797305775830256783) ^ (2 ^ 52) = 6401185642563433582 := by rw [show (2 : ℕ) ^ 52 = 2 ^ 48 * 16 by norm_num, pow_mul, s12]; decide
    have s14 : (2 : ZMod 6797305775830256783) ^ (2 ^ 56) = 1659541276247501554 := by rw [show (2 : ℕ) ^ 56 = 2 ^ 52 * 16 by norm_num, pow_mul, s13]; decide
    rw [show 893075092493840672 = 12*2^56+6*2^52+4*2^48+13*2^44+7*2^40+1*2^36+9*2^28+13*2^24+13*2^20+8*2^16+3*2^12+1*2^8+2*2^4 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', s14, s13, s12, s11, s10, s9, s7, s6, s5, s4, s3, s2, s1]; decide⟩
