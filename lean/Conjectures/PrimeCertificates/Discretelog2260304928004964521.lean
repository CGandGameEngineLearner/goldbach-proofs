import Mathlib

theorem Conjectures.PrimeCertificates.Discretelog2260304928004964521 : ∃ x : ℕ, x < 4577758550614655699 ∧ (2 : ZMod 4577758550614655699) ^ x = (2260304928004964521 : ZMod 4577758550614655699) :=
  ⟨641430885125924322, by norm_num, by
    have s0 : (2 : ZMod 4577758550614655699) ^ (2 ^ 0) = 2 := by norm_num
    have s1 : (2 : ZMod 4577758550614655699) ^ (2 ^ 4) = 65536 := by rw [show (2 : ℕ) ^ 4 = 2 ^ 0 * 16 by norm_num, pow_mul, s0]; decide
    have s2 : (2 : ZMod 4577758550614655699) ^ (2 ^ 8) = 1212861356884332076 := by rw [show (2 : ℕ) ^ 8 = 2 ^ 4 * 16 by norm_num, pow_mul, s1]; decide
    have s3 : (2 : ZMod 4577758550614655699) ^ (2 ^ 12) = 3589903759069061467 := by rw [show (2 : ℕ) ^ 12 = 2 ^ 8 * 16 by norm_num, pow_mul, s2]; decide
    have s4 : (2 : ZMod 4577758550614655699) ^ (2 ^ 16) = 3468167590322430742 := by rw [show (2 : ℕ) ^ 16 = 2 ^ 12 * 16 by norm_num, pow_mul, s3]; decide
    have s5 : (2 : ZMod 4577758550614655699) ^ (2 ^ 20) = 2175796235629529977 := by rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, pow_mul, s4]; decide
    have s6 : (2 : ZMod 4577758550614655699) ^ (2 ^ 24) = 2164989100952346505 := by rw [show (2 : ℕ) ^ 24 = 2 ^ 20 * 16 by norm_num, pow_mul, s5]; decide
    have s7 : (2 : ZMod 4577758550614655699) ^ (2 ^ 28) = 1383354689665953270 := by rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 16 by norm_num, pow_mul, s6]; decide
    have s8 : (2 : ZMod 4577758550614655699) ^ (2 ^ 32) = 175529424325163619 := by rw [show (2 : ℕ) ^ 32 = 2 ^ 28 * 16 by norm_num, pow_mul, s7]; decide
    have s9 : (2 : ZMod 4577758550614655699) ^ (2 ^ 36) = 237929437238533368 := by rw [show (2 : ℕ) ^ 36 = 2 ^ 32 * 16 by norm_num, pow_mul, s8]; decide
    have s10 : (2 : ZMod 4577758550614655699) ^ (2 ^ 40) = 396510893829986932 := by rw [show (2 : ℕ) ^ 40 = 2 ^ 36 * 16 by norm_num, pow_mul, s9]; decide
    have s11 : (2 : ZMod 4577758550614655699) ^ (2 ^ 44) = 3313760182173189413 := by rw [show (2 : ℕ) ^ 44 = 2 ^ 40 * 16 by norm_num, pow_mul, s10]; decide
    have s12 : (2 : ZMod 4577758550614655699) ^ (2 ^ 48) = 1367189432491062233 := by rw [show (2 : ℕ) ^ 48 = 2 ^ 44 * 16 by norm_num, pow_mul, s11]; decide
    have s13 : (2 : ZMod 4577758550614655699) ^ (2 ^ 52) = 3712090059419079911 := by rw [show (2 : ℕ) ^ 52 = 2 ^ 48 * 16 by norm_num, pow_mul, s12]; decide
    have s14 : (2 : ZMod 4577758550614655699) ^ (2 ^ 56) = 2050473721404683459 := by rw [show (2 : ℕ) ^ 56 = 2 ^ 52 * 16 by norm_num, pow_mul, s13]; decide
    rw [show 641430885125924322 = 8*2^56+14*2^52+6*2^48+13*2^44+1*2^40+15*2^36+13*2^32+13*2^28+7*2^24+14*2^20+5*2^16+2*2^12+5*2^8+14*2^4+2*2^0 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]; decide⟩
