import Mathlib

theorem Conjectures.PrimeCertificates.Discretelog5467812709579924039 : ∃ x : ℕ, x < 7476072120367329023 ∧ (2 : ZMod 7476072120367329023) ^ x = (5467812709579924039 : ZMod 7476072120367329023) :=
  ⟨2990933060097420524, by norm_num, by
    have s0 : (2 : ZMod 7476072120367329023) ^ (2 ^ 0) = 2 := by norm_num
    have s1 : (2 : ZMod 7476072120367329023) ^ (2 ^ 4) = 65536 := by rw [show (2 : ℕ) ^ 4 = 2 ^ 0 * 16 by norm_num, pow_mul, s0]; decide
    have s2 : (2 : ZMod 7476072120367329023) ^ (2 ^ 8) = 5875798683176024653 := by rw [show (2 : ℕ) ^ 8 = 2 ^ 4 * 16 by norm_num, pow_mul, s1]; decide
    have s3 : (2 : ZMod 7476072120367329023) ^ (2 ^ 12) = 1405429296192460395 := by rw [show (2 : ℕ) ^ 12 = 2 ^ 8 * 16 by norm_num, pow_mul, s2]; decide
    have s4 : (2 : ZMod 7476072120367329023) ^ (2 ^ 16) = 609050217440549328 := by rw [show (2 : ℕ) ^ 16 = 2 ^ 12 * 16 by norm_num, pow_mul, s3]; decide
    have s5 : (2 : ZMod 7476072120367329023) ^ (2 ^ 20) = 2169421494627520250 := by rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, pow_mul, s4]; decide
    have s6 : (2 : ZMod 7476072120367329023) ^ (2 ^ 24) = 7266696515011194513 := by rw [show (2 : ℕ) ^ 24 = 2 ^ 20 * 16 by norm_num, pow_mul, s5]; decide
    have s7 : (2 : ZMod 7476072120367329023) ^ (2 ^ 28) = 541032713640194779 := by rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 16 by norm_num, pow_mul, s6]; decide
    have s8 : (2 : ZMod 7476072120367329023) ^ (2 ^ 32) = 7133193756540079321 := by rw [show (2 : ℕ) ^ 32 = 2 ^ 28 * 16 by norm_num, pow_mul, s7]; decide
    have s9 : (2 : ZMod 7476072120367329023) ^ (2 ^ 36) = 3509967110789501365 := by rw [show (2 : ℕ) ^ 36 = 2 ^ 32 * 16 by norm_num, pow_mul, s8]; decide
    have s10 : (2 : ZMod 7476072120367329023) ^ (2 ^ 40) = 1901799761031718347 := by rw [show (2 : ℕ) ^ 40 = 2 ^ 36 * 16 by norm_num, pow_mul, s9]; decide
    have s11 : (2 : ZMod 7476072120367329023) ^ (2 ^ 44) = 3375365338805587749 := by rw [show (2 : ℕ) ^ 44 = 2 ^ 40 * 16 by norm_num, pow_mul, s10]; decide
    have s12 : (2 : ZMod 7476072120367329023) ^ (2 ^ 48) = 2976751141833567514 := by rw [show (2 : ℕ) ^ 48 = 2 ^ 44 * 16 by norm_num, pow_mul, s11]; decide
    have s13 : (2 : ZMod 7476072120367329023) ^ (2 ^ 52) = 5719515635911994414 := by rw [show (2 : ℕ) ^ 52 = 2 ^ 48 * 16 by norm_num, pow_mul, s12]; decide
    have s14 : (2 : ZMod 7476072120367329023) ^ (2 ^ 56) = 1766785544599104673 := by rw [show (2 : ℕ) ^ 56 = 2 ^ 52 * 16 by norm_num, pow_mul, s13]; decide
    have s15 : (2 : ZMod 7476072120367329023) ^ (2 ^ 60) = 6901766892974981615 := by rw [show (2 : ℕ) ^ 60 = 2 ^ 56 * 16 by norm_num, pow_mul, s14]; decide
    rw [show 2990933060097420524 = 2*2^60+9*2^56+8*2^52+1*2^48+14*2^44+13*2^40+12*2^36+5*2^32+8*2^28+2*2^24+1*2^20+4*2^16+2*2^12+12*2^8+14*2^4+12*2^0 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]; decide⟩
