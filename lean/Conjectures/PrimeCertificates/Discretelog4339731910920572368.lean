import Mathlib

theorem Conjectures.PrimeCertificates.Discretelog4339731910920572368 : ∃ x : ℕ, x < 6605240544663701519 ∧ (2 : ZMod 6605240544663701519) ^ x = (4339731910920572368 : ZMod 6605240544663701519) :=
  ⟨3046423104570718536, by norm_num, by
    have s0 : (2 : ZMod 6605240544663701519) ^ (2 ^ 0) = 2 := by norm_num
    have s1 : (2 : ZMod 6605240544663701519) ^ (2 ^ 4) = 65536 := by rw [show (2 : ℕ) ^ 4 = 2 ^ 0 * 16 by norm_num, pow_mul, s0]; decide
    have s2 : (2 : ZMod 6605240544663701519) ^ (2 ^ 8) = 2489919889263967289 := by rw [show (2 : ℕ) ^ 8 = 2 ^ 4 * 16 by norm_num, pow_mul, s1]; decide
    have s3 : (2 : ZMod 6605240544663701519) ^ (2 ^ 12) = 3551433878228538445 := by rw [show (2 : ℕ) ^ 12 = 2 ^ 8 * 16 by norm_num, pow_mul, s2]; decide
    have s4 : (2 : ZMod 6605240544663701519) ^ (2 ^ 16) = 1300990018535788370 := by rw [show (2 : ℕ) ^ 16 = 2 ^ 12 * 16 by norm_num, pow_mul, s3]; decide
    have s5 : (2 : ZMod 6605240544663701519) ^ (2 ^ 20) = 1977768295378618974 := by rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, pow_mul, s4]; decide
    have s6 : (2 : ZMod 6605240544663701519) ^ (2 ^ 24) = 6108999552401823670 := by rw [show (2 : ℕ) ^ 24 = 2 ^ 20 * 16 by norm_num, pow_mul, s5]; decide
    have s7 : (2 : ZMod 6605240544663701519) ^ (2 ^ 28) = 142286549286575211 := by rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 16 by norm_num, pow_mul, s6]; decide
    have s8 : (2 : ZMod 6605240544663701519) ^ (2 ^ 32) = 3674090272849780805 := by rw [show (2 : ℕ) ^ 32 = 2 ^ 28 * 16 by norm_num, pow_mul, s7]; decide
    have s9 : (2 : ZMod 6605240544663701519) ^ (2 ^ 36) = 2154713295251544778 := by rw [show (2 : ℕ) ^ 36 = 2 ^ 32 * 16 by norm_num, pow_mul, s8]; decide
    have s10 : (2 : ZMod 6605240544663701519) ^ (2 ^ 40) = 5997544741261329613 := by rw [show (2 : ℕ) ^ 40 = 2 ^ 36 * 16 by norm_num, pow_mul, s9]; decide
    have s11 : (2 : ZMod 6605240544663701519) ^ (2 ^ 44) = 5997850429313537480 := by rw [show (2 : ℕ) ^ 44 = 2 ^ 40 * 16 by norm_num, pow_mul, s10]; decide
    have s12 : (2 : ZMod 6605240544663701519) ^ (2 ^ 48) = 5111875680852645166 := by rw [show (2 : ℕ) ^ 48 = 2 ^ 44 * 16 by norm_num, pow_mul, s11]; decide
    have s13 : (2 : ZMod 6605240544663701519) ^ (2 ^ 52) = 3283560441350760423 := by rw [show (2 : ℕ) ^ 52 = 2 ^ 48 * 16 by norm_num, pow_mul, s12]; decide
    have s14 : (2 : ZMod 6605240544663701519) ^ (2 ^ 56) = 1991058289511111866 := by rw [show (2 : ℕ) ^ 56 = 2 ^ 52 * 16 by norm_num, pow_mul, s13]; decide
    have s15 : (2 : ZMod 6605240544663701519) ^ (2 ^ 60) = 876169172075360282 := by rw [show (2 : ℕ) ^ 60 = 2 ^ 56 * 16 by norm_num, pow_mul, s14]; decide
    rw [show 3046423104570718536 = 2*2^60+10*2^56+4*2^52+7*2^48+1*2^44+1*2^40+10*2^36+12*2^32+4*2^28+7*2^24+7*2^20+10*2^16+15*2^12+9*2^8+4*2^4+8*2^0 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]; decide⟩
