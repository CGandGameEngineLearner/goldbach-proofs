import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Conjectures.Goldbach.Type2RationalLineSpacing_aux

theorem dvd_determinant (d : ℕ) (a q b s : ℤ) (v u h j : ZMod d)
    (ha : (a : ZMod d) = h * v) (hq : (q : ZMod d) = h * u)
    (hb : (b : ZMod d) = j * v) (hs : (s : ZMod d) = j * u) :
    (d : ℤ) ∣ a * s - b * q := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
  push_cast
  rw [ha, hq, hb, hs]
  ring

end Conjectures.Goldbach.Type2RationalLineSpacing_aux

namespace Conjectures.Goldbach

/-- A modular line of numerator-denominator pairs increases rational spacing. -/
theorem Type2RationalLineSpacing (d : ℕ) (a q b s : ℤ)
    (hq : 0 < q) (hs : 0 < s)
    (v u h j : ZMod d)
    (ha : (a : ZMod d) = h * v) (hqLine : (q : ZMod d) = h * u)
    (hb : (b : ZMod d) = j * v) (hsLine : (s : ZMod d) = j * u)
    (hne : (a : ℝ) / q ≠ (b : ℝ) / s) :
    (d : ℝ) / ((q : ℝ) * s) ≤ |(a : ℝ) / q - (b : ℝ) / s| := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hprod : 0 < (q : ℝ) * s := mul_pos hqR hsR
  obtain ⟨k, hk⟩ :=
    Type2RationalLineSpacing_aux.dvd_determinant d a q b s v u h j ha hqLine hb hsLine
  have hkR : (a : ℝ) * s - (b : ℝ) * q = (d : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have hk0 : k ≠ 0 := by
    intro hz
    apply hne
    apply (div_eq_div_iff hqR.ne' hsR.ne').mpr
    simpa only [hz, Int.cast_zero, mul_zero, sub_eq_zero] using hkR
  have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
  have hk1R : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk1
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have hbound : (d : ℝ) ≤ |(a : ℝ) * s - (b : ℝ) * q| := by
    rw [hkR, abs_mul, abs_of_nonneg hd0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hk1R hd0
  rw [div_sub_div _ _ hqR.ne' hsR.ne', abs_div, abs_of_pos hprod]
  apply div_le_div_of_nonneg_right _ hprod.le
  simpa only [mul_comm (q : ℝ) (b : ℝ)] using hbound

end Conjectures.Goldbach
