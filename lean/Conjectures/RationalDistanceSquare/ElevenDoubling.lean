import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Push


theorem Conjectures.RationalDistanceSquare.ElevenDoubling : (by
  classical
  exact ∀ h x y : ℤ, ¬ 11 ∣ h → 11 ∣ x * y * (x ^ 2 - y ^ 2) →
    11 ∣ h ^ 2 * y ^ 2 - 4 * x ^ 2 * (h ^ 2 + x ^ 2) →
    11 ∣ x ∧ 11 ∣ y) := by
  intro h x y ha hb hc
  have a : (h : ZMod 11) ≠ 0 := fun t => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd h 11).mp t)
  have b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hb
  have c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hc
  push_cast at b c
  have f : ∀ h x y : ZMod 11, h ≠ 0 → x * y * (x ^ 2 - y ^ 2) = 0 →
      h ^ 2 * y ^ 2 - 4 * x ^ 2 * (h ^ 2 + x ^ 2) = 0 → x = 0 ∧ y = 0 := by decide +kernel
  obtain ⟨u,v⟩ := f _ _ _ a b c
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp u, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp v⟩
