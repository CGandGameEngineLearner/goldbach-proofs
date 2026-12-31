import Conjectures.TriangleLogSaving.Gv01.GCovers
import Conjectures.TriangleLogSaving.Gv01.GXCheck
import Conjectures.TriangleLogSaving.Gv01.GYCheck

namespace GV01

theorem siftX (i : ℕ) (hi : i < 1999986) :
    (sift xoff 1999986).testBit i = true ↔ Nat.Prime (16000057+2*i) := by
  rw [sift_test (fun p hp => (wheel_spec p hp).2.2.2.1) hi,
    prime_iff_wheel (by omega) (by omega) (by omega)]
  apply not_congr
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  obtain ⟨_,_,hc,hx,_,hz,_⟩ := wheel_spec p hp
  have he : i % p = xoff p ↔ i ≡ xoff p [MOD p] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx]
  rw [he, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => ((h.mul_left 2).add_left 16000057).trans hz, fun h =>
    Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl 16000057) (h.trans hz.symm))⟩

theorem siftY (i : ℕ) (hi : i < 1999986) :
    (sift yoff 1999986).testBit i = true ↔ Nat.Prime (23999999-2*i) := by
  rw [sift_test (fun p hp => (wheel_spec p hp).2.2.2.2.1) hi,
    prime_iff_wheel (by omega) (by omega) (by omega)]
  apply not_congr
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  obtain ⟨_,_,hc,_,hy,_,hz⟩ := wheel_spec p hp
  have he : i % p = yoff p ↔ i ≡ yoff p [MOD p] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hy]
  rw [he, ← Nat.modEq_iff_dvd' (by omega : 2*i ≤ 23999999)]
  exact ⟨fun h => (h.mul_left 2).trans hz, fun h =>
    Nat.ModEq.cancel_left_of_coprime hc (h.trans hz.symm)⟩

theorem xBits_lt : xBits < 2^1999986 := by rw [xBits_eq]; exact sift_lt _ _
theorem yBits_lt : yBits < 2^1999986 := by rw [yBits_eq]; exact sift_lt _ _

theorem xBits_test (i : ℕ) (hi : i < 1999986) :
    xBits.testBit i = true ↔ Nat.Prime (16000057+2*i) := by
  rw [xBits_eq, siftX i hi]

theorem yBits_test (i : ℕ) (hi : i < 1999986) :
    yBits.testBit i = true ↔ Nat.Prime (23999999-2*i) := by
  rw [yBits_eq, siftY i hi]

end GV01
