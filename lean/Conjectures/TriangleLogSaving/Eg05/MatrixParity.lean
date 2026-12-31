import Conjectures.TriangleLogSaving.Eg05.DetBox

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Local

def TwiceOdd (z : ℤ) := (4:ℤ) ∣ z-2

structure Parities (x : Seed) : Prop where
  det : (8:ℤ) ∣ (lift x).det
  p : TwiceOdd (lift x).P
  q : TwiceOdd (lift x).Q
  r : TwiceOdd (lift x).Rr
  s : TwiceOdd (lift x).Sg

lemma parities {x : Seed} (h : Pattern x) : Parities x := by
  have he := same_of_dvd (show 4 ∣ 8 by decide) (show residue 8 x = residue 8 pattern from h)
  rw [residue_lift 4 x] at he
  change residue 8 x = residue 8 pattern at h
  rw [residue_lift 8 x] at h
  constructor
  · have hd := congrArg Oct.det h
    rw [Oct.map_det,Int.coe_castRingHom] at hd
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hd.trans (by decide))
  · have ha := congrArg Oct.P he
    rw [Oct.map_P,Int.coe_castRingHom] at ha
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd  _ 4).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (ha.trans (by decide))
  · have ha := congrArg Oct.Q he
    rw [Oct.map_Q,Int.coe_castRingHom] at ha
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd  _ 4).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (ha.trans (by decide))
  · have ha := congrArg Oct.Rr he
    rw [Oct.map_Rr,Int.coe_castRingHom] at ha
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd  _ 4).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (ha.trans (by decide))
  · have ha := congrArg Oct.Sg he
    rw [Oct.map_Sg,Int.coe_castRingHom] at ha
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd  _ 4).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (ha.trans (by decide))

lemma TwiceOdd.half {z : ℤ} (h : TwiceOdd z) (hz : 0 < z) :
    ∃ w : ℕ, z = ↑(2*w:ℕ) ∧ Odd w := by
  unfold TwiceOdd at h
  refine ⟨z.toNat/2,?_,?_⟩
  · omega
  · rw [Nat.odd_iff]; omega

lemma decompose {z : ℤ} {u k t p : ℕ} (h : TwiceOdd z) (hz : 0 < z)
    (hu : Odd u) (hk : Odd k) (ht : Odd t) (hp : Odd p)
    (hd : (u:ℤ)*k*(t*p:ℤ) ∣ z) :
    ∃ v : ℕ, u ∣ v ∧ Odd v ∧ z = ↑(2*k*(t*v)*p:ℕ) := by
  obtain ⟨w,he,hw⟩ := h.half hz
  have ha : u*k*(t*p) ∣ 2*w := by rw [he] at hd; exact_mod_cast hd
  have hb := ((hu.mul hk).mul (ht.mul hp)).coprime_two_right.dvd_of_dvd_mul_left ha
  obtain ⟨r,rfl⟩ := hb
  have hr : Odd r := by
    exact (Nat.odd_mul.mp hw).2
  exact ⟨u*r,dvd_mul_right ..,hu.mul hr,he.trans (by push_cast; ring)⟩

end EG05
end
