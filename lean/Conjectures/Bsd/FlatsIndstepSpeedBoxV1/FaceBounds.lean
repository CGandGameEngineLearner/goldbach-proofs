import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Control
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.FacesCore

/- Adapted from openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Faces.lean.
   Ported to the Goldbach interfaces with direct circuits and explicit estimates. -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Radix Mail
open scoped Classical

variable {c : Scale} (g : Data c) (f : Focus c)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face_pow_le (c : Scale) {x y a b : ℕ} (hx : x ≤ y * c.S ^ a) (h : a ≤ b) :
    x ≤ y * c.S ^ b :=
  hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := c.bit_bound; omega) h))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face_unit (c : Scale) {x y a : ℕ} (hy : 0 < y) (hx : x ≤ y * c.S ^ a) :
    1 + x ≤ y * c.S ^ (a+1) := by
  have hs := c.bit_bound
  have h : 0 < y * c.S ^ a := Nat.mul_pos hy (pow_pos (by omega) _)
  rw [pow_succ, ← mul_assoc]
  exact (show 1 + x ≤ y * c.S ^ a * 2 by omega).trans (Nat.mul_le_mul_left _ hs)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face_add (c : Scale) {x a : ℕ} (hx : x ≤ c.S ^ a) :
    1 + x ≤ c.S ^ (a+1) := by
  simpa only [one_mul] using (face_unit c (y := 1) (a := a) (by decide)
    (by simpa only [one_mul] using hx : x ≤ 1 * c.S ^ a))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face_book : book₁ f ≤ book₂ f :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (r_S c) _)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face_spool : spool f ≤ book₂ f :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (r0_S c) _)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face_small {b : ℕ} (hb : b ≤ book₂ f) :
    1 + spool f + b ≤ f.w * c.S ^ 1002 := by
  have h := face_spool f
  have u : book₂ f ≤ f.w * c.S ^ 1000 := by rw [book₂, shield_eq]
  have z := face_unit c (mail_wp f) (h.trans u)
  exact mail_budget z (hb.trans u) (by decide) (by decide)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face_hw {b B : ℕ} (hb : b ≤ book₂ f) (hB : B ≤ c.S) :
    hardware (spool f) b B ≤ f.w * c.S ^ 1303 := by
  have hl : Nat.clog 2 (spool f + b) ≤ c.S ^ 2 := by
    have h := face_spool f
    exact Nat.clog_le_of_le_pow
      ((show spool f + b ≤ 2 * book₂ f + 1 by omega).trans
        ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Scale.expLe (ctrl_book_log f))))
  unfold hardware
  rw [shield_eq]
  refine (Nat.mul_le_mul (Nat.mul_le_mul hB (face_small f hb))
    (Nat.pow_le_pow_left (face_add c hl) 100)).trans ?_
  rw [← pow_mul, ← mul_assoc, mul_comm c.S f.w, mul_assoc f.w, ← pow_succ', mul_assoc f.w,
    ← pow_add]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face_sign {k : ℕ} (hk : k ≤ f.w * c.S ^ 1303) :
    signetCost g.market (spool f) k ≤ f.w * c.S ^ 1305 := by
  have hS := mail_large c
  have hh : 2 ^ 20 ≤ c.S := by
    obtain ⟨ak,am,a0,ar,ad,aS,_⟩ := c.levels
    omega
  have h1 := face_add c g.ctrl_edges
  have h2 : 1 + spool f ≤ f.w * c.S ^ 1001 := by
    apply face_unit c (mail_wp f)
    simpa only [book₂, shield_eq] using face_spool f
  have h3 := face_add c (show Nat.clog 2 (spool f) ≤ c.S ^ 2 from
    Nat.clog_le_of_le_pow ((Nat.le_succ _).trans
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Scale.expLe (spool_log f)))))
  have u := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  rw [mul_comm (c.S ^ (4+1)), mul_assoc f.w, ← pow_add, mul_assoc f.w, ← pow_add] at u
  have v := mail_budget hk u (l := 1304) (by decide) (by decide)
  refine (Nat.mul_le_mul hh v).trans ?_
  rw [mul_comm, mul_assoc, ← pow_succ]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face_select_fee {n : ℕ} (h : n ≤ 2) :
    c.S ^ shield 10000 + Nat.card g.Color * (f.w * c.S ^ 2000 + 2 * width g.Color + 4 * n) ≤
      f.w * c.S ^ shield 30000 := by
  have hS := mail_large c
  have pos := mail_wp f
  have h₁ : 2 * width g.Color ≤ f.w * c.S ^ 5 :=
    Nat.mul_le_mul (c.bit_bound.trans (w_lower f)) g.ctrl_color_width
  have h₂ : 4 * n ≤ f.w * c.S ^ 1 := by
    rw [pow_one]
    exact (show 4 * n ≤ c.S by omega).trans (Nat.le_mul_of_pos_left _ pos)
  have p := mail_budget (mail_budget (B := f.w) (m := 2000) le_rfl h₁
    (l := 2001) (by decide) (by decide)) h₂ (l := 2002) (by decide) (by decide)
  have u := Nat.mul_le_mul (g.colors.trans (r0_S c)) p
  rw [mul_comm c.S (f.w * _), mul_assoc f.w, ← pow_succ] at u
  exact mail_budget (Nat.le_mul_of_pos_left _ pos) u
    (by rw [shield_eq, shield_eq]; decide) (by rw [shield_eq]; decide)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face_flag_fee : f.b * (f.w * c.S ^ shield 30000) + f.b ≤ f.hop * c.S ^ shield 100000 := by
  rw [Focus.hop, ← mul_assoc]
  have h : f.b ≤ f.b * f.w * c.S ^ 0 := by
    rw [pow_zero,mul_one]; exact Nat.le_mul_of_pos_right _ (mail_wp f)
  exact mail_budget le_rfl h (by rw [shield_eq,shield_eq]; decide) (by rw [shield_eq]; decide)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

end
