import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Courier
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Pins

/- Adapted from openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Control.lean.
   Ported to the Goldbach interfaces with direct circuits and explicit estimates. -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Radix Mail
open scoped Classical

variable {c : Scale} (g : Data c) (f : Focus c)

abbrev Info := Slot f × g.K₁ f × g.K₂ f

abbrev Passport := Slot f → g.Rung → g.Info f

abbrev Hist := Slot f → g.Row → g.Info f

lemma ctrl_s_bound (c : Scale) {n : ℕ} (hn : n ≤ 100000000) : c.S ^ n ≤ c.s := by
  rw [c.s_eq, c.S_eq, ← pow_mul]
  apply Scale.expLe
  refine (Nat.mul_le_mul_left _ hn).trans ?_
  rw [← c.S_eq]
  have := c.levels.s
  omega

lemma ctrl_base : g.P ≤ c.S := g.P_upper.trans (r0_S c)

lemma ctrl_edges : Nat.card g.Edge ≤ c.S ^ 4 := by
  have hs := g.P_site.trans g.ctrl_base
  have hm := g.P_m.trans g.ctrl_base
  have hk := g.P_k.trans g.ctrl_base
  have big := mail_large c
  simp only [Base.Edge, Base.Path, Base.Move, Base.Row, Base.Track, Base.Rung, Dir,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_bool] at *
  calc
    _ ≤ (c.S + 1) * (c.S * c.S) + 2 * (c.S * c.S) + 2 * c.S := by gcongr
    _ ≤ 6 * c.S ^ 3 := by
      have pos : 0 < c.S := by omega
      have a := Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)
      have b := Nat.le_self_pow (by decide : 3 ≠ 0) c.S
      nlinarith only [a, b]
    _ ≤ _ := by rw [pow_succ' c.S 3]; exact Nat.mul_le_mul_right _ (by omega)

lemma ctrl_book_log : Nat.clog 2 (2 * book₂ f + 1) ≤ c.S ^ 2 := by
  have hd := f.d_top
  rw [f.binary, c.h_pow] at hd
  have hd' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd
  have b : book₂ f = 2 ^ (f.bits + c.S * 104 + c.dS * 1000) := by
    rw [book₂, f.w_eq, f.binary, c.s_eq, shield_eq, shield_eq, ← pow_mul,
      ← pow_add, pow_add _ _ (c.dS * 1000), pow_mul _ c.dS, ← c.S_eq]
  apply Nat.clog_le_of_le_pow
  rw [b, ← pow_succ']
  apply Nat.succ_le_of_lt
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have hj := c.levels.j
  rw [c.dJ_eq] at hj
  obtain ⟨ak, am, a0, ar, ad, aS, ap, _⟩ := c.levels
  omega

lemma ctrl_key {b : ℕ} (hb : b ≤ book₂ f) :
    width (Key g.Edge (spool f) b) ≤ c.S ^ 7 := by
  change width ((g.Edge → Fin (spool f + 1)) × Signed b × Fin (b + 1) × Fin (b + 1)) ≤ _
  rw [width_prod, width_prod, width_prod, width_fun, widthSigned, width_fin, width_fin]
  have hlog {n : ℕ} (hn : n ≤ 2 * book₂ f + 1) : Nat.clog 2 n ≤ c.S ^ 2 :=
    Nat.clog_le_of_le_pow (hn.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Scale.expLe (ctrl_book_log f))))
  have h1 := hlog (n := b+1) (by omega)
  have h2 := hlog (n := 2*b+1) (by omega)
  have h3 := Nat.mul_le_mul g.ctrl_edges (spool_log f)
  have hS := mail_large c
  have h4 := Nat.pow_le_pow_right (by omega : 0 < c.S) (by decide : 2 ≤ 6)
  rw [← pow_add, show 4 + 2 = 6 by decide] at h3
  have h5 := Nat.mul_le_mul_left (c.S ^ 6) (by omega : 4 ≤ c.S)
  rw [pow_succ c.S 6]
  omega

lemma message_width : width (g.Rung → g.Info f) ≤ f.w := by
  rw [width_fun]
  have h1 : width (g.K₁ f) ≤ c.S ^ 7 :=
    g.ctrl_key f (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (r_S c) _))
  have h2 : width (g.K₂ f) ≤ c.S ^ 7 := g.ctrl_key f le_rfl
  have hs : width (Slot f) = f.d := by
    change width (Fin f.b) = f.d
    rw [width_fin, f.b_eq, Nat.clog_pow _ _ (by decide : 1 < 2)]
  have hsum : c.S ^ 7 * 2 ≤ f.d :=
    (Nat.mul_le_mul_left _ c.bit_bound).trans
      ((pow_succ c.S 7).symm.le.trans ((ctrl_s_bound c (by decide)).trans f.d_low))
  have hr : Nat.card g.Rung ≤ c.S := by
    rw [Base.Rung, Nat.card_fin]
    exact g.P_m.trans g.ctrl_base
  refine (Nat.mul_le_mul hr ?_).trans (mail_w f)
  change width (Slot f × g.K₁ f × g.K₂ f) ≤ _
  rw [width_prod, width_prod, hs]
  omega

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

end
