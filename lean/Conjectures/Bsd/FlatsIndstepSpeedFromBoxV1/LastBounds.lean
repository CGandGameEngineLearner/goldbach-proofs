import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Routing

/- Dyadic job counts, per-lane resources and public widths at the final stage. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire


namespace End

variable {c : Scale} (l : Level c)

abbrev Job := Fin (l.count / c.H)

lemma lanes_log : c.dH ≤ l.countLog := by
  have := l.cntLog_eq
  have := l.bands.t_max
  omega

lemma job_pow : Nat.card (Job l) = 2 ^ (l.countLog - c.dH) := by
  rw [Job, Nat.card_fin, l.count_pow, c.H_eq, expDiv (lanes_log l)]

lemma job_full : c.H * Nat.card (Job l) = l.count := by
  rw [job_pow, c.H_eq, ← pow_add, Nat.add_sub_of_le (lanes_log l), l.count_pow]

lemma job_pos : 0 < Nat.card (Job l) := by rw [job_pow]; positivity

lemma job_le : Nat.card (Job l) ≤ c.T :=
  (Nat.le_mul_of_pos_left _ c.lanes_pos).trans ((job_full l).le.trans l.count_upper)

lemma h_le (c : Scale) : c.H ≤ c.T := by
  rw [c.H_eq, c.T_eq]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  exact expLe (by omega)

lemma job_time : Nat.card (Job l) * l.t = c.T / c.H := by
  rw [← l.count_full, ← job_full, mul_assoc, Nat.mul_div_cancel_left _ c.lanes_pos]

lemma fast_exp (c : Scale) : c.fastExp = 2 ^ (c.eLog + c.S * 300) := by
  rw [fastExp, c.e_pow, c.s_eq, shield_eq, ← pow_mul, ← pow_add]

lemma fast_cost (c : Scale) : c.fastCost = 2 ^ (c.eLog + c.S * 300 - c.dH) := by
  rw [fastCost, fast_exp, c.H_eq, expDiv]
  unfold eLog
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma cap_le : l.cap ≤ c.fastExp := by
  rw [l.cap_pow, fast_exp]
  unfold Level.uLog
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := l.bands
  exact expLe (by omega)

lemma fast_log (c : Scale) : Nat.clog 2 c.fastExp ≤ 2 * c.h := by
  rw [fast_exp, Nat.clog_pow _ _ (by decide : 1 < 2)]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold eLog boxLog
  omega

lemma cheap_mass : 2 ^ 60 * (Nat.card (Job l) * l.mass) ≤ c.fastCost := by
  rw [fast_cost, job_pow, l.mass_pow, ← pow_add, ← pow_add]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := l.bands
  have := l.cntLog_eq
  unfold Level.massLog Level.volLog Level.bLog eLog
  exact expLe (by omega)

lemma cheap_gates : 2 ^ 60 * (Nat.card (Job l) * l.cost) ≤ c.fastCost := by
  rw [fast_cost, job_pow, l.cost_pow, ← pow_add, ← pow_add]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := l.bands
  have := l.cntLog_eq
  unfold Level.costLog Level.volLog Level.bLog eLog
  exact expLe (by omega)

lemma cheap_public (c : Scale) : 2 ^ 60 * c.T ^ 103 ≤ c.fastCost := by
  rw [fast_cost, c.T_eq, ← pow_mul, ← pow_add]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold eLog boxLog
  exact expLe (by omega)

lemma admin_top : l.admin ≤ c.T ^ 1001 := by
  rw [l.admin_pow, c.T_eq, ← pow_mul]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := l.bands
  unfold Level.adminLog
  exact expLe (by omega)

lemma public_large (c : Scale) : c.T ^ 1002 ≤ c.fastPublic := by
  rw [fastPublic, shield_eq]
  exact Tpow c (by decide)

lemma public_stamp {b : ℕ} (hb : b ≤ c.T ^ 103) : width (c.FastInst b) ≤ c.T ^ 106 := by
  have f : width (Signed c.fastExp) ≤ c.T ^ 1 := by
    rw [widthSigned,pow_one]
    exact (signedLog _).trans (by have := fast_log c; have := tallT c; have := c.h_pos; omega)
  have t : width c.Tick ≤ c.T ^ 1 := by
    change width (Fin c.T) ≤ c.T ^ 1
    rw [width_fin, pow_one]
    exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  change width (Signed c.fastExp × (Fin c.H → Bits b) ×
    (Fin c.H → Fin (c.T / c.H) → c.Tick)) ≤ _
  rw [width_prod, width_prod, width_fun, width_bits, width_fun, width_fun,
    Nat.card_fin, Nat.card_fin]
  exact Tsum c f
    (Tsum c (blockScale (h_le c) hb)
      (blockScale (h_le c) (blockScale (Nat.div_le_self _ _) t))
      (by decide : 104 < 105) (by decide)) (by decide) (by decide)

end End

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
