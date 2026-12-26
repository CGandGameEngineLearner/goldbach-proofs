import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Coeff

/- Quantitative storage estimates for the two stages. -/
noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Scale
open scoped Classical
variable {c : Scale} (g : Data c) (f : Focus c)

lemma edge_bound : Nat.card g.Edge ≤ c.r0 ^ 5 := by
  have h := r0_large c
  have hp : 0 < c.r0 := by omega
  have hm := g.P_m.trans g.P_upper
  have hs := g.P_site.trans g.P_upper
  have hk := g.P_k.trans g.P_upper
  simp only [Base.Edge, Base.Path, Base.Move, Base.Row, Base.Track, Base.Rung, Dir,
    Nat.card_sum, Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by
      rw [Nat.card_eq_fintype_card, Fintype.card_bool]]
  calc
    _ ≤ (c.r0 + 1) * (c.r0 * c.r0) + 2 * (c.r0 * c.r0) + 2 * c.r0 := by gcongr
    _ = c.r0 ^ 3 + 3 * c.r0 ^ 2 + 2 * c.r0 := by ring
    _ ≤ c.r0 * c.r0 ^ 3 := by
      have h2 := Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)
      have h3 := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) c.r0
      have h4 := Nat.mul_le_mul_right (c.r0 ^ 3) h
      omega
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right hp (by decide)

lemma book_log {b : ℕ} (hb : b ≤ book₂ f) : Nat.clog 2 (2*b+1) ≤ c.S ^ 2 := by
  have hd := f.d_top
  rw [f.binary, c.h_pow] at hd
  have hd' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd
  apply Nat.clog_le_of_le_pow
  apply Nat.succ_le_of_lt
  refine (Nat.mul_le_mul_left 2 hb).trans_lt ?_
  rw [book₂, f.w_eq, f.binary, c.s_eq, shield_eq, shield_eq, ← pow_mul,
    ← pow_add, c.S_eq, ← pow_mul, ← pow_add, ← pow_succ']
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  rw [← c.S_eq]
  have hj := c.levels.j
  rw [c.dJ_eq] at hj
  obtain ⟨ak, am, a0, ar, ad, aS, ap, _⟩ := c.levels
  omega

lemma key_width {b : ℕ} (hb : b ≤ book₂ f) : width (Key g.Edge (spool f) b) ≤ c.S ^ 30 := by
  change width ((g.Edge → Fin (spool f + 1)) × Signed b × Fin (b + 1) × Fin (b + 1)) ≤ _
  rw [width_prod, width_prod, width_prod, width_fun, width_fin, widthSigned, width_fin]
  have he := g.edge_bound.trans (Nat.pow_le_pow_left (r0_S c) 5)
  have hlog := book_log f hb
  have hl : Nat.clog 2 (b+1) ≤ c.S^2 :=
    (Nat.clog_mono_right 2 (show b+1 ≤ 2*b+1 by omega)).trans hlog
  have hv := Nat.mul_le_mul he (spool_log f)
  rw [← pow_add, show (5:ℕ) + 2 = 7 by decide] at hv
  have hS : 1024 ≤ c.S := (r0_large c).trans (r0_S c)
  have hp : 0 < c.S := by omega
  have h27 := Nat.pow_le_pow_right hp (by decide : 2 ≤ 7)
  have ha := Nat.mul_le_mul_right (c.S ^ 7) hS
  apply le_trans (b := c.S * c.S ^ 7) (by omega)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hp (by decide)

lemma width_book₁ : width (g.Book₁ f) ≤ f.b * c.S ^ 30 := by
  unfold Book₁ Slot
  rw [width_fun, Nat.card_fin]
  exact Nat.mul_le_mul_left _ (g.key_width f (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (r_S c) _)))

lemma width_book₂ : width (g.Book₂ f) ≤ f.b * c.S ^ 30 := by
  unfold Book₂ Slot
  rw [width_fun, Nat.card_fin]
  exact Nat.mul_le_mul_left _ (g.key_width f le_rfl)

lemma width_rolls : width (g.Rolls f) ≤ f.hop * c.r0 ^ 1100 := by
  unfold Rolls Board Stack Slot
  rw [width_fun, width_fun, width_fun, width_bits, Nat.card_fin,
    show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]
  have h : 2 ≤ c.r0 := le_trans (by decide) (r0_large c)
  have hp : 0 < c.r0 := by omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul g.edge_bound (Nat.mul_le_mul_right _ h))).trans ?_
  rw [spool, shield_eq]
  calc
    _ = f.hop * c.r0 ^ (5 + 1 + 1000) := by
      rw [pow_add c.r0 (5+1) 1000, pow_succ c.r0 5, Focus.hop]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
