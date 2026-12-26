import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.GridView

/- The grid cost of guessing and testing every path. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

variable {c : Scale}

lemma Level.mass_cost (l : Level c) : l.mass ≤ l.cost := by
  rw [l.mass_pow, l.cost_pow]
  apply expLe
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold Level.massLog Level.costLog
  omega

lemma margin (s : Stage c) : c.k * ((s.Q + 2) * s.src.B) ≤ s.src.mass := by
  have b : s.Q + 2 ≤ 2 ^ (s.portsBits + 2) := by
    have a := s.Q_pos
    rw [s.ports_pow] at *
    rw [pow_add]
    omega
  have hk : c.k ≤ 2 ^ c.R0 := by
    obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
    exact (show c.k ≤ c.R0 by omega).trans Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul hk (Nat.mul_le_mul_right _ b)).trans ?_
  rw [s.src.B_pow, ← pow_add, ← pow_add, s.src.mass_pow]
  apply expLe
  have := s.factor_log
  have := c.levels.r0
  have := c.levels.m
  unfold Level.massLog Level.volLog Stage.portsBits
  omega

namespace Splice

variable (s : Stage c)

lemma widthBundle : width s.Bundle = s.src.B := by
  unfold Stage.Bundle
  rw [width_fun, width_bool, mul_one]
  exact mark_card s

lemma widthTrail : width (Trail s) = (s.Q + 2) * s.src.B := by
  unfold Trail
  rw [width_prod, width_fun (Fin (s.Q + 1)) s.Bundle, Nat.card_fin, widthBundle]
  ring

lemma cardLine : Nat.card (Line s) = s.cells * c.k := by
  rw [Line, Nat.card_prod, s.card_pos, Nat.card_fin]

lemma widthHidden : width (Hidden s) ≤ s.cells * s.src.mass := by
  unfold Hidden
  rw [width_fun, widthTrail, cardLine, mul_assoc]
  exact Nat.mul_le_mul_left _ (margin s)

lemma volumeLine : Nat.card (Line s) * s.src.B ≤ s.cells * s.src.cost := by
  have h := widthHidden s
  unfold Hidden at h
  rw [width_fun, widthTrail] at h
  refine le_trans ?_ (h.trans (Nat.mul_le_mul_left s.cells s.src.mass_cost))
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))

lemma grid_budget (n : ℕ) (h : n ≤ s.cellMass) :
    width (Hidden s) + Nat.card s.Pos * n ≤ s.gridMass := by
  rw [s.card_pos, Stage.gridMass, shield_eq, mul_assoc]
  refine (Nat.add_le_add (widthHidden s) (Nat.mul_le_mul_left _ h)).trans ?_
  rw [Stage.cellMass, mul_left_comm s.cells]
  omega

lemma totalCost :
    Nat.card (Line s) * (4 * s.src.B + 20) + 4 * (Finset.univ : Finset (Line s)).card +
      Nat.card s.Pos * s.cellCost + 2 ^ 32 * (1 + Nat.card s.Pos) ≤ s.gridCost := by
  have b := volumeLine s
  have a := Nat.le_mul_of_pos_right (Nat.card (Line s)) s.src.B_pos
  have e := s.src.vol_pos.trans_le s.src.cost_min
  have d := Nat.le_mul_of_pos_right s.cells e
  have := s.cells_pos
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, s.card_pos, Stage.cellCost,
    Stage.gridCost, shield_eq, mul_add, mul_left_comm (Nat.card (Line s)) 4,
    mul_left_comm s.cells, mul_assoc (2 ^ 60)]
  omega

end Splice

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
