import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Routing

/- Room for a parallel set of grid computations and one output compaction. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire


open Radix
variable {c : Scale}

namespace Stage

variable (s : Stage c)

abbrev OutputWire := Row c × s.GridWire

lemma volume_eq : s.dst.volume = 2 ^ 100 * (fanout c * s.cells * s.src.volume) := by
  unfold Level.volume Level.B
  rw [s.growth, shield_eq, s.merger]
  ring

lemma mass_eq : s.dst.mass = 2 ^ 100 * (fanout c * s.cells * s.src.mass) := by
  rw [Level.mass, Level.mass, s.volume_eq, mul_assoc, mul_assoc]

lemma cost_eq : s.dst.cost = 2 ^ 100 * (fanout c * s.cells * s.src.cost) := by
  rw [Level.cost, Level.cost, s.volume_eq, mul_assoc, mul_assoc]

lemma wire_count :
    Nat.card s.OutputWire = fanout c * s.cells * (Nat.card s.Slot * slots c) := by
  rw [OutputWire, GridWire, Wire, Row, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_fin, Nat.card_fin, s.card_pos, mul_assoc]

lemma wire_pos : 0 < Nat.card s.OutputWire := by
  rw [s.wire_count, slots_pow]
  exact Nat.mul_pos (Nat.mul_pos (fanout_pos c) s.cells_pos)
    (Nat.mul_pos s.count_slot (by positivity))

lemma wire_log : Nat.clog 2 (Nat.card s.OutputWire) ≤ 6 * c.h := by
  rw [s.wire_count]
  have x := logProd (fanout c * s.cells) (Nat.card s.Slot * slots c)
  have y := logProd (fanout c) s.cells
  have z := logProd (Nat.card s.Slot) (slots c)
  have p : Nat.clog 2 (fanout c) ≤ c.h := by
    rw [fanout_pow, Nat.clog_pow _ _ (by decide : 1 < 2)]
    obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
    omega
  have q : Nat.clog 2 s.cells ≤ c.h := by rw [← s.card_pos]; exact s.pos_log
  have := s.slot_log
  have := ports_log (c := c)
  omega

lemma compact_term :
    1 + width (Query s.focus.b s.focus.w) + Nat.clog 2 (Nat.card s.OutputWire) ≤
      16 * s.dst.hop := by
  rw [s.focus_b, s.focus_w]
  change 1 + width (Option (Call s.dst.n s.dst.w)) + _ ≤ _
  rw [widthOption]
  have := s.dst.width_le
  have := s.wire_log
  have := s.dst.hop_pos
  have := s.dst.room_for_logs
  have := pow3_dominates c.h
  omega

lemma wire_volume :
    Nat.card s.OutputWire * s.dst.hop =
    (fanout c * s.cells) * (slots c * (radixExtra * s.src.volume)) := by
  rw [s.wire_count, ← s.short_volume]
  ac_rfl

lemma extra_bits :
    2 ^ (32 + shield 1000100 + 1 + 4) * (slots c * (radixExtra * s.src.volume)) ≤
      s.src.cost := by
  rw [slots_pow, radixExtra, s.src.vol_pow, ← pow_add, ← pow_add, ← pow_add, s.src.cost_pow]
  apply expLe
  unfold Level.costLog
  rw [shield_eq, shield_eq]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma compact_fits :
    2 ^ 32 * compactCost s.OutputWire (Query s.focus.b s.focus.w) ≤
      fanout c * s.cells * s.src.cost := by
  have h : 1 + Nat.card s.OutputWire ≤ 2 * Nat.card s.OutputWire := by
    have := s.wire_pos
    omega
  refine (Nat.mul_le_mul_left (2 ^ 32) (Nat.mul_le_mul
    (Nat.mul_le_mul_left (2 ^ shield 1000100) h) s.compact_term)).trans ?_
  rw [show 2 ^ 32 * (2 ^ shield 1000100 * (2 * Nat.card s.OutputWire) * (16 * s.dst.hop)) =
      2 ^ (32 + shield 1000100 + 1 + 4) * (Nat.card s.OutputWire * s.dst.hop) from by
        rw [pow_add, pow_add, pow_add, pow_one, show (2 : ℕ) ^ 4 = 16 by decide]
        ac_rfl, s.wire_volume, mul_left_comm]
  exact Nat.mul_le_mul_left _ s.extra_bits

lemma combined_cost :
    0 + Nat.card (Row c) * s.gridCost + 2 ^ 32 * (1 + Nat.card (Row c)) +
      (2 ^ 32 * compactCost s.OutputWire (Query s.focus.b s.focus.w) +
        2 ^ 32 * Nat.clog 2 s.dst.calls) ≤ s.dst.cost := by
  let B := fanout c * s.cells * s.src.cost
  have a : Nat.card (Row c) * s.gridCost = 2 ^ 60 * B := by
    rw [gridCost, shield_eq, Row, Nat.card_fin]
    unfold B
    ring
  have p : 0 < s.src.cost := s.src.vol_pos.trans_le s.src.cost_min
  have r : Nat.card (Row c) ≤ B := by
    rw [Row, Nat.card_fin]
    exact (Nat.le_mul_of_pos_right _ s.cells_pos).trans (Nat.le_mul_of_pos_right _ p)
  have v : c.h ≤ B := by
    exact (s.own_space.1.trans s.src.cost_min).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (fanout_pos c) s.cells_pos))
  have d : Nat.clog 2 s.dst.calls ≤ 2 * c.h := by
    rw [s.dst.calls_pow, Nat.clog_pow _ _ (by decide : 1 < 2)]
    have := s.dst.callLog_eq
    have := s.dst.vlog
    omega
  have t : 2 ^ 32 * compactCost s.OutputWire (Query s.focus.b s.focus.w) ≤ B :=
    s.compact_fits
  have := c.h_pos
  rw [a, s.cost_eq]
  change _ ≤ 2 ^ 100 * B
  omega

end Stage

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
