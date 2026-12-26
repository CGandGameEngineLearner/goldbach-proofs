import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Cell

/- Logarithmic sizes and available space per box on the short-call layer. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

variable {c : Scale}

lemma logBank (α : Type) [Bus α] [Finite (Bus.Pin α)] :
    Nat.clog 2 (Nat.card α) ≤ width α :=
  Nat.clog_le_of_le_pow (Bus.card α)

lemma logSucc (n : ℕ) : Nat.clog 2 (n + 1) ≤ Nat.clog 2 n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have := Nat.le_pow_clog (by decide : 1 < 2) n
  have : 0 < (2 : ℕ) ^ Nat.clog 2 n := by positivity
  omega

lemma logProd (m n : ℕ) :
    Nat.clog 2 (m * n) ≤ Nat.clog 2 m + Nat.clog 2 n := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

lemma scoreWidth (m p : ℕ) : width (Score m p) ≤ 7 + 5 * Nat.clog 2 m + Nat.clog 2 p := by
  change width (Signed m × Fin (p + 1) × (Bool → Bool → Fin (m + 1))) ≤ _
  rw [width_prod, widthSigned, width_prod, width_fun, width_fun, width_fin, width_fin,
    show Nat.card Bool = 2 by simp]
  have a := logSucc (2 * m)
  have b := logProd 2 m
  rw [show Nat.clog 2 2 = 1 by decide] at b
  have := logSucc m
  have := logSucc p
  omega

lemma page_size (c : Scale) : c.P / c.q / c.T * c.T * c.q = c.P := by
  have h : c.qLog + c.dT ≤ c.boxLog := by
    obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
    unfold qLog boxLog
    omega
  rw [c.box_pow, c.q_pow, c.T_eq, expDiv (by omega), expDiv (by omega),
    ← pow_add, ← pow_add, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]

lemma Level.mark_size (l : Level c) :
    Nat.card (l.Time × Fin (c.P / c.q / c.T) × Fin c.T × Fin c.q) = l.B := by
  simp only [Level.Time, Nat.card_prod, Nat.card_fin, Level.B, ← mul_assoc]
  rw [mul_assoc l.t _ c.T, mul_assoc l.t _ c.q, page_size]

lemma Level.vlog (l : Level c) : l.volLog ≤ 2 * c.h := by
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := l.bands
  unfold Level.volLog Level.bLog boxLog
  omega

lemma Level.room_for_logs (l : Level c) : 2 ^ 240 * c.h ^ 3 ≤ l.hop := by
  rw [c.h_pow, ← pow_mul, ← pow_add, l.hop_pow]
  apply expLe
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  have b := l.d_strong
  rw [shield_eq] at b
  unfold Level.hopLog
  omega

lemma Level.hlog (l : Level c) : l.hopLog ≤ 2 * c.h := l.hop_le.trans l.vlog

lemma h_large (c : Scale) : 1000000000 ≤ c.h := by
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma k_small (c : Scale) : c.k ≤ c.h := by
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma r0_small (c : Scale) : c.r0 ≤ c.h := by
  rw [c.r0_eq, c.h_pow]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  exact expLe (by omega)

namespace Stage

variable (s : Stage c)

lemma count_slot : 0 < Nat.card s.Slot := by
  have a := s.short_volume
  have b : 0 < radixExtra * s.src.volume := Nat.mul_pos (by unfold radixExtra; positivity) s.src.vol_pos
  rw [← a] at b
  exact Nat.pos_of_mul_pos_right b

lemma slot_log : Nat.clog 2 (Nat.card s.Slot) ≤ 3 * c.h := by
  apply Nat.clog_le_of_le_pow
  refine (Nat.le_mul_of_pos_right _ s.dst.hop_pos).trans ?_
  rw [s.short_volume, radixExtra, shield_eq, s.src.vol_pow, ← pow_add]
  have := s.src.vlog
  have := h_large c
  exact expLe (by omega)

lemma slot_space : Nat.card s.Slot * (2 ^ 220 * c.h ^ 3) ≤ s.src.volume := by
  have a := Nat.mul_le_mul_left (Nat.card s.Slot) s.dst.room_for_logs
  rw [s.short_volume, radixExtra, shield_eq] at a
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2 ^ 20)
  rw [mul_left_comm, ← mul_assoc (2 ^ 20), ← pow_add]
  exact a

lemma box_log : Nat.clog 2 (boxScore s.focus) ≤ 3 * c.h := by
  rw [boxScore, s.focus_hop, s.dst.hop_pow, c.s_eq, ← pow_add, Nat.clog_pow _ _ (by decide : 1 < 2)]
  have := s.dst.hlog
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma ports_log : Nat.clog 2 (slots c) ≤ c.h := by
  rw [slots_pow, Nat.clog_pow _ _ (by decide : 1 < 2)]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma width_box : width (BoxScore s.focus) ≤ 32 * c.h := by
  refine (scoreWidth _ _).trans ?_
  have := s.box_log
  have := ports_log (c := c)
  have := h_large c
  omega

lemma width_cell : width s.CellScore ≤ 64 * c.h := by
  refine (scoreWidth _ _).trans ?_
  have := s.box_log
  have := ports_log (c := c)
  have := s.slot_log
  have := h_large c
  have := logProd (Nat.card s.Slot) (boxScore s.focus)
  have := logProd (Nat.card s.Slot) (slots c)
  unfold Stage.cellM Stage.cellP
  omega

end Stage

lemma contact_norm {c : Scale} (l : Layout c) (t : TipV3 c.k) :
    ‖l.contact t‖ = l.M := by
  rw [Layout.contact, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rcases t with ⟨b, j⟩
  cases b <;> simp [poleV3]

lemma mark_card (s : Stage c) : Nat.card s.Mark = s.src.B := s.src.mark_size

lemma pow3_dominates (n : ℕ) : n ≤ n ^ 3 :=
  Nat.le_self_pow (by decide) _

namespace Stage

variable (s : Stage c)

lemma slot_light : Nat.card s.Slot * (2 ^ 100 * c.h) ≤ s.src.volume := by
  refine le_trans ?_ s.slot_space
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (expLe (by decide)) (pow3_dominates _))

lemma slot_base : Nat.card s.Slot * c.h ≤ s.src.volume :=
  (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2 ^ 100))).trans
    s.slot_light

lemma small_logs : 2 ^ 100 * (Nat.card s.Slot * c.h) ≤ s.src.volume := by
  rw [mul_left_comm]
  exact s.slot_light

lemma score_space : Nat.card s.Slot * width (BoxScore s.focus) ≤ s.src.volume := by
  refine (Nat.mul_le_mul_left _ s.width_box).trans ?_
  rw [mul_left_comm]
  have := s.small_logs
  omega

lemma box_guesses : Nat.card s.Slot * boxGuess s.focus ≤ s.src.mass := by
  rw [boxGuess, s.focus_hop, ← mul_assoc, s.short_volume, radixExtra, shield_eq,
    c.r0_eq, shield_eq, s.src.vol_pow, ← pow_mul, ← pow_add, ← pow_add, s.src.mass_pow]
  have := c.levels.m
  have := c.levels.r0
  unfold Level.massLog
  exact expLe (by omega)

lemma box_cost : Nat.card s.Slot * boxCost s.focus ≤ s.src.cost := by
  rw [boxCost, s.focus_hop, ← mul_assoc, s.short_volume, radixExtra, shield_eq,
    c.s_eq, s.src.vol_pow, ← pow_mul, ← pow_add, ← pow_add, s.src.cost_pow]
  have := c.bit_bound
  unfold Level.costLog
  exact expLe (by omega)

lemma mix_cost :
    8 * c.k * s.layout.M * width (BoxScore s.focus) ≤ 128 * s.dst.hop := by
  have a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (k_small c))
    (s.layout.M_le.trans (r0_small c))) s.width_box
  refine a.trans ?_
  rw [show 8 * c.h * c.h * (32 * c.h) = 256 * c.h ^ 3 by ring]
  have := s.dst.room_for_logs
  omega

def agCost := 2 ^ shield 80 * (1 + Nat.card s.Slot) *
  (1 + Nat.clog 2 (Nat.card s.Slot) + Nat.clog 2 (boxScore s.focus) + Nat.clog 2 (slots c))

lemma ag_cost : s.agCost ≤ s.src.volume := by
  have b := s.box_log
  have g := ports_log (c := c)
  have u := s.slot_log
  have := h_large c
  have := s.count_slot
  rw [agCost, shield_eq, mul_assoc]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (show 1 + Nat.card s.Slot ≤ 2 * Nat.card s.Slot by omega)
    (show 1 + Nat.clog 2 (Nat.card s.Slot) + Nat.clog 2 (boxScore s.focus) +
      Nat.clog 2 (slots c) ≤ 8 * c.h by omega))).trans ?_
  rw [show 2 * Nat.card s.Slot * (8 * c.h) = 16 * (Nat.card s.Slot * c.h) by ring]
  have := s.small_logs
  omega

lemma own_space : c.h ≤ s.src.volume ∧ Nat.card s.Slot ≤ s.src.volume := by
  exact ⟨(Nat.le_mul_of_pos_left _ s.count_slot).trans s.slot_base,
    (Nat.le_mul_of_pos_right _ c.h_pos).trans s.slot_base⟩

end Stage

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
