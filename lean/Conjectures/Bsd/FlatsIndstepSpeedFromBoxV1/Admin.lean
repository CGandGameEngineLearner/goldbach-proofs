import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.GridProof

/- Size estimates and threshold circuits for public ticket processing. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

variable {c : Scale}

lemma tallT (c : Scale) : 2 ^ 200 * c.h ≤ c.T := by
  rw [c.h_pow, ← pow_add, c.T_eq]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  exact expLe (by omega)

lemma hugeT (c : Scale) : 2 ^ 200 ≤ c.T :=
  (Nat.le_mul_of_pos_right _ c.h_pos).trans (tallT c)

lemma T_ge_h (c : Scale) : c.h ≤ c.T :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2 : ℕ) ^ 200)).trans (tallT c)

lemma Tpow (c : Scale) {a b : ℕ} (h : a ≤ b) : c.T ^ a ≤ c.T ^ b :=
  Nat.pow_le_pow_right c.t_pos h

lemma Tdouble (c : Scale) {a b : ℕ} (h : a < b) : 2 ^ 200 * c.T ^ a ≤ c.T ^ b := by
  refine (Nat.mul_le_mul_right _ (hugeT c)).trans ?_
  rw [mul_comm, ← pow_succ]
  exact Tpow c h

lemma Tsum (c : Scale) {x y a b d : ℕ} (hx : x ≤ c.T ^ a) (hy : y ≤ c.T ^ b)
    (ha : a < d) (hb : b < d) : x + y ≤ c.T ^ d := by
  have h := Tdouble c (max_lt ha hb)
  have u := hx.trans (Tpow c (le_max_left a b))
  have v := hy.trans (Tpow c (le_max_right a b))
  omega

lemma Level.count_upper (l : Level c) : l.count ≤ c.T := Nat.div_le_self ..

lemma Level.bits_big (l : Level c) : c.T ^ 100 ≤ l.bits := by
  rw [Level.bits, shield_eq]
  exact Nat.le_mul_of_pos_right _ l.G_pos

lemma Level.bits_small (l : Level c) : l.bits ≤ l.U := by
  rw [l.bits_pow, l.U_pow]
  apply expLe
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold Level.bitsLog Level.uLog eLog boxLog
  omega

lemma Level.cap_big (l : Level c) : l.U ≤ l.cap :=
  Nat.le_mul_of_pos_left _ (pow_pos (by rw [c.r0_eq]; positivity) _)

lemma Level.u_pos (l : Level c) : 0 < l.cap := l.U_pos.trans_le l.cap_big

lemma Level.log_cap (l : Level c) : Nat.clog 2 l.cap ≤ 2 * c.h := by
  rw [l.cap_pow, Nat.clog_pow _ _ (by decide : 1 < 2)]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := l.bands
  unfold Level.uLog eLog boxLog
  omega

namespace Stage
variable (s : Stage c)

lemma grid_card : Nat.card s.Grid * Nat.card s.Pos = s.src.count := by
  rw [s.card_pos, Grid, Nat.card_fin, grids]
  apply Nat.eq_of_mul_eq_mul_right s.src.t_pos
  rw [s.src.count_full]
  calc
    _ = s.dst.count * (fanout c * s.cells * s.src.t) := by ring
    _ = _ := by rw [← s.merger, s.dst.count_full]

lemma grid_le : Nat.card s.Grid ≤ c.T := by
  have p : 0 < Nat.card s.Pos := by rw [s.card_pos]; exact s.cells_pos
  exact (Nat.le_mul_of_pos_right _ p).trans (s.grid_card.le.trans s.src.count_upper)

lemma grid_pos : 0 < Nat.card s.Grid := by
  have h := s.src.count_pos
  rw [← s.grid_card] at h
  exact Nat.pos_of_mul_pos_right h

lemma pos_le : Nat.card s.Pos ≤ c.T := s.card_pos.le.trans s.cells_le

lemma cap_up : s.dst.cap = 2 ^ 100 * s.src.cap := by
  rw [s.dst.cap_pow, s.src.cap_pow, ← pow_add, Level.uLog, Level.uLog, s.growth_log]
  congr 1
  omega

lemma bits_up : s.dst.bits = 2 ^ 100 * s.src.bits := by
  rw [s.dst.bits_pow, s.src.bits_pow, ← pow_add, Level.bitsLog, Level.bitsLog, s.growth_log]
  congr 1
  omega

lemma admin_up : s.dst.admin = 2 ^ 100 * s.src.admin := by
  rw [s.dst.admin_pow, s.src.admin_pow, ← pow_add, Level.adminLog, Level.adminLog, s.growth_log]
  congr 1
  omega

lemma cell_exp_log : Nat.clog 2 s.cellM ≤ 6 * c.h := by
  apply (logProd _ _).trans
  have := s.box_log
  have := s.slot_log
  omega

lemma cell_room_log : Nat.clog 2 s.cellP ≤ 4 * c.h := by
  apply (logProd _ _).trans
  have := ports_log (c := c)
  have := s.slot_log
  omega

lemma grid_log : Nat.clog 2 (Nat.card s.Grid) ≤ c.h := by
  have h := s.grid_le
  rw [c.T_eq] at h
  have := c.levels.big
  exact (Nat.clog_le_of_le_pow h).trans (by omega)

lemma pos_log : Nat.clog 2 (Nat.card s.Pos) ≤ c.h := by
  rw [s.card_pos, s.cells_pow, Nat.clog_pow _ _ (by decide : 1 < 2)]
  have := s.cells_log
  have := c.levels.big
  omega

lemma grid_exp_log : Nat.clog 2 (Nat.card s.Pos * s.cellM) ≤ 7 * c.h := by
  apply (logProd _ _).trans
  have := s.pos_log
  have := s.cell_exp_log
  omega

lemma grid_room_log : Nat.clog 2 (Nat.card s.Pos * s.cellP) ≤ 5 * c.h := by
  apply (logProd _ _).trans
  have := s.pos_log
  have := s.cell_room_log
  omega

end Stage

lemma leConstant {n : ℕ} (k : ℕ) :
    Gates (fun i : Fin (n + 1) => i.val ≤ k) (8 * Nat.clog 2 (n + 1) + 1) := by
  by_cases h : k ≤ n
  · let j : Fin (n + 1) := ⟨k, h.trans_lt (Nat.lt_succ_self n)⟩
    exact (((Cost.own _).pair (Cost.const _ j)).map (RadixWire.Gates.fin_le _)).le (by omega)
  · refine ((Cost.const _ True).congr ?_).le (Nat.zero_le _)
    intro x
    exact propext (iff_of_true trivial (x.is_le.trans (le_of_not_ge h)))

lemma geConstant {n : ℕ} (k : ℕ) :
    Gates (fun i : Fin (n + 1) => k ≤ i.val) (8 * Nat.clog 2 (n + 1) + 1) := by
  by_cases h : k ≤ n
  · let j : Fin (n + 1) := ⟨k, h.trans_lt (Nat.lt_succ_self n)⟩
    exact (((Cost.const _ j).pair (Cost.own _)).map (RadixWire.Gates.fin_le _)).le (by omega)
  · refine ((Cost.const _ False).congr ?_).le (Nat.zero_le _)
    intro x
    exact propext (iff_of_false id (fun a => h (a.trans x.is_le)))

lemma signedClip {m : ℕ} (k : ℕ) :
    Gates (fun x : Signed m => x.val.natAbs ≤ k)
      (16 * Nat.clog 2 (2 * m + 1) + 3) := by
  have z : Cost (.own (Signed m)) (Signed.equiv m) 0 := Cost.own _
  have a := z.map (leConstant (m + k))
  have b := z.map (geConstant (m - k))
  refine ((a.andProp b).congr ?_).le (by omega)
  intro x
  apply propext
  simp only [Signed.equiv, Equiv.coe_fn_mk]
  have := x.bound
  omega

lemma aggregation_cost (I : Type) [Fintype I] {m p : ℕ}
    (hi : Nat.card I ≤ c.T) (hj : Nat.clog 2 (Nat.card I) ≤ c.h)
    (hm : Nat.clog 2 m ≤ 10 * c.h) (hp : Nat.clog 2 p ≤ 10 * c.h) :
    Gates (aggregate (m := m) (p := p) (I := I)) (c.T ^ 2) := by
  refine (aggregate_gates (m := m) (p := p) (I := I)).le ?_
  have a := h_large c
  have := c.t_pos
  rw [shield_eq, mul_assoc, sq]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (show 1 + Nat.card I ≤ 2 * c.T by omega)
    (show 1 + Nat.clog 2 (Nat.card I) + Nat.clog 2 m + Nat.clog 2 p ≤ 32 * c.h by omega))).trans ?_
  rw [show 2 ^ 80 * (2 * c.T * (32 * c.h)) = c.T * (2 ^ 86 * c.h) by ring]
  apply Nat.mul_le_mul_left
  have := tallT c
  omega

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
