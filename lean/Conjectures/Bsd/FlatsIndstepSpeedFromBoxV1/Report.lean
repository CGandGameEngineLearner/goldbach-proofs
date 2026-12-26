import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Admin

/-
Block assembly, Report.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Report.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Public reports: the expanded index and its filters
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

variable {c : Scale}

namespace Stage

variable (s : Stage c)

/-- Assignment of cells (within grids) to old blocks -/
def cell : s.Grid × s.Pos ≃ s.src.Block :=
  Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, s.grid_card]
    exact (Nat.card_fin _).symm)

/-- One cell score per cell of all grids -/
abbrev Report := s.Grid → s.Descriptor

abbrev Total :=
  Score (Nat.card s.Grid * (Nat.card s.Pos * s.cellM))
    (Nat.card s.Grid * (Nat.card s.Pos * s.cellP))

def total (a : s.Report) : s.Total :=
  aggregate (fun i => aggregate (a i))

/-- New representation index -/
abbrev Index (r : Rep s.src) := r.index.α × s.Report

lemma width_report : width s.Report ≤ c.T ^ 2 := by
  unfold Report Descriptor
  rw [width_fun, width_fun, ← mul_assoc, s.grid_card, sq]
  have a := tallT c
  exact Nat.mul_le_mul s.src.count_upper (s.width_cell.trans (by omega))

lemma index_small (r : Rep s.src) : width (s.Index r) ≤ s.dst.bits := by
  unfold Index
  rw [width_prod, s.bits_up]
  have a := (s.width_report.trans (Tpow c (by decide : 2 ≤ 100))).trans s.src.bits_big
  have := r.small
  omega

def cutLine := s.src.U / c.r0
def clipLine := 1024 * s.src.cap
def roomLine := 2 ^ shield 50 * s.src.U

def Pass (k : s.Total) : Prop :=
  ∀ i j, k.meter i j ≤ s.cutLine

/-- Meter cut and exponent clip. Removing out-of-range terms will be
covered by `NearV3` error. -/
def Safe (k : s.Total) : Prop :=
  s.Pass k ∧ k.exp.val.natAbs ≤ s.clipLine

/-- Light visit allowance (across all grids) -/
def Light (k : s.Total) : Prop :=
  k.room.val * s.dst.hop ≤ s.roomLine

def Keep (k : s.Total) : Prop :=
  s.Safe k ∧ s.Light k

def Waste (k : s.Total) : Prop :=
  s.Safe k ∧ ¬ s.Light k

lemma total_gates : Gates s.total (c.T ^ 16) := by
  let M := Nat.card s.Pos * s.cellM
  let P := Nat.card s.Pos * s.cellP
  have h : Cost (.own s.Report) (fun a i => aggregate (a i)) (Nat.card s.Grid * c.T ^ 2) := by
    apply Cost.piConst
    intro i
    exact (((Cost.own s.Report).eval i).map
      (aggregation_cost s.Pos s.pos_le s.pos_log (s.cell_exp_log.trans (by omega))
        (s.cell_room_log.trans (by omega)))).le (by omega)
  have q := aggregation_cost (c := c) (m := M) (p := P) s.Grid s.grid_le s.grid_log
    (s.grid_exp_log.trans (by omega)) (s.grid_room_log.trans (by omega))
  refine (h.map q).le ?_
  exact Tsum c ((Nat.mul_le_mul_right _ s.grid_le).trans_eq
    (show c.T * c.T ^ 2 = c.T ^ 3 by ring)) le_rfl (by decide) (by decide)

lemma exp_log : Nat.clog 2 (Nat.card s.Grid * (Nat.card s.Pos * s.cellM)) ≤ 8 * c.h := by
  apply (logProd _ _).trans
  have := s.grid_log
  have := s.grid_exp_log
  omega

lemma room_log : Nat.clog 2 (Nat.card s.Grid * (Nat.card s.Pos * s.cellP)) ≤ 6 * c.h := by
  apply (logProd _ _).trans
  have := s.grid_log
  have := s.grid_room_log
  omega

lemma keep_gates : Gates s.Keep (c.T ^ 16) := by
  let M := Nat.card s.Grid * (Nat.card s.Pos * s.cellM)
  let P := Nat.card s.Grid * (Nat.card s.Pos * s.cellP)
  have fields : Cost (.own s.Total) (scoreEquiv M P) 0 := Cost.own _
  have pass : Cost (.own s.Total) s.Pass
      (Nat.card Bool * (Nat.card Bool * (8 * Nat.clog 2 (M + 1) + 1) + Nat.card Bool) +
        Nat.card Bool) := by
    have inner (i : Bool) : Cost (.own s.Total) (fun k => ∀ j, k.meter i j ≤ s.cutLine)
        (Nat.card Bool * (8 * Nat.clog 2 (M + 1) + 1) + Nat.card Bool) := by
      have z : Cost (.own s.Total) (fun k j => k.meter i j ≤ s.cutLine)
          (Nat.card Bool * (8 * Nat.clog 2 (M + 1) + 1)) := by
        apply Cost.piConst
        intro j
        exact ((((fields.snd.snd.eval i).eval j).map (leConstant s.cutLine))).le (by omega)
      exact z.map Gates.allFin
    have a : Cost (.own s.Total) (fun k i => ∀ j, k.meter i j ≤ s.cutLine)
        (Nat.card Bool * (Nat.card Bool * (8 * Nat.clog 2 (M + 1) + 1) + Nat.card Bool)) :=
      Cost.piConst inner
    exact a.map Gates.allFin
  have safe := pass.andProp (fields.fst.map (signedClip s.clipLine))
  have light : Cost (.own s.Total) s.Light (8 * Nat.clog 2 (P + 1) + 1) := by
    have z := fields.snd.fst.map (leConstant (s.roomLine / s.dst.hop))
    exact (z.congr (fun k => propext (Nat.le_div_iff_mul_le s.dst.hop_pos))).le (by omega)
  refine (safe.andProp light).le ?_
  rw [show Nat.card Bool = 2 by simp]
  have a : Nat.clog 2 M ≤ 8 * c.h := s.exp_log
  have b : Nat.clog 2 P ≤ 6 * c.h := s.room_log
  have f := logProd 2 M
  rw [show Nat.clog 2 2 = 1 by decide] at f
  have := logSucc (2 * M)
  have := logSucc M
  have := logSucc P
  have := h_large c
  have := tallT c
  have u := Tpow c (by decide : 1 ≤ 16)
  rw [pow_one] at u
  omega

def totalMass := Nat.card s.Grid * s.gridMass

end Stage

variable {π : c.Partition} {s : Stage c} {r : Rep s.src}

lemma total_exp_safe (p : Ticket s.src r.key) (k : s.Total) (h : s.Safe k) :
    (p.exp.val + k.exp.val).natAbs ≤ s.dst.cap := by
  have a := p.exp.bound
  have b := h.2
  unfold Stage.clipLine at b
  rw [s.cap_up]
  omega

namespace Spliced

variable (g : Spliced π s r)

/-- Product of grid coefficients -/
def product (p : Ticket s.src r.key) (a : s.Report) (x : Tape c) : ℚ :=
  ∏ i, g.coeff (a i) (fun j => (p.cmd (s.cell (i, j))).frame x)

/-- Expanded summand -/
def term (p : Ticket s.src r.key) (a : s.Report) (x : Tape c) : ℚ :=
  if p.ok then
    2 ^ (p.exp.val + (s.total a).exp.val) * g.product p a x
  else 0

/-- Part of the expansion selected by a condition on report total score.
`Keep` gives the next representation; `Waste` the discard. -/
def part (filter : s.Total → Prop) (x : Tape c) : ℚ :=
  ∑ i : s.Index r,
    if filter (s.total i.2) then g.term (r.issue i.1) i.2 x else 0

lemma splitSafe (x : Tape c) : g.part s.Safe x = g.part s.Keep x + g.part s.Waste x := by
  unfold part
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases l : s.Light (s.total i.2) <;> simp [Stage.Keep, Stage.Waste, l]

end Spliced
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
