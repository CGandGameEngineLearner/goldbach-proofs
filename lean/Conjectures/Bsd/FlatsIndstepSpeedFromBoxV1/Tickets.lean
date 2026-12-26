import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Routing

/-
Block assembly, Tickets.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Tickets.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Issuing new public tickets

One bundle (dealt column of grids) per destination block.
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

open RadixWire

namespace Compile
-- large instance terms with the new key bank

variable {c : Scale} (s : Stage c) (r : Rep s.src)

/-- New ticket given old one and report. Skip also on non-retention;
otherwise use summed exponent. -/
def ticket (p : Ticket s.src r.key) (a : s.Report) :
    Ticket s.dst (key s r) :=
  let k := s.total a
  {
    ok := decide (s.Keep k) && p.ok
    exp :=
      if h : s.Keep k then
        ⟨p.exp.val + k.exp.val, total_exp_safe p k h.1⟩
      else default
    cmd := command s r p a
  }

def issue (i : s.Index r) : Ticket s.dst (key s r) :=
  let p := r.issue i.1
  ticket s r p i.2

abbrev GateInput := Ticket s.src r.key × s.Total

def nextExp (q : GateInput s r) : Signed s.dst.cap :=
  if h : s.Keep q.2 then
    ⟨q.1.exp.val + q.2.exp.val, total_exp_safe q.1 q.2 h.1⟩
  else default

lemma exp_gates : Gates (nextExp s r) (c.T ^ 18) := by
  let M := Nat.card s.Grid * (Nat.card s.Pos * s.cellM)
  let P := Nat.card s.Grid * (Nat.card s.Pos * s.cellP)
  let D := Deck.own (GateInput s r)
  have left : Cost D (fun q => ticketEquiv s.src r.key q.1) 0 := (Cost.own _).fst
  have right : Cost D (fun q => scoreEquiv M P q.2) 0 := (Cost.own _).snd
  have pass := (Cost.own (GateInput s r)).snd.map s.keep_gates
  have x : Cost D (fun q => q.1.exp) 0 := left.snd.fst
  have y : Cost D (fun q => q.2.exp) 0 := right.fst
  have a := pass.itePin x (Cost.const D default)
  have b := pass.itePin y (Cost.const D default)
  have w₁ : Nat.clog 2 (2 * s.src.cap + 1) ≤ 10 * c.h := by
    have := s.src.log_cap
    have := c.h_pos
    exact (signedLog _).trans (by omega)
  have w₂ : Nat.clog 2 (2 * M + 1) ≤ 10 * c.h := by
    have h : Nat.clog 2 M ≤ 8 * c.h := s.exp_log
    have := c.h_pos
    exact (signedLog _).trans (by omega)
  have w₃ : Nat.clog 2 (2 * s.dst.cap + 1) ≤ 10 * c.h := by
    have := s.dst.log_cap
    have := c.h_pos
    exact (signedLog _).trans (by omega)
  refine (signedAdd (z := nextExp s r) _ w₁ w₂ w₃ a b ?_).le ?_
  · intro q
    by_cases h : s.Keep q.2
    · simp only [nextExp, id_eq, dite_eq_left h, ite_eq_left h]
    · simp only [nextExp, id_eq, dite_eq_right h, ite_eq_right h]
      rfl
  · rw [widthSigned, widthSigned]
    have w : Nat.clog 2 (2 * (Nat.card s.Grid * (Nat.card s.Pos * s.cellM)) + 1) ≤
        10 * c.h := w₂
    have p : c.T ≤ c.T ^ 16 := by simpa using Tpow c (by decide : 1 ≤ 16)
    have := T_ge_h c
    have := c.h_pos
    have := Tdouble c (by decide : 16 < 18)
    omega

set_option maxHeartbeats 1600000 in
lemma ticket_gates : Gates (fun q : Origin s r => ticket s r q.1 q.2) (c.T ^ 201) := by
  have src : Cost (.own (Origin s r)) (fun q => ticketEquiv s.src r.key q.1) 0 :=
    (Cost.own _).fst
  have total := (Cost.own (Origin s r)).snd.map s.total_gates
  have keep := total.map s.keep_gates
  have ok := (Cost.decide_wire _ keep).andBool src.fst
  have exp := ((Cost.own (Origin s r)).fst.pair total).map (exp_gates s r)
  have u := ok.pair (exp.pair (command_gates s r))
  rw [shield_eq] at u
  have out : Cost (.own (Origin s r))
      (fun q => ticketEquiv s.dst (key s r) (ticket s r q.1 q.2)) (c.T ^ 201) := by
    refine u.le ?_
    have := Tpow c (by decide : 16 ≤ 200)
    have := Tpow c (by decide : 18 ≤ 200)
    have := Tdouble c (by decide : 200 < 201)
    have : 0 < c.T ^ 200 := pow_pos c.t_pos _
    omega
  exact out

lemma gates_issue : Gates (issue s r) s.dst.admin := by
  have a := (((Cost.own (s.Index r)).fst.map r.gates_issue).pair
    (Cost.own (s.Index r)).snd).map (ticket_gates s r)
  refine a.le ?_
  rw [s.admin_up]
  have := (Tpow c (by decide : 201 ≤ 1000)).trans s.src.admin_min
  omega

/-- Input assembly, for a hardwired grid position in the bundle -/
def gather (y : Frame s.dst (key s r)) (i : Row c) : s.GridInput r :=
  fun h => ((y.1 i).2 h, fun t => y.2 (clock s (i, h, t)))

lemma gather_frame (p : Ticket s.src r.key) (a : s.Report) (b : s.dst.Block)
    (x : Tape c) (i : Row c) :
    gather s r ((command s r p a b).frame x) i =
      (fun h => (p.cmd (s.cell (s.deal a b i, h))).frame x) := by
  funext h
  refine Prod.ext rfl (funext fun t => ?_)
  simp [gather, Command.frame, command]

end Compile
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
