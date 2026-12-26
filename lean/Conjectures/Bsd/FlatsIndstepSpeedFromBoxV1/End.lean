import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Lanes

/-
Block assembly, End.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/End.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Closing a representation by packing into lanes
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

open RadixWire

namespace End

variable {c : Scale} {l : Level c} (r : Rep l)

def packedKeys (p : Ticket l r.key) (i : Fin c.H) : Keys r :=
  fun j => (p.cmd (lane l (i, j))).knob

/-- Gather lane instructions from ticket (ignoring `ok`) -/
def packTicket (p : Ticket l r.key) : c.FastInst (width (Keys r)) where
  exponent := ⟨p.exp.val, p.exp.bound.trans (cap_le l)⟩
  code i := enc (packedKeys r p i)
  read i b :=
    let z := (slot l).symm b
    (p.cmd (lane l (i, z.1))).read z.2

def issue (u : Option r.index.α) : Option (c.FastInst (width (Keys r))) :=
  once u none fun j =>
    let p := r.issue j
    if p.ok then some (packTicket r p) else none

lemma exponent_gates : Gates (fun p : Ticket l r.key => (packTicket r p).exponent) c.T := by
  let D := Deck.own (Ticket l r.key)
  have src : Cost D (ticketEquiv l r.key) 0 := Cost.own _
  have x : Cost D (fun p => p.exp) 0 := src.snd.fst
  have a : Nat.clog 2 (2 * l.cap + 1) ≤ 4 * c.h := by
    have := l.log_cap
    have := c.h_pos
    exact (signedLog _).trans (by omega)
  have b : Nat.clog 2 (2 * c.fastExp + 1) ≤ 4 * c.h := by
    have := fast_log c
    have := c.h_pos
    exact (signedLog _).trans (by omega)
  have d : Nat.clog 2 (2 * 0 + 1) ≤ 4 * c.h := by simp
  refine (signedAdd (z := fun p => (packTicket r p).exponent) _ a d b x
    (Cost.const D (default : Signed 0)) ?_).le ?_
  · intro p
    change p.exp.val = p.exp.val + 0
    exact (add_zero _).symm
  · have := tallT c
    have := c.h_pos
    omega

lemma pack_gates : Gates (packTicket r) c.T := by
  let D := Deck.own (Ticket l r.key)
  have source : Cost D (ticketEquiv l r.key) 0 := Cost.own _
  have atBlock (b : l.Block) : Cost D (fun p => commandEquiv l r.key (p.cmd b)) 0 :=
    source.snd.snd.eval b
  have codes : Cost D (fun p => (packTicket r p).code) 0 := by
    apply Cost.piZero
    intro i
    have k : Cost D (fun p => packedKeys r p i) 0 :=
      Cost.piZero (fun j => (atBlock (lane l (i,j))).fst)
    exact k.map enc_free
  have reads : Cost D (fun p => (packTicket r p).read) 0 :=
    Cost.piZero fun i => Cost.piZero fun b =>
      (atBlock (lane l (i,((slot l).symm b).1))).snd.eval ((slot l).symm b).2
  have all : Cost D (fun p => fastInstEquiv c _ (packTicket r p)) c.T :=
    (exponent_gates r).pair (codes.pair reads)
  exact all

lemma ok_gates :
    Gates (fun j =>
      let p := r.issue j
      if p.ok then some (packTicket r p) else none) (c.T ^ 1002) := by
  let D := Deck.own r.index.α
  let E := D.add r.issue
  have source : Cost E (fun j => ticketEquiv l r.key (r.issue j)) 0 := Cost.last D _
  have flag : Cost E (fun j => (r.issue j).ok = true) 0 := source.fst.map Gates.true_eq
  have pack := ((Cost.last D r.issue).map (pack_gates r)).someFree
  refine (r.gates_issue.bind (flag.itePin pack (Cost.const E none))).le ?_
  rw [widthOption]
  have := public_stamp (key_width r)
  have := admin_top l
  have := Tpow c (by decide : 106 ≤ 1001)
  have p : c.T ≤ c.T ^ 1001 := by simpa using Tpow c (by decide : 1 ≤ 1001)
  have := Tdouble c (by decide : 1001 < 1002)
  have := c.t_pos
  omega

lemma issue_gates :
    Gates (fun u => issue r (dec r.index.α u)) c.fastPublic := by
  have g := dec_cost r.index.α
  refine (cost_once (u := c.T ^ 1002) none (fun _ j =>
    let p := r.issue j
    if p.ok then some (packTicket r p) else none) g ?_).le ?_
  · intro a
    exact ((Cost.last _ (fun u => (dec r.index.α u).getD a)).map (ok_gates r)).le (by omega)
  · rw [widthOption]
    have := r.small.trans l.bits_top
    have := public_stamp (key_width r)
    have := Tpow c (by decide : 101 ≤ 1002)
    have := Tpow c (by decide : 106 ≤ 1002)
    have : 0 < c.T ^ 1002 := pow_pos c.t_pos _
    have big : 2 ^ 200 * c.T ^ 1002 ≤ c.fastPublic := by
      rw [fastPublic, shield_eq]
      exact Tdouble c (by decide)
    omega

/-- Packed evaluator at final height -/
def fast (short : l.d = c.s) : c.Fast where
  a := width r.index.α
  b := width (Keys r)
  a_le := (r.small.trans l.bits_top).trans ((Tpow c (by decide : 101 ≤ 1002)).trans (public_large c))
  b_le := (key_width r).trans ((Tpow c (by decide : 103 ≤ 1002)).trans (public_large c))
  inst u := issue r (dec r.index.α u)
  gates := issue_gates r
  localSum := laneSum r
  cheap := cheap r short

/-- Term for a given `Fast` instruction (all lanes) -/
def laneValue (x : Tape c) (p : c.FastInst (width (Keys r))) : ℚ :=
  2 ^ p.exponent.val * ∏ i, laneSum r (p.code i, x ∘ p.read i)

lemma pack_eq (x : Tape c) (p : Ticket l r.key) :
    laneValue r x (packTicket r p) =
      2 ^ p.exp.val * ∏ b, r.block ((p.cmd b).frame x) := by
  have h (i : Fin c.H) :
      laneSum r ((packTicket r p).code i, x ∘ (packTicket r p).read i)
      = ∏ j, r.block ((p.cmd (lane l (i, j))).frame x) := by
    refine (laneSum_eq r _ (packedKeys r p i)).trans (Finset.prod_congr rfl fun j _ => ?_)
    simp [laneFrame, Command.frame, packedKeys, packTicket]
  simp only [laneValue, h]
  refine congrArg (2 ^ p.exp.val * ·) ?_
  simpa only [Fintype.prod_prod_type] using
    (lane l).prod_comp (fun b => r.block ((p.cmd b).frame x))

lemma exact_eval (short : l.d = c.s) (x : Tape c) :
    (fast r short).eval x = r.eval x := by
  refine (sum_dec
    (fun u => (issue r u).elim 0 (laneValue r x)) rfl).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (r.issue j).ok = true <;> simp [issue, once, h, Rep.term, pack_eq]

end End
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
