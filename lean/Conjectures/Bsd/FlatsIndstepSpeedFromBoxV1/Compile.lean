import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Tickets
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Capacity

/-
Block assembly, Compile.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Compile.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Merging grids into a new representation
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

namespace Compile

variable {c : Scale} {π : c.Partition} {s : Stage c} {r : Rep s.src}
  (g : Spliced π s r)

abbrev Guess := Row c → g.bank.α

lemma size_guess : width (Guess g) ≤ s.dst.mass := by
  change width (Row c → g.bank.α) ≤ s.dst.mass
  rw [width_fun, Row, Nat.card_fin]
  refine (Nat.mul_le_mul_left _ g.small).trans ?_
  rw [s.mass_eq]
  calc
    _ = 2 ^ 60 * (fanout c * s.cells * s.src.mass) := by
      rw [Stage.gridMass, shield_eq]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (expLe (by decide))

/-- Run the constituent grids, combine, and squeeze to new slot capacity -/
def execute (p : Frame s.dst (key s r) × Guess g) :
    Finish s.focus.b s.focus.w (Fin s.dst.calls) :=
  squeeze s.dst.calls (combine 1 (fun i =>
    g.run ((p.1.1 i).1, gather s r p.1 i, p.2 i)))

set_option maxHeartbeats 1500000 in
lemma gates : Gates (execute g) s.dst.cost := by
  let Z := Frame s.dst (key s r) × Guess g
  let D := Deck.own Z
  have x := Cost.own Z
  have k : Cost D
      (fun q => (q.1.1 : Row c → s.Descriptor × (s.Pos → r.key.α))) 0 := x.fst.fst
  have frames (i : Row c) : Cost D (fun q => gather s r q.1 i) 0 := by
    apply Cost.piZero
    intro h
    exact ((k.eval i).snd.eval h).pair (Cost.piZero fun t => x.fst.snd.eval (clock s (i,h,t)))
  have u : Cost D (fun q i => g.run ((q.1.1 i).1, gather s r q.1 i, q.2 i))
      (Nat.card (Row c) * s.gridCost) := by
    apply Cost.piConst
    intro i
    have a := (k.eval i).fst.pair ((frames i).pair (x.snd.eval i))
    exact (a.map g.gates).le (by omega)
  have v := ((Cost.const D (1 : SignType)).pair u).map combine_gates
  exact (v.map (squeeze_gates s.dst.calls)).le s.combined_cost

/-- Exact evaluation within load bound (squeeze preserves weights).
This suffices since the bound holds for retained reports with our dealing. -/
lemma execute_eq (y : Frame s.dst (key s r))
    (load : ∑ i, (aggregate (y.1 i).1).room.val ≤ s.dst.calls) :
    (∑ u, weight (execute g (y, u))) = ∏ i, g.coeff (y.1 i).1 (gather s r y i) := by
  let f := fun i u => g.run ((y.1 i).1, gather s r y i, u)
  calc
    _ = ∑ u : Guess g, weight (combine 1 (fun i => f i (u i))) :=
      Finset.sum_congr rfl fun _ _ =>
        weight_squeeze _ _ fun nz =>
          le_trans (visits_combine_le _ _ _ (fun _ => g.visited _ _ _) nz) load
    _ = _ := by
      rw [sum_weight_combine, SignType.coe_one, one_mul]
      simp only [f, ← g.spec]

/-- New representation for the retained sum -/
abbrev rep : Rep s.dst where
  index := { α := s.Index r }
  key := key s r
  bank := { α := Guess g }
  small := s.index_small r
  size_key := size_key s r
  size_bank := size_guess g
  issue := issue s r
  gates_issue := gates_issue s r
  run := execute g
  gates := gates g

variable (p : Ticket s.src r.key) (a : s.Report) (x : Tape c)

lemma block_eq (light : s.Light (s.total a)) (b : s.dst.Block) :
    (rep g).block ((command s r p a b).frame x) =
      ∏ i, g.coeff (a (s.deal a b i))
        (fun h => (p.cmd (s.cell (s.deal a b i, h))).frame x) := by
  refine (execute_eq g ((command s r p a b).frame x) (s.load a light b)).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gather_frame]
  rfl

lemma prod_block (light : s.Light (s.total a)) :
    ∏ b, (rep g).block ((command s r p a b).frame x) =
      g.product p a x := by
  simp_rw [block_eq g p a x light]
  exact (Fintype.prod_prod_type _).symm.trans ((s.dealEquiv a).prod_comp
    (fun j => g.coeff (a j) (fun h => (p.cmd (s.cell (j, h))).frame x)))

lemma term_eq :
    (rep g).term (ticket s r p a) x =
      if s.Keep (s.total a) then g.term p a x else 0 := by
  by_cases keep : s.Keep (s.total a)
  · simp [Rep.term, ticket, keep, Spliced.term, ← prod_block g p a x keep.2]
  · simp [Rep.term, ticket, keep]

lemma rep_eval (y : Tape c) : (rep g).eval y = g.part s.Keep y :=
  Finset.sum_congr (s₁ := Finset.univ (α := s.Index r)) rfl fun i _ =>
    term_eq g (r.issue i.1) i.2 y

end Compile
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
