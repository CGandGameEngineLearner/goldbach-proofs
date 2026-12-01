import Std

namespace GoldbachSweep
structure Row where
  q0 : Nat
  q1 : Nat
  lo : Nat
  hi : Nat
  radius : Nat
  width : Nat
  deriving Inhabited

structure Span where
  last : Nat
  height : Nat
  chain : List Nat

def chain (rows : Array Row) (first last target covered : Nat) : List Nat → Bool
  | [] => decide (target ≤ covered)
  | i::is =>
    let r := rows[i]!
    decide (i < rows.size ∧ r.q0 ≤ first ∧ last ≤ r.q1 ∧ r.lo ≤ covered ∧ covered ≤ r.hi) &&
      chain rows first last target r.hi is

def spans (rows : Array Row) (Q cap first : Nat) : List Span → Bool
  | [] => decide (Q < first)
  | s::ss => decide (first ≤ s.last ∧ cap ≤ first*s.height ∧ s.chain ≠ []) &&
      chain rows first s.last s.height 0 s.chain && spans rows Q cap (s.last+1) ss
end GoldbachSweep
