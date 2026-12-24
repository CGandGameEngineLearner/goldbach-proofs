import Conjectures.Bsd.ClosureExportRcBalletMega.M01CashCore

/-!
Zero-command interfaces for `RankCircuits.Cash.L` (log laws, 3-bit sign masks,
box propagation, tracker, points, solver state) and `RankCircuits.Cash.{LP,Search}`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/RankCircuits/Cash/L/{Mask,Law,Box,Points,Plan,Solve,Front,NSA,Nums}.lean
and OAI/NumberTheory/RankCircuits/Cash/{LP,Search,Frontend}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega.Cash

namespace L

open Proof

/-- Real-log convention used by `Cash.L.Law` (with `log 0 = 0`, `log (-x) = log x`). -/
class Law (K : Type) [Field K] [LinearOrder K] where
  log : K → K
  zero : log 0 = 0
  one : log 1 = 0
  neg : ∀ x : K, log (-x) = log x
  strict : ∀ x y : K, 0 < x → x < y → log x < log y
  prod : ∀ x y : K, x ≠ 0 → y ≠ 0 → log (x * y) = log x + log y
  tangent : ∀ x : K, 0 < x → x ≠ 1 → log x < x - 1
  two : (69314718 : K) / 100000000 < log 2 ∧ log 2 < (69314719 : K) / 100000000

def Link {K : Type} [Field K] [LinearOrder K] [Law K] (x l : K) : Prop :=
  Law.log x = l

def Lg {K : Type} [Field K] [LinearOrder K] [Law K] (x : K) : K :=
  Law.log x

def Diff {K : Type} [Add K] (a b d : K) : Prop :=
  AddOK d b a

/-- Sign index: 0 for positive, 1 for negative, 2 for zero. -/
def sn {K : Type} [Zero K] [LT K] [DecidableLT K] (x : K) : Nat :=
  if 0 < x then 0 else if x < 0 then 1 else 2

/-- Three-bit sign domain membership from `Cash.L.Mask`. -/
def D {K : Type} [Zero K] [LT K] [DecidableLT K] (x : K) (d : Nat) : Prop :=
  d.testBit (sn x) = true

def subMask (a b : Nat) : Bool :=
  (a &&& b) == a

def maskOf : Kind → Nat
  | .eq => 4
  | .gt => 1
  | .ge => 5

def swapD (d : Nat) : Nat :=
  (if d.testBit 1 then 1 else 0) |||
  (if d.testBit 0 then 2 else 0) |||
  (if d.testBit 2 then 4 else 0)

/-- Sign-table row mirroring `Cash.L.Row`. -/
structure Row where
  p : Nat
  n : Nat
  z : Nat

namespace Row

def casesFor (r : Row) (d : Nat) : Nat :=
  (if d.testBit 0 then r.p else 0) |||
  (if d.testBit 1 then r.n else 0) |||
  (if d.testBit 2 then r.z else 0)

def obs {K : Type} [Zero K] [LT K] [DecidableLT K] (r : Row) (x : K) : Nat :=
  if 0 < x then r.p else if x < 0 then r.n else r.z

def Below (a b : Nat) : Prop :=
  ∀ i : Nat, a.testBit i = true → b.testBit i = true

end Row

namespace Product

def left : Row := ⟨14, 50, 3⟩
def right : Row := ⟨21, 41, 3⟩
def out : Row := ⟨36, 24, 3⟩

end Product

/-- Propagator evidence tree mirroring `Cash.L.Box.Ev`. -/
structure BoxState where
  vars : Nat
  domains : List Nat
  active : Bool

/-- Point-linking theory record mirroring `Cash.L.Points`. -/
structure PointRec where
  id : Nat
  signMask : Nat
  logLink : Option Nat

/-- Planning tracker record mirroring `Cash.L.Plan`. -/
structure PlanState where
  wideVars : List Nat
  edges : List (Nat × Nat)
  pending : List Nat

/-- Box-propagation solver state mirroring `Cash.L.Solve`. -/
structure SolveState where
  doms : List Nat
  basis : List (Nat × ℚ)
  queue : List Nat

/-- Numerical comparison helper bundle mirroring `Cash.L.Nums`. -/
def NumComparisonBounds : Prop :=
  (∀ x y : ℝ, 0 < x → x ≤ y → Real.log x ≤ Real.log y) ∧
  (69314718 / 100000000 : ℝ) < Real.log 2 ∧
  Real.log 2 < (69314719 / 100000000 : ℝ) ∧
  (∀ n : ℕ, Real.log ((3 : ℝ) ^ n) = (n : ℝ) * Real.log 3)

end L

namespace LP

open Proof

/-- Sparse simplex cell mirroring `Cash.LP.Cell`. -/
structure Cell where
  y : ℚ
  inc : Vec
  row : Vec
  con : Option Nat
  col : Vec

/-- Sparse simplex tableau state mirroring `Cash.LP.State`. -/
structure State where
  facts : List Fact
  cells : List (Nat × Cell)
  slacks : List ℚ
  bad : Nat
  pivots : Nat

def violation (f : Fact) (r : ℚ) : Bool :=
  r < 0 || (match f.kind with | .eq => r != 0 | _ => false)

/-- Feasibility certificate for an LP dual vector over rational weights. -/
def DualFeasible {K : Type} [Field K] [LinearOrder K]
    (ρ : Nat → K) (hyps : List Fact) (weights : List ℚ) : Prop :=
  weights.length = hyps.length ∧
  (∀ w : ℚ, w ∈ weights → 0 ≤ w) ∧
  (List.zipWith (fun w f => (w : K) * Proof.Vec.eval ρ f.vec) weights hyps).sum < 0

end LP

namespace Search

open Proof

/-- Sign record at a monic polynomial vector mirroring `Cash.Search.Sign`. -/
structure Sign where
  f : Fact
  neg : Bool

def Sign.implies (a : Sign) (k : Kind) (neg : Bool) : Bool :=
  match k with
  | .eq => match a.f.kind with | .eq => true | _ => false
  | .gt => (a.neg == neg) && (match a.f.kind with | .gt => true | _ => false)
  | .ge => (match a.f.kind with | .eq => true | _ => false) || (a.neg == neg)

def Sign.excludes (a : Sign) (k : Kind) (neg : Bool) : Bool :=
  match k with
  | .eq => match a.f.kind with | .gt => true | _ => false
  | .gt => a.implies .ge (!neg)
  | .ge => a.implies .gt (!neg)

/-- Search state mirroring `Cash.Search.State`. -/
structure State where
  lp : LP.State
  signs : List (Vec × Sign)
  updates : Nat
  prod : List Nat

end Search

end Conjectures.Bsd.RcBalletMega.Cash
