import Mathlib

/-!
Zero-command, explicit certificate interface for `RankCircuits.Cash.Proof`,
replacing the source metaprogram engine with pure data structures and
propositional soundness contracts.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/RankCircuits/Cash/{Lemmas,Field,ParseLemmas,Rule,Poly,Build}.lean
and OAI/NumberTheory/RankCircuits/Cash.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega.Cash

namespace Proof

/-- Explicit ordered-field carrier mirroring `Cash.Proof.Setup` without local instance tags. -/
structure Setup (K : Type) where
  f : Field K
  o : LinearOrder K
  strict :
    let _ := f
    let _ := o
    IsStrictOrderedRing K

/-- Formal rational literal `(p - n) / (d + 1)` from `Cash.Lemmas.lean`. -/
structure Q where
  p : Nat
  n : Nat
  d : Nat

namespace Q

def zero : Q := ⟨0, 0, 0⟩
def one : Q := ⟨1, 0, 0⟩
def negOne : Q := ⟨0, 1, 0⟩

def val {K : Type} [Field K] (a : Q) : K :=
  ((a.p : K) - (a.n : K)) / ((a.d : K) + 1)

def okAdd (a b c : Q) : Bool :=
  let r := Nat.add a.d 1
  let s := Nat.add b.d 1
  let t := Nat.add c.d 1
  let lhs := (a.p * s + b.p * r) * t + c.n * (r * s)
  let rhs := (a.n * s + b.n * r) * t + c.p * (r * s)
  lhs == rhs

def okMul (a b c : Q) : Bool :=
  let u := (a.d + 1) * (b.d + 1)
  let t := Nat.add c.d 1
  let lhs := (a.p * b.p + a.n * b.n) * t + c.n * u
  let rhs := (a.p * b.n + a.n * b.p) * t + c.p * u
  lhs == rhs

def okPos (a : Q) : Bool :=
  Nat.ble (Nat.add a.n 1) a.p

def okZero (a : Q) : Bool :=
  a.p == a.n

def okNeg (a b : Q) : Bool :=
  let r := Nat.add a.d 1
  let s := Nat.add b.d 1
  (a.p * s + b.p * r) == (a.n * s + b.n * r)

end Q

/-- Normal-form polynomial node constructors from `Cash.Lemmas.lean`. -/
def z {K : Type} [Zero K] : K := 0
def node {K : Type} [Add K] (a b : K) : K := a + b
def leaf {K : Type} [Field K] (c : Q) (m : K) : K := Q.val c * m
def eps {K : Type} [One K] : K := 1
def pre {K : Type} [Monoid K] (x : K) (n : Nat) (m : K) : K := x ^ n * m

def AddOK {K : Type} [Add K] (a b c : K) : Prop := a + b = c
def MulOK {K : Type} [Mul K] (a b c : K) : Prop := a * b = c

/-- Inequality kinds tracked by the Cash kernel. -/
inductive Kind
  | eq
  | gt
  | ge

def Holds {K : Type} [Zero K] [LT K] [LE K] (k : Kind) (x : K) : Prop :=
  match k with
  | .eq => x = 0
  | .gt => 0 < x
  | .ge => 0 ≤ x

/-- Sparse monomial represented as a sorted list of `(variableIndex, exponent)` pairs. -/
abbrev Monom := List (Nat × Nat)

/-- Sparse polynomial vector mirroring `Cash.Poly.Vec`. -/
inductive Vec
  | zero
  | one (k : Nat) (a : ℚ)
  | fork (sz depth : Nat) (lo hi : Nat) (lhs rhs : Vec)

def Vec.size : Vec → Nat
  | .zero => 0
  | .one _ _ => 1
  | .fork sz _ _ _ _ _ => sz

def Vec.eval {K : Type} [Field K] (ρ : Nat → K) : Vec → K
  | .zero => 0
  | .one k a => (a : K) * ρ k
  | .fork _ _ _ _ lhs rhs => Vec.eval ρ lhs + Vec.eval ρ rhs

/-- Linear inequality fact over sparse moment vectors. -/
structure Fact where
  kind : Kind
  vec : Vec

def Fact.HoldsAt {K : Type} [Field K] [LinearOrder K] (ρ : Nat → K) (f : Fact) : Prop :=
  Holds f.kind (Vec.eval ρ f.vec)

/-- Proof-certificate DAG node replacing the source `Cert` term builder. -/
inductive Cert
  | zero
  | hyp (idx : Nat)
  | scale (c : Q) (sub : Cert)
  | add (lhs rhs : Cert)
  | mul (lhs rhs : Cert)
  | square (expr : Vec)

/-- Declarative replay semantics for a `Cert` against a hypothesis array. -/
def Cert.Valid {K : Type} [Field K] [LinearOrder K]
    (ρ : Nat → K) (hyps : List Fact) (target : Fact) : Cert → Prop
  | .zero => target.kind = .eq ∧ Vec.eval ρ target.vec = 0
  | .hyp i =>
      ∃ f : Fact, hyps[i]? = some f ∧ f.kind = target.kind ∧
        Vec.eval ρ f.vec = Vec.eval ρ target.vec
  | .scale c sub =>
      ∃ f : Fact, sub.Valid ρ hyps f ∧
        0 < Q.val (K := K) c ∧ f.kind = target.kind ∧
        Vec.eval ρ target.vec = Q.val (K := K) c * Vec.eval ρ f.vec
  | .add l r =>
      ∃ f g : Fact, l.Valid ρ hyps f ∧ r.Valid ρ hyps g ∧
        Vec.eval ρ target.vec = Vec.eval ρ f.vec + Vec.eval ρ g.vec ∧
        ((target.kind = .eq ∧ f.kind = .eq ∧ g.kind = .eq) ∨
         (target.kind = .gt ∧ (f.kind = .gt ∨ g.kind = .gt)) ∨
         (target.kind = .ge))
  | .mul l r =>
      ∃ f g : Fact, l.Valid ρ hyps f ∧ r.Valid ρ hyps g ∧
        Vec.eval ρ target.vec = Vec.eval ρ f.vec * Vec.eval ρ g.vec ∧
        ((target.kind = .eq ∧ (f.kind = .eq ∨ g.kind = .eq)) ∨
         (target.kind = .gt ∧ f.kind = .gt ∧ g.kind = .gt) ∨
         (target.kind = .ge))
  | .square e =>
      target.kind = .ge ∧ Vec.eval ρ target.vec = Vec.eval ρ e * Vec.eval ρ e

/-- Disjunctive binary clause mirroring `Cash.Search.Clause`. -/
structure Clause where
  lhs : Fact
  rhs : Fact

/-- Complete Cash polynomial-inequality problem package. -/
structure Problem where
  facts : List Fact
  clauses : List Clause
  seeds : List Vec
  edges : List (Vec × Vec)

/-- Core rule pattern mirroring `Cash.Rule`. -/
structure RuleSpec where
  arity : Nat
  side : Kind
  lhsTag : Nat
  rhsTag : Nat

/-- Contract packaging real-valued rules from `Cash.lean` (sqrt, floor, ceil, norm, dist). -/
def RealRulesHold : Prop :=
  (∀ x : ℝ, 0 ≤ Real.sqrt x ∧ x ≤ Real.sqrt x ^ 2 ∧
    (x < 0 ∨ Real.sqrt x ^ 2 = x) ∧
    (Real.sqrt x = 0 ∨ 0 < x) ∧
    (x ≤ 0 ∨ 0 < Real.sqrt x)) ∧
  (∀ x : ℝ, (⌊x⌋ : ℝ) ≤ x ∧ x < (⌊x⌋ : ℝ) + 1) ∧
  (∀ x : ℝ, x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x + 1) ∧
  (∀ x : ℝ, ‖x‖ = |x|) ∧
  (∀ x y : ℝ, dist x y = |x - y|)

end Proof

end Conjectures.Bsd.RcBalletMega.Cash
