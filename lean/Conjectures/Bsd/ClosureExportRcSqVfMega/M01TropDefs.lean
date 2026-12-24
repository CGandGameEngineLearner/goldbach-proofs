import Mathlib

/-!
Pure zero-command, zero-sugar mathematical definitions for coarse growth
comparisons and packed linear / magnitude Farkas certificates.
Adapted from OAI/NumberTheory/RankCircuits/Trop/{Defs,Basic,Pack,LinearCert,MagCert}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega

namespace Growth

variable {K : Type*} [Field K] [LinearOrder K]

def scale (g : K) : K := max 2 |g|

def Grow (g x y : K) : Prop :=
  ∃ n : ℕ, |x| ≤ max 2 |g| ^ n * |y|

def Much (g x y : K) : Prop :=
  ¬ Grow g y x

def AlmostLE (g x y : K) : Prop :=
  Much g (max (x - y) 0) 1

def AlmostEq (g x y : K) : Prop :=
  Much g (x - y) 1

end Growth

namespace Tropic

open Growth

structure Pack where
  mass : ℕ
  pos : ℕ
  neg : ℕ

namespace Pack

def plus (x y : Pack) : Pack :=
  ⟨Nat.add x.mass y.mass, Nat.add x.pos y.pos, Nat.add x.neg y.neg⟩

def swap (x : Pack) : Pack :=
  ⟨x.mass, x.neg, x.pos⟩

def times (x : Pack) (n : ℕ) : Pack :=
  ⟨Nat.mul n x.mass, Nat.mul n x.pos, Nat.mul n x.neg⟩

def zero : Pack :=
  ⟨0, 0, 0⟩

def spot (w : ℕ) : Pack :=
  ⟨1, w, 0⟩

def check (base : ℕ) (x : Pack) : Bool :=
  Nat.beq x.pos x.neg && !(Nat.ble base x.mass)

end Pack

inductive Decode {A : Type*} [AddCommGroup A] (b : ℕ) : (ℕ → A) → Pack → A → Prop
  | nil (env : ℕ → A) : Decode b env Pack.zero 0
  | cons (env : ℕ → A) (p n : ℕ) {t : Pack} {x : A}
      (next : Decode b (fun i => env (i + 1)) t x) :
      Decode b env ⟨p + n + t.mass, p + b * t.pos, n + b * t.neg⟩
        (p • env 0 - n • env 0 + x)

structure Kit where
  K : Type*
  field : Field K
  order : LinearOrder K
  strict : IsStrictOrderedRing K

structure Basis (k : Kit) where
  base : ℕ
  env : ℕ → k.K

def fork (k : Kit) (cut : ℕ) (l r : ℕ → k.K) (i : ℕ) : k.K :=
  cond (Nat.ble i cut) (l i) (r i)

def Spot (k : Kit) (b : Basis k) (c : Pack) (x : k.K) : Prop :=
  ∃ i : ℕ, c = Pack.spot (b.base ^ i) ∧ b.env i = x

def Checked (k : Kit) (b : Basis k) (c : Pack) : Prop :=
  c.check b.base = true

def Good (k : Kit) (signed minus : Bool) (x : k.K) : Prop :=
  letI := k.field
  letI := k.order
  cond signed (cond minus (x ≤ 0) (0 ≤ x)) (x = 0)

def Cmp (k : Kit) (g x y : k.K) : Prop :=
  letI := k.field
  letI := k.order
  Grow g x y

def Promo (k : Kit) (minus : Bool) (t x : k.K) : Prop :=
  letI := k.field
  letI := k.order
  Grow 2 t x ∧ ¬ Good k true minus x

namespace Lin

def Zero (k : Kit) (b : Basis k) (c : Pack) : Prop :=
  letI := k.field
  Decode b.base b.env c 0

def Ok (k : Kit) (signed : Bool) (t x : k.K) : Prop :=
  letI := k.field
  letI := k.order
  Good k signed false x ∨ Much 2 x t

def NN (k : Kit) (b : Basis k) (signed : Bool) (t : k.K) (c : Pack) : Prop :=
  letI := k.field
  ∃ x : k.K, Decode b.base b.env c x ∧ Ok k signed t x

end Lin

namespace Mag

def unitOf {K : Type*} [Field K] (x : K) : Kˣ :=
  letI := Classical.dec (x = 0)
  if h : x = 0 then 1 else Units.mk0 x h

def Mark (k : Kit) (G g : k.K) : Prop :=
  letI := k.field
  letI := k.order
  Grow G (scale g) 1

def join (k : Kit) (g h : k.K) : k.K :=
  letI := k.field
  letI := k.order
  letI := Classical.dec (scale g ≤ scale h)
  if scale g ≤ scale h then h else g

def Out (k : Kit) (G g : k.K) : Prop :=
  g ≠ G

def Val (k : Kit) (b : Basis k) (c : Pack) (x : k.K) : Prop :=
  letI := k.field
  ∃ u : k.Kˣ, (u : k.K) = x ∧
    Decode b.base (fun i => Additive.ofMul (unitOf (b.env i))) c (Additive.ofMul u)

def UnitEq (k : Kit) (b : Basis k) (c : Pack) : Prop :=
  letI := k.field
  Val k b c 1

def LB (k : Kit) (b : Basis k) (G : k.K) (c : Pack) : Prop :=
  letI := k.field
  letI := k.order
  ∃ x : k.K, Val k b c x ∧ Grow G 1 x

end Mag

end Tropic

end Conjectures.Bsd.RcSqVfMega
