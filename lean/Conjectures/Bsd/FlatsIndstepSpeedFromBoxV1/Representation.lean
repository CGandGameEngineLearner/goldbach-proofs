import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Level
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Twin

/-
Encoding of the public and local parts of a block representation.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Representation.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Invariant: representation by a public sum of block products
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

variable {c : Scale}

abbrev Tape (c : Scale) := c.Tick → c.Input

/-- An instruction for single block -/
structure Command (l : Level c) (key : Bank) where
  knob : key.α
  read : l.Time → c.Tick

/-- A ticket for a weighted block product -/
structure Ticket (l : Level c) (key : Bank) where
  ok : Bool
  exp : Signed l.cap
  cmd : l.Block → Command l key

section
variable (l : Level c) (key : Bank)
def commandEquiv : Command l key ≃ key.α × (l.Time → c.Tick) where
  toFun p := (p.knob, p.read)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Bus (Command l key) := Bus.equiv (commandEquiv l key)
instance : Finite (Bus.Pin (Command l key)) :=
  inferInstanceAs (Finite (Bus.Pin (key.α × (l.Time → c.Tick))))

def ticketEquiv :
    Ticket l key ≃ Bool × Signed l.cap × (l.Block → Command l key) where
  toFun p := (p.ok, p.exp, p.cmd)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Bus (Ticket l key) := Bus.equiv (ticketEquiv l key)
instance : Finite (Bus.Pin (Ticket l key)) :=
  inferInstanceAs (Finite (Bus.Pin (Bool × Signed l.cap × (l.Block → Command l key))))
end

/-- Block input type -/
abbrev Frame (l : Level c) (key : Bank) :=
  key.α × (l.Time → c.Input)

def Command.frame {l : Level c} {key : Bank}
    (p : Command l key) (x : Tape c) : Frame l key :=
  (p.knob, fun i => x (p.read i))

/-- Two-level representation with size budgets from `Level`:
* public part generates tickets from indices
* block hardware gets knob and tick data, computes by guess sum
  and Tag calls -/
structure Rep (l : Level c) where
  index : Bank
  key : Bank
  bank : Bank
  small : width index.α ≤ l.bits
  size_key : width key.α ≤ l.knob
  size_bank : width bank.α ≤ l.mass
  issue : index.α → Ticket l key
  gates_issue : Gates issue l.admin
  /-- Block circuit function per guess, producing sign and queries -/
  run : Frame l key × bank.α → Finish l.n l.w (Fin l.calls)
  gates : Gates run l.cost

variable {l : Level c} (r : Rep l)

/-- Value at one block -/
def Rep.block (y : Frame l r.key) : ℚ :=
  ∑ u, weight (r.run (y, u))

/-- Ticket summand (dyadic weight × product of block values; or zero) -/
def Rep.term (p : Ticket l r.key) (x : Tape c) : ℚ :=
  if p.ok then 2 ^ p.exp.val * ∏ b, r.block ((p.cmd b).frame x)
  else 0

/-- Represented function, summing over public indices -/
def Rep.eval (x : Tape c) : ℚ :=
  ∑ i, r.term (r.issue i) x

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
