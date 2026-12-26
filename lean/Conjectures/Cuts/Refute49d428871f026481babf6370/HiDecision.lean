import Conjectures.Cuts.Refute49d428871f026481babf6370.HiRows
namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

def proper (p : Atom × Atom) (b : Atom) : Bool :=
  usable p b.t && fits p.1 p.2 b

def choices : List (List ℕ) := patterns ++ searchRows false

def candidates (p : Atom × Atom) : List Atom := (choices.flatMap cells).filter (proper p)

def incompatible (p : Atom × Atom) (a d : Atom) : Bool :=
  a.y == d.y || decide (6 < pop (a.y ||| d.y)) || !enters p.1 p.2 a d

def separate (p : Atom × Atom) : Bool :=
  (candidates p).all fun a => (candidates p).all (incompatible p a)

def extra (p : Atom × Atom) : Bool :=
  ss.all fun a => !proper p a || (a.y == mask [27,116] &&
    (((searchRows true).flatMap cells).filter (proper p)).all (incompatible p a))

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
theorem extra_ok : bases.all extra = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
theorem separate_ok : bases.all separate = true := by decide +kernel

end RH.Hi

