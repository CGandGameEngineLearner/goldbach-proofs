import Mathlib.Data.Finset.Card

namespace LC06

abbrev Bits := Finset (Fin 5)

def bit (i : Fin 5) (b : Bits) : ℕ := if i ∈ b then 1 else 0

inductive Lit : (Bits → ℕ) → Prop
  | zero : Lit (fun _ => 0)
  | one : Lit (fun _ => 1)
  | pos (i : Fin 5) : Lit (bit i)
  | neg (i : Fin 5) : Lit (fun b => if i ∈ b then 0 else 1)

inductive Model (swapped : Bool) : (Bits → ℕ) → Prop
  | mono {f g : Bits → ℕ} (hf : Lit f) (hg : Lit g) :
      Model swapped (fun b => f b * g b)
  | add : Model swapped (fun b => bit 0 b + bit 1 b)
  | left (ht : swapped = true) :
      Model swapped (fun b => bit 0 b * bit 2 b + bit 1 b)
  | right (ht : swapped = true) :
      Model swapped (fun b => bit 0 b + bit 1 b * bit 2 b)

end LC06
