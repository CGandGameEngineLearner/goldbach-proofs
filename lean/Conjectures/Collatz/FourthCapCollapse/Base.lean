import Conjectures.Collatz.ScaleProfile
import Conjectures.Collatz.FourthCutLift.Product

open Finset
open scoped Classical
open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch
namespace CapCollapse

abbrev K (n x : ℕ) := (words n x).card
abbrev sel (r n : ℕ) := starts (2*n) r
def Mix (n x y z : ℕ) : Prop :=
  (∀ j : ℕ, j < n → U j z % 2 = U j x % 2) ∧
  (∀ j : ℕ, j < n → U (n+j) z % 2 = U (n+j) y % 2)
noncomputable def E (n : ℕ) (S : Finset ℕ) : ℕ :=
  ((S ×ˢ S).filter (fun p => (∃ z ∈ S, Mix n p.1 p.2 z) ∧ (∃ z ∈ S, Mix n p.2 p.1 z))).card
def Bounded := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → U p x = x → x ≤ M
def mass (n y : ℕ) := (I (2*n)).filter (fun x => U (2*n) x = y)
def part (n y i : ℕ) := (mass n y).filter (fun x => K n x = i)
def q (d : ℕ) : ℕ := 2 * 3^(d-1)

end CapCollapse
