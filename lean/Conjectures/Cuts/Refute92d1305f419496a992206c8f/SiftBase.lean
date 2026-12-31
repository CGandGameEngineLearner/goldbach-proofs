import Conjectures.TriangleLogSaving.Gr05.Bank

open Finset
open scoped Classical
noncomputable section
namespace AsymG
open Crown

def dens (N : ℕ) (H : Finset ℤ) : ℝ :=
  ∏ p ∈ (Y N).primesLE, (1-((H.image fun a : ℤ => (a : ZMod p)).card:ℝ)/p)

def sifted (N l u : ℕ) (H : Finset ℤ) :=
  (Icc l u).filter fun (z : ℕ) => ∀ a ∈ H, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ (z:ℤ)+a

end AsymG
