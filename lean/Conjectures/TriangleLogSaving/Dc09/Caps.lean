import Conjectures.TriangleLogSaving.Dc09.Mesh

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Dike

open scoped Topology

open Wdg Lanes
variable {K Z N D : ℕ} {X V d δ u : ℝ}
def price (K N : ℕ) (X : ℝ) (u : ℝ) := normC K N X * (1-30*u) * (wid K u)^2
def flowAsk (K N : ℕ) (X δ u : ℝ) :=
   ⌊price K N X u * (2 * target K (edgeN K δ) u - 100*(K:ℝ)^2)⌋₊
def F (K Z : ℕ) (V d u : ℝ) (U : ℕ → Set ℕ) (i x : ℕ) (b : Bool) :=
    frac Z (spanH (wid K u)) (baseP K V d u i x b) (U i)
def mean (K Z : ℕ) (V d u : ℝ) (U : ℕ → Set ℕ) (i x : ℕ) :=
    if i=0 then (1:ℝ) else if i=2*K+1 then 0 else if x < K^2 then
      (F K Z V d u U i x true + F K Z V d u U i x false) / 2 else 0
def payment (K Z N : ℕ) (V d u : ℝ) (U : ℕ → Set ℕ) (i x y : ℕ) (b : Bool) :=
   ((block K Z N V d u i x y b).filter fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card
end Dike
