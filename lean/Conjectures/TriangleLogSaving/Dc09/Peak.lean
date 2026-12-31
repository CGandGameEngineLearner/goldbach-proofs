import Conjectures.TriangleLogSaving.Dc09.Opt

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Dike

open scoped Topology

open Wdg Lanes
variable {K Z N D : ℕ} {X V d δ u : ℝ}

def peak (K N : ℕ) :=
  let X := N/2
  let D := (2^(K-1)*X-1).sqrt+1
  (range (N+1)).sup (fun t => if hit N K D t then t else 0)

def Estimate : Prop := ∀ {K Z N D : ℕ} {X V d δ u : ℝ}, Region K Z N D X V d δ u →
    D = (2^(K-1)*(N/2)-1).sqrt+1 →
    |val K N (peak K N) X - opt (K*δ^2)| ≤ 100*u
end Dike
