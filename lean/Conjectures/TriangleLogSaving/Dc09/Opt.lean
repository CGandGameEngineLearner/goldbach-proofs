import Conjectures.TriangleLogSaving.Dc09.Factor

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Dike

open scoped Topology

open Wdg Lanes
variable {K Z N D : ℕ} {X V d δ u : ℝ}
def opt (w : ℝ) := min (9/8*w) (9/26*H^2)
def val (K N t : ℕ) (X : ℝ) := (t:ℝ)*K / normC K N X
end Dike
