import Conjectures.TriangleLogSaving.Gi02.PriorBase

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace FArc

open scoped Topology

open DR AreaH
variable {n H T : ℕ} {a : ℝ}
structure Room (T n H : ℕ) : Prop where
  pos : 0 < H
  room : (T:ℝ)^12000 * H ≤ n
  gap : log n ≤ 8*log ((n:ℝ)/H)
  cop : ∀ b : ℕ, 1 ≤ b → b ≤ T^400 → H.Coprime b
end FArc
