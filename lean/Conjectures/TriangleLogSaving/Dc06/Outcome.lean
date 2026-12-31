import Conjectures.TriangleLogSaving.Dc06.Base

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Spill

open scoped Topology

open Lanes Wdg
variable {m b r C J K Z N D : ℕ} {X V d δ u : ℝ}
variable {M : ℕ → ℕ → ℕ} {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}

def Success (b r K N D : ℕ) (V δ ε : ℝ) (M : ℕ → ℕ → ℕ) : Prop :=
 let F := fine N
 let B := (ends N D).card
 let bin := bin b V δ
 0 < B ∧ ∃ (t : ℕ) (v : ℕ → ℕ → ℕ), 0 < t ∧ t ≤ (F.filter Nat.Prime).card ∧
 (1-ε)*B ≤ 2*(t:ℝ) ∧
 (∀ j < t, D < v j 0 ∧ D < v j (2*K+1) ∧
  (∀ i ≤ 2*K+1, (v j i).Prime) ∧ (∀ i ∈ Finset.Icc 1 (2*K), v j i ≤ D) ∧
  ∀ i < 2*K+1, v j i * v j (i+1) ∈ F) ∧
 Set.InjOn (fun z : ℕ × ℕ => v z.1 z.2 * v z.1 (z.2+1)) {z | z.1 < t ∧ z.2 < 2*K+1} ∧
 ∀ i < b, ∀ j < b,
  let n := ((Finset.range t).filter fun a => bin (v a 1) = i ∧ bin (v a (2*K)) = j).card
  |2*(n:ℝ)/B - (M i j:ℝ)/(b*r:ℕ)| ≤ ε/(b:ℝ)^2
end Spill
