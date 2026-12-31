import Conjectures.TriangleLogSaving.Dc06.Base

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Spill

open scoped Topology

open Lanes Wdg
variable {m b r C J K Z N D : ℕ} {X V d δ u : ℝ}
variable {M : ℕ → ℕ → ℕ} {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}

structure Route (m K Z N D : ℕ) (X V d δ η : ℝ) (s t : ℕ × ℕ) : Prop extends Env m K Z N D X V d δ η where
  size : ∀ l < K, ∀ i ≤ 2*K+1, sizeOK Z (width m K i δ) (mark m K s t l i V d δ) ∧
    (N:ℝ) < (mark m K s t l i V d δ)^3
  prodOK : ∀ l < K, ∀ i ≤ 2*K,
    let v := fun i => mark m K s t l i V d δ
    let a := fun i => width m K i δ
    X ≤ 2*(v i*v (i+1)) ∧ ((1+a i)*v i)*((1+a (i+1))*v (i+1)) ≤ X
  edge : ∀ l < K, ∀ i ≤ 2*K+1, ∀ p ∈ level m K Z s t l i V d δ,
    D < p ↔ i = 0 ∨ i = 2*K+1

theorem safeLane (g : Env m K Z N D X V d δ u) {c j : ℕ}
    (hc : c < m^2) (hj : j < K/m^2) : lane m K c j < K := by
  have := g.mp
  have h : (c+1)*(K/m^2) ≤ K :=
    (Nat.mul_le_mul_right _ hc).trans (Nat.mul_div_le K (m^2))
  rw [Nat.add_mul,one_mul] at h
  unfold lane
  omega

end Spill
