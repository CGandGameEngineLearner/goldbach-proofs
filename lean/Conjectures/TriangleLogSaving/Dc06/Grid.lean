import Conjectures.TriangleLogSaving.Dc06.Seed
import Conjectures.TriangleLogSaving.Dc06.Arc

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lanes

open scoped Topology

open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

def layer (K Z : ℕ) (V δ : ℝ) (j i : ℕ) :=
  band Z (Lanes.wide K i δ) (Lanes.pos K V δ j i)
def pipe (K Z N : ℕ) (V δ : ℝ) (j i : ℕ) :=
  arc Z N (Lanes.wide K i δ) (Lanes.pos K V δ j i) (Lanes.wide K (i+1) δ) (Lanes.pos K V δ j (i+1))
def net (K Z N : ℕ) (V δ : ℝ) (i : ℕ) :=
  (range K).biUnion fun j => pipe K Z N V δ j i

structure Grid (K Z N D : ℕ) (X V d δ : ℝ) : Prop extends Site K Z N D X V d δ where
  sizes : ∀ j < K, ∀ i ≤ 2*K+1,
    let U := Lanes.pos K V δ j i
    let b := Lanes.wide K i δ
    (100 ≤ U ∧ (Z:ℝ) ≤ U^4 ∧ (1+b)*U ≤ Z) ∧ (N:ℝ) < U^3 ∧
    1 ≤ b*(log Z)^3 ∧ b ≤ 1/100
  bands : ∀ j < K, ∀ i ≤ 2*K+1, ∀ p ∈ layer K Z V δ j i, D < p ↔ i = 0 ∨ i = 2*K+1
  apart : ∀ j < K, ∀ i ≤ 2*K+1, ∀ l < K, ∀ r ≤ 2*K+1,
    ∀ p ∈ layer K Z V δ j i, p ∈ layer K Z V δ l r →
      i = r ∧ (2 ≤ i → i < 2*K → j = l)
  rect : ∀ j < K, ∀ i ≤ 2*K,
    let P := Lanes.pos K V δ j
    let w := fun i => Lanes.wide K i δ
    X ≤ 2*(P i * P (i+1)) ∧ ((1+w i)*P i)*((1+w (i+1))*P (i+1)) ≤ X

end Lanes
