import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Spill

open scoped Topology

variable {m b r C J K Z N D : ℕ} {X V d δ u : ℝ}
def valid (b m i : ℕ) (t : ℕ × ℕ) : Prop :=
  1 ≤ t.1 ∧ t.1+4 ≤ m ∧ t.2 < t.1 ∧
  i*m^2 ≤ b*t.1^2 ∧ b*(t.1+3)^2 < (i+1)*m^2

structure Plan (b r m C J : ℕ) (M : ℕ → ℕ → ℕ) (L R : ℕ → ℕ × ℕ) (x y : ℕ → ℕ) : Prop where
  bp : 1 ≤ b
  rp : 1 ≤ r
  size : C = (b*r)*J
  upper : 2*C ≤ m^2
  full : m^2 ≤ 2*C + 50*b*r*m
  pos : 1 ≤ J
  first : ∀ c < C, x c < b ∧ valid b m (x c) (L c)
  last : ∀ c < C, y c < b ∧ valid b m (y c) (R c)
  il : ∀ c < C, ∀ t < C, L c = L t → c = t
  ir : ∀ c < C, ∀ t < C, R c = R t → c = t
  mass : ∀ i < b, ∀ j < b,
    ((range C).filter fun c => x c = i ∧ y c = j).card = J*M i j


end Spill
