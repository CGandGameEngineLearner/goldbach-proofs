import Conjectures.TriangleLogSaving.Gi02.Base

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PhaseWin

open scoped Topology

def R (s : ℕ → Finset (ℕ × ℕ)) := s = single ∨ s = early ∨ s = late ∨ s = comp
def ok (B c : ℝ) (S T : ℕ → Finset (ℕ × ℕ)) (n : ℕ) :=
  ∀ z : ℝ, ‖mass (S n) z - (c:ℂ)*mass (T n) z‖*(log n)^2 ≤ B*n
def diffAt (S T : ℕ → Finset (ℕ × ℕ)) (c : ℝ) (n : ℕ) (z : ℝ) :=
  ‖mass (gate (S n) n) z - (c:ℂ)*mass (gate (T n) n) z‖
def allThree (c d e : ℝ) (n : ℕ) (z : ℝ) :=
  diffAt late early c n z + diffAt comp early d n z + diffAt early single e n z
def before (c d e : ℝ) := ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, Even n →
  ok B c late early n ∧ ok B d comp early n ∧ ok B e early single n
def after (c d e : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ θ : ℝ,
    let bad := ((Ico x (2*x)).filter Even).filter fun n =>
      ∃ a : ℝ, |a-θ| * (x:ℝ) ≤ 1 ∧ (x:ℝ) < allThree c d e n a * (log x)^((17:ℝ)/8)
    (bad.card:ℝ)*(log x)^((1:ℝ)/4) ≤ K*x
end PhaseWin
