module

public import EHP.Certificates.FiniteCircleData

@[expose] public section
namespace EHP.Certificates

/-- On a closed interval of half-diameters, the root and chord-center
fields are lower bounds. The radius is an upper bound on half the
distance from the midpoint of the circular arc to either endpoint. -/
structure CircularArcCell where
  upper : ℚ
  root : ℚ
  center : ℚ
  radius : ℚ

def CircularArcCell.validWith (c : CircularArcCell) (pairBound : ℚ → ℚ) (n : ℕ) (A L K gap a : ℚ) : Prop :=
  0 < a ∧ a ≤ c.upper ∧ c.upper ≤ 6/7 ∧ 0 ≤ c.root ∧ c.root^n ≤ a ∧
  0 ≤ c.center ∧ c.center^2+c.upper^2 ≤ 1 ∧ 0 < c.radius ∧
  (63/50)*c.radius ≤ 1 ∧ 2-2*c.center ≤ 4*c.radius^2 ∧
  gap ≤ L*c.root*pairBound c.center +
    (157/25)*A*(circleCoefficient n)^2*
      (max 0 (circleCoefficient n*c.center-K*((63/50)*c.radius)))^2

instance instDecidableCircularArcCellValidWith (c : CircularArcCell) (pairBound : ℚ → ℚ) (n : ℕ) (A L K gap a : ℚ) :
    Decidable (c.validWith pairBound n A L K gap a) := by unfold CircularArcCell.validWith; infer_instance

def CircularArcCell.coversWith (pairBound : ℚ → ℚ) (n : ℕ) (A L K gap right : ℚ) : ℚ → List CircularArcCell → Bool
  | _, [] => false
  | a, c::cs => decide (c.validWith pairBound n A L K gap a) &&
      (decide (right ≤ c.upper) || CircularArcCell.coversWith pairBound n A L K gap right c.upper cs)

abbrev CircularArcCell.covers (n : ℕ) := CircularArcCell.coversWith (fun C => 1+(C/n)^2) n

end EHP.Certificates
