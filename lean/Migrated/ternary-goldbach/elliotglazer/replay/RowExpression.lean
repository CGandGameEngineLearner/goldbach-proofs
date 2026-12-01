import RectTemplate
import FlexibleRows

open Real GoldbachEnergy GoldbachEnergy.MathExpr
noncomputable section
namespace GoldbachBoxes

def coords (s : Slab) (r : Box) (m : Nat) : Nat → ℚ
  | 0 => s.a | 1 => s.b | 2 => if s.factor=900 then 96/1000 else 88/1000
  | 3 => r.q0 | 4 => r.q1 | 5 => (r.radius:ℚ)/m | 6 => r.width
  | 7 => (r.lo:ℚ)/2^32 | 8 => (r.hi:ℚ)/2^32 | _ => 0

def geomOK (r : Box) (m : Nat) := decide (0 < m ∧ 0 < r.q0 ∧ 0 < r.radius ∧ r.radius≤9 ∧ 0 < r.width ∧ r.width≤18)

theorem mesh_from_expression (s : Slab) (r : Box) (m : Nat) (geom : geomOK r m=true)
    (value : (rectangleFormula m (decide (r.lo=0)) (decide (r.hi=0))).real
      (fun j => ((coords s r m j:ℚ):ℝ)) ≤ 0.315) : Box.withMesh s r m := by
  obtain ⟨hm,hq,ha,h9,hw,h18⟩ := of_decide_eq_true geom
  refine ⟨hm,hq,ha,h9,hw,h18,?_⟩
  let v : Nat → ℝ := fun j => coords s r m j
  change (rectangleFormula m _ _).real v ≤ _ at value
  unfold rectangleFormula at value
  have eqn := rectExpr_real v m r.q1 (.varRef 0) (.varRef 1) (.varRef 2) (.varRef 3)
    (.varRef 4) (.varRef 5) (.varRef 6) (.varRef 7) (.varRef 8) (decide (r.lo=0)) (decide (r.hi=0))
    (by simp [real,v,coords]) (by simp [real,v,coords] <;> positivity) (by simp [real,v,coords] <;> positivity)
    (by simp [real,v,coords] <;> positivity) (by simp [real,v,coords])
    (by simp [real,v,coords]) (by simp [real,v,coords])
  rw [eqn] at value
  have c96 : (96/1000:ℝ) = 0.096 := by norm_num
  have c88 : (88/1000:ℝ) = 0.088 := by norm_num
  by_cases hf : s.factor=900 <;> simpa [real,v,coords,Slab.allowance,hf,c96,c88] using value

#print axioms mesh_from_expression
end GoldbachBoxes
