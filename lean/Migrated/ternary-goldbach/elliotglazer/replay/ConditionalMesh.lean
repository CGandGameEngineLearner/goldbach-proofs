import RowExpression
import CappedFormula
import ScaledBinding

open Real GoldbachEnergy
namespace GoldbachBoxes

theorem mesh_from_cap_using (unit : unitCap 68719476736 ≤ 304) (s : Slab) (r : Box) (m : Nat) (geom : geomOK r m=true)
    (ok : decide (0 < r.q1 ∧ r.q1 ≤ 68719476736 ∧ 0 ≤ s.b)=true)
    (value : (capFormula m (decide (r.lo=0)) (decide (r.hi=0))).real
      (fun j => ((coords s r m j:ℚ):ℝ)) ≤ 0.315) : Box.withMesh s r m := by
  obtain ⟨hm,hq,ha,h9,hw,h18⟩ := of_decide_eq_true geom
  obtain ⟨hq1,hM,hb⟩ := of_decide_eq_true ok
  letI : NeZero r.q1 := ⟨hq1.ne'⟩
  refine ⟨hm,hq,ha,h9,hw,h18,?_⟩
  apply (rectAmount_unit_cap hM unit (by exact_mod_cast hb : (0:ℝ) ≤ s.b)).trans
  let v : Nat → ℝ := fun j => coords s r m j
  change (capFormula m _ _).real v ≤ _ at value
  have h := capFormula_real v m r.q1 (decide (r.lo=0)) (decide (r.hi=0))
    (by simp [v,coords]) (by simp [v,coords] <;> positivity) (by simp [v,coords] <;> positivity)
    (by simp [v,coords] <;> positivity) (by simp [v,coords]) (by simp [v,coords]) (by simp [v,coords])
  rw [h] at value
  have c96 : (96/1000:ℝ) = 0.096 := by norm_num
  have c88 : (88/1000:ℝ) = 0.088 := by norm_num
  by_cases hf : s.factor=900 <;> simpa [v,coords,Slab.allowance,hf,c96,c88] using value

#print axioms mesh_from_cap_using
end GoldbachBoxes

open GoldbachEnergy GoldbachBoxes
namespace ScaledGrid

def coordTest (s : Slab) (r : Box) (m : Nat) (args : Array Int) :=
  decide (args.size=9) && (Array.range 9).all fun j => decide (rational (args.getD j 0)=coords s r m j)

theorem coordinates {s : Slab} {r : Box} {m : Nat} {args : Array Int}
    (ok : coordTest s r m args=true) (j : Nat) : val (args.getD j 0) = ((coords s r m j : ℚ):ℝ) := by
  obtain ⟨len,pass⟩ := Bool.and_eq_true_iff.mp ok
  have len' : args.size=9 := of_decide_eq_true len
  by_cases h : j < 9
  · have mem : j < (Array.range 9).size := by simpa using h
    have eqn : rational (args.getD j 0)=coords s r m j := of_decide_eq_true (by simpa using (Array.all_eq_true.mp pass) j mem)
    rw [←rational_cast,eqn]
  · have sz : ¬j < args.size := by simpa only [len'] using h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have zero : coords s r m (9+n)=0 := by rw [Nat.add_comm]; rfl
    simp [Array.getD,sz,zero]

theorem mesh_of_scaled_using (unit : unitCap 68719476736 ≤ 304) (s : Slab) (r : Box) (m : Nat) (args : Array Int)
    (coord : coordTest s r m args=true) (geom : geomOK r m=true)
    (rangeOK : decide (0 < r.q1 ∧ r.q1 ≤ 68719476736 ∧ 0 ≤ s.b)=true)
    (cap : (capFormula m (decide (r.lo=0)) (decide (r.hi=0))).real
      (fun j => val (args.getD j 0)) ≤ 0.315) : Box.withMesh s r m := by
  apply mesh_from_cap_using unit s r m geom rangeOK
  have eqn : (fun j => val (args.getD j 0)) = (fun j => ((coords s r m j:ℚ):ℝ)) :=
    funext (coordinates coord)
  rwa [←eqn]

#print axioms mesh_of_scaled_using
end ScaledGrid
