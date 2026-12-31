import Conjectures.TriangleLogSaving.Gu10.Balance
import Conjectures.TriangleLogSaving.Gu10.Upper
import Conjectures.TriangleLogSaving.Gu10.Lower

theorem Conjectures.TriangleLogSaving.Gu10 : (open scoped Classical in
let feasible := fun (balanced : Bool) (g : ℝ) =>
  ∃ (k : ℕ) (p t : Fin k → ℝ),
   (∀ i, 0 ≤ p i ∧ (t i = 0 ∨ (1/4 ≤ t i ∧ t i ≤ 1/2) ∨ t i = 1)) ∧
   (∑ i, p i) = 1 ∧ (∑ i, if t i = 0 then p i else 0) = g ∧
   (balanced = true → 0 ≤ ∑ i, if 1/4 ≤ t i ∧ t i ≤ 1/2 then
       p i * t i * (8*t i - 3) else 0) ∧
   (∀ u v : ℝ, 0 ≤ ∑ i, p i * (t i - 1/10) * (u + v*t i)^2)
let z := (Real.sqrt (11/40) + Real.sqrt (9/10)) /
   ((3/8)*Real.sqrt (11/40) + Real.sqrt (9/10))
let h := (9/10:ℝ)*(z-1)^2
IsGreatest {g : ℝ | feasible false g} (729/1690) ∧
IsGreatest {g : ℝ | feasible true g} (h/(h+1/10))) := by
  intro feasible z h
  obtain ⟨hz,ht,he,l,hl,hb⟩ := SOpt.bal
  have hv : ((9/10:ℝ)*(40/31-1)^2)/((9/10)*(40/31-1)^2+1/10) = 729/1690 := by norm_num
  constructor
  · rw [← hv]
    refine ⟨SOpt.lower false (13/40) (40/31) (by norm_num) (by norm_num) (by simp)
      (by norm_num) (by norm_num) (by norm_num),?_⟩
    exact fun _ h' => SOpt.ub false _ _ le_rfl (fun _ => rfl) SOpt.plain _ h'
  · exact ⟨SOpt.lower true (3/8) z (by norm_num) (by norm_num) (fun _ => rfl) hz ht he,
      fun _ h' => SOpt.ub true z l hl (by simp) hb _ h'⟩
