import E05Short

/-! The boolean predicate used in both files is exactly the two unit tests. -/
namespace Local33
def unit105 (x : Nat) : Bool := x%3 != 0 && x%5 != 0 && x%7 != 0

theorem unitTable : (List.range 105).all (fun x =>
    unit105 x == decide (Nat.Coprime x 105)) = true := by decide +kernel

theorem unitOK (x : Nat) : unit105 x = true ↔ Nat.Coprime x 105 := by
  have hv := List.all_eq_true.mp unitTable (x%105) (List.mem_range.mpr (by omega))
  have hx : unit105 (x%105) = unit105 x := by
    unfold unit105
    rw [show x%105%3=x%3 by omega,show x%105%5=x%5 by omega,show x%105%7=x%7 by omega]
  have hg : Nat.Coprime x 105 ↔ Nat.Coprime (x%105) 105 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm x 105, Nat.gcd_rec 105 x]
  rw [hx] at hv
  rw [hg,eq_of_beq hv,decide_eq_true_eq]

theorem passOK (x y : Nat) : pass x y = true ↔ Nat.Coprime x 105 ∧ Nat.Coprime y 105 := by
  rw [← unitOK,← unitOK]
  simp only [pass,unit105,ok,Bool.and_eq_true]
  grind

theorem e05Units (n s a : Nat) : ∃ r : Nat, r < 3 ∧
    3 ≤ ((List.range 11).filter (fun j =>
      let x := 2^s*(2*(a+(r+3*j))+1)
      decide (Nat.Coprime (x+104) 105 ∧
          Nat.Coprime ((n+1+105-(x%105))%105) 105))).length := by
  obtain ⟨r,hr,ht⟩ := e05short n s a
  refine ⟨r,hr,?_⟩
  have eq (x y : Nat) :
      pass x y = decide (Nat.Coprime x 105 ∧ Nat.Coprime y 105) := by
    apply Bool.eq_iff_iff.mpr
    rw [passOK,decide_eq_true_eq]
  simpa only [cm,residue,eq] using ht

#print axioms passOK
#print axioms e05Units
end Local33
