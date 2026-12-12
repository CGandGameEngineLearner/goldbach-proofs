import Local33

/-!
A 33-slot companion to the E05 residue predicate (not its 105-slot target).
The original Nat.Coprime checks are expressed as nonvanishing mod 3,5,7.
The right residue is defined before any subtraction that might truncate.
-/
namespace Local33
set_option maxHeartbeats 3000000

theorem scale (x y t : Nat) : pass (x+2*t) (y+2*t) = pass (53*x+t) (53*y+t) := by
  have a : (x+2*t)%3 = 0 ↔ (53*x+t)%3 = 0 := by omega
  have b : (x+2*t)%5 = 0 ↔ (53*x+t)%5 = 0 := by omega
  have c : (x+2*t)%7 = 0 ↔ (53*x+t)%7 = 0 := by omega
  have d : (y+2*t)%3 = 0 ↔ (53*y+t)%3 = 0 := by omega
  have e : (y+2*t)%5 = 0 ↔ (53*y+t)%5 = 0 := by omega
  have f : (y+2*t)%7 = 0 ↔ (53*y+t)%7 = 0 := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [pass,ok,bne_iff_ne,Bool.and_eq_true,ne_eq,a,b,c,d,e,f]

theorem powers (s x y : Nat) : ∃ r : Nat, r < 3 ∧
    3 ≤ ((List.range 11).filter
       (fun j => pass (x+2^s*(r+3*j)) (y+2^s*(r+3*j)))).length := by
  induction s generalizing x y with
  | zero =>
    obtain ⟨r,hr,ht⟩ := three x y
    refine ⟨r,hr,?_⟩
    simpa only [Nat.pow_zero,Nat.one_mul,Nat.add_assoc] using ht
  | succ s ih =>
    obtain ⟨r,hr,ht⟩ := ih (53*x) (53*y)
    refine ⟨r,hr,?_⟩
    simpa only [Nat.pow_succ, Nat.mul_comm (2^s) 2, Nat.mul_assoc, scale] using ht

def residue (n x : Nat) : Bool :=
  pass (x+104) ((n+1+105-(x%105))%105)

theorem reflect (n x : Nat) :
    residue n x = pass (x+104) (104*(n+1)+x) := by
  have a : ((n+1+105-(x%105))%105)%3 = 0 ↔ (104*(n+1)+x)%3 = 0 := by omega
  have b : ((n+1+105-(x%105))%105)%5 = 0 ↔ (104*(n+1)+x)%5 = 0 := by omega
  have c : ((n+1+105-(x%105))%105)%7 = 0 ↔ (104*(n+1)+x)%7 = 0 := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [residue,pass,ok,bne_iff_ne,Bool.and_eq_true,ne_eq,a,b,c]

def cm (n s a i : Nat) : Bool :=
  residue n (2^s*(2*(a+i)+1))

theorem expand (n s a i : Nat) : cm n s a i =
    pass ((2^s*(2*a+1)+104)+2^(s+1)*i) ((104*(n+1)+2^s*(2*a+1))+2^(s+1)*i) := by
  unfold cm
  rw [reflect,show 2*(a+i)+1=2*a+1+2*i by omega, Nat.mul_add (2^s),
    Nat.pow_succ,Nat.mul_assoc (2^s) 2 i]
  rw [Nat.add_right_comm (2^s*(2*a+1)),Nat.add_assoc (104*(n+1))]

/-- The residue statement does not require n even or s positive. -/
theorem e05short (n s a : Nat) : ∃ r : Nat, r < 3 ∧
    3 ≤ ((List.range 11).filter (fun j => cm n s a (r+3*j))).length := by
  obtain ⟨r,hr,ht⟩ := powers (s+1) (2^s*(2*a+1)+104) (104*(n+1)+2^s*(2*a+1))
  refine ⟨r,hr,?_⟩
  simpa only [expand] using ht

theorem cmSharp : ((List.range 32).filter (cm 374 1 31)) = [14,17] := by decide
theorem cmLast : ((List.range 33).filter (cm 374 1 31)) = [14,17,32] := by decide
#print axioms e05short
#print axioms cmSharp
#print axioms cmLast
end Local33
