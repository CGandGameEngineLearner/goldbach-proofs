module
public import NumericTables
public section
namespace ButheNumeric

@[expose] def tick (v i s k : Nat) : Int :=
  let q := v/k
  (if i*k ≤ 1000000 then largeValue (i*k) else smallValue q)+muValue k*Int.ofNat (q-s)

@[expose] def run (v i s : Nat) : Nat→Nat→Int→Int
  | 0,_,acc => acc
  | n+1,k,acc => run v i s n (k+1) (acc+tick v i s k)

def SumOk (v i s a n : Nat) (z : Int) : Prop :=
  ∀ h : Nat→Int, (∀ k, h (k+1)=h k+tick v i s k) → h (a+n)=h a+z

private theorem run_eq (v i s n a : Nat) (acc : Int) (h : Nat→Int)
    (step : ∀ k, h (k+1)=h k+tick v i s k) :
    h (a+n)+acc=h a+run v i s n a acc := by
  induction n generalizing a acc with
  | zero => rfl
  | succ n ih =>
    have t := ih (a+1) (acc+tick v i s a)
    rw [step a,show a+1+n=a+(n+1) by omega] at t
    rw [run]; omega

theorem checked {v i s a n : Nat} {z : Int} (hit : run v i s n a 0=z) : SumOk v i s a n z := by
  intro h step
  simpa only [Int.add_zero,hit] using run_eq v i s n a 0 h step

theorem join {v i s a n m : Nat} {z w : Int} (l : SumOk v i s a n z)
    (r : SumOk v i s (a+n) m w) : SumOk v i s a (n+m) (z+w) := by
  intro h step
  rw [←Nat.add_assoc,r h step,l h step,Int.add_assoc]

def Certified (i : Nat) : Prop :=
  ∃ s, s*s ≤ 1000000000000/i ∧ 1000000000000/i < (s+1)*(s+1) ∧
    SumOk (1000000000000/i) i s 1 s 1

def Rows (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → i=16384 ∨ i=16385 ∨ Certified i
theorem rows_join {a b c : Nat} (x : Rows a b) (y : Rows b c) : Rows a c := by
  intro i l u
  by_cases h : i < b
  · exact x i l h
  · exact y i (by omega) u

end ButheNumeric
