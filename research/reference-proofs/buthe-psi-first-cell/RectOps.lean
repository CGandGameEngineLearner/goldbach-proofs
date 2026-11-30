module
public import PackedCode
public import SparseRows
import all SparseRows
public section
namespace ButheNumeric.Rect

@[expose] def candidate (i k : Nat) : Int :=
  if i*k≤1000000 then Fast.big (i*k) else Fast.small (1000000000000/i/k)
@[expose] def page (i j : Nat) : Int :=
  let l:=Pack.multiplier i
  let m:=Pack.mask 1024
  Int.ofNat (Pack.part (Pack.word 1 1024 (j*1024+1)) m l) -
    Int.ofNat (Pack.part (Pack.word (-1) 1024 (j*1024+1)) m l)

def Sum (f : Nat→Int) (a n : Nat) (z : Int) := ∀ h : Nat→Int,
  (∀ k, h (k+1)=h k+f k) → h (a+n)=h a+z
@[expose] def fold (f : Nat→Int) : Nat→Nat→Int→Int
  | 0,_,z => z
  | n+1,a,z => fold f n (a+1) (z+f a)
private theorem eval_fold (f : Nat→Int) (a n : Nat) (z : Int)
    (h : Nat→Int) (step : ∀ k, h (k+1)=h k+f k) :
    h (a+n)+z=h a+fold f n a z := by
  induction n generalizing a z with
  | zero => rfl
  | succ n ih =>
    have t:=ih (a+1) (z+f a)
    rw [step a,show a+1+n=a+(n+1) by omega] at t
    rw [fold]; omega
theorem checked {f : Nat→Int} {a n : Nat} {z : Int} (ok : fold f n a 0=z) : Sum f a n z := by
  intro h step
  simpa only [Int.add_zero,ok] using eval_fold f a n 0 h step
theorem join {f : Nat→Int} {a n m : Nat} {z w : Int} (l : Sum f a n z)
    (r : Sum f (a+n) m w) : Sum f a (n+m) (z+w) := by
  intro h step
  rw [←Nat.add_assoc,r h step,l h step,Int.add_assoc]
theorem change_fold {f g : Nat→Int} {a n : Nat} (eq : ∀ j, a≤j → j<a+n → f j=g j) (acc : Int) :
    fold f n a acc=fold g n a acc := by
  induction n generalizing a acc with
  | zero => rfl
  | succ n ih =>
    rw [fold,fold,eq a (by omega) (by omega)]
    apply ih
    intro j l r; exact eq j (by omega) (by omega)

def Certified (i : Nat) := ∃ (K blocks : Nat) (s t : Int),
  blocks≤976 ∧ K≤1000000000000/i ∧ 1000000/i≤K ∧ K*(blocks*1024)≤1000000000000/i ∧
  1000000000000/i<(blocks*1024+1)*(K+1) ∧ Sum (candidate i) 1 K s ∧ Sum (page i) 0 blocks t ∧
  s+t-Fast.small (blocks*1024)*Int.ofNat K=1
theorem certify {i K blocks : Nat} {s t : Int}
    (bounds : decide (blocks≤976 ∧ K≤1000000000000/i ∧ 1000000/i≤K ∧
      K*(blocks*1024)≤1000000000000/i ∧ 1000000000000/i<(blocks*1024+1)*(K+1))=true)
    (left : Sum (candidate i) 1 K s) (right : Sum (page i) 0 blocks t)
    (val : s+t-Fast.small (blocks*1024)*Int.ofNat K=1) : Certified i := by
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true bounds
  exact ⟨K,blocks,s,t,a,b,c,d,e,left,right,val⟩

def Mixed (a b : Nat) := ∀ i, a≤i → i<b → ButheNumeric.Covered i ∨ Certified i
theorem from_sparse {a b : Nat} (old : Sparse a b) : Mixed a b := fun i l h => Or.inl (old i l h)
theorem rect_one {i : Nat} (ok : Certified i) : Mixed i (i+1) := by
  intro j l h
  obtain rfl : j=i := by omega
  exact Or.inr ok
theorem mixed_join {a b c : Nat} (l : Mixed a b) (r : Mixed b c) : Mixed a c := by
  intro i x y
  by_cases h : i < b
  · exact l i x h
  · exact r i (by omega) y

end ButheNumeric.Rect
