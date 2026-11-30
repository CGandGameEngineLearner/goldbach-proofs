module
public import RowIntroduction
public section
namespace ButheNumeric

def Split (n : Nat) : Prop := ∃ a b : Nat, 1<a ∧ 1<b ∧ a*b=n ∧ a.gcd b=1
def Covered (n : Nat) := Split n ∨ n=16384 ∨ Certified n
def Sparse (lo hi : Nat) := ∀ n, lo≤n → n<hi → Covered n

@[expose] def skipOK (i a : Nat) : Bool :=
  decide (1<a ∧ 1<i/a ∧ i%a=0 ∧ a.gcd (i/a)=1)
private theorem skip_correct {i a : Nat} (ok : skipOK i a=true) : Split i := by
  obtain ⟨p,q,d,g⟩ := of_decide_eq_true ok
  exact ⟨a,i/a,p,q,by have e:=Nat.mod_add_div i a; omega,g⟩

@[expose] def skips : Nat→Nat→Nat→Bool
  | 0,_,_ => true
  | n+1,i,w => skipOK i (w%512) && skips n (i+1) (w >>> 9)
theorem skip_interval {a n w : Nat} (hit : skips n a w=true) : Sparse a (a+n) := by
  induction n generalizing a w with
  | zero => intro i l h; omega
  | succ n ih =>
    simp only [skips,Bool.and_eq_true] at hit
    intro i l h
    by_cases e : i=a
    · exact e ▸ Or.inl (skip_correct hit.1)
    · exact ih hit.2 i (by omega) (by omega)

private theorem singleton {a : Nat} (h : Covered a) : Sparse a (a+1) := by
  intro i l u
  obtain rfl : i=a := by omega
  exact h
theorem certified_single {a : Nat} (h : Certified a) : Sparse a (a+1) :=
  singleton (Or.inr (Or.inr h))
theorem old_single : Sparse 16384 16385 := singleton (Or.inr (Or.inl rfl))
theorem sparse_join {a b c : Nat} (l : Sparse a b) (r : Sparse b c) : Sparse a c := by
  intro i x y
  by_cases h : i < b
  · exact l i x h
  · exact r i (by omega) y

end ButheNumeric
