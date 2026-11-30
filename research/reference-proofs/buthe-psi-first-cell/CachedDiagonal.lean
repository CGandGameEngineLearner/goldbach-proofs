import DiagonalCheck

open Finset
namespace ButheAnchor.Seven

def cachedTick (v s u m k : ℕ) : ℤ :=
  let q := v/k
  (Int.ofNat (slots m 12 ((q-1)%256))-2048) +
  (Int.ofNat (slots u 2 ((k-1)%256))-1)*Int.ofNat (q-s)

def cachedRun (v s u m : ℕ) : ℕ→ℕ→ℤ→ℤ
  | 0,_,acc => acc
  | n+1,k,acc => cachedRun v s u m n (k+1) (acc+cachedTick v s u m k)

theorem cached_sum (v s u m n a : ℕ) (acc : ℤ) :
    cachedRun v s u m n a acc=acc+∑ j ∈ range n, cachedTick v s u m (a+j) := by
  induction n generalizing a acc with
  | zero => simp [cachedRun]
  | succ n ih =>
    rw [cachedRun,ih,sum_range_succ']
    simp only [Nat.add_zero]
    have eq : (∑ j ∈ range n,cachedTick v s u m (a+(j+1)))=
        ∑ j ∈ range n,cachedTick v s u m (a+1+j) := by
      apply sum_congr rfl; intro j _; rw [show a+(j+1)=a+1+j by omega]
    rw [eq]; abel

def cacheBounds (v i a n ub mb : ℕ) : Bool := decide (
  0<a ∧ R < i*a ∧ (a-1)/256=ub ∧ (a+n-2)/256=ub ∧
  0 < v/(a+n-1) ∧ (v/(a+n-1)-1)/256=mb ∧ (v/a-1)/256=mb)

theorem cached_row {v i s a n ub mb u m : ℕ} {total : ℤ}
    (bounds : cacheBounds v i a n ub mb=true)
    (hu : muWord ub=u) (hm : smallWord mb=m) (ok : cachedRun v s u m n a 0=total) :
    rowSum v i s a n=total := by
  simp only [cacheBounds,decide_eq_true_eq] at bounds
  obtain ⟨pos,big,ul,ur,qp,ml,mr⟩ := bounds
  rw [cached_sum,zero_add] at ok
  rw [←ok]
  apply sum_congr rfl
  intro j hj
  have jl := mem_range.mp hj
  have kpos : 0 < a+j := by omega
  have lb : v/(a+n-1) ≤ v/(a+j) := Nat.div_le_div_left (by omega) kpos
  have rb : v/(a+j) ≤ v/a := Nat.div_le_div_left (by omega) pos
  have ui : (a+j-1)/256=ub := by omega
  have mi : (v/(a+j)-1)/256=mb := by omega
  have ik := Nat.mul_le_mul_left i (show a ≤ a+j by omega)
  simp only [tick,lookupM,show ¬i*(a+j) ≤ R by omega,ite_false,smallValue,prefixValue,
    show v/(a+j)≠0 by omega,muValue,cachedTick,ui,mi,hu,hm]
  rfl

end ButheAnchor.Seven
