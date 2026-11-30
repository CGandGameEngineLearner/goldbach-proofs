import MertensHyperbola
import BigValues

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

def lookupM (v i k : ℕ) : ℤ :=
  if i*k ≤ R then largeValue (i*k) else smallValue (v/k)
def tick (v i s k : ℕ) : ℤ := lookupM v i k + muValue k * Int.ofNat (v/k-s)
def rowSum (v i s a n : ℕ) := ∑ j ∈ range n, tick v i s (a+j)

def tickRun (v i s : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0,_,acc => acc
  | len+1,k,acc => tickRun v i s len (k+1) (acc+tick v i s k)

theorem run_sum (v i s len k : ℕ) (acc : ℤ) :
    tickRun v i s len k acc=acc+rowSum v i s k len := by
  induction len generalizing k acc with
  | zero => simp [tickRun,rowSum]
  | succ n ih =>
    rw [tickRun,ih]
    simp only [rowSum,sum_range_succ',Nat.add_zero]
    have h : (∑ j ∈ range n,tick v i s (k+(j+1))) =
        ∑ j ∈ range n,tick v i s (k+1+j) := by
      apply sum_congr rfl; intro j _; rw [show k+(j+1)=k+1+j by omega]
    rw [h]; abel

theorem run_cert {v i s len k : ℕ} {sum : ℤ} (h : tickRun v i s len k 0=sum) :
    rowSum v i s k len=sum := by simpa only [run_sum,zero_add] using h

theorem row_join {v i s a n m : ℕ} {l r : ℤ}
    (h : rowSum v i s a n=l) (j : rowSum v i s (a+n) m=r) :
    rowSum v i s a (n+m)=l+r := by
  unfold rowSum at *
  rw [sum_range_add,h,←j]; simp only [Nat.add_assoc]

private theorem ioc_ones {T : Type*} [AddCommMonoid T] (f : ℕ→T) (n : ℕ) :
    ∑ k ∈ Ioc 0 n,f k=∑ j ∈ range n,f (1+j) := by
  induction n with
  | zero => simp
  | succ n h => rw [sum_Ioc_succ_top (Nat.zero_le _),sum_range_succ,h,Nat.add_comm 1 n]

def TrueAt (i : ℕ) := largeValue i=mertens (A/i)
def ValidRow (i : ℕ) := rowSum (A/i) i (A/i).sqrt 1 (A/i).sqrt=1
def Span (p : ℕ→Prop) (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → p i
theorem span_join {p : ℕ→Prop} {lo cut hi : ℕ} (h : Span p lo cut) (t : Span p cut hi) :
    Span p lo hi := by
  intro i l r
  by_cases c : i < cut
  · exact h i l c
  · exact t i (by omega) r

theorem row_sound {i : ℕ} (hi : 0 < i) (bound : i ≤ R)
    (smallOK : ∀ n ≤ R, smallValue n=mertens n)
    (muOK : ∀ n, 0 < n → n ≤ R → muValue n=μ n)
    (children : ∀ k, 1 < k → i*k ≤ R → TrueAt (i*k))
    (cert : rowSum (A/i) i (A/i).sqrt 1 (A/i).sqrt=1) : TrueAt i := by
  let v := A/i
  have vp : 0 < v := Nat.div_pos (bound.trans (by decide : R≤A)) hi
  have root : R=A.sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  have sq : v.sqrt ≤ R := root ▸ Nat.sqrt_le_sqrt (Nat.div_le_self A i)
  have recEq : (∑ k ∈ Ioc 0 v.sqrt, tick v i v.sqrt k)=1 := by
    rw [ioc_ones]; exact cert
  have first := diagonal_sound vp (lookupM v i) muValue (hu:=fun k p h => muOK k p (h.trans sq))
    (hc:=recEq)
  have hh : lookupM v i 1=mertens v := by
    apply first
    intro k hk _
    unfold lookupM
    have vdiv : v/k=A/(i*k) := Nat.div_div_eq_div_mul A i k
    split_ifs with h
    · rw [vdiv]; exact children k hk h
    · apply smallOK
      rw [vdiv]
      exact (Nat.div_le_div_left (by omega : R ≤ i*k) (by decide : 0 < R)).trans (by decide)
  simpa [TrueAt,lookupM,bound,v] using hh

/-- One progression of indices is closed under every dependency of its rows. -/
theorem family_sound {step : ℕ} (pos : 0 < step)
    (smallOK : ∀ n ≤ R, smallValue n=mertens n)
    (muOK : ∀ n, 0 < n → n ≤ R → muValue n=μ n)
    (rows : ∀ j, 0 < j → step*j ≤ R →
      rowSum (A/(step*j)) (step*j) (A/(step*j)).sqrt 1 (A/(step*j)).sqrt=1)
    {j : ℕ} (jp : 0 < j) (hb : step*j ≤ R) : TrueAt (step*j) := by
  generalize heq : R-step*j=distance
  induction distance using Nat.strong_induction_on generalizing j with
  | ind d ih =>
    apply row_sound (Nat.mul_pos pos jp) hb smallOK muOK _ (rows j jp hb)
    intro k hk hkR
    have prod := Nat.mul_pos pos jp
    have gt : step*j < step*j*k := by
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hk prod
    rw [Nat.mul_assoc] at hkR gt ⊢
    exact ih (R-step*(j*k)) (by omega) (Nat.mul_pos jp (by omega)) hkR rfl

end ButheAnchor.Seven
