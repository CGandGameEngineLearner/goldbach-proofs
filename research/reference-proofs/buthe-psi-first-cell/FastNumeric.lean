module
public import NumericPageProof
public section
namespace ButheNumeric.Fast

@[expose] def mu (n : Nat) : Int :=
  let i := n-1
  Int.ofNat (slots (wordU (i/256)) 2 (i%256))-1
@[expose] def small (n : Nat) : Int :=
  let i := n-1
  if n=0 then 0 else Int.ofNat (slots (wordS (i/256)) 12 (i%256))-2048
@[expose] def big (n : Nat) : Int :=
  let i := n-1
  Int.ofNat (slots (wordL (i/128)) 20 (i%128))-524288

theorem mu_eq (n : Nat) : mu n=muValue n := by simp only [mu,wordU_eq]; rfl
theorem small_eq (n : Nat) : small n=smallValue n := by simp only [small,wordS_eq]; rfl
theorem big_eq (n : Nat) : big n=largeValue n := by simp only [big,wordL_eq]; rfl

@[expose] def fastTick (v i s k : Nat) : Int :=
  let q := v/k
  (if i*k ≤ 1000000 then big (i*k) else small q)+mu k*Int.ofNat (q-s)
theorem fast_eq (v i s k : Nat) : fastTick v i s k=ButheNumeric.tick v i s k := by
  simp only [fastTick,ButheNumeric.tick,big_eq,small_eq,mu_eq]

@[expose] def fastRun (v i s : Nat) : Nat→Nat→Int→Int
  | 0,_,acc => acc
  | n+1,k,acc => fastRun v i s n (k+1) (acc+fastTick v i s k)
theorem fast_run_eq (v i s n k : Nat) (acc : Int) : fastRun v i s n k acc=run v i s n k acc := by
  induction n generalizing k acc with
  | zero => rfl
  | succ n ih => rw [fastRun,run,fast_eq,ih]

theorem checkedFast {v i s a n : Nat} {z : Int} (hit : fastRun v i s n a 0=z) : SumOk v i s a n z :=
  checked ((fast_run_eq ..).symm.trans hit)

end ButheNumeric.Fast
