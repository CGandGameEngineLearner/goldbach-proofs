import Mathlib.Data.Nat.Basic

namespace H5

def ones (n : ℕ) : ℕ := (1 <<< n) - 1

def repeatBits (N d v : ℕ) : ℕ :=
  ones (d*(N/d+1)) / ones d * v

def multiple (N : ℕ) (rev : Bool) (u : ℕ) : ℕ :=
  let d := 2*u+3
  let i := if rev then N-1-(u+1) else u+1
  repeatBits N d (1 <<< (i % d)) ^^^ (1 <<< i)

def excludes (N : ℕ) (rev : Bool) : ℕ → ℕ
  | 0 => 0
  | u+1 => excludes N rev u ||| multiple N rev u

def sieveP : ℕ :=
  let v := excludes 262144 false 362
  (ones 262144 ^^^ (v &&& ones 262144)) &&& (ones 262144 - 3)

def sieveQ : ℕ :=
  let v := excludes 1048576 true 724
  ones 1048576 ^^^ (v &&& ones 1048576)

def reduceHalf (v k : ℕ) : ℕ := (v ||| (v >>> k)) &&& ones k

def project : ℕ → ℕ → ℕ
  | 0, v => v
  | k+1, v => project k (reduceHalf v (4096 <<< k))

def center (i : ℕ) : ℕ := 1048576 + 6*(i/2) + 4*(i % 2)

def qAt (k : ℕ) : ℕ := 2*(1048576-1-k)+1

def parityMask (P Q S : ℕ) (n : ℕ) : ℕ :=
  P &&& ((Q &&& (S ^^^ ones 1048576)) >>> (1048576 - n/2))

def available (P Q S : ℕ) (n : ℕ) : ℕ := project 6 (parityMask P Q S n)

end H5
