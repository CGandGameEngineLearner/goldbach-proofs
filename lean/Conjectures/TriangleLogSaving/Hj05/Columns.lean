import Conjectures.TriangleLogSaving.Hj05.Mask
namespace H5

def sqs (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | x+1 => sqs p x ||| (1 <<< (x*x % p))

def signal (p u k : ℕ) : Bool :=
  if p = 2 then decide (qAt k % 8 = 3 ∨ qAt k % 8 = 5)
  else (!(u.testBit (qAt k % p))) ^^ (decide (p % 4 = 3 ∧ qAt k % 4 = 3))

def word (p u : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => word p u k ||| (if signal p u k then (1 <<< k) else 0)

def periodWord (p : ℕ) := word p (sqs p p) (2*p)

def columns (p : ℕ) : ℕ := repeatBits 1048576 (2*p) (periodWord p)

end H5
