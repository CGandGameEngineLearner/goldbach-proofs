import Conjectures.TriangleLogSaving.Oj02.Choices
namespace OJ.Alg
open Finset

def fits (m v : ℕ) : Bool := (m &&& (2^171 - 1)) &&& v == (m &&& (2^171 - 1))

def normalize (f : ℕ → ℕ) (v : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) v (f 0) (fun n => f (n+1))

def walk (f : ℕ → ℕ) (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::ms => (if fits m v then normalize f (v ^^^ m) else 0) + walk f v ms

def order : List ℕ := [170,34,61,67,79,39,78,10,95,154,124,112,45,51,105,44,96,7,77,40,9]
def pivot (v : ℕ) := (order.find? (fun x => v.testBit x)).getD 0
def starting (x : ℕ) := ordinary.filter (fun m => m.testBit x)

def normals : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, v => (n+1) * walk (normals n) v (starting (pivot v))

def series : List (List ℕ) → ℕ → ℕ
  | [], _ => 1
  | a::as, v => walk (series as) v a

def bans (i : ℕ) : ℕ := 
  if i = 30 then 0x10000001000000080008200000000200 else
  if i = 37 then 0x4000400000010000000000060000008110000000000 else
  if i = 47 then 0x2008000e0000000100000000000 else
  if i = 103 then 0x400000000010000000040080000000400000400 else
  if i = 121 then 0x800000082000000400000000 else
  if i = 173 then 0x10000000020000008010000000680 else
  0
def keep (i m : ℕ) : Bool := m &&& bans i == 0
def good (i : ℕ) : List ℕ := (choices i).filter (keep i)
def slots : List ℕ := [37,173,30,47,103,121]
def survCount (m : ℕ) := series (slots.map good) (xMask ^^^ m)
def fullCount (m : ℕ) := normals 6 (xMask ^^^ m)

end OJ.Alg
