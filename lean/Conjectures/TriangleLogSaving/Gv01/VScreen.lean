import Conjectures.TriangleLogSaving.Gv01.Local

namespace GV01

def px : List ℕ := [0,11,12,20,32,36,38]
def py : List ℕ := [0,9,24,33,45,51,53,59]

def anyShift (v t : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: ls => if i ≤ t then (v >>> (t-i)) ||| anyShift v t ls else anyShift v t ls

def supportAt (X Y t : ℕ) : ℕ := anyShift X t py ||| anyShift Y t px

def demands (X Y base : ℕ) : List ℕ → ℕ
  | [] => base
  | t :: ts => supportAt X Y t &&& demands X Y base ts

def screen (X Y : ℕ) : ℕ :=
  (X ^^^ Y) &&& (demands X Y X px ||| demands X Y Y py)

def central (X Y : ℕ) : ℕ :=
  ((screen X Y >>> 62) % (2^1999863)) <<< 62

end GV01
