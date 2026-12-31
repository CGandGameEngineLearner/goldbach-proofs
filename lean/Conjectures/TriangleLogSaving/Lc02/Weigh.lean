import Conjectures.TriangleLogSaving.Lc02.Sieve
import Conjectures.TriangleLogSaving.Lc02.Keys

namespace LC02

def pk (z : ℕ) : ℕ := z / 16777216
def invKey (z : ℕ) : ℕ := z % 16777216

def masses (L : List ℕ) : ℕ := L.foldr (fun z x => pk z * x) 1

def groupKey : List ℕ := posit ++ negat ++ twice
def allKey : List ℕ := groupKey ++ extr

def weight (p : ℕ) : ℤ :=
  if D < p then 0
  else if masses posit % p = 0 then 1
  else if masses negat % p = 0 then -1
  else if masses twice % p = 0 then -2
  else 0

def markAt (r z i : ℕ) : ℕ :=
  let p := pk z
  let u := cell r i * invKey z % p
  if p < width then pulse p >>> u
  else if u = 0 then 1 else if p-u < width then 1 <<< (p-u) else 0

def markAny (r z : ℕ) : ℕ :=
  markAt r z 0 ||| markAt r z 1 ||| markAt r z 2

def cutAt (z : ℕ) : ℕ := (D*pk z - cell 0 2) / 30030

def markLast (r z : ℕ) : ℕ :=
  (markAt r z 2 >>> cutAt z) <<< cutAt z

def marks (r : ℕ) : ℕ :=
  (groupKey.foldl (fun b z => b ||| markAny r z) 0) |||
  (extr.foldl (fun b z => b ||| markLast r z) 0)

def dOK (x d : ℕ) : Bool :=
  if d = 0 then Nat.gcd x (masses allKey) == 1 else
    decide (2 ≤ d ∧ d < x ∧ x % d = 0 ∧ d ≤ x/d)

def approxW (x d : ℕ) : ℤ :=
  if d = 0 then 0 else (if D < x/d then 1 else 0) - weight d - weight (x/d)

def columnOK (j a b c : ℕ) : Bool :=
  dOK (cell j 0) a && dOK (cell j 1) b && dOK (cell j 2) c &&
  let y := approxW (cell j 0) a + approxW (cell j 1) b + approxW (cell j 2) c
  decide (y.natAbs ≤ if excepts.contains j then 1 else 0)

def recordR (r c : ℕ) : Bool :=
  let j := r + 15015 * (c % 262144)
  let a := c / 262144
  if a = 0 then decide (N ≤ 2 * cell j 2)
  else if a < 1048576 then
    let d := a / 3
    let x := N - cell j (a % 3)
    decide (2 ≤ d ∧ d < x ∧ x % d = 0)
  else
    let b := a-1048576
    columnOK j (b / 1048576 / 1048576) (b / 1048576 % 1048576) (b % 1048576)

def flags (cert : List ℕ) : ℕ :=
  cert.foldl (fun b c => b ||| (1 <<< (c % 262144))) 0

def checkR (r : ℕ) (cert : List ℕ) : Bool :=
  ((mask r &&& marks r &&& (marks r ^^^ flags cert)) == 0) &&
    cert.all (recordR r)

def blockOK (lo hi : ℕ) (f : ℕ → List ℕ) : Bool :=
  (List.range' lo (hi-lo)).all fun r => !(wheel r) || checkR r (f r)

def chooseAt (mid : ℕ) (f g : ℕ → List ℕ) (r : ℕ) :=
  if r < mid then f r else g r

end LC02
