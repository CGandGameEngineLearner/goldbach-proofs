import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.CoordinateLists

namespace LanglandsGroups.ChevalleyAllTypes.Coords

/-- Base 16, with bias 8. Each coordinate is digit minus eight. -/
def digit (x i : ℕ) : ℕ := x / 16^i % 16

def coord (x i : ℕ) : Int := (digit x i : Int) - 8

/-- Product plus 64. Truncation is inactive, even at digits 0 and 15. -/
def term (a b : ℕ) : ℕ := a*b + 128 - 8*(a+b)

def inner (x y : ℕ) : ℕ :=
  term (digit x 0) (digit y 0) +
  term (digit x 1) (digit y 1) +
  term (digit x 2) (digit y 2) +
  term (digit x 3) (digit y 3) +
  term (digit x 4) (digit y 4) +
  term (digit x 5) (digit y 5) +
  term (digit x 6) (digit y 6) +
  term (digit x 7) (digit y 7)

def dot (x y : ℕ) : Int := (inner x y : Int) - 512
def norm (x : ℕ) := inner x x - 512

def eight (p : ℕ → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7

/-- k = 3 + <y,x∨>. The integer z is just a candidate. Check membership
and all eight reflection equations independently. -/
def checkReflection (xs : List ℕ) (x y : ℕ) : Bool :=
  inner x y == 512 ||
  let d := norm x
  let k := (2 * inner x y + 3*d - 1024) / d
  let z := y + k * 0x88888888 + 3*x - (k*x + 3 * 0x88888888)
  k*d + 1024 == 2 * inner x y + 3*d &&
    xs.contains z &&
    eight (fun i => digit z i + k * digit x i + 24 == digit y i + 3 * digit x i + k*8)

def closed (xs : List ℕ) : Bool := xs.all fun x => xs.all (checkReflection xs x)

def row (xs : List ℕ) (x : ℕ) (k : ℕ) := xs.countP (fun y => inner x y == k)

def stats (xs : List ℕ) (adj orth : ℕ) (x : ℕ) : Bool :=
  norm x == 8 && row xs x 520 == 1 && row xs x 516 == adj &&
  row xs x 512 == orth && row xs x 508 == adj && row xs x 504 == 1


set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem g2_geometry : g2.length = 12 ∧ g2.Nodup ∧
    g2.countP (fun x => norm x == 2) = 6 ∧
    g2.countP (fun x => norm x == 6) = 6 ∧ closed g2 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem f4_geometry : f4.length = 48 ∧ f4.Nodup ∧
    f4.countP (fun x => norm x == 4) = 24 ∧
    f4.countP (fun x => norm x == 8) = 24 ∧ closed f4 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem e6_geometry : e6.length = 72 ∧ e6.Nodup ∧
    e6.all (stats e6 20 30) = true ∧ closed e6 = true := by decide +kernel

end LanglandsGroups.ChevalleyAllTypes.Coords
