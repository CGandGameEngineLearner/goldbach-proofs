import Conjectures.TriangleLogSaving.Pa03.Matrix

namespace PA3

/- Compatibility must hold across the whole fiber, not just within
   a single pair of signals. -/
def adj (i h : ℕ) : Bool :=
  let a := ouRM i
  let b := ouRM h
  i == h || ((a &&& b) != 0 && (a &&& b) != a && (a &&& b) != b)

def graph (a b c : ℕ) : Bool :=
  adj a b && adj a c && adj b c && adj b a && adj c a && adj c b

def link (n m : Node) : Bool :=
  n.2.all fun i => m.2.all fun l => adj i l

def supports (j : ℕ) (n : Node) : Bool :=
  (List.range 181).all fun e =>
    !possible j n.1 e || (scale j n.1 != 0 &&
      n.2.all fun i => decide (i < 181) && value j n.1 e i != 0)

/- Disagreement of squared minors rules out simultaneous changes:
   a flip at i has squared size 4 * (original reading at i)^2. -/
def incompatible (j h : ℕ) (n m : Node) (e : ℕ) : Bool :=
  n.2.any fun i => m.2.contains i && n.2.any fun l => m.2.contains l &&
    (value j n.1 e i * value h m.1 e l)^2 != (value j n.1 e l * value h m.1 e i)^2

def leftN : Node := ((128,135,182), [128,135])
def rightN : Node := ((135,160,181), [135,160])
def lastN : Node := ((135,181,182), [135])

def excludePair (a b : Node) : Bool :=
  (a == leftN && b == rightN) || !link a b ||
    (List.range 181).all fun e =>
      !possible 181 a.1 e || !possible 182 b.1 e || incompatible 181 182 a b e

def excludeLast (c : Node) : Bool :=
  c == lastN || (List.range 181).all fun e =>
    !possible 181 leftN.1 e || !possible 182 rightN.1 e || !possible 183 c.1 e ||
    incompatible 181 183 leftN c e || incompatible 182 183 rightN c e

def onlyThree (i : ℕ) : Bool := !(adj i 128 && adj i 135 && adj i 160) ||
  (i == 128 || i == 135 || i == 160)

def lastCheck (e : ℕ) : Bool := !possible 181 leftN.1 e ||
  !possible 182 rightN.1 e || !possible 183 lastN.1 e ||
    (value 181 leftN.1 e 182 != 0 && value 183 lastN.1 e 182 != 0)

end PA3
