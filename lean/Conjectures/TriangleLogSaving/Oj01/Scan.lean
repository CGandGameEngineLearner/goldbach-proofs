import Conjectures.TriangleLogSaving.Oj01.Plane

namespace OJOne

/-- Rows containing x and avoiding y. A subset of all such rows suffices. -/
def side (b : Bool) (x y : ℕ) :=
  (idx x).filter (fun i => (code b i).testBit x && !(code b i).testBit y)

def witnesses (b : Bool) (x y : ℕ) := side b x y ++ side b y x

/-- The two masks retain ordered pairs with zero or at most one
row keeping the pair together, respectively. -/
def scan (b : Bool) : List ℕ → ℕ × ℕ
  | [] => (full, full)
  | i :: is =>
    let s := scan b is
    let p := plane (code b i)
    (s.1 &&& p, (s.2 &&& p) ||| s.1)

def pairCheck (b : Bool) (x y : ℕ) :=
  (scan b (witnesses b x y)).2 == (2^(171*x+y) ||| 2^(171*y+x))

def pointCheck (x : ℕ) :=
  (List.range x).all fun y => pairCheck false x y && pairCheck true x y

def groupCheck (s n : ℕ) := (List.range' s n).all pointCheck

end OJOne
