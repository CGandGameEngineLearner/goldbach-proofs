import Mathlib.Data.Nat.Prime.Basic

/- Apache-2.0. Products of divisors become cyclic shifts of exponent sets.
Each branch computes both directed endpoints together. -/
namespace OrdinaryQ

def unitN : ℕ := 10^20

abbrev RowData := ℕ × ℕ × ℕ

def indexOf (p l x : ℕ) : ℕ :=
  if Nat.ble (2*x) p then (l >>> (11*x)) &&& 2047
  else Nat.mod (((l >>> (11*(p-x))) &&& 2047) + (p-1)/2) (p-1)

def walk (p g l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, x => x == 1
  | k+1, i, x => indexOf p l x == i && walk p g l k (i+1) (Nat.mod (x*g) p)

def valid (r : RowData) : Bool :=
  let (p,g,l) := r
  indexOf p l (p-1) == (p-1)/2 && walk p g l (p-1) 0 1

def turn (n r m : ℕ) : ℕ :=
  m ||| (((m <<< r) ||| (m >>> (n-r))) &&& ((1 <<< n)-1))

def mask (p l : ℕ) : List ℕ → ℕ
  | [] => 1 ||| (1 <<< ((p-1)/2))
  | q :: qs => turn (p-1) (indexOf p l (Nat.mod q p)) (mask p l qs)

def activeRow (L : List ℕ) (f : ℕ) (a : RowData) : Bool :=
  let p := a.1
  !(f.testBit p) && (p == 3 || mask p a.2.2 L == (1 <<< (p-1))-1)

def query (L : List ℕ) (f size : ℕ) (rs : List RowData) : List ℕ :=
  ((rs.takeWhile fun a => a.1 ≤ 2*size+1).filter (activeRow L f)).map Prod.fst

inductive Guide where
  | leaf
  | fork (ends : ℕ) (more : List (ℕ × Guide))

def descend (ends : ℕ) (more : List (ℕ × Guide)) (p : ℕ) : Guide :=
  if ends.testBit p then .fork 0 [] else (more.lookup p).getD .leaf

def merge (p : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  ((unitN+(p-1)*(a.1+p*b.1))/(p*p),(unitN+(p-1)*(a.2+p*b.2))/(p*p)+1)

def runList (next : ℕ → ℕ → ℕ → ℕ × ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, _ => (0,0)
  | p :: ps, f, t =>
    let f' := f ||| (1 <<< p)
    let t' := t - unitN/(p*p)
    merge p (next p f' t') (runList next ps f' t')

def run (rs : List RowData) : ℕ → Guide → List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, _, t => (0,t)
  | _+1, .leaf, _, _, _, t => (0,t)
  | k+1, .fork ends more, L, size, f, t =>
    if 961 < 2*size+1 then (0,t) else
    runList (fun p => run rs k (descend ends more p) (p::L) (size*2))
      (query L f size rs) f t

end OrdinaryQ
