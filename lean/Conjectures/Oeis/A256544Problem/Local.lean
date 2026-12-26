
-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

/-! Bounded residue checks for the rotation graph. All data are natural
numbers. The correctness arguments are independent of the supplied tables. -/
namespace Triad.Local

def force {α : Sort _} (v : Nat) (f : Nat → α) :=
  match v with
  | 0 => f 0
  | n+1 => f (n+1)

def rt (m x : Nat) := Nat.mod (Nat.div (Nat.mul x x) 8) m
def sum (m x y z : Nat) := Nat.add (Nat.add (rt m x) (rt m y)) (rt m z)
def miss (m b x y z : Nat) : Bool := !(Nat.beq (sum m x y z) b)
def mix (m b x y z : Nat) :=
  let a := Nat.add (Nat.mul 3 x) (Nat.mul 32 m)
  let c := Nat.add (Nat.mul 3 y) (Nat.mul 32 m)
  let d := Nat.add (Nat.mul 3 z) (Nat.mul 32 m)
  let p := Nat.mul 2 (Nat.add (Nat.add x y) z)
  miss m b (Nat.sub a p) (Nat.sub c p) (Nat.sub d p)

def test3 (m b x y z : Nat) :=
  let y' := Nat.sub (Nat.mul 4 m) y
  let z' := Nat.sub (Nat.mul 4 m) z
  mix m b x y z && mix m b x y' z && mix m b x y z' && mix m b x y' z'

def duo (m b x y z : Nat) :=
  let p := Nat.add (Nat.mul 32 m) (Nat.mul 3 y)
  let q := Nat.mul 4 z
  let h := Nat.add (Nat.mul 32 m) (Nat.mul 4 y)
  let j := Nat.mul 3 z
  miss m b (Nat.mul 5 x) (Nat.add p q) (Nat.sub h j) &&
  miss m b (Nat.mul 5 x) (Nat.sub p q) (Nat.add h j)
def test5 (m b x y z : Nat) :=
  duo m b x y z && duo m b y z x && duo m b z x y

def raw (m s b r x y z : Nat) :=
  miss m b (Nat.mul s x) (Nat.mul s y) (Nat.mul s z) &&
  (if Nat.beq s 5 then test5 m b x y z else if Nat.beq s 3 then test3 m b x y z else true) &&
  Nat.beq (Nat.mod (sum m x y z) m) r

def center (m k x : Nat) :=
  let a := Nat.mod (Nat.add (Nat.mul k x) (Nat.mul 2 m)) (Nat.mul 4 m)
  if Nat.beq a 0 then Nat.mul 2 m else a

def nonzero (m k x y z : Nat) : Bool :=
  !(Nat.beq (center m k x) (Nat.mul 2 m) &&
    Nat.beq (center m k y) (Nat.mul 2 m) && Nat.beq (center m k z) (Nat.mul 2 m))
def coord (m u v w a : Nat) := Nat.beq (Nat.add u (Nat.mul 12 m))
  (Nat.add (Nat.mul 2 (Nat.add v w)) (Nat.mul 3 a))
def commutes (m k x y z a b c : Nat) :=
  let u := center m k x
  let v := center m k y
  let w := center m k z
  coord m u v w (center m k a) && coord m v u w (center m k b) && coord m w u v (center m k c)

abbrev Pred := Nat → Nat → Nat → Bool

def step (d q x : Nat) := Nat.mod (Nat.sub (Nat.add x (Nat.mul 4 d)) (Nat.mul 2 q)) d

def via (d x y z : Nat) (f : Pred) (h : Nat) :=
  Nat.beq (Nat.mod h 3) 0 &&
  (let q := Nat.div h 3
   f (step d q x) (step d q y) (step d q z))

def branch (d x y z : Nat) (f : Pred) :=
  let h := Nat.add (Nat.add x y) z
  via d x y z f h || via d x y z f (Nat.add h d) || via d x y z f (Nat.add h (Nat.mul 2 d))

def two (a b c e : Bool) :=
  if a then b || c || e else if b then c || e else c && e

def forks (d x y z : Nat) (f : Pred) :=
  let y' := Nat.sub d y
  let z' := Nat.sub d z
  two (branch d x y z f) (branch d x y' z f)
    (branch d x y z' f) (branch d x y' z' f)

def ready (m d s b r : Nat) : Nat → Pred
  | 0, x,y,z => raw m s b r x y z
  | fuel+1, x,y,z =>
    raw m s b r x y z && forks d x y z (ready m d s b r fuel)

def along (m d k : Nat) (f : Pred) (x y z : Nat) :=
  !(branch d x y z fun a b c => f a b c && !(commutes m k x y z a b c))

def valid (m d k : Nat) (f : Pred) (x y z : Nat) :=
  let u := Nat.sub d y
  let v := Nat.sub d z
  !(f x y z) || (nonzero m k x y z &&
    along m d k f x y z && along m d k f x u z && along m d k f x y v && along m d k f x u v)

def check (m d s b r k fuel x y z : Nat) := valid m d k (ready m d s b r fuel) x y z

end Triad.Local

namespace Triad.Local

def scan (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, i, bits => Nat.beq bits 0 || f i
  | k+1, i, bits =>
    if Nat.beq bits 0 then true
    else
      let w := Nat.shiftLeft 13 k
      scan f k i (Nat.land bits (Nat.sub (Nat.shiftLeft 1 w) 1)) &&
      scan f k (Nat.add i (Nat.shiftLeft 1 k)) (Nat.shiftRight bits w)

def every (f : Nat → Bool) (bits : Nat) := scan f 10 0 bits

def ones (n : Nat) := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 n)) 1) 8191
def rep (n x : Nat) := Nat.mul (ones n) x
def cut (n a : Nat) := Nat.land a (Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 n)) 1)
def pack (f : Nat → Nat) : Nat → Nat → Nat
  | 0, i => f i
  | k+1, i =>
    let j := Nat.shiftLeft 1 k
    Nat.lor (pack f k i) (Nat.shiftLeft (pack f k (Nat.add i j)) (Nat.mul 13 j))

def tri (m i : Nat) := Nat.mod (Nat.div (Nat.mul i (Nat.add i 1)) 2) m
def deck (m a b k : Nat) := pack (fun i => tri m (Nat.add (Nat.mul a i) b)) k 0
def tap (m n c : Nat) :=
  force (Nat.mod c (Nat.mul 2 m)) fun j =>
  force (Nat.mod j 4) fun b =>
    cut n (Nat.shiftRight (deck m 4 b 11) (Nat.mul 13 (Nat.div j 4)))
def side (m s x : Nat) := if Nat.beq s 0 then x else Nat.sub (Nat.sub m 1) x
def sideB (m n s x : Nat) :=
  if Nat.beq s 0 then x else Nat.sub (rep n (Nat.sub m 1)) x
def measure (m s i : Nat) := side m s (tri m (Nat.add (Nat.mul 5 i) 2))
def levels (m n s : Nat) := sideB m n s (cut n (deck m 5 2 10))

def flags (m n s v : Nat) :=
  Nat.land (rep n 4096) (Nat.add (levels m n s) (rep n (Nat.sub 4096 v)))
def between (m n s l u : Nat) :=
  if Nat.ble u l then 0 else Nat.sub (flags m n s l) (flags m n s u)

def compatible (m n s i : Nat) :=
  let p := sideB m n s (tap m n (Nat.add (Nat.mul 3 i) 3))
  let q := sideB m n s (tap m n (Nat.sub (Nat.mul 4 m) (Nat.mul 3 i)))
  let t := Nat.add (levels m n s) (rep n (Nat.add 4096 (measure m s i)))
  Nat.land (rep n 4096) (Nat.land (Nat.sub t p) (Nat.sub t q))

def oddNum (i : Nat) := Nat.add (Nat.mul 2 i) 1
def pick (code r : Nat) := Nat.land 2047 (Nat.shiftRight code (Nat.mul 11 r))
def key (m i j k : Nat) := Nat.mod (Nat.add (Nat.add (tri m i) (tri m j)) (tri m k)) m
def fee (m r : Nat) := Nat.add m (Nat.mod (Nat.add (Nat.mul 25 r) 9) m)
def final5 (m d code depth i j k : Nat) :=
  force (key m i j k) fun r =>
    let w := pick code r
    Nat.beq w 0 || check m d 5 (fee m r) r (Nat.sub w 1) depth (oddNum i) (oddNum j) (oddNum k)

def cell5 (m d n s lo hi code depth i a j : Nat) :=
  let b := measure m s j
  let c := Nat.add a b
  let v := between m n s (max b (Nat.sub lo c)) (Nat.sub (Nat.add hi 1) c)
  let mask := Nat.land v (Nat.land (compatible m n s i) (compatible m n s j))
  every (final5 m d code depth i j) mask

def row5 (m d n s lo hi code depth i : Nat) :=
  let a := measure m s i
  let v := between m n s a (Nat.add (Nat.div (Nat.sub hi a) 2) 1)
  every (cell5 m d n s lo hi code depth i a) (Nat.land v (compatible m n s i))

def plane5 (m d n s lo hi code depth : Nat) :=
  every (row5 m d n s lo hi code depth) (between m n s 0 (Nat.add (Nat.div hi 3) 1))

def sieve5 (m d n lo hi code depth : Nat) :=
  plane5 m d n 0 lo hi code depth && plane5 m d n 1 lo hi code depth

end Triad.Local

namespace Triad.Local

def slot (m d lo hi code opts i : Nat) : Bool :=
  let b := pick opts i
  let t := (m*i+b-9)/25
  let w := pick code (t % m)
  decide (25*t+9=m*i+b ∧ t % 3=1 ∧ m≤b ∧ b<2*m ∧
    lo≤b-m ∧ b-m≤hi ∧ lo≤2*m-3-b ∧ 2*m-3-b≤hi ∧
    0 < w ∧ d*(w-1) % (4*m)=0)

def roster (m d lo hi code opts : Nat) : Nat → Bool
  | 0 => true
  | i+1 => slot m d lo hi code opts i && roster m d lo hi code opts i

inductive Book (m : Nat) : Prop
  | make (d n lo hi code dep opts : Nat)
      (size : 120 ≤ m ∧ m≤937 ∧ (d=4*m ∨ d=2*m ∧ m % 2=1) ∧
        d≤4*n ∧ n≤m ∧ lo≤hi ∧ hi < m)
      (selected : roster m d lo hi code opts 75 = true)
      (sieved : sieve5 m d n lo hi code dep = true)

inductive Books : Nat → Nat → Prop
  | one {a : Nat} (h : Book a) : Books a (a+1)
  | join {a b c : Nat} (f : Books a b) (g : Books b c) : Books a c

end Triad.Local

namespace Triad.Local

def allUp (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => p i && allUp p i

def lowRow (code r : Nat) := Nat.land 0xffffffffffffffffffffff (Nat.shiftRight code (Nat.mul 88 r))
def lowWord (row i : Nat) := Nat.land 0x3fffff (Nat.shiftRight row (Nat.mul 22 i))
def multL (w : Nat) := Nat.land w 3
def costL (w : Nat) := Nat.land (Nat.shiftRight w 2) 511
def shL (w : Nat) := Nat.land (Nat.shiftRight w 11) 255
def depL (w : Nat) := Nat.land (Nat.shiftRight w 19) 7

def lowSlot (m code opts i : Nat) :=
  let u := Nat.land 8191 (Nat.shiftRight opts (Nat.mul 13 i))
  let s := multL u
  let b := costL u
  let j := shL u
  let t := (m*(i % (3*s^2))+b)/s^2
  let v := lowWord (lowRow code (t % m)) j
  decide ((s=1 ∨ s=3) ∧ j<4 ∧ multL v=s ∧ costL v=b ∧
    s^2*(8*t+3)=8*(m*(i % (3*s^2))+b)+3 ∧
    (t % 3=1 ∨ shL v=0 ∧ depL v=0))

def lowPass (m i j l r w : Nat) :=
  Nat.beq w 0 || check m (Nat.mul 4 m) (multL w) (costL w) r (shL w) (depL w)
    (oddNum i) (oddNum j) (oddNum l)

def lowRun (m i j l r : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | z+1, row =>
    Nat.beq row 0 || (lowPass m i j l r (lowWord row 0) &&
      lowRun m i j l r z (Nat.shiftRight row 22))

def lowEnd (m code i j l : Nat) := force (key m i j l) fun r =>
  lowRun m i j l r 4 (lowRow code r)

def lowTest (m code : Nat) :=
  allUp (fun l => allUp (fun j => allUp (fun i => lowEnd m code i j l)
    (Nat.add j 1)) (Nat.add l 1)) m

inductive Low (m : Nat) : Prop
  | make (code opts : Nat) (pos : 0 < m ∧ m<120)
      (selected : allUp (lowSlot m code opts) 27=true)
      (sieved : lowTest m code=true)
  | rotor (d n lo hi code dep opts : Nat)
      (size : 0 < m ∧ m≤937 ∧ (d=4*m ∨ d=2*m ∧ m % 2=1) ∧
        d≤4*n ∧ n≤m ∧ lo≤hi ∧ hi < m)
      (selected : roster m d lo hi code opts 75 = true)
      (sieved : sieve5 m d n lo hi code dep = true)
  | rotate (e : m=2 ∨ m=18)
inductive Lows : Nat → Nat → Prop
  | one {a : Nat} (h : Low a) : Lows a (a+1)
  | join {a b c : Nat} (f : Lows a b) (g : Lows b c) : Lows a c

end Triad.Local

end A256544ProblemProof
