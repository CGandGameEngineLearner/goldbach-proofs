import Mathlib
namespace ST
abbrev G := GaussianInt
namespace Cb
abbrev Deck := ℕ × ℕ
end Cb
namespace Cb
structure D where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
def D.g (x : D) : G := ⟨(x.a:ℤ)-x.b,(x.c:ℤ)-x.d⟩
def enc (x : G) : D := ⟨x.re.toNat,(-x.re).toNat,x.im.toNat,(-x.im).toNat⟩
def pl (x y : D) : D := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def mi (x y : D) : D := ⟨x.a+y.b,x.b+y.a,x.c+y.d,x.d+y.c⟩
def tm (x y : D) : D :=
  ⟨x.a*y.a+x.b*y.b+x.d*y.c+x.c*y.d,x.a*y.b+x.b*y.a+x.c*y.c+x.d*y.d,
    x.a*y.c+x.b*y.d+x.c*y.a+x.d*y.b,x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩
def dn (x : D) : ℕ :=
  x.a*x.a+x.b*x.b+x.c*x.c+x.d*x.d-2*(x.a*x.b+x.c*x.d)
def sameD (x y : D) : Bool := (x.a+y.b == x.b+y.a) && (x.c+y.d == x.d+y.c)
def divD (p w : D) : Bool :=
  let q := dn p
  let t := tm w ⟨p.a,p.b,p.d,p.c⟩
  t.a % q == t.b % q && t.c % q == t.d % q

def slot (d : Deck) (i : ℕ) : ℕ :=
  if i == 0 || d.2 < i then 1+1024*1099511627776+1024*2251799813685248 else
  (d.1 >>> (62*i)) % 4611686018427387904
def pole (h : ℕ) : D := ⟨h % 256,0,h/256 % 256,0⟩
def zeroD (h : ℕ) : D := ⟨h/65536 % 65536,0,h/4294967296 % 256,0⟩
def c1 (h : ℕ) := h/1099511627776 % 2048
def c2 (h : ℕ) := h/2251799813685248 % 2048
def pickD (h : ℕ) : D := ⟨h % 256,128,h/256 % 256,128⟩
def threeD : D := ⟨3,0,0,0⟩
def cubD (x : D) := tm (tm x x) x
def cpD (p f : D) : Bool :=
  let q := dn p
  Nat.gcd q (dn f) == 1 || (decide (Nat.Prime q) && !divD p f)
def fastVal (f fb c : D) (h : ℕ) : Bool :=
  let p := pole h
  let r := zeroD h
  let q := dn p
  (q == 1) ||
    (q != 0 && cpD p f && cpD p c && divD p (mi fb (tm r c)))
def fastRow (e f : D) (n i j k l : ℕ) : Bool :=
  let x := pickD n
  let y := pickD (n/65536)
  let z := pickD (n/4294967296)
  let m := tm e f
  let b := mi (tm e (tm z z)) (tm x y)
  let c := mi (tm f (tm y y)) (tm x z)
  let q := pl (cubD x) (tm m (mi (pl (tm f (cubD y)) (tm e (cubD z))) (tm threeD (tm x (tm y z)))))
  let p := pole i
  let r := pole j
  let s := pole k
  let t := pole l
  let v := fastVal f (tm f b) c
  sameD q (tm (tm p r) (tm s t)) &&
    Nat.gcd (dn p) (dn r * dn s * dn t) == 1 &&
    Nat.gcd (dn r) (dn s * dn t) == 1 && Nat.gcd (dn s) (dn t) == 1 &&
    v i && v j && v k && v l
def ix (n : ℕ) := n/281474976710656 % 8192
def jx (n : ℕ) := n/2305843009213693952 % 8192
def kx (n : ℕ) := n/18889465931478580854784 % 8192
def testD (e f : D) (d : Deck) (i n : ℕ) : Bool :=
  let u := slot d i
  let a := slot d (ix n)
  let b := slot d (jx n)
  let c := slot d (kx n)
  decide (ix n < i) && decide (jx n < i) && decide (kx n < i) &&
    c1 u+c1 a+c1 b+c1 c == 4096 && c2 u+c2 a+c2 b+c2 c == 4096 &&
    fastRow e f n u a b c
def march (e f : D) (d : Deck) (s : ℕ) : ℕ → List ℕ → Bool
  | i,[] => decide (s ≤ i)
  | i,n::ns => testD e f d i n && march e f d s (i+1) ns
end Cb
namespace Cb
def Walk (e f : G) (d : Deck) (i j : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P i → (∀ a b l, march (enc e) (enc f) d b a l → P a → P b) → P j

lemma Walk.trans {e f : G} {d : Deck} {i j k : ℕ}
    (h : Walk e f d i j) (g : Walk e f d j k) : Walk e f d i k :=
  fun P hi t => g P (h P hi t) t

lemma byRows {e f : G} {d : Deck} {i j : ℕ} (l : List ℕ)
    (h : march (enc e) (enc f) d j i l) : Walk e f d i j :=
  fun _ hi t => t _ _ _ h hi
end Cb
end ST
