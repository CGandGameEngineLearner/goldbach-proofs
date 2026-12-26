-- SPDX-License-Identifier: Apache-2.0

/- YfPoly -/
section
namespace Linnik2.VioletLedger

inductive Rows where
  | nil
  | term (key pos neg : Nat) (tail : Rows)

noncomputable section

namespace Rows

def step (f : Rows → Rows → Rows) (x y : Rows) : Rows :=
  Rows.casesOn (motive := fun _ => Rows) x y fun i p n t =>
    Rows.casesOn (motive := fun _ => Rows) y x fun j q m u =>
      Bool.rec (motive := fun _ => Rows) (.term j q m (f x u))
        (Bool.rec (motive := fun _ => Rows) (.term i p n (f t y))
          (.term i (Nat.add p q) (Nat.add n m) (f t u)) (Nat.beq i j)) (Nat.ble i j)

def mergeRows (x : Rows) : Rows → Rows :=
  Rows.rec (motive := fun _ => Rows → Rows) (fun y => y)
    (fun i p n t h y => Rows.rec (motive := fun _ => Rows)
      (.term i p n t) (fun j q m u r =>
        Bool.rec (motive := fun _ => Rows) (.term j q m r)
          (Bool.rec (motive := fun _ => Rows) (.term i p n (h (.term j q m u)))
            (.term i (Nat.add p q) (Nat.add n m) (h u)) (Nat.beq i j)) (Nat.ble i j)) y) x

def neg (x : Rows) : Rows :=
  Rows.rec (motive := fun _ => Rows) .nil (fun i p n _ r => .term i n p r) x

def scale (c : Nat) (x : Rows) : Rows :=
  Rows.rec (motive := fun _ => Rows) .nil
    (fun i p n _ r => .term i (Nat.mul p c) (Nat.mul n c) r) x

def shift (i p n : Nat) (x : Rows) : Rows :=
  Rows.rec (motive := fun _ => Rows) .nil (fun j q m _ r =>
    .term (Nat.add i j) (Nat.add (Nat.mul p q) (Nat.mul n m))
      (Nat.add (Nat.mul p m) (Nat.mul n q)) r) x

def times (x y : Rows) : Rows :=
  Rows.rec (motive := fun _ => Rows) .nil (fun i p n _ r =>
    mergeRows (shift i p n y) r) x

def norm (x : Rows) : Nat :=
  Rows.rec (motive := fun _ => Nat) 0 (fun _ p n _ r =>
    Nat.add (Nat.add (Nat.sub p n) (Nat.sub n p)) r) x

def negative (x : Rows) : Bool :=
  Rows.casesOn (motive := fun _ => Bool) x false fun i p n t =>
    Bool.and (Nat.beq i 0) (Nat.ble (Nat.succ (Nat.add p (norm t))) n)

end Rows

def unit : Nat := 343515872700000000000000

structure Poly where
  deg : Nat
  den : Nat
  rows : Rows

namespace Poly

def zero : Poly := ⟨0,0,.nil⟩
def atom (k : Nat) : Poly := ⟨1,0,.term (Nat.pow 16 k) 1 0 .nil⟩
def num (k : Nat) : Poly := ⟨0,0,.term 0 k 0 .nil⟩
def lit (k : Nat) : Poly := ⟨0,1,.term 0 k 0 .nil⟩

def lift (a : Poly) (n : Nat) : Rows :=
  Bool.rec (motive := fun _ => Rows)
    (Rows.scale (Nat.pow unit (Nat.sub n a.den)) a.rows) a.rows (Nat.beq a.den n)

def neg (a : Poly) : Poly := ⟨a.deg,a.den,Rows.neg a.rows⟩
def scalar (c : Nat) (a : Poly) : Poly := ⟨a.deg,a.den,Rows.scale c a.rows⟩
def add (a b : Poly) : Poly :=
  let t := Nat.max a.den b.den
  ⟨Nat.max a.deg b.deg,t,Rows.mergeRows (a.lift t) (b.lift t)⟩
def mul (a b : Poly) : Poly :=
  ⟨Nat.add a.deg b.deg,Nat.add a.den b.den,Rows.times a.rows b.rows⟩

def check (a : Poly) : Bool :=
  Bool.and (Nat.ble a.deg 15) a.rows.negative

end Poly
end
end Linnik2.VioletLedger
end

/- YfStock -/
section
namespace Linnik2.VioletLedger

noncomputable section

def Rows.quad (x : Rows) : Rows :=
  Rows.rec (motive := fun _ => Rows) .nil (fun i p n t r =>
    .term (Nat.add i i) (Nat.add (Nat.mul p p) (Nat.mul n n)) (Nat.mul 2 (Nat.mul p n))
      (Rows.mergeRows (Rows.shift i (Nat.add p p) (Nat.add n n) t) r)) x

def radix : Nat := 4398046511104

def weight (k : Nat) : Nat := Nat.mul (Nat.div k 128) (Nat.pow 10 (Nat.mod k 64))
def signed (k : Nat) (a : Poly) : Poly :=
  let b := a.scalar (weight k)
  Bool.rec (motive := fun _ => Poly) b b.neg (Nat.ble 64 (Nat.mod k 128))

def coef (z i : Nat) : Poly :=
  let h := Nat.mod (Nat.div z (Nat.pow radix i)) radix
  Bool.rec (motive := fun _ => Poly) (signed h (Poly.num 1)) Poly.zero (Nat.beq h 0)

structure Stock where
  term : Nat → Poly
  cut : Nat → Poly
  energy : Poly
  gram : Nat → Nat → Poly

namespace Stock

def linear (s : Stock) (n : Nat) : Nat → Poly :=
  Nat.rec (motive := fun _ => Nat → Poly) (fun _ => Poly.zero) (fun _ f k =>
    Poly.add (signed (Nat.mod (Nat.div k 256) radix) (s.term (Nat.mod k 256)))
      (f (Nat.div k 1125899906842624))) n

def product (f : Nat → Poly) (n : Nat) : Nat → Poly :=
  Nat.rec (motive := fun _ => Nat → Poly) (fun _ => Poly.num 1) (fun _ g k =>
    Poly.mul (f (Nat.mod k 1024)) (g (Nat.div k 1024))) n

def square (a : Poly) : Poly := ⟨Nat.add a.deg a.deg,Nat.add a.den a.den,a.rows.quad⟩

def positive (s : Stock) (t v : Nat) : Poly :=
  Bool.rec (motive := fun _ => Poly)
    (Bool.rec (motive := fun _ => Poly)
      (s.gram (Nat.mod v 256) (Nat.div v 256))
      (square (s.linear (Nat.mod v 64) (Nat.div v 64))) (Nat.beq t 2))
    (Poly.num (weight v)) (Nat.beq t 1)

def payment (s : Stock) (k : Nat) : Poly :=
  let t := Nat.mod k 4
  let n := Nat.mod (Nat.div k 4) 8
  let w := Nat.div k 32
  let v := Nat.div w (Nat.pow 1024 n)
  Bool.rec (motive := fun _ => Poly)
    (Bool.rec (motive := fun _ => Poly) (Poly.mul (product s.cut n w) (s.positive t v)) (s.positive t v) (Nat.beq n 0))
    (signed v (s.energy.mul (product s.term n w)))
    (Nat.beq t 0)

def collect (s : Stock) (n : Nat) : Nat → Poly :=
  Nat.rec (motive := fun _ => Nat → Poly) s.payment (fun _ f z =>
    Bool.rec (motive := fun _ => Poly)
      (let t := Nat.pow 16 (Nat.mod z 65536)
       let r := Nat.div z 65536
       Poly.add (f (Nat.mod r t)) (f (Nat.div r t)))
      Poly.zero (Nat.beq z 0)) n

def check (s : Stock) (n z : Nat) := (s.collect n z).check

end Stock
end
end Linnik2.VioletLedger
end

/- YfForm -/
section
namespace Linnik2.VioletLedger
noncomputable section

structure Den where
  d : Nat
  exact : unit / d * d = unit

inductive Form where
  | id (i : Nat)
  | num (n : Nat)
  | frac (n : Nat) (d : Den)
  | vector (i : Nat)
  | neg (a : Form)
  | add (a b : Form)
  | mul (a b : Form)

namespace Form

instance : Add Form := ⟨Form.add⟩
instance : Neg Form := ⟨Form.neg⟩
instance : Sub Form := ⟨fun a b => a + -b⟩
instance : Mul Form := ⟨Form.mul⟩
instance (n : Nat) : OfNat Form n := ⟨.num n⟩

def sq (a : Form) := a*a
def cb (a : Form) := a*a*a
def inv (d : Den) : Form := .frac 1 d

def compile (s : Nat → Poly) (z : Nat) (f : Form) : Poly :=
  Form.rec (motive := fun _ => Poly) s Poly.num
    (fun n d => Poly.lit (Nat.mul n (Nat.div unit d.d))) (coef z)
    (fun _ => Poly.neg) (fun _ _ => Poly.add) (fun _ _ => Poly.mul) f

end Form

def lookup (t : List Form) : Nat → Form :=
  List.rec (motive := fun _ => Nat → Form) (fun _ => 0)
    (fun f _ h j => Nat.casesOn (motive := fun _ => Form) j f h) t

structure Register where
  term : List Form
  cut : List Form
  energy : Form
  gram : List Form

def Register.stock (r : Register) (s : Nat → Poly) : Stock where
  term i := (lookup r.term i).compile s 0
  cut i := (lookup r.cut i).compile s 0
  energy := r.energy.compile s 0
  gram i z := (lookup r.gram i).compile s z

end
end Linnik2.VioletLedger
end

/- YfBase -/
section
namespace Linnik2.VioletLedger
noncomputable section

def d6 : Den := ⟨1000000,by decide⟩
def d10 : Den := ⟨10000000000,by decide⟩
def d2 : Den := ⟨2,by decide⟩
def d3 : Den := ⟨3,by decide⟩
def d4 : Den := ⟨4,by decide⟩
def d6s : Den := ⟨6,by decide⟩
def d7 : Den := ⟨7,by decide⟩
def d12 : Den := ⟨12,by decide⟩
def d16 : Den := ⟨16,by decide⟩
def d20 : Den := ⟨20,by decide⟩
def d512 : Den := ⟨512,by decide⟩
def d2808 : Den := ⟨2808,by decide⟩
def d127101 : Den := ⟨127101,by decide⟩
def dec (n : Nat) : Form := .frac n d6
def fine (n : Nat) : Form := .frac n d10

inductive Zone where | center | first | second
inductive Task where | single | low | high | pair

namespace Base
open Form (sq vector)
def d : Form := .id 0
def dd : Form := .id 1
def x : Form := .id 2
def l : Form := .id 3
def b : Form := .id 4
def e : Form := .id 5
def c : Form := .id 6
def f : Form := .id 7
def u : Form := .id 8
def r : Form := .id 9
def D := 1+d
def A := sq (dec 172400)+2*dec 172400*l+x
def charge := u-Form.frac 5 d512*c-Form.frac 12 d512*f
def cost := Form.inv d512*(36*sq b+78*sq e+5*c+12*f)
def first := dec 106380+dec 14000*l+dec 18000*x+dec 105000*d-dec 490000*u+dec 120000*dd
def second := dec 60400+dec 14000*l+dec 45000*x+dec 54400*d+dec 106000*u+dec 71000*dd
def rebate := dec 240+dec 3000*x+dec 180*d+dec 10000*u+dec 2000*dd
def budget := dec 825190*D+dec 687500*dd+dec 265625*x+u
def small := dec 22000-dec 73000*x-dec 80000*dd+dec 24000*l-u
def rate : Zone → Form
  | .second => second
  | _ => first
def slope (z : Zone) := (budget-dec 2204300*rate z-dec 4097540*rebate)*Form.frac 100000 d127101
def intensity : Zone → Form
  | .center => dec 320000
  | _ => dec 0
def wider (a b : Form) : Zone → Form
  | .center => a
  | _ => b
def dl := wider (-dec 550000) (-dec 850000)
def dh := wider (dec 550000) (dec 5622000)
def xm := wider (dec 560000) 28
def um := wider (dec 24000) (dec 7197000)
def bm := wider (dec 584238) (dec 10117181)
def em := wider (dec 396912) (dec 6873271)
def lm := wider (dec 748332) (dec 5291503)
def side (z : Zone) := wider small (-small) z
def margin : Zone → Form
  | .second => second-first
  | _ => first-second

def common : List Form := [dd,x,u,b,e,c,f,charge,D,rebate,dec 4097540*D-budget,x-sq l,A,
    budget-dec 814800*D]
def limits (z : Zone) : List Form := [d-dl z,dh z-d,um z-u,xm z-x,(dl z+dh z)*d-dd-dl z*dh z,
    bm z-b,em z-e,lm z+l,lm z-l,sq (dh z)-dd]
def priced (z : Zone) : List Form := [slope z,rate z,side z,margin z]
def chargeRows (z : Zone) (t : Task) := match t with
  | .pair => [r,rate z-r]
  | _ => [r,r]

def matrices : List Form := [
  x*sq (vector 0)+2*l*vector 0*vector 1+sq (vector 1),
  charge*sq (vector 0)+Form.frac 36 d512*(2*b*vector 0*vector 1+sq (vector 1))+
    Form.frac 78 d512*(2*e*vector 0*vector 2+sq (vector 2))]

end Base
end
end Linnik2.VioletLedger
end

/- YfPlot -/
section
namespace Linnik2.VioletLedger
noncomputable section

structure Cell where
  lo : Nat
  hi : Nat
  a : Nat
  b : Nat

structure Plot extends Cell where
  vl : Nat
  vh : Nat
  sl : Nat
  sm : Nat
  jm : Nat
  gm : Nat
  cs : Nat
  cj : Nat
  cg : Nat
  cl : Nat

def Zone.cap : Zone → Nat
  | .center => 24000
  | _ => 7197000

namespace Plot

def SafeV (p : Plot) :=
  (p.vl ≤ p.a ∨ 1000000*p.vl ≤ p.lo^2) ∧
  (p.b ≤ p.vh ∨ p.hi ≤ p.vh ∨ 522060 ≤ p.vh ∨ 3283900 ≤ p.lo+5*p.vh) ∧
  (p.sl = 0 ∨ 1000000*p.sl+p.hi^2 ≤ 1000000*p.vl) ∧
  (250000 ≤ p.sm ∨ 1000000*p.vh ≤ 1000000*p.sm+p.lo^2)

def SafeJ (p : Plot) :=
  (4*p.sm ≤ p.jm ∨
   5124*p.hi+794000 ≤ 1000*p.jm+5124*p.vl ∨
   265880000 ≤ 142*p.jm+500*p.vl ∨
   334990000 ≤ 177*p.jm+100*p.lo+500*p.vl ∨
   235670000+50*p.hi ≤ 145*p.jm+500*p.vl ∨
   17907000+15*p.hi ≤ 15*p.jm+50*p.vl) ∧
  4*p.sm+3*p.jm ≤ 4*p.gm

def SafeC (p : Plot) (z : Zone) :=
  8242641*p.sm ≤ 100*p.cs^2 ∧ 43264*p.jm ≤ p.cj^2 ∧
  33131536*p.gm ≤ 10000*p.cg^2 ∧ 512*z.cap*p.sm ≤ 5*p.cl^2

instance (p : Plot) : Decidable p.SafeV := by unfold SafeV;infer_instance
instance (p : Plot) : Decidable p.SafeJ := by unfold SafeJ;infer_instance
instance (p : Plot) (z : Zone) : Decidable (p.SafeC z) := by unfold SafeC;infer_instance
def Safe (p : Plot) (z : Zone) := p.SafeV ∧ p.SafeJ ∧ p.SafeC z
instance (p : Plot) (z : Zone) : Decidable (p.Safe z) := by unfold Safe;infer_instance

end Plot
end
end Linnik2.VioletLedger
end

/- YfTables -/
section
namespace Linnik2.VioletLedger
noncomputable section

abbrev Table := Nat → Nat → Form

def stripe (n : Nat) (f : Nat → Form) : Form :=
  Nat.rec (motive := fun _ => Form) 0 (fun i a => a + f i) n

def table (a : List (List Form)) : Table := fun i j =>
  lookup (a.getD (max i j) []) (min i j)

def quad (n : Nat) (A : Table) (v : Nat → Form := Form.vector) : Form :=
  stripe n (fun i => v i * stripe n (fun j => A i j*v j))

def couple (A : Table) (s t : Nat → Nat) : Table :=
  fun i j => A (s i) (s j)*A (t i) (t j)-A (s i) (t j)*A (t i) (s j)

def wedge (n : Nat) (A : Table) (s t : List Nat) : Form :=
  quad n (couple A (fun i => s.getD i 0) (fun i => t.getD i 0))

def wedge4 (A : Table) :=
  wedge 6 A [0,0,0,1,1,2] [1,2,3,2,3,3]
def wedge3 (A : Table) :=
  wedge 3 A [0,0,1] [1,2,2]
def wedge7 (A : Table) :=
  wedge 21 A [0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,4,4,5] [1,2,3,4,5,6,2,3,4,5,6,3,4,5,6,4,5,6,5,6,6]

end
end Linnik2.VioletLedger
end

/- YfLeaf -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Form (sq cb)
variable (i : Nat)

def m : Form := .id i
def V : Form := .id (i+1)
def S : Form := .id (i+2)
def J : Form := .id (i+3)
def H : Form := .id (i+4)
def K : Form := .id (i+5)
def yo : Form := .id (i+6)
def wo : Form := .id (i+7)
def y : Form := .id (i+8)
def w : Form := .id (i+9)
def B : Form := .id (i+10)
def C : Form := .id (i+11)
def L : Form := .id (i+12)
def q : Form := .id (i+13)
def G := S i+dec 750000*J i
def G2 := S i+2*J i
def R := y i-yo i
def T := w i-wo i
def slot := if i=10 then 55 else 56
def j : Form := .id (slot i)
def pick := V i+j i
def Z (z : Zone) := V i+dec 500000*j i+Base.intensity z*wo i

def fields (p : Plot) : List Form :=
  [m i-dec p.lo,dec p.hi-m i,V i-dec p.vl,dec p.vh-V i,S i-dec p.sl,dec p.sm-S i,J i,4*S i-J i,
    m i-V i,dec p.jm-J i,dec p.gm-G i,(dec p.lo+dec p.hi)*m i-dec p.lo*dec p.hi-V i+S i]
def lines : List Form :=
  [dec 5124000*(m i-V i)+dec 794-J i,dec 3283900-m i-5*V i,dec 3284132-m i-5*V i-dec 583000*J i,
    dec 2658800-5*V i-dec 1420000*J i,dec 3349900-m i-5*V i-dec 1770000*J i,
    dec 2356700+dec 500000*m i-5*V i-dec 1450000*J i,dec 1790700+dec 1500000*m i-5*V i-dec 1500000*J i]
def ash : List Form :=
  [dec 349470-dec 65000*m i-dec 335000*J i-dec 620000*H i,dec 401910-dec 380000*m i-dec 228000*J i-dec 330000*H i,
    dec 347090-dec 15000*m i-dec 310000*V i-dec 280000*J i-dec 350000*H i,
    dec 375780-dec 280000*m i-dec 253000*J i-dec 412000*H i]
def iris : List Form :=
  [dec 348106+dec 800000*m i-dec 4550000*V i-dec 182000*J i+6*H i-dec 2936000*K i,
   dec 351198+dec 991000*m i-dec 4850000*V i-dec 276000*J i+6*H i-dec 2830000*K i,
   dec 358220+dec 1040000*m i-5*V i-dec 275000*J i+6*H i-dec 2730000*K i,
   dec 425106+dec 203000*m i-dec 3470000*V i-dec 393000*J i+6*H i-dec 3496000*K i,
   dec 348839+dec 182000*m i-dec 1800000*V i-dec 180000*J i+2*H i-dec 1050000*K i,
   dec 356099+dec 350000*m i-2*V i-dec 270000*J i+2*H i-dec 1040000*K i,
   dec 376582-dec 224000*m i-dec 340000*V i-dec 198000*J i-dec 124000*K i,
   dec 375106-dec 280000*m i-dec 320000*J i-dec 433000*K i]
def square : List Form :=
  [B i+dec 51000*S i,dec 734600*S i-B i,dec 184000*J i-B i,C i,q i,Base.b*S i-q i,Base.e*G i-q i]
def shapes (z : Zone) : List Form :=
  [V i-H i,H i-K i,K i,S i,m i,V i,G i,Z i z,1-Z i z,dec 225000*V i+wo i,dec 271000*V i-wo i,
    dec 225000*(m i-V i)+yo i-wo i,dec 271000*(m i-V i)-yo i+wo i]
def bounds (p : Plot) : List Form :=
  [dec p.cs*S i-C i,dec p.cj*J i-C i,dec p.cg*G i-C i,dec p.cl*S i-L i,dec p.cl*S i+L i]

end
end Linnik2.VioletLedger.Stem
end

/- YfCones -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Form (sq cb vector)

def bil (a b c : Form) := a*sq (vector 0)+2*b*vector 0*vector 1+c*sq (vector 1)
def tri (a b c d e f : Form) := bil a b c + f*sq (vector 2)+2*d*vector 0*vector 2+2*e*vector 1*vector 2
def rh := dec 172400

namespace Stem
variable (i : Nat)

def moment : Table := table [
  [S i],
  [H i-m i*V i,K i-sq (V i)],
  [yo i,wo i,sq rh],
  [R i,T i,rh*Base.l,Base.x] ]

def uncentered := sq (vector 0)+2*vector 0*(m i*vector 1+V i*vector 2)+
  V i*sq (vector 1)+2*H i*vector 1*vector 2+K i*sq (vector 2)+sq rh*sq (vector 3)+Base.x*sq (vector 4)+
  2*yo i*vector 1*vector 3+2*wo i*vector 2*vector 3+2*R i*vector 1*vector 4+
  2*T i*vector 2*vector 4+2*rh*Base.l*vector 3*vector 4

def core : List Form := [uncentered i,
  tri (S i) (yo i) (sq rh) (R i) (rh*Base.l) Base.x,
  bil (m i-V i) (V i-H i) (H i-K i),
  bil (m i) (V i) (H i),
  bil (1-m i) (m i-V i) (V i-H i),
  bil (sq (dec 90380)) (yo i) (J i),
  bil (sq (dec 88560)) (yo i) (G i),
  quad 4 (moment i),
  bil (dec 225000) (yo i) (dec 225000*S i+wo i-2*m i*yo i),
  bil (dec 271000) (yo i) (dec 271000*S i-wo i+2*m i*yo i)]

def irisC : List Form := [
  bil (S i) (C i) (sq (dec 287100)*sq (S i)),
  bil (G i) (C i) (sq (dec 57560)*sq (G i)),
  bil (J i) (C i) (sq (dec 208000)*sq (J i))]

def residual : List Form := [
  bil Base.c (L i) (cb (S i)),bil Base.f (L i) (cb (G i)),
  bil (Base.c*S i) (L i) (sq (S i)),bil (Base.f*G i) (L i) (sq (G i)),
  bil (sq Base.b) (q i) (sq (S i)),bil (sq Base.e) (q i) (sq (G i))]

def probe (k : Nat) := vector k+vector (k+1)*m i+vector (k+2)*V i+vector (k+3)*S i+
   vector (k+4)*J i+vector (k+5)*wo i+vector (k+6)*y i+vector (k+7)*w i
def blends : List Form := [
  sq (probe i 0)+2*Base.d*probe i 0*probe i 8+Base.dd*sq (probe i 8),
  sq (probe i 0)+2*Base.l*probe i 0*probe i 8+Base.x*sq (probe i 8),
  wedge4 (moment i)]

def planar : List Form := [
  Base.A*S i-sq (y i),Base.x*S i-sq (R i),
  (K i-sq (V i))*Base.A-sq (w i),(K i-sq (V i))*Base.x-sq (T i),
  sq rh*S i-sq (yo i),sq rh*(K i-sq (V i))-sq (wo i),
  dec 225000*(dec 225000*S i+wo i-2*m i*yo i)-sq (yo i),
  dec 271000*(dec 271000*S i-wo i+2*m i*yo i)-sq (yo i),
  J i*sq (dec 90380)-sq (yo i),G i*sq (dec 88560)-sq (yo i)]
def curves (p : Plot) : List Form := [
  Base.c*cb (S i)-sq (L i),Base.f*cb (G i)-sq (L i),
  sq (dec 287100)*cb (S i)-sq (C i),sq (dec 57560)*cb (G i)-sq (C i),
  sq (dec 208000)*cb (J i)-sq (C i),
  sq (dec p.sm)*S i*Base.c-sq (L i),sq (dec p.gm)*G i*Base.f-sq (L i)]
end Stem
end
end Linnik2.VioletLedger
end

/- YfMenu -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Form (sq cb)

def dTr : Den := ⟨1000000000000,by decide⟩

def spike (p : Plot) (k : Nat) : Form :=
  Form.frac (Nat.max (2*k*p.hi) (2000000000000-2*k*p.lo)) dTr

def six (o a w S T : Form) : List Form :=
  let f := dec 734600*S
  let g := dec 184000*T
  let b := Base.b*S
  let e := 4*Base.e*S
  let u := Base.e*(S+dec 750000*T)
  [o+w*(f+b)-a,o+w*(f+e)-a,o+w*(f+u)-a,o+w*(g+b)-a,o+w*(g+e)-a,o+w*(g+u)-a]

namespace Stem
variable (i : Nat)
def bid (z : Zone) (t : Task) (first : Bool) : Form :=
  match t with
  | .single => Base.rate z
  | .high => pick i*Base.rate z
  | .low => 0
  | .pair => if first then Base.rate z-(1-pick i)*Base.r else pick i*Base.r
def fare (z : Zone) (t : Task) (first : Bool) :=
  Base.slope z*(dec 1180000-Z i z)*Z i z+Base.rebate+bid i z t first

def cut (a : Form) := K i-2*a*H i+sq a*V i-sq (V i-a*m i)
def bin := B i+q i
def cube := C i+L i
def static (x : Form) :=
  Base.D*(sq (sq (m i))+sq (S i)+2*sq x*S i)+
  (cb (m i)-cb x-(m i-x)*(S i+sq x))*y i+
  (S i+sq x)*Form.inv d2*w i+(sq (m i)-sq x)*bin i+(m i-x)*cube i

def fourth (p : Plot) (a : Form) (h k : Nat) :=
  let x := m i*dec h
  six (static i x) a (Form.inv d6s) (cut i (2*(m i-x))) (sq (spike p k)*J i)

def third := Base.D*cb (m i)+dec 750000*sq (m i)*y i+dec 500000*m i*bin i+dec 250000*cube i

def more := Base.D*(m i-3*sq (m i)+3*cb (m i))+dec 250000*sq (1-3*m i)*y i+
  (dec 1500000*m i-dec 500000)*bin i+dec 750000*cube i

def rise :=
  let r := m i-V i
  Base.D*(cb (m i)+dec 500000*(1-3*m i+r)*r)+
    dec 250000*((3*sq (m i)+dec 500000*(1-3*m i-r))*y i+(dec 500000*(3*m i-1)-r)*w i)+
    (3*m i-dec 1125000)*Form.inv d6s*bin i+dec 250000*cube i

def extra (p : Plot) (a : Form) :=
  if 1000000 ≤ 3*p.lo then more i-a else 0

def last (p : Plot) (a : Form) : List Form :=
  if 375000 ≤ p.lo then
    six (rise i) a (Form.inv d12) (cut i (-dec 500000)) (sq (dec 2500000)*J i)
  else [0,0,0,0,0,0]

def menu (p : Plot) (z : Zone) (t : Task) (first : Bool) :=
  let a := fare i z t first
  fourth i p a 0 1000000 ++ fourth i p a 160000 840000 ++ fourth i p a 330000 670000 ++
  fourth i p a 500000 500000 ++ [third i-a,extra i p a] ++ last i p a ++ [Base.D-a]

end Stem
end
end Linnik2.VioletLedger
end

/- YfAxis -/
section
namespace Linnik2.VioletLedger
noncomputable section

def dMid : Den := ⟨2000000,by decide⟩
inductive Band where
  | centered (n : Nat)
  | interval (l h : Nat)

namespace Band

def form (i : Nat) : Band → Form
  | .centered n => dec n*Form.id i
  | .interval l h => Form.frac (l+h) dMid + Form.frac (h-l) dMid*Form.id i

def base : Zone → List Band
  | .center => [.centered 550000,.centered 0,.centered 560000,.centered 748332,.centered 584238,
      .centered 396912,.centered 2457600,.centered 1024000,.centered 24000,.centered 250000]
  | _ => [.centered 6000000,.centered 0,.centered 28000000,.centered 5300000,.centered 10200000,
      .centered 7000000,.centered 738000000,.centered 308000000,.centered 7200000,.centered 12000000]

def norm : Zone → Nat
  | .center => 520000
  | _ => 2800000
def tail : Zone → Nat
  | .center => 200000
  | _ => 3500000
def top : Zone → Nat
  | .center => 150000
  | _ => 2600000
def stem (z : Zone) (p : Plot) : List Band :=
  [.interval p.lo p.hi,.interval p.vl p.vh,.centered 0,.centered 1000000,.centered 530000,
    .centered 530000,.centered 138000,.centered 138000,.centered (norm z),.centered (norm z),
    .centered 184000,.centered 36000,.centered (tail z),.centered (top z)]

def pair : List Band :=
  [.centered 0,.centered 520000,.centered 251000,.centered 751000,
    .centered 32000000,.centered 32000000,.centered 32000000,.centered 32000000,
    .centered 751000,.centered 0,
    .centered 32000000,.centered 32000000,.centered 32000000,.centered 32000000,
    .centered 530000,.centered 530000,.centered 260000,.centered 1000000,.centered 1000000]

def block (z : Zone) (p q : Plot) (i : Nat) : Band :=
  if i < 10 then (base z).getD i (.centered 0) else
  if i < 24 then (stem z p).getD (i-10) (.centered 0) else
  if i < 38 then (stem z q).getD (i-24) (.centered 0) else
  pair.getD (i-38) (.centered 0)

def raw (z : Zone) (p q : Plot) (i : Nat) : Form :=
  if i = 47 then fine 1*Form.id i else (block z p q i).form i

def chart (z : Zone) (p q : Plot) (i : Nat) : Form :=
  let g := raw z p q
  if i=1 then (g 0).sq else
  if i=12 then g 11-(g 10).sq else
  if i=26 then g 25-(g 24).sq else g i

def atoms (i : Nat) : Poly := if i < 64 then Poly.atom i else Poly.zero

def axis (z : Zone) (p q : Plot) (i : Nat) : Poly := (chart z p q i).compile atoms 0

end Band
end
end Linnik2.VioletLedger
end

/- YfPressure -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Form (sq)
def d11 : Den := ⟨11,by decide⟩
def d44 : Den := ⟨44,by decide⟩
namespace Stem
variable (i : Nat)

def drift := dec 3088800*j i-dec 2808000*w i
def X := drift i+Base.x*pick i
def adjust := Form.frac 10 d11*wo i
def ref := V i+adjust i
def step := j i-adjust i
def scatter := K i-sq (V i)
def radius := Base.x*sq (ref i)+X i*(1-2*ref i)
def pad := Form.frac 1000 d2808
def densityCuts : List Form := [
  pick i,1-pick i,X i,Base.x-X i,X i-sq (R i),(1-m i)*(Base.x-X i)-sq (R i),
  X i*V i-sq (T i),(Base.x-X i)*(1-V i)-sq (T i),
  S i*(X i-sq (R i))-sq (T i-m i*R i)]
def pressure : List Form := [
  Base.x+drift i,Base.x-drift i,
  (Form.frac 10 d44+pad)*Base.x-dec 1100000*sq (step i),
  Form.frac 10 d11*Base.x*scatter i+pad*radius i-(dec 1100000+Base.x*pad)*sq (step i),
  X i*sq (1-pick i)+(Base.x-X i)*sq (pick i),
  sq Base.x-sq (drift i),
  dec 1100000*V i+w i+pad*X i-(dec 398000*V i+wo i),
  dec 1100000*(1-V i)-w i+pad*(Base.x-X i)-(dec 398000*(1-V i)-wo i),
  4*V i*(1-V i)+fine 10-4*scatter i,dec 1000001-4*scatter i,
  scatter i,Base.x*scatter i-sq (T i),X i-2*m i*T i+sq (m i)*V i,
  radius i,Base.x-radius i]
def densityGrams : List Form := [
  tri 1 (m i) (V i) (R i) (T i) (X i),
  bil (S i) (T i-m i*R i) (X i-sq (R i)),
  bil (1-m i) (R i) (Base.x-X i),
  bil (1-V i) (T i) (Base.x-X i),
  bil (V i) (T i) (X i),bil 1 (R i) (X i)]
end Stem
end
end Linnik2.VioletLedger
end

/- YfBundle -/
section
namespace Linnik2.VioletLedger
noncomputable section

namespace Base
def cut (z : Zone) (t : Task) := common ++ limits z ++ priced z ++ chargeRows z t
end Base

namespace Stem
variable (i : Nat)
def products (b : Form) := [b*m i,b*V i,b*S i,b*J i,b*wo i]
def terms := products i Base.d ++ products i Base.l ++ products i Base.b ++ products i Base.e
def tests (p : Plot) (z : Zone) (t : Task) (f : Bool) :=
  fields i p ++ lines i ++ ash i ++ iris i ++ square i ++ shapes i z ++ bounds i p ++
    planar i ++ curves i p ++ menu i p z t f ++ densityCuts i ++ pressure i
def matrices :=
  core i ++ irisC i ++ residual i ++ blends i ++ densityGrams i
end Stem

def alphabet := [1] ++ (List.range 57).map Form.id ++ Stem.terms 10 ++ Stem.terms 24
def solo (z : Zone) (t : Task) (p : Plot) : Register where
  term := alphabet
  cut := Base.cut z t ++ Stem.tests 10 p z t true
  energy := Base.u-Base.cost
  gram := Base.matrices ++ Stem.matrices 10

def soloBook (z : Zone) (t : Task) (p : Plot) : Stock :=
  (solo z t p).stock (Band.axis z p p)

end
end Linnik2.VioletLedger
end

/- YfJoint -/
section
namespace Linnik2.VioletLedger
noncomputable section
namespace Joint
open Form (sq cb)
open Stem
def arc : Form := .id 39
def s : Form := .id 40
def z : Form := .id 41
def du : Form := .id 42
def dv : Form := .id 43
def tu : Form := .id 44
def tv : Form := .id 45
def cross : Form := .id 46
def dr : Form := .id 47
def ux : Form := .id 48
def vx : Form := .id 49
def ut : Form := .id 50
def vt : Form := .id 51
def x : Form := .id 52
def yx : Form := .id 53
def zz : Form := .id 54

def eps := fine 1
def er := fine 100
def ee := fine 1000
def A := Base.A + eps
def a (i : Nat) := S i+11*eps
def b (i : Nat) := dec 750000*J i+eps
def sun (i : Nat) := S i+20*eps
def moon (i : Nat) := G i+20*eps
def bar (i : Nat) := sq (m i)-sq (V i)-sq arc
def D := 1-V 10-V 24
def gap := dec 1100000*(dec 1000001-V 10-V 24)-w 10-w 24+
    dec 1000001*Form.frac 1000 d2808*Base.x
def heights : List Form := [
    dec 1000001-V 10-V 24,gap,dec 1350733-m 10-m 24,
    dec 3198811-m 10-m 24-2*(V 10+V 24),
    dec 1670305-m 10-m 24-dec 400000*(V 10+V 24)-dec 150000*(J 10+J 24)]
def bottom : List Form := [
    arc-s-m 10*m 24+4*eps,s+(1-m 10)*(1-m 24)+2*eps,
    gap-(sq (R 10)+sq (R 24))*Form.frac 1000 d2808]
def guards : List Form := [a 10*a 24-sq s,b 10*b 24-sq z,
    dec 251000+s,dec 251000-s,z,dec 751000-z,arc,dec 520000-arc]
def sides (i : Nat) : List Form := [bar i,m i-arc]
def tails : List Form := [du,dv,tu,tv]
def more : List Form := [z+cross,z-cross,eps-dr,eps+dr,sq z-sq cross,b 10*b 24-sq cross]
def edges : List Form := [ux,vx,ut,vt]
def air (p q r : Form) : List Form := [p,q,p+q+2*r,p+q-2*r,p*q-sq r]
def test (a b c d : Form) := a+sq d*b+2*d*c
def samples (a b c : Form) : List Form :=
    [dec 250000,dec 500000,dec 750000,1,dec 1250000,dec 1500000,2,3,4].map (test a b c)
def lines : List Form := air (sun 10) (sun 24) (s+eps) ++ air (moon 10) (moon 24) (s+z) ++
    samples (a 10) (a 24) s ++ samples (b 10) (b 24) (-z) ++ [Form.frac 10 dTr-sq dr]
def basis : List Form := [s+eps,sun 10,sun 24,s+z,moon 10,moon 24]

def bridge : Table := table [[a 10],[s,a 24],[y 10,y 24,A] ]
def central : List Form := [quad 3 bridge,bil (b 10) z (b 24)]
def arms (i : Nat) : List Form := [bil (m i+arc) (V i) (m i-arc),
    bil (bar i) (m i*w i-V i*y i) (A*m i)]
def cubics : List Form := [
    tri (cb (sun 10)) (cb (s+eps)) (cb (sun 24)) (L 10-ee+du) (L 24-ee+dv) ((1+eps)*(Base.c+eps)),
    tri (cb (moon 10)) (cb (s+z)) (cb (moon 24)) (L 10-ee+tu) (L 24-ee+tv) ((1+eps)*(Base.f+eps))]
def squares : List Form := [bil (b 10) cross (b 24),
    tri (sq (sun 10)) (sq (s+dr)) (sq (sun 24)) (q 10-er+ux) (q 24-er+vx) ((1+eps)*(sq Base.b+eps)),
    tri (sq (moon 10)) (sq (s+cross)) (sq (moon 24)) (q 10-er+ut) (q 24-er+vt) ((1+eps)*(sq Base.e+eps))]

def pairCuts := heights ++ bottom ++ guards ++ sides 10 ++ sides 24 ++ tails ++ more ++ edges ++ lines
def pairGrams := central ++ arms 10 ++ arms 24 ++ cubics ++ squares ++ [wedge3 bridge]

def k := m 10*m 24+s
def U := m 10-H 10-x
def W := m 24-H 24-yx
def P := V 10-K 10-zz
def Q := V 24-K 24-zz
def thick := Base.x+dec 7

def pool : List Form := [D+er,dec 225000*D-wo 10-wo 24+er,dec 271000*D+wo 10+wo 24+er,
    thick*(D+er)-sq (T 10+T 24),(Base.A+er)*(D+er)-sq (w 10+w 24)]
def block : List Form := [x,yx,zz,U,W,P,Q,U-P,W-Q,D-U,D-W,D-P-Q,x-zz,yx-zz,
    V 10-yx,V 24-x,k-x,k-yx,k+zz-x-yx,zz-sq k]
def cliffs : List Form := [(D+er)*(P+er)-sq U,(D+er)*(Q+er)-sq W,sq (D+er)-sq U-sq W]
def diskCuts := pool ++ block.map (·+er) ++ cliffs

def hollow := table [
  [D+er],[D,1+er],[-wo 10-wo 24,0,sq rh+er],[-T 10-T 24,0,rh*Base.l,thick] ]
def main := table [
  [1+er],[m 10,V 10+er],[m 24,k,V 24+er],
  [V 10,H 10,yx,K 10+er],[V 24,x,H 24,zz,K 24+er],
  [0,yo 10,yo 24,wo 10,wo 24,sq rh+er],[0,R 10,R 24,T 10,T 24,rh*Base.l,thick] ]
def flat := table [
  [1+er],[m 10,V 10+er],[m 24,k,V 24+er],[k,yx,x,zz+er] ]
def core := table [
  [S 10+er],[s,S 24+er],[H 10-m 10*V 10,yx-m 24*V 10,K 10-sq (V 10)+er],
  [x-m 10*V 24,H 24-m 24*V 24,zz-V 10*V 24,K 24-sq (V 24)+er],
  [yo 10,yo 24,wo 10,wo 24,sq rh+er],[R 10,R 24,T 10,T 24,rh*Base.l,thick] ]
def weighted (i : Nat) (x yx : Form) :=
    tri (m i+er) (V i) (H i+er) k yx (x+er)
def upper (i j : Nat) (x yx : Form) :=
    tri (1-m i+er) (m i-V i) (V i-H i+er) (m j-k) (k-yx) (V j-x+er)
def gapForms := [bil (D+er) U (P+er),bil (D+er) W (Q+er)]
def weightForms := [weighted 10 x yx, weighted 24 yx x,upper 10 24 x yx,upper 24 10 yx x]
def diskGrams := [quad 4 hollow,quad 7 main,quad 4 flat] ++ gapForms ++ weightForms ++
    [quad 6 core,wedge7 main]
end Joint

def twin (z : Zone) (p q : Plot) : Register where
  term := alphabet ++ Joint.basis
  cut := Base.cut z .pair ++ Stem.tests 10 p z .pair true ++ Stem.tests 24 q z .pair false ++
    Joint.pairCuts ++ Joint.diskCuts ++ [dec 1000001-Stem.pick 10-Stem.pick 24]
  energy := Base.u-Base.cost
  gram := Base.matrices ++ Stem.matrices 10 ++ Stem.matrices 24 ++ Joint.pairGrams ++ Joint.diskGrams

def twinBook (z : Zone) (p q : Plot) : Stock :=
  (twin z p q).stock (Band.axis z p q)

end
end Linnik2.VioletLedger
end
