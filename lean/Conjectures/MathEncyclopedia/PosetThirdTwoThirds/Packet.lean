import Mathlib.Data.Nat.Basic

/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

namespace Balance.Packet

def low : Nat := 2 ^ 244
def step : Nat := 808
def offset : Nat := 2 ^ 96
def hi : Nat := 2 ^ 198
def getU (z i : Nat) := Nat.land (Nat.shiftRight z i) (low-1)
def getV (z i : Nat) := Nat.land (Nat.shiftRight z (i+244)) (low-1)
def getCell (z i : Nat) := Nat.land (Nat.shiftRight z i) (low*low-1)
def slack (z i : Nat) := Nat.sub (getV z i) (Nat.shiftLeft (getU z i) 96)
def dot (z : Nat) : List (Nat × Nat) → Nat
| [] => 0
| (i,r)::l => Nat.add (Nat.mul (getCell z i) r) (dot z l)

structure Unit where
  j : Nat
  g : Nat
  incl : Nat
  strip : List Nat
  rows : List (Nat × Nat)
  q : Nat
  p : Nat

inductive Tree where
| mk (u : Unit) (next : List Tree)

structure Context where
  all : List Tree
  valid : Nat
  mask : Nat
  umask : Nat
  mark : Nat
  high : Nat

def bad (ctx : Context) (z : Nat) :=
  Nat.land ctx.mark (Nat.xor (Nat.sub (Nat.lor z ctx.mark)
    (Nat.shiftLeft (Nat.land z ctx.umask) 340)) ctx.mark)

def quad (ctx : Context) (z n : Nat) (u : Unit) : Bool :=
  let a := getU z u.j
  let t := Nat.sub (Nat.shiftLeft a 96) (Nat.add (getV z u.j) (Nat.mul u.p a))
  let b := Nat.mul u.q a
  let k := (t + b - 1) / b
  Nat.beq t 0 || (Nat.ble 1 b && Nat.ble (t*k+n) (slack z ctx.high + k*(k-1)/2*b))

def skip (b : Nat) : List Nat → Bool
| [] => false
| x::xs => Nat.beq (Nat.land b x) 0 || skip b xs

def every (b : Nat) (f : Tree → Nat → Nat) : List Tree → Nat → Nat
| [], v => v
| (.mk u l)::ts, v =>
  bif Nat.beq (Nat.land b u.incl) 0 || skip b u.strip then every b f ts v
  else every b f ts (f (.mk u l) v)

def run (ctx : Context) : Nat → List Tree → Nat → Nat → Nat → Nat
| 0, _, _, _, _ => 0
| d+1, l, z, c, v =>
  let b := bad ctx z
  bif (!Nat.beq (Nat.land z ctx.valid) z) || (!Nat.beq (Nat.shiftRight b ctx.high) 0) ||
     !(Nat.ble c (slack z ctx.high)) then 0
  else bif Nat.beq b 0 then v else
  every b (fun (.mk u s) bits =>
    bif u.rows.isEmpty then bif quad ctx z c u then bits else 0
    else
      let y := Nat.land (dot z u.rows) ctx.mask
      let f := Nat.land bits 1
      run ctx d (s ++ [.mk u s]) (Nat.add y (Nat.mul (Nat.land z u.incl) f))
        (Nat.mul c f) (Nat.shiftRight bits 1)) l v

def holds (a b : Nat) := Nat.beq (Nat.land a b) a
def dis (a b : Nat) := Nat.beq (Nat.land a b) 0
def single (a : Nat) := Nat.beq (Nat.land a (Nat.sub a 1)) 0
def scale : Nat := 2^76
def spot (a : Nat) := Nat.mul a 808
def coef (x : Nat) := Nat.shiftLeft x 244
def place (p x : Nat) := Nat.shiftLeft x p
def pair (a b : Nat) := Nat.add a (coef b)
def lo (k : Nat) := Nat.sub (Nat.shiftLeft 1 k) 1

inductive Cash where
| miss (mask : Nat) (value : Int)
| clear (mask : Nat) (value : Int)
structure Toll where
  who : Nat
  test : Nat
  fee : Int
structure Late where
  need : Nat
  mult : Nat
structure Score where
  const : Int
  rate : List Cash
  turn : List Toll
  late : List Late

def charge (a : Nat) : List Cash → Int
| [] => .ofNat 0
| .miss m v ::l => bif holds m a then charge a l else Int.add v (charge a l)
| .clear m v::l => bif dis a m then Int.add v (charge a l) else charge a l

def cost (a b : Nat) : List Toll → Int
| [] => .ofNat 0
| t :: l => bif Nat.beq t.who b && dis a t.test then Int.add t.fee (cost a b l) else cost a b l

def penalty (a : Nat) : List Late → Nat
| [] => 0
| t :: l => bif holds t.need a then penalty a l else Nat.add t.mult (penalty a l)

def more (x c : Nat) : List Nat → List Nat
| [] => []
| a :: l => bif holds c a then Nat.add a x :: more x c l else more x c l

def ideals : Nat → Nat → List Nat
| 0, _ => [0]
| n+1, p =>
  let r := ideals n p
  r ++ more (Nat.shiftLeft 1 n) (Nat.land (Nat.shiftRight p (Nat.mul 12 n)) 4095) r

def ones : Nat → Nat
| 0 => 0
| k+1 => Nat.add 1 (Nat.shiftLeft (ones k) 808)

structure Pads where
  valid : Nat
  mask : Nat
  umask : Nat
  mark : Nat
  high : Nat
  path : Nat
  nm : Nat
  bm : Nat

def pads (m : Nat) : Pads :=
  let r := ones m
  ⟨Nat.mul r (pair (lo 96) (lo 198)),Nat.mul r (lo 488),Nat.mul r (lo 96),
    Nat.shiftLeft r 442,spot (Nat.sub m 1),Nat.mul r (pair (lo 30) (lo 138)),
    Nat.mul r (pair (lo 30) (lo 110)),Nat.mul r (lo 110)⟩
structure Layer where
  pad : Pads
  sc : Score
  last : Nat
  forbidden : Nat
  hints : Nat
  total : Nat
structure Item where
  key : Nat
  off : Nat
  g : Nat
  b : Nat
  q : Nat
  ok : Bool
  active : Bool
  n : Nat
  incl : Nat
  t : Tree

def above (a : Nat) : List Item → List Item → List Item
| [], acc => acc
| h :: l, acc => above a l (bif holds a h.key then h::acc else acc)

def neighbors (a : Nat) : List Item → List Item
| [] => []
| h :: l => bif single (Nat.sub h.key a) then h::neighbors a l else neighbors a l

def footprint : List Item → Nat
| [] => 0
| h :: l => Nat.add (place h.off (lo 488)) (footprint l)

def pathcost (s : Score) (j k : Nat) (r : Int) :=
  Int.add (.ofNat scale) (Int.add r (cost j (Nat.sub k j) s.turn))

def signedOK (u : Int) (n : Nat) :=
  Nat.beq u.natAbs u.toNat && Nat.ble u.toNat n

def edgesOK (s : Score) (j : Nat) (r : Int) : List Item → Bool
| [] => true
| h::l => signedOK (pathcost s j h.key r) (lo 82) && edgesOK s j r l

def accum (s : Score) (j : Nat) (r : Int) : List Item → Nat
| [] => 0
| h::l => Nat.add (Nat.mul (pair 1 (pathcost s j h.key r).toNat) h.g) (accum s j r l)

def lost (u : Layer) (j p : Nat) : List Item → Nat
| [] => 0
| h::l =>
  let k := bif Nat.beq (Nat.sub h.key j) u.last then
    Nat.add h.b (Nat.mul (Nat.land h.g u.pad.umask) p) else h.b
  Nat.add k (lost u j p l)

def strips (incl : Nat) : List Item → List Nat
| [] => []
| h::l => Nat.xor incl h.incl :: strips incl l

def collect : List Item → List (Nat × Nat)
| [] => []
| h::l => (h.off,h.n)::collect l

def trees : List Item → List Tree
| [] => []
| h::l => h.t :: trees l

def nextOK : List Item → Bool
| [] => true
| h::l => h.active && nextOK l

def item (u : Layer) (k j : Nat) (done : List Item) : Item :=
  let hi := above j done []
  let es := neighbors j hi
  let f := u.pad
  let p := spot k
  let r := charge j u.sc.rate
  let a := r.toNat
  let active := Nat.beq (Nat.land (Nat.shiftRight u.forbidden j) 1) 0
  let g₀ := Nat.land (accum u.sc j r es) f.mask
  let hint := spot (Nat.land (Nat.shiftRight u.hints (Nat.mul k 7)) 127)
  let mu := Nat.div (getV g₀ hint) (getU g₀ hint)
  let q := bif Nat.beq j u.total then
    (Int.add (.ofNat offset) u.sc.const).toNat
    else bif active then Nat.add mu a else offset
  let g := Nat.add g₀ (place p (pair 1 q))
  let pen := penalty j u.sc.late
  let bet := bif u.sc.late.isEmpty then 0 else
    Nat.add (lost u j pen es) (bif dis j u.last then place p pen else 0)
  let pre := Nat.add g₀ (place p (coef a))
  let neg := coef (Nat.mul mu (Nat.land g₀ f.umask))
  let nr := Nat.sub pre neg
  let proper := hi.tail
  let incl := Nat.add (place p (lo 488)) (footprint hi)
  let ln := bif proper.isEmpty then [] else (p,nr)::collect proper
  let st := bif proper.isEmpty then [] else strips incl es
  let node := Tree.mk ⟨p,0,incl,st,ln,a,getV nr f.high⟩ (trees proper)
  let ok := (bif Nat.beq j u.total then active && signedOK r 0 else true) && Nat.ble pen (lo 82) && edgesOK u.sc j r es && holds g f.path && holds bet f.bm &&
    (bif active then signedOK r (lo 82) && Nat.ble mu (lo 102) && nextOK hi && Nat.ble neg pre && holds nr f.nm &&
      (bif (proper.isEmpty && !hi.isEmpty) then Nat.beq (getU nr f.high) 1 else true) else true)
  ⟨j,p,g,bet,q,ok,active,nr,incl,node⟩

def make (u : Layer) : List Nat → Nat → List Item
| [], _ => []
| j::tail, k =>
  let done := make u tail (Nat.add k 1)
  item u k j done :: done

def finish : List Item → List Tree → List Tree
| [], acc => acc.tail
| h::t, acc => finish t (bif h.active then h.t::acc else acc)
def inspect : List Item → Bool
| [] => true
| x::xs => x.ok && inspect xs

def solve (u : Layer) (keys : List Nat) (d v : Nat) :=
  let all := make u keys 0
  match all with
  | [] => false
  | x::_ =>
    let f := u.pad
    let z := Nat.sub x.g (coef x.b)
    let ctx : Context := ⟨finish all [],f.valid,f.mask,f.umask,f.mark,f.high⟩
    signedOK (Int.add (.ofNat offset) u.sc.const) (lo 102) && Nat.ble keys.length 127 && inspect all && Nat.ble (coef x.b) x.g && Nat.beq (run ctx d ctx.all z 1 v) 1

def check (n p f hints d v : Nat) (s : Score) :=
  let ks := ideals n p
  let H := Int.sub s.const (.ofNat (Nat.mul n scale))
  let u : Layer := ⟨pads ks.length,{s with const := H},Nat.shiftLeft 1 (Nat.sub n 1),f,hints,lo n⟩
  solve u ks d v
end Balance.Packet
