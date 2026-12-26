import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryTransfer
-- SPDX-License-Identifier: Apache-2.0
/- Adapted from BlueLinnikTwoPowerShiftsModThreeUnequal at 26e6688ad7eb.
   RidgeFocus. Integer tables are written in hexadecimal where shorter. -/

namespace Linnik2.Skew.Band.Willow
noncomputable section
open Finset

def a : ℕ := 126430
def b (j : ℕ) : ℕ := 436370 + 500*j
def d (j : ℕ) : ℕ := b j + a
def lo (j : ℕ) : ℕ := 2*d j - 999700
def hi (j : ℕ) : ℕ := min (d j / 2) ((1999300 - 2*d j)/3)
def x (j : ℕ) : ℕ := max 1000 (lo j - a)
def y (j : ℕ) : ℕ := hi j - a
def z (j : ℕ) : ℕ := max (y j) (lo j)
def w (j : ℕ) : ℕ := min (hi j) (b j / 2)
def width (j : ℕ) : ℕ := 2*((y j-x j)+(w j-z j))

def gain (j : ℕ) : ℕ := 1000000 * width j / (b j + width j)

theorem exact_gain : ((List.range 124).map gain).sum = 40212880 := by decide +kernel

end
end Linnik2.Skew.Band.Willow
namespace Linnik2.Skew.Band.Sedge
noncomputable section
open Finset
open Willow

/-- Integer parameters in millionths. A digit holds the loss at one available size. -/
def step : ℕ := 500
def topIndex : ℕ := 1000
def full : ℕ := 1000000
def radix : ℕ := 1073741824

def place (j i : ℕ) : Prop :=
  let u := i*step
  let v := (i+1)*step
  (Willow.x j < u ∧ v < Willow.y j) ∨ (Willow.z j < u ∧ v < Willow.w j) ∨
  (Willow.x j + v < Willow.b j ∧ Willow.b j < u + Willow.y j) ∨ (Willow.z j + v < Willow.b j ∧ Willow.b j < u + Willow.w j) ∨
  (Willow.y j = Willow.z j ∧ Willow.x j < u ∧ v+Willow.x j < Willow.b j ∧ 2*Willow.w j = Willow.b j)

instance (j i : ℕ) : Decidable (place j i) := by unfold place; dsimp; infer_instance

def miss (j i : ℕ) := if place j i then 0 else 1

def book (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => miss j (topIndex-n) + radix * book j n

def pay (j i r : ℕ) :=
  if place j i then full else ((i-2)*full - (r % radix))/(i+1)

/-- The first entry is the current sum of losses in base radix, the second is
the previous return. Only the lowest digit enters the current return. -/
def bank (j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let q := bank j i
    let m := pay j i q.1
    (q.1 / radix + (if 2 ≤ i then full - min m q.2 else 0) * book j topIndex,m)

def value (j i : ℕ) := pay j i (bank j i).1
def gainAt (j : ℕ) := value j (Willow.b j / step)

end
end Linnik2.Skew.Band.Sedge
namespace Linnik2.Skew.Band.Sedge
noncomputable section
open Finset
open Willow

/- Evaluate the finite bank recursion with strict natural-number operations.
The lemmas below identify the binary representation including the low digit. -/
namespace GainCheck

def available (j i : ℕ) : Bool :=
  let u := Nat.mul i 500
  let v := Nat.mul (Nat.succ i) 500
  let p := Willow.x j
  let q := Willow.y j
  let h := Willow.z j
  let k := Willow.w j
  let b := Willow.b j
  Nat.ble (Nat.succ p) u && Nat.ble (Nat.succ v) q ||
  Nat.ble (Nat.succ h) u && Nat.ble (Nat.succ v) k ||
  Nat.ble (Nat.succ (Nat.add p v)) b && Nat.ble (Nat.succ b) (Nat.add u q) ||
  Nat.ble (Nat.succ (Nat.add h v)) b && Nat.ble (Nat.succ b) (Nat.add u k) ||
  Nat.beq q h && Nat.ble (Nat.succ p) u && Nat.ble (Nat.succ (Nat.add v p)) b &&
    Nat.beq (Nat.mul 2 k) b

lemma available_eq (j i : ℕ) : available j i = true ↔ place j i := by
  simp only [available,place,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,
    and_assoc,or_assoc]
  rfl

def boolGate (c : Bool) (a b : ℕ) : ℕ :=
  Bool.rec (motive:=fun _ => ℕ) a b c

lemma branch (a b : ℕ) (c : Bool) {p : Prop} [Decidable p] (h : c = true ↔ p) :
    boolGate c a b = if p then b else a := by
  cases c <;> simp_all [boolGate]

lemma gate (a b : ℕ) (c : Bool) :
    Bool.rec (motive:=fun _ => ℕ) a b c = if c = true then b else a := by
  cases c <;> rfl

lemma choice_eq (j i a b : ℕ) :
    boolGate (available j i) a b = if place j i then b else a :=
  branch a b (available j i) (available_eq j i)

def record (j i : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun k d =>
    Nat.add (boolGate (available j (topIndex-k)) 1 0) (Nat.shiftLeft d 30)) i

lemma record_succ (j i : ℕ) : record j (i+1) =
    boolGate (available j (topIndex-i)) 1 0 + (record j i <<< 30) := rfl

lemma record_eq (j i : ℕ) : record j i = book j i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [record_succ,book,ih,choice_eq,Nat.shiftLeft_eq_mul_pow,mul_comm _ (2 ^ 30)]
    rfl

def quote (j i r : ℕ) : ℕ :=
  boolGate (available j i)
    (Nat.div (Nat.sub (Nat.mul (Nat.sub i 2) 1000000) (Nat.land r 1073741823)) (Nat.succ i))
    1000000

lemma quote_eq (j i r : ℕ) : quote j i r = pay j i r := by
  have hm : Nat.land r 1073741823 = r % radix := Nat.and_two_pow_sub_one_eq_mod r 30
  rw [quote,choice_eq,hm]
  rfl

def advance (j k : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
    let m := quote j k q.1
    (Nat.add (Nat.shiftRight q.1 30) (Nat.mul
      (Bool.rec (motive:=fun _ => ℕ) 0
        (Nat.sub 1000000 (Nat.sub m (Nat.sub m q.2))) (Nat.ble 2 k))
      (record j topIndex)),m)
def run (j i : ℕ) : ℕ × ℕ :=
  Nat.rec (motive:=fun _ => ℕ × ℕ) (0,0) (advance j) i
lemma run_succ (j i : ℕ) : run j (i+1) = advance j i (run j i) := rfl

lemma advance_eq (j i : ℕ) (q : ℕ × ℕ) : advance j i q =
    let m := pay j i q.1
    (q.1 / radix + (if 2 ≤ i then full - min m q.2 else 0) * book j topIndex,m) := by
  simp only [advance,gate,Nat.ble_eq,quote_eq,record_eq]
  change ((q.1 >>> 30) + (if 2 ≤ i then full -
      (pay j i q.1 - (pay j i q.1 - q.2)) else 0) *
        book j topIndex,pay j i q.1) = _
  rw [Nat.shiftRight_eq_div_pow,Nat.sub_sub_eq_min]
  rfl

lemma run_eq (j i : ℕ) : run j i = bank j i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run_succ,ih,bank,advance_eq]

def result (j : ℕ) : ℕ :=
  let i := Nat.div (Willow.b j) 500
  quote j i (run j i).1

lemma result_eq : gainAt = result := by
  funext j
  simp only [result,run_eq,quote_eq]
  rfl

end GainCheck

theorem segment0 : ((List.range' 0 16).map gainAt).sum = 15702198 := by
  rw [GainCheck.result_eq]
  decide +kernel

theorem segment1 : ((List.range' 16 16).map gainAt).sum = 15119820 := by
  rw [GainCheck.result_eq]
  decide +kernel

theorem segment2 : ((List.range' 32 16).map gainAt).sum = 14485095 := by
  rw [GainCheck.result_eq]
  decide +kernel

theorem segment3 : ((List.range' 48 16).map gainAt).sum = 13700874 := by
  rw [GainCheck.result_eq]
  decide +kernel

theorem segment4 : ((List.range' 64 16).map gainAt).sum = 12719813 := by
  rw [GainCheck.result_eq]
  decide +kernel

theorem segment5 : ((List.range' 80 16).map gainAt).sum = 10954238 := by
  rw [GainCheck.result_eq]
  decide +kernel

theorem segment6 : ((List.range' 96 16).map gainAt).sum = 7523945 := by
  rw [GainCheck.result_eq]
  decide +kernel

theorem segment7 : ((List.range' 112 12).map gainAt).sum = 1963042 := by
  rw [GainCheck.result_eq]
  decide +kernel

end
end Linnik2.Skew.Band.Sedge
namespace Linnik2.Finch.Ore
noncomputable section
open Finset

structure Chord where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq

structure Amp where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

end
end Linnik2.Finch.Ore
namespace Linnik2.Finch.Ore.Amp
noncomputable section
open Finset

def nil : Amp := ⟨0,0,0⟩
def add (u v : Amp) : Amp := ⟨u.a+v.a,u.b+v.b,u.c+v.c⟩
def tail (u : Amp) : Amp := ⟨u.b,u.c,0⟩
def key (u : Amp) := (u.a:ℤ)+5*(u.b+5*(u.c:ℤ))

end
end Linnik2.Finch.Ore.Amp
namespace Linnik2.Finch.Ore
noncomputable section
open Finset

structure Tag where
  y : ℤ
  z : ℤ
  p : Chord
  q : Chord
  b : Amp
  d : Amp
  deriving DecidableEq

end
end Linnik2.Finch.Ore
namespace Linnik2.Finch.Ore.Chord
noncomputable section
open Finset

def nil : Chord := ⟨0,0,0,0,0⟩
def minus (u v : Chord) : Chord := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d,u.e-v.e⟩
def neg (u : Chord) : Chord := ⟨-u.a,-u.b,-u.c,-u.d,-u.e⟩
def tail (u : Chord) : Chord := ⟨u.b,u.c,u.d,u.e,0⟩
def key (u : Chord) := u.a+11*(u.b+11*(u.c+11*(u.d+11*u.e)))

end
end Linnik2.Finch.Ore.Chord
namespace Linnik2.Finch.Ore.Tag
noncomputable section
open Finset

def neutral : Tag := ⟨0,0,Chord.nil,Chord.nil,Amp.nil,Amp.nil⟩
def py : Tag := ⟨1,0,⟨-1,0,0,0,0⟩,Chord.nil,Amp.nil,Amp.nil⟩
def qz : Tag := ⟨0,1,Chord.nil,⟨-1,0,0,0,0⟩,Amp.nil,Amp.nil⟩

def py1 : Tag := { py with b := ⟨1,0,0⟩ }
def qz1 : Tag := { qz with d := ⟨1,0,0⟩ }
def py2 : Tag := { neutral with b := ⟨2,0,0⟩ }
def qz2 : Tag := { neutral with d := ⟨2,0,0⟩ }

def minus (u v : Tag) : Tag := ⟨u.y-v.y,u.z-v.z,u.p.minus v.p,u.q.minus v.q,u.b.add v.b,u.d.add v.d⟩
def neg (u : Tag) : Tag := ⟨-u.y,-u.z,u.p.neg,u.q.neg,u.b,u.d⟩
def key (u : Tag) := u.y+100*(u.z+100*(u.p.key+200000*u.q.key))

def ready (u : Tag) : Prop := 2 ∣ u.y ∧ 2 ∣ u.z ∧ u.p.a = 0 ∧ u.q.a = 0 ∧ u.b.a = 0 ∧ u.d.a = 0
instance (u : Tag) : Decidable (ready u) := by unfold ready; infer_instance
def half (u : Tag) : Tag := ⟨u.y/2,u.z/2,u.p.tail,u.q.tail,u.b.tail,u.d.tail⟩
def step (u : Tag) := if ready u then half u else u
def roll (u : Tag) : ℕ → Tag
  | 0 => u
  | n+1 => (step u).roll n

def face (u : Tag) := if u.key < 0 then u.neg else u
def canon (u : Tag) := (roll u 4).face
def hush (u : Tag) : Prop := u.y = u.z ∧ u.y ≠ 0
instance (u : Tag) : Decidable (hush u) := by unfold hush; infer_instance

end
end Linnik2.Finch.Ore.Tag
namespace Linnik2.Finch.Ore
noncomputable section
open Finset

abbrev Poly := List (Tag × ℤ)

def rankKey (t : Tag) := t.key+1000000000000000*(t.b.key+125*t.d.key)

def fixed (u : Tag × ℤ) : Tag × ℤ :=
  if u.1.hush then (Tag.neutral,0) else (u.1.canon,u.2)

def target (k : ℤ) : Poly := [(Tag.py,5*k),(Tag.py1,4*k),(Tag.py2,-(2*k)),(Tag.qz,5*k),(Tag.qz1,4*k),(Tag.qz2,-(2*k))]

abbrev Coeff := List ℤ
abbrev Panel := List (Tag × Coeff)
abbrev Strip := List (Tag × Coeff × Coeff)

def dot : Coeff → Coeff → ℤ
  | x::xs, y::ys => x*y+dot xs ys
  | _, _ => 0

def pairs (A B : Panel) (k : ℤ) : Poly :=
  A.flatMap fun u => B.map fun v => (u.1.minus v.1, k * dot u.2 v.2)

def row (A : Panel) := pairs A A 1
def left (Z : Strip) : Panel := Z.map fun u => (u.1,u.2.1)
def right (Z : Strip) : Panel := Z.map fun u => (u.1,u.2.2)

def bill (Z : Strip) : ℤ :=
  (Z.map fun u => (Z.map fun v => |dot u.2.1 v.2.1 + dot u.2.2 v.2.2|).sum).sum

structure Data where
  x : Panel
  y : Panel
  z : Strip
  w : List Panel

def Data.poly (D : Data) :=
  (row D.x ++ pairs (left D.z) D.x 2) ++
  (row D.y ++ pairs (right D.z) D.y 2) ++ D.w.flatMap row

def Data.check (D : Data) : Bool :=
  D.x.all (fun u => u.1.y == u.1.z) && D.y.all (fun u => u.1.z == 0) &&
    D.z.all (fun u => u.1.y == 0) &&
    D.w.all (fun A => A.all (fun u => u.1.y == u.1.z || u.1.z == 0))

def join (u : Tag × ℤ) : Poly → Poly
  | [] => [u]
  | v :: vs => if u.1 = v.1 then (u.1,u.2+v.2)::vs else u::v::vs

def blend (l : Poly) := l.foldr join []
def weave : ℕ → Poly → Poly → Poly
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | m+1, u::l, v::r =>
    if (rankKey u.1) ≤ (rankKey v.1) then u::weave m l (v::r) else v::weave m (u::l) r

def blocks (n : ℕ) : List Poly → List Poly
  | l::r::more => weave n l r :: blocks n more
  | a => a

def chain : ℕ → List Poly → List Poly
  | 0, a => a
  | n+1, a => blocks (2^(n+1)) (chain n a)

def natural (l : Poly) := (chain 13 (l.map fun x => [x])).flatten
def canon (l : Poly) := blend (natural (l.map fixed))
def faceValue (u : Tag × ℤ) := if u.1 = Tag.neutral then u.2 else |u.2|
def total (l : Poly) : ℤ := ((canon l).map faceValue).sum

end
end Linnik2.Finch.Ore
namespace Linnik2.Finch.Ore.RidgeVectors
noncomputable section

def RV0 : Amp := ⟨0,0,0⟩
def RV1 : Chord := ⟨0,0,0,0,0⟩
def RV2 : Chord := ⟨0,1,0,0,0⟩
def RV3 : Chord := ⟨1,0,0,0,0⟩
def RV4 : Amp := ⟨0,1,0⟩
def RV5 : Chord := ⟨0,-1,0,0,0⟩
def RV6 : Chord := ⟨-1,0,0,0,0⟩
def RV7 : Amp := ⟨0,0,1⟩
def RV8 : Amp := ⟨1,0,0⟩
def RV9 : Chord := ⟨0,0,1,0,0⟩
def RV10 : Chord := ⟨0,0,-1,0,0⟩
def RV11 : Chord := ⟨0,-1,1,0,0⟩
def RV12 : Chord := ⟨-1,1,0,0,0⟩
def RV13 : Chord := ⟨1,1,0,0,0⟩
def RV14 : Chord := ⟨1,-1,0,0,0⟩
def RV15 : Chord := ⟨2,0,0,0,0⟩
def RV16 : Chord := ⟨0,1,-1,0,0⟩
def RV17 : Chord := ⟨0,2,0,0,0⟩
def RV18 : Chord := ⟨-1,0,1,0,0⟩
def RV19 : Chord := ⟨0,-2,0,0,0⟩
def RV20 : Chord := ⟨0,1,1,0,0⟩
def RV21 : Chord := ⟨-2,0,0,0,0⟩
def RV22 : Chord := ⟨-1,-1,0,0,0⟩
def RV23 : Chord := ⟨1,0,-1,0,0⟩
def RV24 : Chord := ⟨0,-1,-1,0,0⟩

end
end Linnik2.Finch.Ore.RidgeVectors

namespace Linnik2.Finch.Ore.OreGold
noncomputable section
open Linnik2.Finch.Ore.RidgeVectors
open Finset

def a0 : Panel :=
  [(⟨-8,-8,⟨0,0,0,1,0⟩,⟨0,0,0,1,0⟩,RV0,RV0⟩,[-17803,-130750,502755,-1784539,694801,685773,-2537618,-430312,-279694]),
  (⟨-4,-4,RV9,RV9,RV0,RV0⟩,[11865,-45148,50630,-670994,1134064,12316026,-15042036,954563,-161286]),
  (⟨-4,-4,RV9,RV9,RV0,RV4⟩,[4802,-276700,-85927,1485001,-2362584,-4734518,5880704,-426842,527407]),
  (⟨-2,-2,RV2,RV2,RV0,RV0⟩,[-12903,-103664,12537,643750,124603,2052185,-2007817,-12098779,-14595643]),
  (⟨-1,-1,RV3,RV3,RV0,RV0⟩,[-1084,348638,-464352,-280743,995860,780443,-1433267,-729650,-3228986]),
  (⟨0,0,RV1,RV1,RV0,RV0⟩,[-76819,38860,0,955556,0,0,-15504603,0,5634252]),
  (⟨0,0,RV1,RV1,RV0,RV4⟩,[35244,213688,0,-1049407,0,0,-7263841,0,-33788178]),
  (⟨0,0,RV1,RV1,RV4,RV0⟩,[52815,-389625,0,-2005249,0,0,5603908,0,-1761047]),
  (⟨1,1,RV6,RV6,RV0,RV0⟩,[-1084,348638,464352,-280743,-995860,-780443,-1433267,729650,-3228986]),
  (⟨2,2,RV5,RV5,RV0,RV0⟩,[-12903,-103664,-12537,643750,-124603,-2052185,-2007817,12098779,-14595643]),
  (⟨4,4,RV10,RV10,RV0,RV0⟩,[11865,-45148,-50630,-670994,-1134064,-12316026,-15042036,-954563,-161286]),
  (⟨4,4,RV10,RV10,RV0,RV4⟩,[4802,-276700,85927,1485001,2362584,4734518,5880704,426842,527407]),
  (⟨8,8,⟨0,0,0,-1,0⟩,⟨0,0,0,-1,0⟩,RV0,RV0⟩,[-17803,-130750,-502755,-1784539,-694801,-685773,-2537618,430312,-279694])]

def x1 : Panel :=
  [(⟨-8,0,⟨0,0,0,1,0⟩,RV1,RV0,RV0⟩,[38432,-2261,63256,-233624,544811,-818527,119065,-675630,657385,-1064063,352883,-1368,-2687669,-850968,342028,1963928,-1024100,1982765]),
  (⟨-4,0,RV9,RV1,RV0,RV0⟩,[1154,182126,-38033,-323680,103700,76549,-328654,853422,1476537,3145889,1197722,-735108,648768,2465555,6313673,4464261,-8541428,9958691]),
  (⟨-4,0,RV9,RV1,RV0,RV4⟩,[-35209,-154383,-627405,-696337,324474,-1555693,-1020321,-41187,-84838,-2247459,-164000,322535,-410145,390799,-2066945,-1799936,3045061,118331]),
  (⟨-4,0,RV9,RV1,RV0,RV8⟩,[52848,97861,966153,1101450,-534450,177600,395619,-1504875,-1260202,-1055109,138451,-332515,-137396,-326486,-655062,-230467,455536,-141362]),
  (⟨-4,0,RV9,RV1,RV4,RV0⟩,[30032,-539251,-436938,-72785,-183766,-581184,34653,-336686,-1031896,1142948,-2450589,814167,745416,-574545,-76468,1290701,526665,34632]),
  (⟨-4,0,RV9,RV1,RV8,RV0⟩,[-28086,189038,-226208,-799555,643805,1578283,1702326,-2364196,-2357008,-647773,-952287,50899,22182,-511013,-667880,244316,75561,-193047]),
  (⟨-4,0,RV17,RV1,RV0,RV0⟩,[-4233,98939,-1913,213537,-714005,-954389,-357866,-78850,81028,-638464,129657,-287392,-324267,-262300,-1325381,-1741150,-616916,1250180]),
  (⟨-2,0,RV11,RV1,RV0,RV0⟩,[12456,70886,153033,579154,593838,-245248,-467759,176088,-673388,513515,-497649,-2523237,299563,398440,648859,-321385,1500377,844500]),
  (⟨-2,0,RV2,RV1,RV0,RV0⟩,[6734,-67612,-220718,-357879,52487,336267,431191,13695,588357,-73945,2667947,-1383461,-1897786,4296062,-5469373,-5344284,-6324847,10818161]),
  (⟨-2,0,RV2,RV1,RV0,RV4⟩,[6501,158457,196568,-198239,737443,-58049,-2006162,481879,-899452,-1071111,-3143442,-1912731,809332,-1795420,1477835,1312242,1311724,-1888429]),
  (⟨-2,0,RV2,RV1,RV0,RV8⟩,[-22717,-48696,480032,499220,-875836,-529793,672999,88994,443721,1155053,-1480697,1366327,79680,-2559231,-440776,-802821,-730774,296253]),
  (⟨-2,0,RV2,RV1,RV4,RV0⟩,[-5427,-70707,-241,-277437,228325,440603,624662,651173,940463,-1759162,-1053237,5905138,5089465,-1061107,-484770,2791172,-3139303,4345725]),
  (⟨-1,0,RV12,RV1,RV0,RV0⟩,[13828,17741,401905,185671,376972,-355935,982487,155947,834699,-683112,-682713,-288082,915975,58481,-613669,-85348,-640889,984619]),
  (⟨-1,0,RV3,RV1,RV0,RV0⟩,[-18863,-11618,-418173,-239541,-671650,766370,-560184,385199,-271605,1912527,-1331769,-1575178,-512728,-4160862,-836653,-2483125,-968696,1626400]),
  (⟨0,0,RV1,RV1,RV0,RV0⟩,[29824,71411,0,-434013,0,0,-12135,0,236658,1265614,0,0,2031689,3147698,0,-2647774,0,-59461499]),
  (⟨0,0,RV1,RV1,RV0,RV4⟩,[-57805,-192013,0,522249,0,0,181155,0,901256,-1268551,0,0,-1210340,819100,0,3887561,0,-12077200])]
def x2 : Panel :=
  [(⟨0,0,RV1,RV1,RV0,RV8⟩,[-40767,-188457,0,700735,0,0,-504971,0,-941748,715281,0,0,-1059596,2810300,0,1433348,0,-840485]),
  (⟨0,0,RV1,RV1,RV4,RV0⟩,[-33858,35443,0,421885,0,0,-53502,0,726412,-1746807,0,0,-1864767,-1335041,0,4715604,0,-9979627]),
  (⟨0,0,RV1,RV1,RV8,RV0⟩,[-94807,46044,0,766272,0,0,246967,0,-569192,180294,0,0,-896842,2573392,0,780108,0,-521383]),
  (⟨1,0,RV6,RV1,RV0,RV0⟩,[-18863,-11618,418173,-239541,671650,-766370,-560184,-385199,-271605,1912527,1331769,1575178,-512728,-4160862,836653,-2483125,968696,1626400]),
  (⟨1,0,RV14,RV1,RV0,RV0⟩,[13828,17741,-401905,185671,-376972,355935,982487,-155947,834699,-683112,682713,288082,915975,58481,613669,-85348,640889,984619]),
  (⟨2,0,RV5,RV1,RV0,RV0⟩,[6734,-67612,220718,-357879,-52487,-336267,431191,-13695,588357,-73945,-2667947,1383461,-1897786,4296062,5469373,-5344284,6324847,10818161]),
  (⟨2,0,RV5,RV1,RV0,RV4⟩,[6501,158457,-196568,-198239,-737443,58049,-2006162,-481879,-899452,-1071111,3143442,1912731,809332,-1795420,-1477835,1312242,-1311724,-1888429]),
  (⟨2,0,RV5,RV1,RV0,RV8⟩,[-22717,-48696,-480032,499220,875836,529793,672999,-88994,443721,1155053,1480697,-1366327,79680,-2559231,440776,-802821,730774,296253]),
  (⟨2,0,RV5,RV1,RV4,RV0⟩,[-5427,-70707,241,-277437,-228325,-440603,624662,-651173,940463,-1759162,1053237,-5905138,5089465,-1061107,484770,2791172,3139303,4345725]),
  (⟨2,0,RV16,RV1,RV0,RV0⟩,[12456,70886,-153033,579154,-593838,245248,-467759,-176088,-673388,513515,497649,2523237,299563,398440,-648859,-321385,-1500377,844500]),
  (⟨4,0,RV19,RV1,RV0,RV0⟩,[-4233,98939,1913,213537,714005,954389,-357866,78850,81028,-638464,-129657,287392,-324267,-262300,1325381,-1741150,616916,1250180]),
  (⟨4,0,RV10,RV1,RV0,RV0⟩,[1154,182126,38033,-323680,-103700,-76549,-328654,-853422,1476537,3145889,-1197722,735108,648768,2465555,-6313673,4464261,8541428,9958691]),
  (⟨4,0,RV10,RV1,RV0,RV4⟩,[-35209,-154383,627405,-696337,-324474,1555693,-1020321,41187,-84838,-2247459,164000,-322535,-410145,390799,2066945,-1799936,-3045061,118331]),
  (⟨4,0,RV10,RV1,RV0,RV8⟩,[52848,97861,-966153,1101450,534450,-177600,395619,1504875,-1260202,-1055109,-138451,332515,-137396,-326486,655062,-230467,-455536,-141362]),
  (⟨4,0,RV10,RV1,RV4,RV0⟩,[30032,-539251,436938,-72785,183766,581184,34653,336686,-1031896,1142948,2450589,-814167,745416,-574545,76468,1290701,-526665,34632]),
  (⟨4,0,RV10,RV1,RV8,RV0⟩,[-28086,189038,226208,-799555,-643805,-1578283,1702326,2364196,-2357008,-647773,952287,-50899,22182,-511013,667880,244316,-75561,-193047]),
  (⟨8,0,⟨0,0,0,-1,0⟩,RV1,RV0,RV0⟩,[38432,-2261,-63256,-233624,-544811,818527,119065,675630,657385,-1064063,-352883,1368,-2687669,-850968,-342028,1963928,1024100,1982765])]
def a1 : Panel := x1 ++ x2

def a2 : Strip :=
  [(⟨0,-8,RV1,⟨0,0,0,1,0⟩,RV0,RV0⟩,[30811,204528,-931485,2555440,-1591602,869642,-643325,-649411,85431],[32871,1998,209012,-342804,431019,1184398,196338,1822668,887295,-1237516,-260061,798892,-2855172,-975962,-2586443,1907957,2564976,1137030]),
  (⟨0,-4,RV1,RV9,RV0,RV0⟩,[-33547,243182,64478,-915004,1289805,-17239491,14395442,-3793932,-5767326],[13960,7147,-270268,-324597,-844419,1000544,-123402,744845,-1967021,950889,489083,-1093262,355625,1776923,1784115,2930579,7069895,10585356]),
  (⟨0,-2,RV1,RV2,RV0,RV0⟩,[22724,186269,11283,-1012855,91095,-2183800,-1545467,23716166,20181161],[3479,30081,272860,325321,509295,-308492,-433637,359551,429055,-986589,3096552,1241244,2987390,1453375,735897,-3903516,7254134,13915103]),
  (⟨0,-1,RV1,RV3,RV0,RV0⟩,[-7248,-581738,740057,166202,-2318228,1226637,7507,-923803,-856404],[-7079,23094,-360876,-67319,-166205,120669,364612,-1331946,563761,1298671,1238132,1882354,-91162,-4644552,3600136,-2747046,2298021,1084431]),
  (⟨0,1,RV1,RV6,RV0,RV0⟩,[-7248,-581738,-740057,166202,2318228,-1226637,7507,923803,-856404],[-7079,23094,360876,-67319,166205,-120669,364612,1331946,563761,1298671,-1238132,-1882354,-91162,-4644552,-3600136,-2747046,-2298021,1084431]),
  (⟨0,2,RV1,RV5,RV0,RV0⟩,[22724,186269,-11283,-1012855,-91095,2183800,-1545467,-23716166,20181161],[3479,30081,-272860,325321,-509295,308492,-433637,-359551,429055,-986589,-3096552,-1241244,2987390,1453375,-735897,-3903516,-7254134,13915103]),
  (⟨0,4,RV1,RV10,RV0,RV0⟩,[-33547,243182,-64478,-915004,-1289805,17239491,14395442,3793932,-5767326],[13960,7147,270268,-324597,844419,-1000544,-123402,-744845,-1967021,950889,-489083,1093262,355625,1776923,-1784115,2930579,-7069895,10585356]),
  (⟨0,8,RV1,⟨0,0,0,-1,0⟩,RV0,RV0⟩,[30811,204528,931485,2555440,1591602,-869642,-643325,649411,85431],[32871,1998,-209012,-342804,-431019,-1184398,196338,-1822668,887295,-1237516,260061,-798892,-2855172,-975962,2586443,1907957,-2564976,1137030])]

def a3 : Panel :=
  [(⟨-2,-2,RV2,RV2,RV0,RV0⟩,[-12870,6376,-37067,82726,-55013,30233,448866,-528304,3177744,-584167,657569,-1010892]),
  (⟨-2,-2,RV2,RV2,RV0,RV4⟩,[2696,-26187,13134,-15254,54317,-27798,-780139,-661683,-3257542,-2362426,-724806,2095882]),
  (⟨-2,-2,RV2,RV2,RV8,RV0⟩,[19696,7397,29817,-60525,63083,-18542,-750700,650575,-2211418,1182421,-951448,1386536]),
  (⟨-2,0,RV2,RV1,RV0,RV0⟩,[11668,2143,6390,-30534,130026,-10204,906171,-557228,2439783,1680591,5828331,-584970]),
  (⟨-2,0,RV2,RV1,RV0,RV8⟩,[-30414,33820,-1405,-12834,-92606,30546,-2122919,600108,-185280,520296,-2711798,-259152]),
  (⟨-2,0,RV2,RV1,RV4,RV0⟩,[-19882,-25336,14366,-21854,-57660,136471,1439644,-943883,-568345,268122,-3076453,-1318818]),
  (⟨-2,0,RV2,RV1,RV8,RV0⟩,[34454,3007,-4195,19302,-107508,-133248,1429997,2091219,-1844095,1277920,-2111784,823077]),
  (⟨-1,-1,RV3,RV3,RV0,RV0⟩,[812,-30097,-69990,-38813,-16076,-64346,-980254,-194649,586284,4567733,-196190,3660192]),
  (⟨-1,-1,RV3,RV3,RV0,RV8⟩,[-2917,43358,45603,45322,41897,133877,440877,-1190837,-1749597,1173744,-351199,918974]),
  (⟨-1,-1,RV3,RV3,RV4,RV0⟩,[-3158,-21825,9828,-7983,-24959,134588,343561,1523678,-254960,-2465263,1038556,-3513972]),
  (⟨-1,-1,RV3,RV3,RV8,RV0⟩,[19008,21774,56069,21380,8289,-128954,1899463,-645168,-328963,-2613526,-534609,267298]),
  (⟨-1,0,RV3,RV1,RV0,RV0⟩,[-10900,-1132,-8688,7960,2904,-59712,-1600943,386049,1697919,-4026188,-18022,-2380231]),
  (⟨0,0,RV1,RV1,RV0,RV0⟩,[-23809,0,26360,62706,0,0,17,2042349,1,-236,1768506,6063382]),
  (⟨0,0,RV1,RV1,RV0,RV4⟩,[24401,0,-20335,-32344,0,0,-6,-739814,-1,213,-1577728,-4626433]),
  (⟨0,0,RV1,RV1,RV4,RV0⟩,[54772,0,-37624,56032,0,0,-17,-2116477,0,298,-2056140,384582]),
  (⟨0,0,RV1,RV1,RV8,RV0⟩,[-23271,0,11532,-50697,0,0,-17,-2180745,1,-3,62564,2228221]),
  (⟨1,0,RV6,RV1,RV0,RV0⟩,[-10900,1132,-8688,7960,-2904,59712,1600949,386023,-1697920,4026178,-16855,-2380260]),
  (⟨1,1,RV6,RV6,RV0,RV0⟩,[812,30097,-69990,-38813,16076,64346,980251,-194664,-586282,-4567653,-197517,3660226]),
  (⟨1,1,RV6,RV6,RV0,RV8⟩,[-2917,-43358,45603,45322,-41897,-133877,-440895,-1190830,1749597,-1173637,-351539,918981]),
  (⟨1,1,RV6,RV6,RV4,RV0⟩,[-3158,21825,9828,-7983,24959,-134588,-343538,1523683,254958,2464940,1039271,-3513990]),
  (⟨1,1,RV6,RV6,RV8,RV0⟩,[19008,-21774,56069,21380,-8289,128954,-1899473,-645138,328964,2613682,-533849,267279]),
  (⟨2,0,RV5,RV1,RV0,RV0⟩,[11668,-2143,6390,-30534,-130026,10204,-906178,-557214,-2439782,-1682283,5827844,-584955]),
  (⟨2,0,RV5,RV1,RV0,RV8⟩,[-30414,-33820,-1405,-12834,92606,-30546,2122927,600075,185280,-519512,-2711951,-259149]),
  (⟨2,0,RV5,RV1,RV4,RV0⟩,[-19882,25336,14366,-21854,57660,-136471,-1439660,-943860,568345,-267240,-3076529,-1318815]),
  (⟨2,0,RV5,RV1,RV8,RV0⟩,[34454,-3007,-4195,19302,107508,133248,-1429965,2091242,1844094,-1277301,-2112154,823086]),
  (⟨2,2,RV5,RV5,RV0,RV0⟩,[-12870,-6376,-37067,82726,55013,-30233,-448874,-528297,-3177744,583969,657739,-1010893]),
  (⟨2,2,RV5,RV5,RV0,RV4⟩,[2696,26187,13134,-15254,-54317,27798,780129,-661695,3257543,2362649,-724122,2095862]),
  (⟨2,2,RV5,RV5,RV8,RV0⟩,[19696,-7397,29817,-60525,-63083,18542,750710,650564,2211418,-1182136,-951792,1386543])]

def a4 : Panel :=
  [(⟨-6,0,⟨0,-1,0,1,0⟩,RV1,RV0,RV0⟩,[8797,110761,-1563592,-110154,317123,-1205372,859675,1112711,491283,198531,54151,-694634]),
  (⟨-6,0,RV20,RV1,RV0,RV0⟩,[-3701,-22968,822630,166639,-533739,406202,-1329436,-1745133,-926481,-888907,-415288,-364632]),
  (⟨-4,-4,RV9,RV9,RV0,RV0⟩,[9870,46367,418796,-8183,529708,-520664,2450069,973368,2032916,2175935,-1415906,1801022]),
  (⟨-4,0,RV9,RV1,RV0,RV0⟩,[-16985,-32302,-226205,147386,-942799,-273894,-2540386,-723542,-3811317,-1865852,1664010,876041]),
  (⟨-3,0,RV18,RV1,RV0,RV0⟩,[-717,41208,-449878,-865042,-1256662,-1047118,-1598161,10719,-189044,-1127765,227528,646]),
  (⟨-3,0,RV13,RV1,RV0,RV0⟩,[-3032,-153272,-524816,1011660,1721795,2305551,1346641,-574557,1067968,-1058878,194316,-1004155]),
  (⟨-2,-2,RV2,RV2,RV0,RV0⟩,[-16183,-169058,203764,587663,-415215,-704364,-82591,2487725,-1732430,3983637,-399555,9005867]),
  (⟨-2,0,RV11,RV1,RV0,RV0⟩,[25186,-236379,812240,-312458,262299,2236995,-660639,-1197363,-672719,730396,-1665625,-16981]),
  (⟨-2,0,RV2,RV1,RV0,RV0⟩,[-11198,-433771,147650,600127,-586939,-2073955,921715,1174137,1521129,-8574701,2470806,-8482094]),
  (⟨-2,0,RV2,RV1,RV0,RV4⟩,[20380,579484,-635862,1752,392595,108058,730058,-3208841,556188,366181,-2743625,-2437394]),
  (⟨-2,0,RV2,RV1,RV4,RV0⟩,[-28243,734197,123433,756048,-1358858,183190,-196552,-843941,4529199,2329136,2374396,816527]),
  (⟨-2,0,RV15,RV1,RV0,RV0⟩,[18571,-17337,-578609,-1733978,1007282,428682,39659,-788567,-1275941,1410808,-684869,-475751]),
  (⟨-1,-1,RV3,RV3,RV0,RV0⟩,[24318,78585,-298100,51181,-1910890,-1610631,-429920,-59926,35670,951950,-2034594,2108950]),
  (⟨-1,0,RV3,RV1,RV0,RV0⟩,[-31249,-56651,414893,-13193,2957071,948019,967934,456500,81876,-1080291,2094331,605112]),
  (⟨0,0,RV1,RV1,RV0,RV0⟩,[-45914,-98166,-1,-275079,-31,-1049731,1028449,-30,39,-775,-11950448,2364593]),
  (⟨0,0,RV1,RV1,RV0,RV4⟩,[23527,135487,0,-1068333,-27,-654395,1677478,-3,18,525,8349511,641621]),
  (⟨0,0,RV1,RV1,RV4,RV0⟩,[20296,-180945,1,116646,14,-473003,908221,-2,36,136,3527438,17281054]),
  (⟨0,0,RV1,RV1,RV8,RV0⟩,[65593,-17828,1,2672472,46,-607585,-1129928,-11,-4,-83,-1635178,-897393]),
  (⟨1,0,RV6,RV1,RV0,RV0⟩,[-31249,-56652,-414894,-13177,-2957130,947972,967770,-456454,-81889,1080525,2094214,605276]),
  (⟨1,1,RV6,RV6,RV0,RV0⟩,[24318,78585,298100,51171,1910946,-1610594,-429813,59858,-35621,-952198,-2034473,2108839]),
  (⟨2,0,RV21,RV1,RV0,RV0⟩,[18571,-17338,578608,-1733973,-1007316,428646,39585,788575,1275934,-1410906,-684607,-475778]),
  (⟨2,0,RV5,RV1,RV0,RV0⟩,[-11198,-433771,-147649,600122,586928,-2073891,921790,-1174210,-1521084,8575137,2469312,-8481828]),
  (⟨2,0,RV5,RV1,RV0,RV4⟩,[20380,579484,635860,1748,-392651,107933,730026,3208846,-556182,-366520,-2743592,-2437385]),
  (⟨2,0,RV5,RV1,RV4,RV0⟩,[-28243,734196,-123433,756038,1358880,183123,-196446,843957,-4529213,-2328842,2374737,816483]),
  (⟨2,0,RV16,RV1,RV0,RV0⟩,[25186,-236380,-812240,-312457,-262322,2236954,-660670,1197443,672649,-730642,-1665496,-17004]),
  (⟨2,2,RV5,RV5,RV0,RV0⟩,[-16183,-169058,-203763,587668,415266,-704263,-82581,-2487750,1732475,-3983766,-398837,9005701]),
  (⟨3,0,RV22,RV1,RV0,RV0⟩,[-3032,-153272,524815,1011667,-1721901,2305484,1346554,574660,-1068017,1058862,194154,-1004031]),
  (⟨3,0,RV23,RV1,RV0,RV0⟩,[-717,41209,449879,-865050,1256755,-1047083,-1598087,-10772,189049,1127828,227304,622]),
  (⟨4,0,RV10,RV1,RV0,RV0⟩,[-16985,-32301,226208,147381,942941,-273840,-2540363,723522,3811281,1866091,1663680,875982]),
  (⟨4,4,RV10,RV10,RV0,RV0⟩,[9870,46367,-418798,-8179,-529818,-520679,2450054,-973378,-2032852,-2176155,-1415517,1801021]),
  (⟨6,0,RV24,RV1,RV0,RV0⟩,[-3701,-22968,-822630,166634,533796,406170,-1329422,1745142,926446,888867,-415462,-364647]),
  (⟨6,0,⟨0,1,0,-1,0⟩,RV1,RV0,RV0⟩,[8797,110762,1563591,-110152,-317143,-1205348,859670,-1112755,-491237,-198506,54192,-694619])]

def a5 : Panel :=
  [(⟨-4,0,RV20,RV1,RV0,RV0⟩,[-12273,7113,-11663,-11012,-264401,-226345,235385,6668,-289875,-1765032,1195556,-850005,806787]),
  (⟨-2,-2,RV9,RV2,RV0,RV0⟩,[1221,7992,20491,21253,-498970,-1680340,1286737,-2577670,1138640,-1009845,434608,29253,9443246]),
  (⟨-2,0,RV9,RV1,RV0,RV0⟩,[-2569,-48910,-66740,539902,776653,1151377,1610475,2572727,-2985592,1889128,-1014295,-1164108,-989920]),
  (⟨-2,0,RV9,RV1,RV0,RV4⟩,[27246,5661,-46570,-420084,-312126,1517305,-3435827,35083,-235280,-969664,-104861,161941,-4189]),
  (⟨-2,0,RV9,RV1,RV4,RV0⟩,[-12535,53861,113813,-469640,377897,242229,-1130620,227023,233043,879009,-589753,166139,-518059]),
  (⟨-1,0,RV18,RV1,RV0,RV0⟩,[-4955,-11288,7712,-235746,-129292,-707416,966010,-343657,483357,-447527,81079,131113,39416]),
  (⟨-1,0,RV13,RV1,RV0,RV0⟩,[18480,-2595,-13149,121716,-4610,823576,-804513,-495487,973013,556704,-3571394,-875425,229697]),
  (⟨0,0,RV11,RV1,RV0,RV0⟩,[-1927,2870,-14042,-38845,-210528,-316199,975723,-2980791,-1310224,-6030725,1549670,-4027278,1771844]),
  (⟨0,0,RV2,RV1,RV0,RV0⟩,[8700,-40232,50062,4333,-76214,-1474720,-1057085,3224693,-5302241,1859451,-8131960,-12591348,4809465]),
  (⟨0,0,RV2,RV1,RV0,RV4⟩,[-2534,-59882,-50136,-831836,342193,523340,937217,-1585199,1768153,2278930,1248797,5517796,-420538]),
  (⟨0,0,RV2,RV1,RV0,RV8⟩,[44363,59838,-1442,557596,-325595,1292805,-821275,-797935,659604,-1653117,3492581,1895029,-1684438]),
  (⟨0,0,RV2,RV1,RV4,RV0⟩,[-30574,62753,-51866,-36332,303177,-169044,-417580,-951339,-1594557,3183624,-752868,3001978,49716148]),
  (⟨0,0,RV2,RV1,RV8,RV0⟩,[24432,15796,25368,108583,412665,1356347,2126894,-2035627,-688403,-445366,1787162,1544798,-1943850]),
  (⟨0,0,RV15,RV1,RV0,RV0⟩,[-6632,-3915,-3027,-15416,-547602,-330320,346498,-1473778,3153704,-2166778,-4618573,-1698420,512343]),
  (⟨1,0,RV3,RV1,RV0,RV0⟩,[-136,-6600,-31131,-10303,-818127,-1474992,-635950,736751,-4616804,-438846,11697019,4437777,249548]),
  (⟨1,0,RV3,RV1,RV8,RV0⟩,[-36741,25181,20748,-89346,1643253,974279,451293,1597306,160224,-562791,518570,243400,61902]),
  (⟨1,1,RV3,RV6,RV0,RV0⟩,[20154,-4680,1047,-33563,-96035,858615,327885,-1807065,1582709,-209707,-9428653,-5822380,8076371]),
  (⟨2,0,RV1,RV1,RV0,RV0⟩,[-24419,44377,-19698,67651,-526437,-6639,204004,-1384738,-2608492,7296057,-3968247,2662000,-55943959]),
  (⟨2,0,RV1,RV1,RV0,RV4⟩,[-15723,-2528,49182,427412,1127874,-1208908,-1276463,-2171755,2837980,-3170991,2669693,-1224059,1305391]),
  (⟨2,0,RV1,RV1,RV0,RV8⟩,[-10506,-4777,50384,-204742,-756501,955263,1200579,3855834,1119403,-5023339,4382387,1432612,611830]),
  (⟨2,0,RV1,RV1,RV4,RV0⟩,[-25258,-73187,-25577,322765,-109083,-125685,-1851031,-1006715,5932410,-2411263,-292217,2516307,111060]),
  (⟨2,0,RV1,RV1,RV8,RV0⟩,[41821,1269,20372,-84754,157662,30663,537265,4076036,2485456,-2525644,4924479,150895,895319]),
  (⟨2,2,RV1,RV5,RV0,RV0⟩,[-8051,-3432,-7681,-95815,-383530,1079690,327150,-1583646,1382850,6506316,8227606,-17038765,18193278]),
  (⟨2,2,RV1,RV5,RV0,RV4⟩,[4611,-15024,35656,183516,-675017,378182,321430,368012,-2821802,2954677,-6690409,12689654,40692418]),
  (⟨2,2,RV1,RV5,RV0,RV8⟩,[47689,7673,-55470,-225647,1377945,-1723994,-457950,-729656,-2913014,-541793,1147094,1859609,-1868030]),
  (⟨2,2,RV1,RV5,RV4,RV0⟩,[-17101,-33379,31990,-106943,66593,1232388,-569862,-1961451,-5430393,-7678014,-3617257,4289985,-8866957]),
  (⟨2,2,RV1,RV5,RV8,RV0⟩,[10991,55463,-64505,-165223,-198883,-1004731,1216114,1557485,3153429,-5840174,-9401440,-2459687,-1021796]),
  (⟨3,0,RV6,RV1,RV0,RV0⟩,[25144,-21051,67371,83694,40167,-572518,589301,-2449377,-788916,2179827,2060714,2475923,-623234]),
  (⟨3,0,RV14,RV1,RV0,RV0⟩,[-34514,29258,-38261,111100,-171945,-453326,-361702,2686189,1698383,-775906,974939,2157522,-358938]),
  (⟨4,0,RV5,RV1,RV0,RV0⟩,[22611,-12425,20276,-68214,157322,-450899,112680,783185,4087167,6480067,-2248870,5008560,572769]),
  (⟨4,4,RV5,RV10,RV0,RV0⟩,[-6198,7997,-23560,-68896,-19349,541782,125330,-1211886,-4008446,-4784430,323563,-5567777,8304800]),
  (⟨6,0,RV10,RV1,RV0,RV0⟩,[-2764,1295,-921,61168,12839,294935,-361664,626608,864687,730988,-1828804,-336381,-2404066])]

def entry : Data := ⟨a0,a1,a2,[a3,a4,a5]⟩

theorem coherent : entry.check = true := by decide +kernel
theorem columns : bill entry.z = 4237375850793180 := by decide +kernel
set_option maxRecDepth 8192 in
theorem balance : total (target 2000000000000000 ++ entry.poly) = 12979855184818640 := by decide +kernel

end
end Linnik2.Finch.Ore.OreGold
/- Symmetric Bareiss elimination only needs to check the lower triangle.
   Work with absolute values in the divisibility test. -/
namespace Linnik2.RidgeLower
noncomputable section
open GBLin.Pressure

abbrev Table := List (List ℤ)

def agree (n : ℕ) (H : Table) := ∀ i < n, ∀ j < n, mat H i j = mat H j i

def minor (H : Table) (i j : ℕ) :=
  mat H 0 0 * mat H (i+1) (j+1) - mat H (i+1) 0 * mat H (j+1) 0

def exactLower (n : ℕ) (p : ℤ) (H : Table) :=
  (List.range n).all fun i => (List.range (i+1)).all fun j =>
    Nat.beq ((minor H i j).natAbs % p.natAbs) 0

def step (n : ℕ) (p : ℤ) (H : Table) :=
  (List.range n).map fun i => (List.range n).map fun j => minor H i j / p

def test (n : ℕ) : ℤ → Table → Bool :=
  Nat.rec (motive:=fun _ => ℤ → Table → Bool) (fun _ _ => true)
    (fun k prior p H =>
      decide (0 < mat H 0 0) && exactLower k p H && prior (mat H 0 0) (step k p H)) n

lemma succ_test (n : ℕ) (p : ℤ) (H : Table) : test (n+1) p H =
    (decide (0 < mat H 0 0) && exactLower n p H && test n (mat H 0 0) (step n p H)) := rfl

lemma get_range {α : Type} {i n : ℕ} (hi : i < n) (f : ℕ → α) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getElem_range]

variable {n : ℕ} {H : Table} (h : agree (n+1) H)
include h

lemma minor_comm {i j : ℕ} (hi : i < n) (hj : j < n) : minor H i j = minor H j i := by
  unfold minor
  rw [h _ (Nat.succ_lt_succ hi) _ (Nat.succ_lt_succ hj),Int.mul_comm (mat H (i+1) 0)]

lemma minor_eq (i : ℕ) {j : ℕ} (hj : j < n) :
    mat H 0 0 * mat H (i+1) (j+1) - mat H (i+1) 0 * mat H 0 (j+1) = minor H i j := by
  rw [h 0 (Nat.succ_pos _) _ (Nat.succ_lt_succ hj)]
  rfl

lemma exact_eq (p : ℤ) : bexact n p H = exactLower n p H := by
  apply Bool.eq_iff_iff.mpr
  simp only [bexact,exactLower,List.all_eq_true,List.mem_range,beq_iff_eq,Nat.beq_eq,
    ← Nat.dvd_iff_mod_eq_zero,Int.natAbs_dvd_natAbs,Int.dvd_iff_emod_eq_zero]
  constructor
  · intro v i hi j hj
    have ht := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj) hi
    rw [← minor_eq h i ht]
    exact v i hi j ht
  · intro v i hi j hj
    rw [minor_eq h i hj]
    rcases Nat.le_total j i with a|a
    · exact v i hi j (Nat.lt_succ_of_le a)
    rw [minor_comm h hi hj]
    exact v j hj i (Nat.lt_succ_of_le a)

lemma step_eq (p : ℤ) : bstep n p H = step n p H := by
  unfold bstep step
  refine List.map_congr_left fun i _ => List.map_congr_left fun j hj => ?_
  rw [minor_eq h i (List.mem_range.mp hj)]

lemma step_agree (p : ℤ) : agree n (step n p H) := by
  intro i hi j hj
  rw [mat,mat,step,get_range hi,get_range hj,get_range hj,get_range hi,minor_comm h hi hj]

omit h in
lemma test_eq {m : ℕ} (hs : agree m H) (p : ℤ) : bpsd m p H = test m p H := by
  induction m generalizing H p with
  | zero => rfl
  | succ m ih =>
    rw [bpsd,succ_test,exact_eq hs,step_eq hs,ih (step_agree hs p)]

omit h in
lemma combined (m : ℕ) (A : Table) (p : ℤ) :
    (symOK m A && bpsd m p A) = (symOK m A && test m p A) := by
  by_cases h' : symOK m A = true
  · simp only [symOK,List.all_eq_true,List.mem_range,beq_iff_eq] at h'
    rw [test_eq h']
  · simp [h']

end
end Linnik2.RidgeLower

/- Opposite off-diagonal polynomials may differ by a single trailing zero.
   Bernstein coefficients are unchanged by padding before the substitution. -/
namespace Linnik2.RidgeLower
noncomputable section
open GBLin.Pressure

lemma add_nil (p : List ℤ) : padd p [] = p := by cases p <;> rfl

lemma padd_pad (p q : List ℤ) :
    padd (p ++ [0]) (q ++ [0]) = padd p q ++ [0] := by
  induction p generalizing q with
  | nil => cases q <;> simp [padd]
  | cons x xs ih =>
    cases q with
    | nil => simp [padd,add_nil]
    | cons y ys => simp [padd,ih]

lemma psmul_pad (a : ℤ) (q : List ℤ) : psmul a (q ++ [0]) = psmul a q ++ [0] := by
  induction q <;> simp_all [psmul]

lemma padd_len (p q : List ℤ) : (padd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons x xs ih =>
    cases q with
    | nil => simp [padd]
    | cons y ys =>
      simp only [padd,List.length_cons,ih]
      omega

lemma psmul_len (a : ℤ) (q : List ℤ) : (psmul a q).length = q.length := by
  induction q <;> simp_all [psmul]

variable {d : ℤ} (hd : d ≠ 0)
include hd

lemma linear (a x : ℤ) (xs : List ℤ) : pmul [a,d] (x::xs) =
    if a = 0 then 0 :: psmul d (x::xs)
    else padd (psmul a (x::xs)) (0::psmul d (x::xs)) := by
  simp [pmul,psmul,padd,hd,add_nil]

lemma linear_pad (a x : ℤ) (xs : List ℤ) :
    pmul [a,d] ((x::xs) ++ [0]) = pmul [a,d] (x::xs) ++ [0] := by
  rw [List.cons_append,linear hd,linear hd,← List.cons_append,psmul_pad,psmul_pad]
  split
  · rfl
  rw [← List.cons_append,padd_pad]

lemma linear_len (a x : ℤ) (xs : List ℤ) :
    (pmul [a,d] (x::xs)).length = (x::xs).length + 1 := by
  rw [linear hd]
  split <;> simp [padd_len,psmul_len]

lemma compose_len (e a : ℤ) (N : ℕ) (p : List ℤ) :
    (hcomp e a d N p).length = p.length := by
  induction p generalizing N with
  | nil => rfl
  | cons x xs ih =>
    rw [hcomp,padd_len]
    specialize ih (N-1)
    cases hq : hcomp e a d (N-1) xs with
    | nil =>
      rw [hq] at ih
      simp [pmul,← ih]
    | cons y ys =>
      rw [hq] at ih
      rw [linear_len hd,ih]
      simp

lemma compose_pad (e a : ℤ) (N : ℕ) (p : List ℤ) :
    hcomp e a d N (p ++ [0]) = hcomp e a d N p ++ [0] := by
  induction p generalizing N with
  | nil => simp [hcomp,pmul,padd]
  | cons x xs ih =>
    rw [List.cons_append,hcomp,hcomp,ih]
    cases hq : hcomp e a d (N-1) xs with
    | nil =>
      rw [List.nil_append,linear hd]
      split <;> simp [psmul,padd,pmul]
    | cons y ys =>
      rw [linear_pad hd]
      cases hp : pmul [a,d] (y::ys) with
      | nil =>
        have h := linear_len hd a y ys
        rw [hp] at h
        simp at h
      | cons z zs => simp [padd]

omit hd in
lemma get_pad (i : ℕ) (q : List ℤ) : (q ++ [0]).getD i 0 = q.getD i 0 := by
  induction q generalizing i with
  | nil => cases i <;> simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _

omit hd in
lemma bern_pad (N : ℕ) (p : List ℤ) : bern N (p ++ [0]) = bern N p := by
  simp only [bern,get_pad]

lemma same (N : ℕ) (e a : ℤ) {p q : List ℤ}
    (h : p = q ∨ p ++ [0] = q ∨ p = q ++ [0]) :
    bern N (hcomp e a d N p) = bern N (hcomp e a d N q) := by
  rcases h with rfl | rfl | rfl
  · rfl
  · rw [compose_pad hd,bern_pad]
  · rw [compose_pad hd,bern_pad]

end
end Linnik2.RidgeLower

namespace Linnik2.RidgeLower
noncomputable section
open GBLin.Pressure

abbrev Forms := ℕ → ℕ → List ℤ

def symmetric (P : Forms) (N : ℕ) :=
  (List.range 10).all fun i => (List.range 10).all fun j =>
    ((P i j == P j i) || (P i j ++ [0] == P j i) || (P i j == P j i ++ [0])) && Nat.ble (P i j).length (N+1)

end
end Linnik2.RidgeLower

namespace Linnik2.RidgeLower
noncomputable section
open GBLin.Pressure

def matrix (P : Forms) (N : ℕ) (a d : ℤ) (k : ℕ) :=
  ((List.range 10).map (fun i => (List.range 10).map (fun j =>
    bern N (hcomp 60 a d N (P i j))))).map (fun row => row.map (fun p => p.getD k 0))

def checks (P : Forms) (N : ℕ) (a d : ℤ) :=
  (List.range 10).all (fun i => (List.range 10).all (fun j =>
    decide ((hcomp 60 a d N (P i j)).length ≤ N+1))) &&
    (List.range (N+1)).all (fun k =>
      symOK 10 (matrix P N a d k) && bpsd 10 1 (matrix P N a d k))

lemma reduce (P : Forms) (N : ℕ) (a d : ℤ) (hs : symmetric P N = true) (hd : d ≠ 0)
    (ht : (List.range (N+1)).all (fun k => test 10 1 (matrix P N a d k)) = true) :
    checks P N a d = true := by
  simp only [symmetric,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,
    beq_iff_eq,Nat.ble_eq,or_assoc] at hs
  rw [checks,Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  constructor
  · intro i hi
    rw [List.all_eq_true]
    intro j hj
    rw [decide_eq_true_eq,compose_len hd]
    exact (hs i (List.mem_range.mp hi) j (List.mem_range.mp hj)).2
  intro k hk
  have hg : agree 10 (matrix P N a d k) := by
    intro i hi j hj
    rw [mat,mat,matrix,List.map_map,get_range hi,get_range hj,Function.comp_apply,
      Function.comp_apply,List.map_map,List.map_map,get_range hj,get_range hi,
      Function.comp_apply,Function.comp_apply,same hd N 60 a (hs i hi j hj).1]
  rw [Bool.and_eq_true,test_eq hg]
  refine ⟨?_,List.all_eq_true.mp ht _ hk⟩
  simp only [symOK,List.all_eq_true,List.mem_range,beq_iff_eq]
  exact hg

end
end Linnik2.RidgeLower

namespace Linnik2.Ferric
noncomputable section
open Finset
open GBLin.Pressure

def flWint : List ℤ := [100, 908, 43100, 3410000, 1000000000, 300000000000, 2000000000000000, 0xad78ebc5ac6200000, 0x2863c1f5cdae42f9540000000, 0x4d0985cb1d3608ae1e3fa000000000]

def flDl : ℤ := 0x11744ceb3c02ef0d4cd80
def fllintL : List ℤ := [0x122aa7bf7da832407b341, -0x3a2218cb2bb3d1735e60, 0x10e0e1abdc8b084f0e02c, -0x353c64974d15f6560ce0, 0x7d6a033897e2f666b7b6, -0x1860050e73be236dc690, 0x26d1186ac5b1199a5a3c, -0x770b38bf341936d5b80, 0x9020c5a7422c2175811, -0x1b4088ec8782d602e70, 0x1ac0048b48543950ab0, -0x4fd9782ed15687c740, 0x422aaf73a48dbc3f60, -0xc26ce71ec36917900, 0x8b0fc740de482f700, -0x174b1ca8ab05a8c00, 0xd3c21bcecceda100]

def flQint (i j : ℕ) : List ℤ :=
  padd (if i = j then psmul (Db * Db * flWint.getD i 0) fllintL else [])
    (psmul (-flDl) ((List.range 10).foldr
      (fun h acc => padd (psmul (flWint.getD h 0) (pmul (Mint h i) (Mint h j))) acc) []))

def flcpoly (a d : ℤ) (i j : ℕ) : List ℤ := hcomp 60 a d 20 (flQint i j)

def flcmat (a d : ℤ) : List (List (List ℤ)) :=
  (List.range 10).map (fun i => (List.range 10).map (fun j => bern 20 (flcpoly a d i j)))

def flkmat (B : List (List (List ℤ))) (k : ℕ) : List (List ℤ) :=
  B.map (fun row => row.map (fun p => p.getD k 0))

/-- Certificate on `r ∈ [a/60, (a+d)/60]`. -/
def flintervalOK (a d : ℤ) : Bool :=
  (List.range 10).all (fun i => (List.range 10).all (fun j => decide ((flcpoly a d i j).length ≤ 21))) &&
  (List.range 21).all (fun k => symOK 10 (flkmat (flcmat a d) k) && bpsd 10 1 (flkmat (flcmat a d) k))

private theorem coeffsOK : RidgeLower.symmetric flQint 20 = true := by decide +kernel

theorem pass0 : flintervalOK 0 42 = true :=
  RidgeLower.reduce flQint 20 0 42 coeffsOK (by decide) (by decide +kernel)

theorem pass1 : flintervalOK 42 13 = true :=
  RidgeLower.reduce flQint 20 42 13 coeffsOK (by decide) (by decide +kernel)

theorem pass2 : flintervalOK 55 25 = true :=
  RidgeLower.reduce flQint 20 55 25 coeffsOK (by decide) (by decide +kernel)

end
end Linnik2.Ferric
namespace Linnik2.Finch.Loam
noncomputable section
open Finset
open Linnik2.Finch.Ore

def adjusted (k : ℤ) : Poly := [(Tag.py,k),(Tag.py1,4*k),(Tag.py2,-(2*k)),(Tag.qz,k),(Tag.qz1,4*k),(Tag.qz2,-(2*k))]

end
end Linnik2.Finch.Loam
namespace Linnik2.Finch.Loam.LoamGold
noncomputable section
open Linnik2.Finch.Ore.RidgeVectors
open Finset
open Linnik2.Finch.Ore

def a0 : Panel :=
  [(⟨-4,-4,RV9,RV9,RV0,RV0⟩,[896,3234,60645,62658,-463028,-332616,-2313153,3574296,64527,-1295829]),
  (⟨-4,-4,RV9,RV9,RV0,RV4⟩,[416,1173,-47026,-47460,148830,16453,748800,-851858,7812,74457]),
  (⟨-4,-4,RV9,RV9,RV4,RV0⟩,[3478,14310,-51827,-51145,-575461,-63551,-2895345,3293751,-30212,-287904]),
  (⟨-2,-2,RV2,RV2,RV0,RV0⟩,[12146,-12294,-1782,-384,-215135,63760,-407266,204441,12716203,-15536042]),
  (⟨-1,-1,RV3,RV3,RV0,RV0⟩,[-7747,-13657,-4204,-478,-3421984,-3399127,170741,1523257,770303,-2789503]),
  (⟨0,0,RV1,RV1,RV0,RV0⟩,[-12726,-76620,-12383,0,0,2652246,0,5933835,0,1325239]),
  (⟨0,0,RV1,RV1,RV0,RV4⟩,[-22576,30562,-3484,0,0,-1346418,0,2679669,0,-34839307]),
  (⟨0,0,RV1,RV1,RV0,RV8⟩,[41182,-7416,-2094,0,0,-7116002,0,510260,0,2442896]),
  (⟨0,0,RV1,RV1,RV4,RV0⟩,[-55397,40291,4320,0,0,-1336219,0,-2245542,0,-1175626]),
  (⟨0,0,RV1,RV1,RV8,RV0⟩,[67069,29998,4248,0,0,-104180,0,-135871,0,1235959]),
  (⟨1,1,RV6,RV6,RV0,RV0⟩,[-7747,-13657,-4204,478,3421984,-3399127,-170741,1523257,-770303,-2789503]),
  (⟨2,2,RV5,RV5,RV0,RV0⟩,[12146,-12294,-1782,384,215135,63760,407266,204441,-12716203,-15536042]),
  (⟨4,4,RV10,RV10,RV0,RV0⟩,[896,3234,60645,-62658,463028,-332616,2313153,3574296,-64527,-1295829]),
  (⟨4,4,RV10,RV10,RV0,RV4⟩,[416,1173,-47026,47460,-148830,16453,-748800,-851858,-7812,74457]),
  (⟨4,4,RV10,RV10,RV4,RV0⟩,[3478,14310,-51827,51145,575461,-63551,2895345,3293751,30212,-287904])]

def a1 : Panel :=
  [(⟨-4,0,RV9,RV1,RV0,RV0⟩,[7099,-28003,54319,691749,-1011154,995682,-820251,-20406,304312,3683423,-2423976,6709698,-2981586,5419582]),
  (⟨-4,0,RV9,RV1,RV0,RV4⟩,[-7759,24177,1355,-1094246,997907,-272595,2142655,5750,-906146,-1888607,923581,-3567704,1606385,-1389437]),
  (⟨-4,0,RV9,RV1,RV4,RV0⟩,[3989,20204,-28073,-741861,696569,-3174445,-2468525,586007,681676,827029,-2611191,1477212,-917807,1284910]),
  (⟨-4,0,RV17,RV1,RV0,RV0⟩,[12186,-3427,-45659,745189,-331292,-141357,1740445,-452187,-704651,-1197237,1532697,-211170,406998,793690]),
  (⟨-3,0,RV18,RV1,RV0,RV0⟩,[-1988,-1535,-30679,464690,60075,247868,581664,757011,1285528,95102,-588953,864276,-262775,799686]),
  (⟨-2,0,RV11,RV1,RV0,RV0⟩,[15980,-1202,46950,-258866,-401880,-785887,427428,850270,462815,-1578637,-2780279,-713549,-698670,1727785]),
  (⟨-2,0,RV2,RV1,RV0,RV0⟩,[-11874,11010,26699,-24032,-728494,-27222,-144007,3125108,-505408,-4354946,8066936,2952765,6294703,12866159]),
  (⟨-2,0,RV2,RV1,RV0,RV4⟩,[-15160,28829,-25675,-209375,-190694,-402185,-219955,2216936,1157877,6212183,-6199860,-2112861,636209,-6116236]),
  (⟨-2,0,RV2,RV1,RV0,RV8⟩,[18758,-42759,29088,-39417,872163,143772,1271505,-3586965,-146147,-990831,-2123333,861497,-4160741,-1124551]),
  (⟨-2,0,RV2,RV1,RV4,RV0⟩,[19361,49295,-38400,-789069,486152,1920051,178235,-2299792,-3107527,2011985,1188903,8509250,-2172008,9119166]),
  (⟨-2,0,RV2,RV1,RV8,RV0⟩,[-14601,-45533,-69024,429939,1031707,950501,-482295,354175,974081,558473,726397,282264,274203,799095]),
  (⟨-1,0,RV3,RV1,RV0,RV0⟩,[-11444,-6267,-3887,66479,158035,-177779,1859638,2039371,2497371,1337217,-1882253,1168615,3728688,2440904]),
  (⟨0,0,RV1,RV1,RV0,RV0⟩,[29233,-14236,0,0,-155804,250405,0,0,-4380558,438718,0,0,9212978,-40909085]),
  (⟨0,0,RV1,RV1,RV0,RV4⟩,[21755,20579,0,0,-605855,119137,0,0,4614989,-4742972,0,0,-7529788,-9808955]),
  (⟨0,0,RV1,RV1,RV0,RV8⟩,[-59591,-5858,0,0,-211573,-341672,0,0,-4861091,-475663,0,0,-3861819,-662365]),
  (⟨0,0,RV1,RV1,RV4,RV0⟩,[-26878,48050,0,0,170485,2021914,0,0,3562553,-2755479,0,0,-6250372,-22646911]),
  (⟨0,0,RV1,RV1,RV8,RV0⟩,[-30801,-21756,0,0,-467855,-1096909,0,0,-4566009,-1378810,0,0,-7950003,-3693502]),
  (⟨1,0,RV6,RV1,RV0,RV0⟩,[-11444,-6267,3887,-66479,158035,-177779,-1859638,-2039371,2497371,1337217,1882253,-1168615,3728688,2440904]),
  (⟨2,0,RV5,RV1,RV0,RV0⟩,[-11874,11010,-26699,24032,-728494,-27222,144007,-3125108,-505408,-4354946,-8066936,-2952765,6294703,12866159]),
  (⟨2,0,RV5,RV1,RV0,RV4⟩,[-15160,28829,25675,209375,-190694,-402185,219955,-2216936,1157877,6212183,6199860,2112861,636209,-6116236]),
  (⟨2,0,RV5,RV1,RV0,RV8⟩,[18758,-42759,-29088,39417,872163,143772,-1271505,3586965,-146147,-990831,2123333,-861497,-4160741,-1124551]),
  (⟨2,0,RV5,RV1,RV4,RV0⟩,[19361,49295,38400,789069,486152,1920051,-178235,2299792,-3107527,2011985,-1188903,-8509250,-2172008,9119166]),
  (⟨2,0,RV5,RV1,RV8,RV0⟩,[-14601,-45533,69024,-429939,1031707,950501,482295,-354175,974081,558473,-726397,-282264,274203,799095]),
  (⟨2,0,RV16,RV1,RV0,RV0⟩,[15980,-1202,-46950,258866,-401880,-785887,-427428,-850270,462815,-1578637,2780279,713549,-698670,1727785]),
  (⟨3,0,RV23,RV1,RV0,RV0⟩,[-1988,-1535,30679,-464690,60075,247868,-581664,-757011,1285528,95102,588953,-864276,-262775,799686]),
  (⟨4,0,RV19,RV1,RV0,RV0⟩,[12186,-3427,45659,-745189,-331292,-141357,-1740445,452187,-704651,-1197237,-1532697,211170,406998,793690]),
  (⟨4,0,RV10,RV1,RV0,RV0⟩,[7099,-28003,-54319,-691749,-1011154,995682,820251,20406,304312,3683423,2423976,-6709698,-2981586,5419582]),
  (⟨4,0,RV10,RV1,RV0,RV4⟩,[-7759,24177,-1355,1094246,997907,-272595,-2142655,-5750,-906146,-1888607,-923581,3567704,1606385,-1389437]),
  (⟨4,0,RV10,RV1,RV4,RV0⟩,[3989,20204,28073,741861,696569,-3174445,2468525,-586007,681676,827029,2611191,-1477212,-917807,1284910])]

def a2 : Strip :=
  [(⟨0,-4,RV1,RV9,RV0,RV0⟩,[-3549,-25853,4743,4539,721208,-418402,7175745,-6733341,1613352,-3166886],[16408,-532,6816,336528,-168388,-1427332,-353101,257531,-340830,1609225,-1548749,-6034349,-2638151,5143577]),
  (⟨0,-2,RV1,RV2,RV0,RV0⟩,[-17138,16373,-165,317,-121739,-1141669,266668,1677335,-23237921,19441990],[7489,5652,5168,-85820,401752,861879,-1418181,-2127118,-631385,-450574,4357793,-7041395,1417534,15151832]),
  (⟨0,-1,RV1,RV3,RV0,RV0⟩,[15061,19878,3371,276,6134779,4451148,-1221680,-18472,226654,-1193254],[-12348,-10477,-4442,514973,25613,330873,-298688,-2550484,2756431,715524,-737344,-532331,3842587,1625709]),
  (⟨0,1,RV1,RV6,RV0,RV0⟩,[15061,19878,3371,-276,-6134779,4451148,1221680,-18472,-226654,-1193254],[-12348,-10477,4442,-514973,25613,330873,298688,2550484,2756431,715524,737344,532331,3842587,1625709]),
  (⟨0,2,RV1,RV5,RV0,RV0⟩,[-17138,16373,-165,-317,121739,-1141669,-266668,1677335,23237921,19441990],[7489,5652,-5168,85820,401752,861879,1418181,2127118,-631385,-450574,-4357793,7041395,1417534,15151832]),
  (⟨0,4,RV1,RV10,RV0,RV0⟩,[-3549,-25853,4743,-4539,-721208,-418402,-7175745,-6733341,-1613352,-3166886],[16408,-532,-6816,-336528,-168388,-1427332,353101,-257531,-340830,1609225,1548749,6034349,-2638151,5143577])]

def a3l : Panel :=
  [(⟨-2,-2,RV2,RV2,RV0,RV0⟩,[28514,-21084,25941,-91475,119004,-101318,-105909,338899,-480265,-2744128,4789838,-788467,1434312,261461,2875229,494053,-1416619]),
  (⟨-2,-2,RV2,RV2,RV0,RV4⟩,[19525,36531,-27878,61177,-71413,187296,-181486,36803,197696,2441444,831076,421100,1013962,77379,3324346,-24912965,24124260]),
  (⟨-2,-2,RV2,RV2,RV0,RV8⟩,[-38459,17946,-1809,29736,301272,-174722,28840,-75263,-877715,198246,-2251408,-144472,-860272,-682830,-110657,1047444,-863885]),
  (⟨-2,-2,RV2,RV2,RV4,RV0⟩,[17529,8388,-3652,18608,-191584,158550,183869,398619,-375689,2426090,-3661438,-815347,-1563137,-817582,893680,856683,892723]),
  (⟨-2,-2,RV2,RV2,RV8,RV0⟩,[-35298,17002,-4320,72702,60537,-65950,-152495,-1021992,1131087,-418320,-1056757,1801126,-201975,889767,-2202267,-892795,1713043]),
  (⟨-2,0,RV2,RV1,RV0,RV0⟩,[7738,35502,-19084,36841,-61233,192892,470423,-874820,555576,1409173,696917,-3478250,939773,1118608,-10648062,26736986,-21874161]),
  (⟨-2,0,RV2,RV1,RV0,RV4⟩,[-6672,-32440,-40577,49034,-70617,-37119,94660,1602945,-2012709,-1939829,-3135970,684954,-269625,-95109,400064,247451,555182]),
  (⟨-2,0,RV2,RV1,RV0,RV8⟩,[-230,-25660,35857,-93273,-189682,-24603,-391242,-1887157,2424168,667081,275664,3525127,-2419099,-384889,1973785,-2552966,2696850]),
  (⟨-2,0,RV2,RV1,RV4,RV0⟩,[1890,-37803,17013,55045,-290506,-47825,55981,639894,-1456200,-3190878,1633781,322767,1028702,37990,988658,2409930,1322613]),
  (⟨-2,0,RV2,RV1,RV8,RV0⟩,[-17111,-48705,14041,-143103,154079,-70542,-19040,1489750,1292760,1528943,-1195991,464594,-921326,-2172843,-1707788,1131104,-1219338]),
  (⟨-1,-1,RV3,RV3,RV0,RV0⟩,[2504,-6366,25212,34724,67666,119938,258766,1033184,89546,578630,1036873,3444769,-8247822,262818,1569925,-183962,-3824871]),
  (⟨-1,-1,RV3,RV3,RV0,RV8⟩,[-2402,10557,-25258,-53180,28643,108613,-95120,-1109027,-1182855,-1042262,876509,-1470494,557017,-8399077,-17936636,-885192,13875963]),
  (⟨-1,-1,RV3,RV3,RV4,RV0⟩,[-14325,3236,-22635,-72972,-74492,-151044,330647,818276,496133,849161,-510940,-1274838,1286911,2315506,1755942,80457,577201]),
  (⟨-1,-1,RV3,RV3,RV8,RV0⟩,[8155,-8302,7708,41215,47689,91738,-480883,-395424,345078,-1235368,-802656,-2552122,7220136,-2600343,-4135648,-472122,2663025]),
  (⟨-1,0,RV3,RV1,RV0,RV0⟩,[-2990,-12397,-20873,2274,74607,104959,-1254747,-532446,-404110,280494,-546009,-1604438,2520876,10860774,16709804,-1992642,-4590432]),
  (⟨-1,0,RV3,RV1,RV0,RV8⟩,[-40,6539,3486,-21588,-83088,-212526,1086675,-102707,1418931,14185,-1092482,278960,3512769,-2468295,-31135,109230,-30422]),
  (⟨-1,0,RV3,RV1,RV8,RV0⟩,[14302,39816,28998,86417,-155733,-392112,466936,-554447,-791363,435556,641766,2612899,-1864266,1286152,2013245,9457,-278557]),
  (⟨0,0,RV1,RV1,RV0,RV0⟩,[11563,771,-125799,-59632,-262,1628,393809,-712593,-5492,-1129706,100452,3712938,-21151,20817,1725728,28639,4413109]),
  (⟨0,0,RV1,RV1,RV0,RV4⟩,[-7487,138,79616,14429,-286,-487,409683,-1113915,16145,-87835,-69767,-2530356,33310,-2293,4740447,178067,-2687665])]

def a3r : Panel :=
  [(⟨0,0,RV1,RV1,RV0,RV8⟩,[-2,-787,17502,47893,429,-678,-994893,2190644,-14227,1555892,-27607,-1040547,-15217,-19663,-4542506,-134805,-2672484]),
  (⟨0,0,RV1,RV1,RV4,RV0⟩,[-15292,-559,41704,1032,956,-205,786900,156915,8772,-243673,-120951,-4370490,79478,-2667,9341896,122065,39776452]),
  (⟨0,0,RV1,RV1,RV8,RV0⟩,[4580,-630,40329,21788,-225,-467,-889044,936599,-10818,519541,53878,2099198,-52597,-6569,-30647574,-1094675,8328388]),
  (⟨1,0,RV6,RV1,RV0,RV0⟩,[-2675,12121,-21313,1574,-76230,-105219,-1253613,-543756,432562,293028,453926,-1615896,-2488276,-10837497,16656269,3176853,-4402278]),
  (⟨1,0,RV6,RV1,RV0,RV8⟩,[-187,-6637,5177,-20450,84871,213074,1085168,-130192,-1426678,22173,1102000,129042,-3492958,2460296,11509,-103897,38015]),
  (⟨1,0,RV6,RV1,RV8,RV0⟩,[15504,-40872,27948,86782,156944,391048,461288,-540574,783600,428779,-515520,2695174,1839336,-1255536,1990472,129228,-313265]),
  (⟨1,1,RV6,RV6,RV0,RV0⟩,[1721,6830,25679,34794,-67334,-120392,255865,1043742,-131246,561039,-850750,3582831,8182111,-250413,1431481,328413,-3991024]),
  (⟨1,1,RV6,RV6,RV0,RV8⟩,[-1820,-10279,-26333,-54102,-29498,-107718,-90528,-1075988,1213540,-1048282,-951947,-1412149,-540796,8393509,-17999578,-496621,13799524]),
  (⟨1,1,RV6,RV6,RV4,RV0⟩,[-13812,-5597,-21803,-71771,75451,152424,326846,802905,-509313,852006,438232,-1320469,-1258155,-2340499,1791938,47258,628678]),
  (⟨1,1,RV6,RV6,RV8,RV0⟩,[7761,10320,6820,40739,-48551,-92658,-474254,-407084,-316291,-1221111,679383,-2687971,-7190486,2583707,-4065016,157718,2798537]),
  (⟨2,0,RV5,RV1,RV0,RV0⟩,[8159,-35620,-19319,36340,61970,-192303,469928,-884142,-527978,1405031,-893248,-3441321,-905546,-1167856,-8890061,-27164926,-22299110]),
  (⟨2,0,RV5,RV1,RV0,RV4⟩,[-7063,33063,-39952,49289,70450,36294,97396,1626438,1982931,-1898418,3208752,506205,239158,72211,413761,-230143,593256]),
  (⟨2,0,RV5,RV1,RV0,RV8⟩,[-245,25900,34802,-93770,188561,25058,-401943,-1923757,-2406947,648120,-121114,3507560,2380930,456242,1769708,2639166,2693828]),
  (⟨2,0,RV5,RV1,RV4,RV0⟩,[-774,38560,17000,55189,289772,46218,55555,664256,1449209,-3199839,-1563315,461251,-1050403,-46746,1155434,-2365011,1272235]),
  (⟨2,0,RV5,RV1,RV8,RV0⟩,[-17074,49862,14940,-142584,-154373,71941,-19175,1471092,-1327439,1534770,1210964,348583,900541,2150926,-1657983,-1220408,-1248734]),
  (⟨2,2,RV5,RV5,RV0,RV0⟩,[29598,20124,26883,-90946,-118225,103501,-102179,359183,484336,-2786969,-4778852,-452355,-1436374,-271648,2916441,-295927,-1473927]),
  (⟨2,2,RV5,RV5,RV0,RV4⟩,[19815,-36153,-27852,60818,71269,-186977,-182172,31358,-204109,2428595,-853626,471428,-976709,-45534,1734791,24849456,24534443]),
  (⟨2,2,RV5,RV5,RV0,RV8⟩,[-39055,-19301,-2117,30198,-300700,173220,34766,-61342,880272,224743,2236007,-279567,863178,679519,-57860,-1043435,-867192]),
  (⟨2,2,RV5,RV5,RV4,RV0⟩,[19401,-6258,-3439,18189,190810,-159043,180973,394531,365968,2462679,3582100,-1052208,1591768,805586,922840,-782877,901022]),
  (⟨2,2,RV5,RV5,RV8,RV0⟩,[-37387,-18317,-5687,72433,-60500,64191,-154842,-1042452,-1118454,-414453,1142480,1704175,175031,-858030,-2248866,710675,1751653])]

def a3 : Panel := a3l ++ a3r

def a4 : Panel :=
  [(⟨-8,0,⟨0,0,0,1,0⟩,RV1,RV0,RV0⟩,[-583419,-440876,-1089099,-341492,356271,-111538,99600,-45718,708287,470712,522540,-468760]),
  (⟨-6,0,RV20,RV1,RV0,RV0⟩,[218671,170720,244231,-448156,-374868,-242262,324448,-1151161,-1486552,-1815802,-2357313,1779787]),
  (⟨-4,-4,RV9,RV9,RV0,RV0⟩,[260523,-247553,-75118,255420,76775,-1347932,1052003,565278,2320586,720729,1673766,-3028080]),
  (⟨-4,0,RV9,RV1,RV0,RV0⟩,[-171475,496786,157969,-46099,1103908,150701,-2314409,-25125,-2853695,-339085,-2908229,2078118]),
  (⟨-4,0,RV17,RV1,RV0,RV0⟩,[113787,-212785,530434,7384,-610977,1872445,1025893,-792507,-685587,535886,1530295,-593717]),
  (⟨-3,0,RV18,RV1,RV0,RV0⟩,[-710077,14769,-353889,480424,114354,152080,657855,1031799,-731736,-632137,388188,123243]),
  (⟨-2,-2,RV2,RV2,RV0,RV0⟩,[-236812,-25592,734463,241300,76755,1653755,-200773,-129740,240112,2155670,6206443,-7211546]),
  (⟨-2,0,RV2,RV1,RV0,RV0⟩,[76072,-52196,676158,685869,-136547,-1912386,1192528,878111,-4565786,-1605666,-6891603,13240187]),
  (⟨-2,0,RV2,RV1,RV0,RV4⟩,[52764,91650,-1755935,-353847,1601785,-239979,388550,509870,2644999,235040,1160743,-109469]),
  (⟨-2,0,RV2,RV1,RV4,RV0⟩,[-156137,522961,-502503,-546923,-554539,-486191,-360750,-2862318,5249449,-1576613,-9153933,-8524872]),
  (⟨-2,0,RV15,RV1,RV0,RV0⟩,[677872,-532273,-15825,-673535,-291672,-960211,-707391,952717,-290627,249704,844694,701210]),
  (⟨-1,-1,RV3,RV3,RV0,RV0⟩,[21914,-110486,888949,1024380,535715,-1554278,1668439,-1275809,467791,-1586926,-258072,-2654414]),
  (⟨-1,0,RV12,RV1,RV0,RV0⟩,[245430,-200687,-555423,-922821,-2199332,600093,1047260,-656675,-879478,-188528,663862,-460128]),
  (⟨-1,0,RV3,RV1,RV0,RV0⟩,[-250949,974068,306321,-1653163,364165,412876,-1779950,1458316,-1696015,3882481,1277595,2307528]),
  (⟨-1,0,RV3,RV1,RV8,RV0⟩,[226258,-413941,146408,1540756,776153,2377514,-3576536,1647048,1167106,-799394,359540,-891226]),
  (⟨0,0,RV1,RV1,RV0,RV0⟩,[0,-376199,335123,0,-548495,-1098975,-3,-3799827,-5,7885483,8,2824058]),
  (⟨0,0,RV1,RV1,RV0,RV4⟩,[0,394694,89379,0,-2260949,896524,1,1470996,4,-7141417,-7,-1610218]),
  (⟨0,0,RV1,RV1,RV0,RV8⟩,[0,-293820,911054,0,583057,932507,3,1461347,1,946646,0,-812042]),
  (⟨0,0,RV1,RV1,RV4,RV0⟩,[0,-20270,621442,0,-173453,-3031463,-9,3636372,4,829344,18,-20837421]),
  (⟨0,0,RV1,RV1,RV8,RV0⟩,[0,-257964,751471,1,3457459,459000,3,-2943985,-3,-4723075,-2,-3438993]),
  (⟨1,0,RV6,RV1,RV0,RV0⟩,[250949,974068,306320,1653163,364164,412866,1779954,1458314,1696016,3882483,-1277592,2307525]),
  (⟨1,0,RV6,RV1,RV8,RV0⟩,[-226258,-413941,146408,-1540755,776150,2377496,3576550,1647047,-1167103,-799397,-359545,-891237]),
  (⟨1,0,RV14,RV1,RV0,RV0⟩,[-245430,-200687,-555423,922821,-2199331,600098,-1047260,-656675,879479,-188526,-663862,-460127]),
  (⟨1,1,RV6,RV6,RV0,RV0⟩,[-21914,-110486,888950,-1024379,535716,-1554269,-1668447,-1275809,-467793,-1586926,258076,-2654413]),
  (⟨2,0,RV21,RV1,RV0,RV0⟩,[-677872,-532273,-15826,673534,-291672,-960215,707385,952717,290629,249705,-844693,701206]),
  (⟨2,0,RV5,RV1,RV0,RV0⟩,[-76072,-52196,676159,-685870,-136545,-1912378,-1192538,878107,4565788,-1605669,6891582,13240219]),
  (⟨2,0,RV5,RV1,RV0,RV4⟩,[-52764,91650,-1755935,353846,1601785,-239977,-388549,509873,-2644998,235040,-1160743,-109474]),
  (⟨2,0,RV5,RV1,RV4,RV0⟩,[156137,522961,-502503,546923,-554539,-486191,360745,-2862311,-5249453,-1576626,9153946,-8524832]),
  (⟨2,2,RV5,RV5,RV0,RV0⟩,[236812,-25592,734463,-241299,76754,1653752,200782,-129740,-240113,2155676,-6206431,-7211574]),
  (⟨3,0,RV23,RV1,RV0,RV0⟩,[710077,14769,-353889,-480424,114354,152084,-657854,1031798,731738,-632136,-388191,123242]),
  (⟨4,0,RV19,RV1,RV0,RV0⟩,[-113787,-212785,530434,-7383,-610976,1872450,-1025883,-792508,685585,535888,-1530295,-593722]),
  (⟨4,0,RV10,RV1,RV0,RV0⟩,[171475,496786,157969,46099,1103907,150690,2314411,-25128,2853695,-339087,2908225,2078128]),
  (⟨4,4,RV10,RV10,RV0,RV0⟩,[-260523,-247553,-75117,-255421,76775,-1347927,-1052010,565280,-2320585,720730,-1673758,-3028087]),
  (⟨6,0,RV24,RV1,RV0,RV0⟩,[-218671,170720,244231,448156,-374867,-242260,-324450,-1151162,1486551,-1815804,2357308,1779800]),
  (⟨8,0,⟨0,0,0,-1,0⟩,RV1,RV0,RV0⟩,[583419,-440876,-1089100,341491,356270,-111538,-99601,-45717,-708287,470712,-522539,-468762])]

def a5 : Panel :=
  [(⟨-4,0,RV20,RV1,RV0,RV0⟩,[-2820,1951,-5918,2934,23392,161405,612593,869737,-1169496,-127693,306360,2623549,-580526,2061542]),
  (⟨-2,-2,RV9,RV2,RV0,RV0⟩,[-2703,-11694,21876,-11925,-170373,753334,1215982,784334,-948515,2002789,-5234058,3102360,-6219248,7768793]),
  (⟨-2,0,RV9,RV1,RV0,RV0⟩,[-14762,1165,-58022,-29330,-69795,1668169,-1519716,569951,3286955,-5111478,4287566,-6689431,9326948,2922966]),
  (⟨-2,0,RV9,RV1,RV0,RV4⟩,[19649,-2645,24945,57437,233642,-1978500,194106,-476998,-1871648,945067,-730533,-799725,106166,51421]),
  (⟨-2,0,RV9,RV1,RV4,RV0⟩,[-8940,-4692,48313,5389,415467,-1495894,-4332013,1279647,1993388,98310,1523910,-636480,1085562,241697]),
  (⟨-2,0,RV17,RV1,RV0,RV0⟩,[4855,4340,-27152,25083,-155484,-496327,1681285,-220600,581138,31648,2717519,942503,840750,1994336]),
  (⟨-1,0,RV13,RV1,RV0,RV0⟩,[6574,11210,-8533,5302,3589,-663173,600174,-980782,763193,-1328120,2425682,-3586483,-1811897,2121081]),
  (⟨0,0,RV11,RV1,RV0,RV0⟩,[-5752,15927,1940,-24397,236410,-142393,1048247,326776,2720844,356992,-1017742,1658091,-3926102,-212987]),
  (⟨0,0,RV2,RV1,RV0,RV0⟩,[32897,-1751,50880,41178,-288747,823907,676334,1283205,7075980,-3050591,4551732,5071031,4921979,-3422008]),
  (⟨0,0,RV2,RV1,RV0,RV4⟩,[-39300,49528,9602,-13042,167958,260830,-1655809,35815,-1661057,2811891,-2899143,-5131459,293894,2007185]),
  (⟨0,0,RV2,RV1,RV0,RV8⟩,[4580,-65704,-40843,-1044,129423,-511624,450015,-31599,-2231236,1247806,-2121711,-1132434,1145604,1430862]),
  (⟨0,0,RV2,RV1,RV4,RV0⟩,[-1827,15981,-7749,31432,246786,219727,267391,505985,231398,-2346560,-11442174,-4631813,-11866649,116102696]),
  (⟨0,0,RV2,RV1,RV8,RV0⟩,[16147,-34360,-31028,-71483,109795,-943598,-1421199,-437302,-1511666,-1455753,89470,-6008883,-5363736,-1818544]),
  (⟨0,0,RV15,RV1,RV0,RV0⟩,[-848,-26215,12508,30546,-581908,811964,-1058263,776553,-1962273,215560,1272714,577819,-1724178,280388]),
  (⟨1,0,RV3,RV1,RV0,RV0⟩,[16372,7707,-24844,5263,427081,363392,-1368597,-1192304,-1138330,1905943,-4158281,14705478,21794275,2722408]),
  (⟨1,0,RV3,RV1,RV8,RV0⟩,[-48446,-16628,-10935,52180,-99491,-465053,1867930,5793718,-1121639,808101,696679,1309454,1758699,174754]),
  (⟨1,1,RV3,RV6,RV0,RV0⟩,[6905,-10442,24685,-10311,-214974,-1840,-334998,-503256,2650270,-2002348,173167,-9709702,-13558652,10206933]),
  (⟨2,0,RV1,RV1,RV0,RV0⟩,[16292,16462,-25248,27567,-325040,322404,-442666,22972,843955,2371767,-6383103,-3208514,-22445252,-129750987]),
  (⟨2,0,RV1,RV1,RV0,RV4⟩,[-36505,-6848,8134,1937,176800,-533037,1505704,-5635064,301340,-3143009,5772145,2604393,-1746306,-859770]),
  (⟨2,0,RV1,RV1,RV0,RV8⟩,[16586,18103,18496,-69355,-281307,-104957,262904,4849567,-5299141,-979448,2133268,7199448,6850234,-1649827]),
  (⟨2,0,RV1,RV1,RV4,RV0⟩,[-19458,-11461,42431,-5088,-596643,421390,-527349,-3797519,-5084286,-6392591,-2964938,7092184,-5082205,-105150]),
  (⟨2,0,RV1,RV1,RV8,RV0⟩,[-3485,-15235,49811,-98286,484465,115250,2156087,1275626,2788077,2337930,-2113268,-4976640,-1041253,686738]),
  (⟨2,2,RV1,RV5,RV0,RV0⟩,[5641,4113,-2225,10393,-728969,-798494,270810,-130317,1748155,-1593125,-6433712,-10926695,30148553,13176658]),
  (⟨2,2,RV1,RV5,RV0,RV4⟩,[18714,3207,-21666,-2236,-541715,83294,-834304,-378848,755918,5225863,5722375,4072380,-16583988,115651989]),
  (⟨2,2,RV1,RV5,RV0,RV8⟩,[8771,-19684,6733,35078,1390314,1345898,166316,-1046165,408158,790432,-1612283,-122043,4120668,2106623]),
  (⟨2,2,RV1,RV5,RV4,RV0⟩,[-30926,-16233,-18138,-10485,-60156,-557778,-1215990,1085268,6315547,1803770,-902456,13128103,-7831621,-8269676]),
  (⟨2,2,RV1,RV5,RV8,RV0⟩,[7247,11010,-2403,32381,664342,284890,-357066,3217772,-4797049,-4799604,7861678,-5525435,-9843111,-1208411]),
  (⟨3,0,RV14,RV1,RV0,RV0⟩,[6729,3809,1968,-12176,-101225,333918,-79519,-1255233,-3667391,2323982,347605,1343242,-204820,-180311]),
  (⟨4,0,RV5,RV1,RV0,RV0⟩,[-11767,-15781,20253,27829,-210006,660979,-577629,-517974,-829029,6876922,4129294,-9888693,10108910,4897739]),
  (⟨4,0,RV16,RV1,RV0,RV0⟩,[3150,32588,-26865,-19605,166770,-1019551,1065415,-1180216,1377520,253622,3503887,1921667,262399,1789430]),
  (⟨4,4,RV5,RV10,RV0,RV0⟩,[3536,-12934,-363,-1474,58021,48725,-752147,1929303,1340927,-5151855,-5159586,4570422,-4400841,7281023]),
  (⟨6,0,RV19,RV1,RV0,RV0⟩,[4894,3580,14059,-7564,69831,692964,116092,-1953394,-1255022,3842308,1141433,-301678,-758952,-325833]),
  (⟨8,0,RV24,RV1,RV0,RV0⟩,[10331,12819,-11649,1370,209718,-527061,724111,-489178,-310082,-2495714,-1064117,588410,-17729,149167])]

def entry : Data := ⟨a0,a1,a2,[a3,a4,a5]⟩

theorem coherent : entry.check = true := by decide +kernel
theorem columns : bill entry.z = 3023197776105984 := by decide +kernel
set_option maxRecDepth 8192 in
theorem balance : total (adjusted 10000000000000000 ++ entry.poly) = 29524625451307517 := by decide +kernel

end
end Linnik2.Finch.Loam.LoamGold
namespace Linnik2.Hemlock
noncomputable section
open Finset
open GBLin.Pressure
open Ferric

def panel : List (List ℤ) := [
  [100000000, 27796145, 66737074, 0, 0, 0, 0, 0, 0, 0, -30154909, -466606342, -182959787, 0, 0, 0, 0, 0, 0, 0],
  [27796145, 725506735, 349503727, 0, 0, 0, 0, 0, 0, 0, 936151, -886807588, 1316483556, 0, 0, 0, 0, 0, 0, 0],
  [66737074, 349503727, 8924815537, 0, 0, 0, 0, 0, 0, 0, -13822307, -678630389, -7235952128, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 3410000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2273334470000, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, -666667000000000, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 300000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, -200000100000000000, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0x6c6b935b8bbd400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, -0x4847b9f0b196af0000, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0xa56fa5b99019a5c8000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, -0x6e4a7218e4fa8cc7600000, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0x2684c2e58e9b04570f1fd000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, -0x19add81b1dc721d8562511c0000000, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4977e8dc68679bdf2d50e57280000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, -0x30fa9cd87863f885e90ee442fe000000000],
  [-30154909, 936151, -13822307, 0, 0, 0, 0, 0, 0, 0, 9215800, 130869645, 71191868, 0, 0, 0, 0, 0, 0, 0],
  [-466606342, -886807588, -678630389, 0, 0, 0, 0, 0, 0, 0, 130869645, 2976025818, -578902224, 0, 0, 0, 0, 0, 0, 0],
  [-182959787, 1316483556, -7235952128, 0, 0, 0, 0, 0, 0, 0, 71191868, -578902224, 10065109844, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -2273334470000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1515588140000, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -666667000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 444454000000000, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -200000100000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133336200000000000, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -0x4847b9f0b196af0000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x3030139c5d12ee0000, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -0x6e4a7218e4fa8cc7600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x49875bec77850268c00000, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -0x19add81b1dc721d8562511c0000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x111ea7a19a5423e08b2a2780000000, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -0x30fa9cd87863f885e90ee442fe000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x20a7402b33a3cc0e206f7f271c000000000] ]

def side (a : ℤ) (i j : ℕ) : List ℤ :=
  let u := mat panel i j
  let t := mat panel i (j+10)+mat panel (i+10) j
  let s := mat panel (i+10) (j+10)
  if u = 0 ∧ t = 0 ∧ s = 0 then [] else [125*u+a*s,a*t,a*u]

def term (i j h k : ℕ) :=
  let q := side 27 h k
  if q = [] then [] else pmul q (pmul (Mint h i) (Mint k j))

def inner (i j h : ℕ) :=
  (List.range 10).foldr (fun k acc => padd (term i j h k) acc) []

def field (i j : ℕ) :=
  padd (psmul (Db*Db) (pmul (side (-27) i j) fllintL))
    (psmul (-flDl) ((List.range 10).foldr (fun h acc => padd (inner i j h) acc) []))

def scale (a d : ℤ) (i j : ℕ) := hcomp 60 a d 22 (field i j)

def center (a d : ℤ) :=
  (List.range 10).map (fun i => (List.range 10).map (fun j => bern 22 (scale a d i j)))

def valid (a d : ℤ) : Bool :=
  (List.range 10).all (fun i => (List.range 10).all (fun j => decide ((scale a d i j).length ≤ 23))) &&
  (List.range 23).all (fun k => symOK 10 (flkmat (center a d) k) && bpsd 10 1 (flkmat (center a d) k))

private theorem coeffsOK : RidgeLower.symmetric field 22 = true := by decide +kernel

theorem pass0 : valid 0 54 = true :=
  RidgeLower.reduce field 22 0 54 coeffsOK (by decide) (by decide +kernel)

theorem pass1 : valid 54 26 = true :=
  RidgeLower.reduce field 22 54 26 coeffsOK (by decide) (by decide +kernel)

end
end Linnik2.Hemlock

/- Coral inputs used in the next phase of the finite verification. -/
namespace Linnik2.Finch.Melia.Coral
noncomputable section
open Linnik2.Finch.Ore.RidgeVectors
open Finset
open Linnik2.Finch.Ore

def a0x0 : Panel :=
  [(⟨-2,-2,RV2,RV2,RV0,RV0⟩,[-10601,-138297,19785,322015,192822,704751,-262293,-359459,-512545,-1981704,712538,945938,-41795,-441290,-457887,2350061,-5394563,1744475,-927984,1341445,-5729234,1043866,-6564048,440698,-1166731,5076169]),
  (⟨-2,-2,RV2,RV2,RV8,RV0⟩,[-23615,313403,-297298,378354,-244585,-74956,830472,-125516,144799,-123038,24917,-710964,-503832,475171,2703519,-1068022,-8693,125816,-9984,-666472,1743567,-1084955,3314309,1886767,3966978,-2128683]),
  (⟨-2,-2,RV2,RV2,RV4,RV0⟩,[-40082,40841,409802,21952,-85435,-493522,-822660,-132186,400329,1874219,-689622,-223823,1047636,1075267,848735,164821,1774553,2769172,-442144,1677235,4026599,1048786,-8840500,8387949,15283277,14311871]),
  (⟨-2,-2,RV2,RV2,RV0,RV4⟩,[-13520,44584,31479,-229094,263972,-255409,222922,-158073,-841806,1853801,-44884,-511233,99793,-850360,1011418,-747325,3901345,-1472587,902196,-7938896,1092399,3741965,-2891301,-12938875,-9660594,12467188]),
  (⟨-2,-1,RV2,RV3,RV0,RV0⟩,[-7490,18399,-174604,-450890,-1146971,-532899,723675,1078912,1203873,777764,199643,49490,122697,594530,-1413874,142174,-1637167,818206,-1075449,606586,-624074,-1736317,277495,-1160195,-2769150,1183327]),
  (⟨-2,0,RV2,RV1,RV0,RV0⟩,[-7795,-47380,146802,-175476,671879,-178871,233664,99477,892315,-313212,-288485,154749,-117270,-794035,-269004,298458,1512118,-1795226,-6057,5936312,4396499,-6152291,9433913,10311783,13967391,-15282195]),
  (⟨-2,0,RV2,RV1,RV4,RV0⟩,[45745,161726,198545,434274,571244,321157,-853057,-254891,-1694279,-1903080,1531610,-642678,194110,3109223,-1999063,-401879,1904499,281685,272026,2448606,1919294,3123700,-1755018,1205866,15509,189086]),
  (⟨-2,1,RV2,RV6,RV4,RV0⟩,[14677,93309,-366150,-170184,11324,47216,146811,420041,631978,1387986,-804369,-93687,-1824695,-28337,395728,-68332,-39332,618674,652814,913863,490847,1927092,404901,-227631,-274274,-1223935]),
  (⟨-1,-2,RV3,RV2,RV0,RV0⟩,[-27335,-161031,-884008,-484437,233917,-698516,-367924,-246461,-1285877,-1656423,-543627,-438730,-689585,-541737,1218877,-488197,819094,-902827,344545,-709703,620966,-850866,-818015,-139919,2126680,-1274791]),
  (⟨-1,-2,RV3,RV2,RV8,RV0⟩,[54429,56031,1053229,98230,1181802,1308739,239734,1287262,956027,978163,2221966,1250515,-310669,-65233,-726525,501697,408980,-1504231,1066147,149272,1713990,-346439,1477809,-568261,-1422788,-409993]),
  (⟨-1,-1,RV3,RV3,RV0,RV0⟩,[-29865,5778,-859866,844740,214118,494179,552633,-315343,-1346922,65058,846951,619679,-563241,1957415,-1840609,2483570,2576007,4554850,-521413,1375649,-2561591,-4351253,-3300596,-53070,-1472819,6171065]),
  (⟨-1,-1,RV3,RV3,RV8,RV0⟩,[-1494,39943,295982,-63882,732641,-1066883,-179479,27631,669401,-1807341,-640192,-764502,2289179,326861,-1904477,-802287,-2637768,-4021743,-1032863,2791807,4424418,-6123606,-4427354,-7724428,-5871965,10805930]),
  (⟨-1,-1,RV3,RV3,RV0,RV8⟩,[45473,85830,299847,-799930,-436161,-703804,363214,773612,1619288,-153595,-74425,-1874586,-718070,-1467122,1855500,-1131143,-3236629,4809562,-5941385,-32595,-3613495,47074,-2150988,308112,4562130,762255]),
  (⟨-1,-1,RV3,RV3,RV4,RV0⟩,[23270,4838,345446,-584532,-238863,1530604,-935149,-1349227,-1529861,954353,-2007632,-279136,2594229,-2206510,1055817,-2149306,-608497,134710,12609,531062,895049,858584,597634,-1447014,-1046057,-115618]),
  (⟨-1,0,RV3,RV1,RV0,RV0⟩,[-37284,-135055,33445,-304449,-473117,42318,-200136,256688,137918,1007117,758906,296909,762867,250463,-985978,-1345733,511003,-5357045,4420201,279603,8495660,3583794,5260957,-678334,-3851378,-4674977]),
  (⟨-1,0,RV3,RV1,RV8,RV0⟩,[30134,194484,-359534,542443,-210590,-710773,-314624,-648494,149318,480337,442723,2814234,2435878,71853,3205846,-2113537,-2179350,-162029,793956,2864065,-2487268,-2362695,-2001485,381128,-835806,1196148]),
  (⟨-1,0,RV12,RV1,RV0,RV0⟩,[-1250,-50580,-142975,-5299,-268922,886088,-37646,378666,-1030215,248730,289481,-380443,-680830,484598,22972,225486,-244541,-1512093,-1147204,-1165255,162726,1213318,-1909979,-503373,-1048416,571114]),
  (⟨-1,1,RV3,RV6,RV0,RV0⟩,[14702,90181,494661,636257,-282204,268130,-106741,-748106,1408685,601300,-503158,-1442469,-1028490,265980,-1463629,1931041,36421,481950,-483165,-2431987,-2088812,-191535,1190467,2870749,707186,2157068])]

def a0x1 : Panel :=
  [(⟨-1,2,RV3,RV5,RV4,RV0⟩,[-26147,149984,265822,124581,209476,1584410,-1469421,-354447,-538071,107165,-972914,937101,1045799,-403171,627427,-1041267,-455128,-30168,581080,1360,197574,453052,58304,172050,-128716,-78949]),
  (⟨0,-2,RV1,RV2,RV0,RV0⟩,[-34355,126278,113273,-253267,379103,-358628,-931881,-10610,-472865,-301248,-105188,-267604,-1179145,900847,235971,6601,-2316479,3131829,-4472832,-71536,-1849528,-1304756,16906111,-7511891,-20534513,-9350581]),
  (⟨0,-2,RV1,RV2,RV8,RV0⟩,[31133,5967,-115877,-78773,504397,-756282,746217,2140718,-1672073,800185,-3182743,1453526,573364,-2434767,-2709333,1442699,2403161,-2015440,2077486,761696,-3238950,488536,-5117691,-84033,872611,2106640]),
  (⟨0,-2,RV1,RV2,RV0,RV8⟩,[46933,-94829,-82494,172463,47477,500025,1257856,-2189088,-583579,1003680,-1498660,-3149834,-105041,-999351,-3475792,-1963350,-3416690,-567209,102907,2799690,856412,-1076856,-818456,-1351841,-1714650,708425]),
  (⟨0,-2,RV1,RV2,RV4,RV0⟩,[61245,-178287,6144,458316,-1371198,-323128,-327274,-1951606,3028136,350087,714070,-970958,1537939,1621519,683789,-1012334,1310916,-1644013,2106139,-1118115,-808742,79875,-679754,-1585997,515268,-2304958]),
  (⟨0,-2,RV1,RV2,RV0,RV4⟩,[21280,91652,-159133,-343189,-903242,613141,1185826,385917,2295352,-2022110,-946586,1964096,2272282,-641579,-2370445,14054,4821863,1460387,411119,179241,-319988,2075474,1555041,-1563112,-502170,480599]),
  (⟨0,-2,RV1,RV15,RV0,RV8⟩,[32899,-149115,1167,753770,-565886,121450,-1360032,620456,-821001,972347,1303078,-1202695,-1046633,-1004229,2604783,94900,1468073,-238820,-761364,-1466902,-151211,562301,-1311401,436833,150767,242887]),
  (⟨0,-1,RV1,RV3,RV0,RV0⟩,[-19474,3469,432378,741324,563072,-688393,-505720,-71510,-678358,349669,-533816,394819,2571447,219719,-770672,1094288,726488,-1049057,-2407306,-9175306,-6996788,7672575,4936263,10018092,10185156,-15328601]),
  (⟨0,-1,RV1,RV3,RV0,RV8⟩,[-23967,-2259,10465,354165,65583,-390674,-755042,2382,607359,1152157,678576,440375,-3826663,-716504,-1765415,1798038,-3831128,-6495481,8218836,-1472308,-2152524,-5964,-2678821,4268698,2172289,-116076]),
  (⟨0,-1,RV1,RV3,RV4,RV0⟩,[-12356,29946,580496,-12856,-920107,1033988,-38632,558421,623034,-1284648,-1325906,73032,-3869974,1774064,937182,281215,870543,813052,3691871,1080136,1205414,973878,-285372,-1666658,-1255162,1820317]),
  (⟨0,-1,RV1,RV3,RV0,RV4⟩,[52351,-127860,174027,-1129429,526524,148269,59494,-1733961,-170021,-2599461,-724716,1928625,-2511424,161850,4107860,1536441,4853607,-447968,1540709,-960989,-627402,1063634,-1947045,129183,2208065,626413]),
  (⟨0,-1,RV1,RV12,RV0,RV0⟩,[-1526,71825,273768,-596125,72546,-833641,-247002,-73562,-553161,-803877,688075,495640,691613,380099,-650052,-770991,263261,1173437,2099692,-354841,-2076773,-1157364,-2032213,1409855,1373634,1788989]),
  (⟨0,-1,RV1,RV12,RV0,RV8⟩,[-2276,-118092,192890,130452,-245288,860493,1455153,1163817,-986871,1038656,-364233,-529381,-145703,-402838,1265810,-2139941,187478,1505145,-4366431,973521,2716447,-720739,2654361,-644503,253640,-1279465]),
  (⟨0,0,RV1,RV1,RV0,RV0⟩,[11083,-125368,-59427,280539,154682,-101997,88227,6112,167636,698903,1068039,225060,-861704,-1069460,-746498,2577002,1797634,-1515615,-12646125,-4188805,3062310,-8083153,-336866,-1290192,2862531,15660526]),
  (⟨0,0,RV1,RV1,RV8,RV0⟩,[-32925,11423,324003,-820272,819417,115404,63782,303642,1076024,926258,136216,-262825,-800231,-406974,572136,-193596,-70543,-203791,-267229,7031662,-12988909,-2743215,-2482206,-1753955,3476239,1780127]),
  (⟨0,0,RV1,RV1,RV0,RV8⟩,[10,42092,83291,114546,-118763,11400,-418765,-201110,-212218,-129875,-612726,521659,835486,487304,1042690,464818,291228,-71539,5175194,1307175,1247476,-13575672,1971386,2169567,-8495479,16613907]),
  (⟨0,0,RV1,RV1,RV4,RV0⟩,[-10521,23041,267262,191557,162200,99726,445351,229486,1058350,-162657,-197536,-308889,32330,174157,320725,-812256,-466348,815265,1585470,411300,-2618015,14969790,15582,3765591,-16027317,21713681]),
  (⟨0,0,RV1,RV1,RV0,RV4⟩,[-24854,187895,-248097,-263762,-257592,573796,-127226,-38022,-912033,-1189907,707080,-1742634,-884207,-225344,-657658,-3503831,-1874208,912425,686257,-414666,1716123,4556671,975236,-3927748,26292587,13348321])]

def a0x2 : Panel :=
  [(⟨0,1,RV1,RV6,RV0,RV0⟩,[-21663,15216,412104,533519,-308552,-803749,-543741,57101,251944,-223100,-976020,1887522,-148294,841669,-499660,542758,312830,-708482,-6227075,7436931,4651820,8830212,-9772603,-14495550,226275,-13897010]),
  (⟨0,1,RV1,RV6,RV0,RV8⟩,[-26196,-56243,216907,457440,327181,-463248,-310837,-425181,-541175,1200209,1636187,-1263661,276178,-3102842,-64427,313991,2960714,8463314,5248205,5895784,717141,605066,2336697,-5587471,-38045,-1069420]),
  (⟨0,1,RV1,RV6,RV4,RV0⟩,[-232,2057,-433008,-222143,1027863,-278248,916998,105754,561445,-1125253,2551184,-1545196,3359462,-812471,337992,1710941,-402969,132387,4196020,-110997,-106501,1553542,1489753,2984284,-985229,2445962]),
  (⟨0,1,RV1,RV6,RV0,RV4⟩,[157,52016,-586130,-1116122,-356482,1126569,-927026,1735047,-3156,1569472,-83685,-1499011,3293701,2145663,1888165,5844441,-601637,-775821,1071921,923508,487953,1456343,1220184,-1235555,1089853,1157763]),
  (⟨0,1,RV1,RV14,RV0,RV0⟩,[-33835,-67593,87315,-441077,-123320,-864903,258271,381121,-710825,-404477,-834301,-943040,-260179,1140989,-530958,63079,-782287,-1157679,1219770,2778428,-169056,-845386,1806603,-1971882,720483,1672463]),
  (⟨0,1,RV1,RV14,RV0,RV8⟩,[10577,220947,-481818,-234132,173009,847789,893666,-898586,861870,-158820,124216,1660178,191960,-542597,-2046251,-767090,-839029,-1663895,-2418419,-3974718,2855,-1094120,-968732,1868104,-48909,-678634]),
  (⟨0,2,RV1,RV5,RV0,RV0⟩,[-41447,151961,118974,-399541,-197819,-789548,-252758,-183002,-90151,-41112,780669,-1654360,-228902,-652201,1133687,-2034064,1703452,-3338281,-2651697,-818567,944243,-2515921,-12938977,17920587,-15696330,-8885284]),
  (⟨0,2,RV1,RV5,RV8,RV0⟩,[-22538,-114555,179874,-3131,-974011,-422574,1666360,-1984868,-1421765,1653248,1396584,3239313,1015491,1770914,299043,414149,-1421938,569981,347532,3045434,-2927941,949094,1968392,-3060552,2500106,1134368]),
  (⟨0,2,RV1,RV5,RV0,RV8⟩,[18384,-108517,-575344,85943,-560286,479624,-970877,1840031,221438,449982,1349515,2634041,-444963,-1327877,-1381611,-6167553,-1121989,2424585,1529131,-1818817,-1475125,-1061153,383895,1240177,-231202,1222213]),
  (⟨0,2,RV1,RV5,RV4,RV0⟩,[72657,-174339,-444683,873361,1312805,65912,-1492047,1440201,1305747,-513640,-2427098,-324280,624961,566877,1109096,-408384,-1849898,2503894,1438015,992025,1181495,180105,-1500980,-163891,-577499,-1250841]),
  (⟨0,2,RV1,RV5,RV0,RV4⟩,[17048,-88841,200948,532194,647854,597751,2952647,881446,-774894,-400817,-74505,-593272,405553,3469282,2962013,-87255,-4036707,-1865350,40265,-1314053,1259638,999736,-1287489,1712345,1972102,-183828]),
  (⟨0,2,RV1,RV21,RV0,RV8⟩,[12330,140617,-840102,618358,62802,409134,-1569063,-1731719,598443,-293735,-191984,-237901,-812907,-1009966,-223291,2555370,-658220,-20361,-1184059,537480,839767,770398,1263305,-294021,-441065,373282]),
  (⟨1,-1,RV6,RV3,RV0,RV0⟩,[-33087,-9128,-317287,872058,649771,-379926,91271,747910,1108630,-350682,1491894,299681,29524,-868805,2582667,-1330449,218194,-149439,-1181288,1821544,2344521,282126,-402719,-2301309,-292412,2171596]),
  (⟨1,0,RV6,RV1,RV0,RV0⟩,[30922,49671,134956,-224143,454940,-1014560,1029147,-250497,-277729,-364430,-476744,-255973,-1238698,-372608,-950292,809002,-1264733,7270539,3828985,-5914782,5531395,958243,-2162758,2914566,-2188183,-5235349]),
  (⟨1,0,RV6,RV1,RV8,RV0⟩,[11605,73017,-278937,815790,-591451,-496720,436518,-253378,-375874,1410388,-3717225,-1074189,-84889,1507895,930957,-555502,1989313,-751279,1141274,1308228,-4129222,-2918665,3241383,1069295,-156140,530617]),
  (⟨1,0,RV14,RV1,RV0,RV0⟩,[24044,-20535,-243702,-251861,-106448,252658,139336,-301993,-327884,-925203,541510,349906,24728,-1449554,-811228,808378,526447,1104162,-1858406,146446,6206,1473715,1241511,539689,-615474,524962]),
  (⟨1,1,RV6,RV6,RV0,RV0⟩,[25032,84950,504128,550171,-1051661,378381,378375,436327,-1069435,-971656,401877,616613,-7670,-3626943,1663012,1248264,-1206267,-6148779,-94097,1361105,-1716482,-3752862,2955677,-197141,1154736,4705576]),
  (⟨1,1,RV6,RV6,RV8,RV0⟩,[-30179,-156985,862580,132832,-425841,-232594,-1048191,416767,28214,-940166,-485356,507628,898644,2581880,-1410747,-2418131,1219974,3837306,-328098,-3755935,-1769668,-6632315,4019540,7694674,523081,10024433])]

def a0x3 : Panel :=
  [(⟨1,1,RV6,RV6,RV0,RV8⟩,[-28145,-149978,-455263,-580525,1218035,773051,-996643,-681973,965861,607899,128822,-823591,-307131,2106162,-1141074,-3247746,1876572,-4437332,-3701321,1597197,-4082661,2302920,777054,-1241767,829322,2634303]),
  (⟨1,1,RV6,RV6,RV4,RV0⟩,[26510,30533,-999836,-481271,-140886,-360647,169429,565729,-79860,788531,-149086,1493945,-1525906,2012194,-247810,-1573180,-599096,120098,140819,-1462735,758137,-331729,303463,2114421,748533,119785]),
  (⟨1,2,RV6,RV5,RV0,RV0⟩,[67250,1793,244907,-826383,-937368,-304224,-1017404,-23007,-1165346,375556,1198230,-988958,-82196,1134168,-1540654,1725148,-566365,506087,-296781,862009,-279967,-383593,148625,-978783,1110655,-916999]),
  (⟨1,2,RV6,RV5,RV8,RV0⟩,[-97152,-94971,-124898,158638,193817,1424765,1113081,-544017,2137774,-215238,-1409100,53546,114321,-1535939,42666,1561831,424735,2255151,604907,-1772248,1593497,-1512934,-1644027,179843,-419226,-970905]),
  (⟨2,-1,RV5,RV3,RV4,RV0⟩,[19467,-154897,-184217,-360827,136811,-465945,680506,-712163,392580,1268582,942300,-306830,35784,-1097371,815608,-309875,5551,252931,804908,-441570,-1383841,2318433,272330,914933,-573623,-748192]),
  (⟨2,0,RV5,RV1,RV0,RV0⟩,[-23139,44201,332606,-262100,189516,631711,-364310,49957,439539,903566,436445,223088,244398,790576,32998,341105,-1210685,2003549,2602141,-6106094,-554117,-8309583,-9354525,-14691199,4398892,-13962054]),
  (⟨2,0,RV5,RV1,RV4,RV0⟩,[-51059,-157139,-102874,110274,-1462052,-178266,-549511,587226,-360751,-3054490,-828402,-797684,1147133,-1326387,381736,618716,-2551964,-732706,329257,-3054613,-885213,2337025,556865,-1664195,822382,-117525]),
  (⟨2,1,RV5,RV6,RV0,RV0⟩,[3858,-13944,242944,-24399,1243698,287300,573648,-793689,-926335,-393499,-583133,130253,94909,-276666,497743,-2661335,749636,-595087,-14077,46017,-785888,-1239053,402648,2572213,-2030041,928694]),
  (⟨2,2,RV5,RV5,RV0,RV0⟩,[10605,64598,-66332,542377,-628670,6382,722168,1074452,-123281,-974803,1155545,-1930313,-567998,45101,-935847,-142981,5623473,-2590828,-123477,3423411,-4076670,1124600,3408018,-1791415,1003124,2874412]),
  (⟨2,2,RV5,RV5,RV4,RV0⟩,[-1564,48830,214414,-65259,845625,-1485717,-316010,-367563,839483,208410,-644068,815659,-376974,-124062,690443,573330,-761755,-2691235,712415,-3705569,190585,1334385,8975022,-13870093,10850842,13911770]),
  (⟨2,2,RV5,RV5,RV0,RV4⟩,[-2788,-21903,84976,-413423,19613,-128914,-522980,-408629,23733,1154477,-643363,2132234,-724300,-499646,-272556,2321725,-2699509,1602798,-2947121,3334870,5253203,5359963,4616644,15796270,-1252228,12896666])]

def a1x0 : Panel :=
  [(⟨-2,-2,RV2,RV5,RV0,RV0⟩,[49643,-60254,-278842,-929132,909167,-900054,-932265,2736005,1689827,-1279170,-765217,2961956,112256,-341275,1649774,-12531]),
  (⟨-2,-1,RV2,RV6,RV4,RV0⟩,[72396,59423,1529877,544986,-924620,375922,826960,731211,1103576,-405118,-68256,-1192441,530604,1755394,-437812,-1782262]),
  (⟨-2,0,RV2,RV1,RV0,RV0⟩,[-88069,104168,-89080,648121,-1046203,244899,219708,-3308653,-2664996,1418817,2762975,-4261944,-148555,-1384258,-5234731,-668065]),
  (⟨-2,0,RV2,RV1,RV4,RV0⟩,[24772,-88910,-383411,-322673,397503,-317228,-614250,-663511,3444734,3082737,-1285968,1311085,-2036462,11516081,-3086772,-8875093]),
  (⟨-2,2,RV2,RV2,RV4,RV0⟩,[17027,103943,290155,-175139,463162,2489362,287760,1394331,-2082898,196533,-3078391,-1396637,-2464725,413025,-392068,-876858]),
  (⟨-1,-2,RV3,RV5,RV0,RV0⟩,[-72183,8759,-962555,-8698,207565,814027,-2258397,-2624689,741151,1035319,526153,-2374528,1055939,2613127,-3766236,-1898145]),
  (⟨-1,-1,RV3,RV6,RV0,RV0⟩,[-23609,21714,-343542,165604,-201109,62801,-416943,4132,716814,-3113225,-344759,2105936,-1082842,2204556,891696,-293775]),
  (⟨-1,0,RV3,RV1,RV0,RV0⟩,[-13364,-3668,145757,-409963,581538,622179,1280777,160658,-607691,5719420,-850422,-1204736,524799,-1843115,1398272,-773967]),
  (⟨-1,0,RV3,RV1,RV8,RV0⟩,[-119143,-112356,429098,-259486,-1231789,209384,296896,2508945,-33586,-1536923,239062,-783827,7588154,-1755802,-8985960,-11360936]),
  (⟨-1,1,RV3,RV3,RV0,RV0⟩,[218654,-72963,570351,585149,467522,-380060,2226235,457988,-1287500,-610169,-8588,-600941,-365362,-766465,1552134,-406480]),
  (⟨-1,1,RV3,RV3,RV8,RV0⟩,[-81990,37575,-26916,81101,-112165,-453831,228501,2878044,2960486,-1965667,2800329,-4974289,-2165110,916769,1214335,-421595]),
  (⟨-1,2,RV3,RV2,RV8,RV0⟩,[-91241,-6219,522464,-391426,-1120975,-1391773,-1939524,252190,-649709,-858030,-5680402,-2120991,-2971137,-1471748,-721192,-911194]),
  (⟨0,-2,RV1,RV5,RV0,RV0⟩,[68494,150735,174275,-1176996,1436684,1135695,2654673,-258609,-2710284,-1767118,-941978,-3673516,126139,4487786,-8361319,-6118561]),
  (⟨0,-2,RV1,RV5,RV8,RV0⟩,[53402,68980,-416081,-168901,-2426223,1566323,-345690,2537028,-106086,979242,548072,828283,-341552,-5981600,3536756,3572262]),
  (⟨0,-2,RV1,RV5,RV4,RV0⟩,[-188192,-342316,1351956,898581,204040,-784347,1306296,-697442,-1336556,720251,389060,-1089688,-416846,-1557756,868579,782413]),
  (⟨0,-2,RV1,RV5,RV0,RV4⟩,[22595,-156061,1181847,-194299,-1682584,1206105,605519,446603,1315498,3492642,-30520,3041361,-5086112,6202264,1078362,-3106225]),
  (⟨0,-1,RV1,RV6,RV0,RV0⟩,[27434,-182004,-825900,-53253,-296259,-1258322,104353,-223605,654253,771466,-1443030,-9553276,-6680112,1025720,1391899,-471900]),
  (⟨0,-1,RV1,RV6,RV0,RV8⟩,[68583,-35832,-89954,710630,271189,469583,-1331492,57453,401806,-1323079,-690132,-4114226,8633219,-1086771,-10981732,-11066703]),
  (⟨0,0,RV1,RV1,RV0,RV0⟩,[13425,4897,176517,-270531,271153,-26537,60777,-494874,513254,16415,-691489,-1967442,3339198,-2486044,2465091,45885971]),
  (⟨0,0,RV1,RV1,RV8,RV0⟩,[-67682,90857,247863,-160679,-389451,482096,-1006634,-440355,-1158644,-3401903,404186,3091928,-587286,4714429,-855272,3152643]),
  (⟨0,0,RV1,RV1,RV0,RV8⟩,[-19917,52732,191946,477521,-153667,390184,-921694,577578,-930564,-2354381,-1019296,2902369,-1375286,4695919,-221976,2481115]),
  (⟨0,0,RV1,RV1,RV4,RV0⟩,[-6092,-152112,-454308,761927,1136477,306660,84254,1236323,1477599,-682756,-829354,2422067,17833,1081766,1423413,2437011]),
  (⟨0,0,RV1,RV1,RV0,RV4⟩,[-64866,-71100,-317659,875140,482132,536862,501180,480355,1246033,-1579894,-695514,2518438,-252992,418581,1268653,1456375]),
  (⟨0,1,RV1,RV3,RV0,RV0⟩,[-1958,12784,-393803,-113208,-105974,-1416612,1103794,-326753,2099015,2410822,-4139054,4119366,4585349,-7793608,-3214242,-8945234]),
  (⟨0,1,RV1,RV3,RV0,RV8⟩,[-56275,38316,-290954,-716297,46292,1446777,-426486,-1702653,798156,-470653,734609,-1321026,1005534,-3970828,18333562,-14690297]),
  (⟨0,1,RV1,RV3,RV4,RV0⟩,[-101052,147038,548970,-1465229,1145146,-229593,-889039,-2048594,1416300,-188951,1391010,840768,-2959024,-953489,-4541802,4543293])]

def a1x1 : Panel :=
  [(⟨0,2,RV1,RV2,RV0,RV0⟩,[49096,247828,323589,25867,-284328,-2754750,-1098528,-282775,-1231976,1588832,4393095,1377394,4938716,4080307,5404432,-2561258]),
  (⟨0,2,RV1,RV2,RV0,RV4⟩,[-5922,140365,-103028,409190,137846,-60636,-1078991,890132,-2406506,531835,3682019,3446793,-8094192,-5612558,-7757172,-3371000]),
  (⟨1,-1,RV6,RV6,RV0,RV0⟩,[-151836,296062,-24226,141847,137708,317796,-533404,2960443,360603,3310507,-460493,-347910,1240539,-1112105,778809,-1320815]),
  (⟨1,-1,RV6,RV6,RV8,RV0⟩,[27178,-133870,141511,-163836,670387,31199,-688551,-3023358,-2571164,1298523,-4000834,4399918,2911275,-1218461,-625058,551363]),
  (⟨1,0,RV6,RV1,RV0,RV0⟩,[129524,-142988,975294,278792,1667058,384870,-3023322,858319,2248814,649493,2162342,-2739146,-524821,-5296289,593730,-4551470]),
  (⟨1,0,RV6,RV1,RV8,RV0⟩,[-54535,65006,-48124,698939,910582,-1023615,1302154,211118,-2756245,-1687656,-1616607,-1329736,621521,1043583,16004084,-12030703]),
  (⟨1,0,RV6,RV1,RV4,RV0⟩,[131957,69788,-1205451,-429565,-2249623,-520227,925127,479378,-986049,334683,152169,-400556,120036,541341,-656076,830480]),
  (⟨1,0,RV6,RV1,RV0,RV4⟩,[-52394,119515,-120709,-1331768,255135,-2526572,1849237,1556549,-1251300,-147541,-174987,315544,-114402,1752619,-2916442,1785247]),
  (⟨1,1,RV6,RV3,RV0,RV0⟩,[-39044,-103870,-570572,917055,-1639436,934294,601932,-1244449,-574643,-1032404,-203490,1876465,-259923,1269087,-668530,2022549]),
  (⟨1,2,RV6,RV2,RV0,RV0⟩,[86474,-313973,132407,-971003,-763681,-95448,-197311,-2828028,1018722,-2414977,1471125,617416,-93643,-2691399,1769995,-4599848]),
  (⟨1,2,RV6,RV2,RV8,RV0⟩,[7916,476436,-320420,1215490,1327709,1179670,1904638,-1235251,3049068,-52878,-744348,620728,-1196448,-1587504,-1186980,-65174]),
  (⟨2,-2,RV5,RV5,RV4,RV0⟩,[75676,261590,426800,1684272,-734060,-1788827,-498182,-1560271,1105593,481219,323887,181600,206854,1852577,-18719,-301998]),
  (⟨2,-1,RV5,RV6,RV4,RV0⟩,[-33656,-143139,-294698,-626972,604116,560307,2098184,-249048,121352,483897,6756030,2539441,2339831,-314606,-244761,-1331290]),
  (⟨2,0,RV5,RV1,RV0,RV0⟩,[22159,267790,829636,-1305657,-1052447,353877,400489,-1701534,1709518,-1270039,-484210,11494,-277147,-2541385,2273762,-5655941]),
  (⟨2,0,RV5,RV1,RV4,RV0⟩,[20697,-67433,-259427,326784,556074,-1172139,277067,-165863,-1239608,-892553,-103408,2270183,-8374929,-7443780,-5828690,-6774483]),
  (⟨2,1,RV5,RV3,RV4,RV0⟩,[64857,63403,-60951,-231580,657083,578874,-3099436,1581081,-5196480,1365973,457993,128924,1205924,2425351,3327092,-997108]),
  (⟨2,2,RV5,RV2,RV0,RV0⟩,[-23176,-348949,-576259,415277,523792,120154,652180,1154944,-948319,1382209,1253420,631227,1098704,2075686,216395,2126253])]

def a2x0 : Panel :=
  [(⟨-2,-1,RV2,RV6,RV0,RV0⟩,[-6048,100238,22518,21925,46114,1514,-281180,-9706,-389169,381022,78440,306931,-397607,-233303,-143707,197279,436244,191123,-658335,365452,253050,-333980,-2784330,2848754,-2489036,6468969,722139,-11381200,9583035,-23808686,9269747,-2428514,242513]),
  (⟨-2,-1,RV2,RV6,RV4,RV0⟩,[17205,87052,238426,-166592,1162369,417344,2283522,-185253,-2460027,-1393617,763495,255389,-1571483,751634,-34184,-1545484,1854597,1946376,-2836333,-57194,-1947569,1185602,-1623150,1257726,-202070,1443536,598638,-1382903,241018,2057078,-926753,-1065347,807392]),
  (⟨-2,0,RV2,RV1,RV0,RV0⟩,[-6096,75419,80510,-52661,262757,-17773,300698,-144784,-1050003,339881,89420,554632,215929,-1398147,-427059,526494,-2300405,-718112,-63383,424928,7079538,-4831733,10636936,-2091961,12568888,-12627786,-3484522,91559,1223378,-5995450,4029501,4803725,103451]),
  (⟨-2,0,RV2,RV1,RV4,RV0⟩,[-31263,-97133,-216524,-137886,618331,65718,-849023,192926,-669351,2061156,-564233,1445827,-774198,-1786589,540248,1328524,846713,1540819,-3181420,-2407296,-7862515,10737199,4275447,-1244591,-607549,-6408779,1048270,-676434,-1893615,-503926,3146760,3720496,699601]),
  (⟨-2,2,RV2,RV2,RV4,RV0⟩,[-22240,-17945,196191,475017,1577825,-701679,206958,-1756355,1112133,224641,-256272,-916553,-15943,1409109,1245431,2195686,267409,-1563241,-347362,-788866,-535439,-587803,113696,174982,-473416,-371857,-165265,-968691,-526020,43755,-398900,-272699,461271]),
  (⟨-1,0,RV3,RV1,RV0,RV0⟩,[5970,76172,-59231,-36080,75068,-51651,72134,228980,400188,434345,-61250,177159,-218501,525297,-614311,-226102,-668537,477092,730439,-1456012,525642,-547877,-5279067,524740,673591,-386091,-910039,-12764401,3442103,3770702,-7506812,26830471,5179189]),
  (⟨-1,0,RV3,RV1,RV8,RV0⟩,[-14219,405734,228343,54839,285801,583876,-221030,748634,312367,546707,1217185,-1697653,-2755955,558635,-672599,-602980,-4625803,-1444262,3358578,2760470,-1019896,1042148,-1121144,-8995962,-8764870,-2934662,-677352,5301303,-4641153,-2412697,5079271,4117314,-973745]),
  (⟨-1,0,RV3,RV1,RV0,RV4⟩,[30567,-101774,-90036,-162729,-77615,-618366,-244514,-814856,-587992,3081624,-63344,2622239,-4160129,5143807,1287780,-3527819,-2283969,-497501,1902069,1425878,384387,242243,660546,931006,1390057,-850866,802801,-1100091,-597254,340863,144047,-3192526,-924523]),
  (⟨-1,1,RV3,RV3,RV0,RV0⟩,[9175,183222,-211760,73321,252487,-503853,326795,324902,540236,50018,83456,614660,440337,1280327,-2903975,317081,-540286,2289356,864464,-13820427,6761391,2105948,-12989,3309523,-4506930,86296,-2918763,2893769,-2166479,1976949,8927023,-1278889,1006829]),
  (⟨-1,2,RV3,RV2,RV8,RV0⟩,[-35141,187361,-358229,-864809,-690336,-78368,1261529,-341600,-526963,-243237,1072139,-857138,-679745,3014581,2114102,4538433,751758,-2993305,-1069666,-475140,-594862,-1046812,622470,239367,-809569,-394486,-901408,-1010209,-1000595,103831,168970,-322939,1096462]),
  (⟨0,-2,RV1,RV5,RV0,RV0⟩,[3119,112738,56202,25525,-148065,-2356,-103274,-548818,-208955,491267,1202801,-543206,-375512,-567044,-301143,-147808,-3121623,-233187,-1629445,-421553,-2098622,3774374,3012046,10143552,1936276,7553216,-11989300,14193880,4781330,-6169109,-10370253,5418599,2556989]),
  (⟨0,-2,RV1,RV5,RV8,RV0⟩,[33589,173310,-1390,180091,-752131,-450301,129448,-1470250,128597,-473248,1005230,-844264,1617920,-352615,-402392,40668,-5503880,2150201,-8210726,670315,-2984927,2013017,-1548999,-3046502,-722074,-5305934,3517616,-3962545,-198527,1772168,4508118,-1115824,-967281]),
  (⟨0,-2,RV1,RV5,RV4,RV0⟩,[27999,357861,59204,104058,-453244,-456833,-366021,-1620719,-2036218,1242853,837374,177231,-722522,-3826896,-952681,2233617,5629759,-455759,5015968,362201,-343070,2065224,799964,-628121,-1135208,-239069,757420,-1290140,-405904,3086055,-715773,-263652,-760469]),
  (⟨0,-2,RV1,RV5,RV0,RV4⟩,[-20791,41466,-131263,-55655,460919,84348,-785284,-44642,-1384796,2547984,315640,1143929,-513967,-2313923,80873,1574315,-1137844,2268717,-5385611,2233182,6765248,-9030047,-5377765,335381,-5864831,3958851,248100,2202645,-1981009,4206663,-4561794,-2202038,895788])]

def a2x1 : Panel :=
  [(⟨0,-1,RV1,RV6,RV0,RV0⟩,[-4470,9387,-50705,-93011,122671,-110124,275033,-59165,-170248,-56399,-388888,451664,821528,-67354,-595866,572917,-1426974,1271310,1092577,539241,399936,1093475,-397368,723651,-272169,1398061,-1411592,-1957806,-1680348,-1184040,-3740810,2614282,-38360039]),
  (⟨0,-1,RV1,RV6,RV0,RV8⟩,[-31193,267931,82764,-33439,148818,180120,-528526,371494,-168396,-65864,299163,-328826,-725644,-516523,-1726344,-215008,-4347210,-263585,2157479,934769,-1215661,2323766,-2199531,9644695,9681541,3693448,2618683,-10040406,1642038,11392170,1948118,-9844723,1391171]),
  (⟨0,-1,RV1,RV6,RV4,RV0⟩,[2382,-247585,-8632,-322547,139729,-764529,936973,-448553,-1240974,-674316,-1846443,2385138,1976728,-3005083,-1076146,1680962,-6666358,-2800833,4545750,976677,-1327900,1054636,-3218423,-1410967,-5299121,1076901,-917680,641370,-8258,-899745,765061,-607949,6425413]),
  (⟨0,-1,RV1,RV14,RV0,RV8⟩,[-11238,472946,285621,-55584,-290754,-441453,-344110,486462,-285243,-906462,-4436079,2612669,1266966,1398029,2861240,-1267869,1395174,131169,-2159028,-42780,-491409,-91242,-1453360,551347,-1096876,-2565374,-3315959,2885996,1503503,748416,-1445792,15996,372397]),
  (⟨0,1,RV1,RV3,RV0,RV0⟩,[870,100109,-14021,-55532,116208,149824,124640,252500,366575,291042,184906,-243361,-14140,25788,-507093,367648,-1231401,418007,1492994,-4462140,-164316,-172118,-699481,1015172,-2607193,-10758197,14110783,1791368,9632268,-5825507,-19074778,-7062402,626753]),
  (⟨0,1,RV1,RV3,RV0,RV8⟩,[-1804,130496,-370640,339194,226765,-361758,105063,160441,-214314,-482606,-417358,-320354,229321,901357,-485375,228911,-688307,2917519,996247,782467,410375,2554471,521023,-13884015,4688047,5335675,-10820929,-5719611,775052,-1953243,-11252697,-8466014,4262656]),
  (⟨0,1,RV1,RV12,RV8,RV0⟩,[-3638,-94220,403534,-659309,-16828,293073,-496199,-323999,-733398,1925341,-387160,-1338423,4125591,3763517,-4650476,996112,998482,3874477,799564,1339025,-751824,636743,453431,-1864560,-417377,-612896,-2645931,-746502,-1588659,-1168690,-1425138,-1208701,3304339]),
  (⟨0,1,RV1,RV12,RV0,RV8⟩,[6001,225747,-127954,-31169,452922,-594189,541570,832286,2067485,819691,2135776,3693091,2633024,175733,-3953875,-890291,2419433,-4247500,-1877491,5296039,-2924024,-1323294,1459029,-149056,161436,272245,788744,1312258,407870,60067,-276293,-863712,-1213]),
  (⟨0,1,RV1,RV12,RV0,RV4⟩,[15164,48195,-376424,-19096,419476,-240974,-302216,221651,-1328084,-83789,-3073294,-4015974,-469127,497518,-3592501,-2189202,643794,-5004011,-2417101,3608342,1648288,1038618,3362592,3105756,-3342861,-708672,1853091,62759,1812979,896138,97233,881981,-869037]),
  (⟨0,2,RV1,RV2,RV0,RV0⟩,[329,8304,-62646,-125607,231440,-216796,-236503,-54287,-228930,-77823,-81856,15622,127141,896918,118207,1330870,-252952,1749084,619870,864444,-289943,-135944,281344,-6999837,3714953,6736582,6781251,9830364,21333394,7614929,8821536,4563768,-2772708]),
  (⟨0,2,RV1,RV2,RV0,RV4⟩,[-4597,86676,-194449,251821,128039,611403,-161706,-389889,-1279362,604795,562022,-196326,3539012,664870,1953862,-3113504,-1292331,-275843,2395209,-4520004,-8790248,-9318547,7555249,1030262,-4676067,1488050,-1880766,-3304947,2022135,2830403,1498645,207382,-666797]),
  (⟨1,-1,RV6,RV6,RV8,RV0⟩,[41727,137346,-117822,-467268,481208,699972,1057523,674708,2238440,2867928,-1641052,-1564509,800212,-2862835,2962219,707706,-648599,2508439,1173086,1465230,-629366,-21792,-108371,1737191,2107547,737106,-2113617,-549463,55466,136588,2848342,-3098000,1048158]),
  (⟨1,0,RV6,RV1,RV0,RV0⟩,[2049,122336,26588,-39628,-7261,-190622,75026,-12101,25430,-181432,-852129,402717,196442,169338,51949,674054,-1379835,1378910,-310928,-763950,731335,242405,9131294,-1844211,3231751,14511986,16082288,1296299,-12410956,-4613301,-3246381,5444227,3008817]),
  (⟨1,0,RV6,RV1,RV8,RV0⟩,[-112,71257,-364557,301202,176016,-178529,2143,21700,-169608,-1749043,-264192,510983,-259341,1673711,-834583,1970431,-35791,7387781,3410915,7874224,-2335355,-2300353,-1105885,7882401,-1216041,-6547848,1861388,4833891,-3401564,-3169101,3502182,2944559,3585143]),
  (⟨2,-2,RV5,RV5,RV4,RV0⟩,[-1495,82406,-83445,-379583,357831,391502,-717040,-2956195,2275188,-1031360,-899667,-90612,13869,262493,-39577,20777,241014,-836177,936068,289465,979033,-1362210,-700722,347970,-240774,669,-716184,-180814,-639339,-265785,-451436,42380,208296])]

end
end Linnik2.Finch.Melia.Coral
