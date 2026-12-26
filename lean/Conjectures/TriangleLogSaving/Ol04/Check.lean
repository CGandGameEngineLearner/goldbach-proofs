import Conjectures.TriangleLogSaving.Ol04.Test
namespace OL
namespace Verify

def domain := (2:ℕ)^171 - 1
def changing := (5316917132970226918797189413670486016 : ℕ)
def branch (p i : ℕ) : List ℕ :=
  if p = 0 then allowed i else
  if p = 1 then (if i = 21 ∨ i = 22 then [151] else allowed i) else
  if i = 22 then [105] else
  if i = (if p = 2 then 44 else if p = 3 then 96 else if p = 4 then 102 else 122) then [134]
  else allowed i

def sepWord (x v : ℕ) := if v.testBit x then v ^^^ domain else v

def unionWords : List ℕ → ℕ
  | [] => 0
  | a::as => a ||| unionWords as

def interWords : List ℕ → ℕ
  | [] => domain
  | a::as => a &&& interWords as

def force (p x i : ℕ) : ℕ :=
  if changing.testBit i then interWords ((branch p i).map fun a => sepWord x (RR i a))
  else sepWord x (R i)

def possible (p i : ℕ) : ℕ :=
  if changing.testBit i then unionWords ((branch p i).map (RR i))
  else R i

def avoid (p x i : ℕ) : ℕ :=
  if changing.testBit i then interWords ((branch p i).map fun a => domain ^^^ sepWord x (RR i a))
  else domain ^^^ sepWord x (R i)

def level : ℕ → List ℕ → ℕ
  | 0, _ => domain
  | _+1, [] => 0
  | k+1, a :: as => (a &&& level k as) ||| level (k+1) as

def sorted : List ℕ → Bool
  | [] => true
  | i :: is => match is with
    | [] => decide (i < 175)
    | j :: js => decide (i < j) && sorted (j :: js)

def check (p x y : ℕ) (J es : List ℕ) : Bool :=
  let m := 2^x ||| 2^y
  let k := J.length / 2
  sorted J && decide (1 ≤ k) &&
  (J.all fun i => (force p x i).testBit y) &&
  ((level 2 (J.map (force p x)) ||| m) == domain) &&
  ((level 2 (J.map (force p y)) ||| m) == domain) &&
  ((level k (J.map (possible p)) &&& (domain ^^^ (m ||| unionWords (es.map (fun z => 2^z))))) == 0) &&
  (es.all fun z => (level 2 (J.map (avoid p z)) ||| m) == domain)

def extract (n j : ℕ) := (n >>> (8*j+8)) % 256

def slot (p x y n : ℕ) : Bool :=
  check p x y ((List.range (n % 16)).map (extract n))
    ((List.range (n / 16 % 16)).map fun j => extract n (j+8))

def specials : ℕ := 0x2d2c2b2a17160800080000002d2c2b2a17160800080000002d2c2b2a17160800080000002d2c2b2a17160800080000002d2c2b2a17150800080000007a3d3c1f1e180b0408000000663d3c1f1e180b0408000000603d3c1f1e180b04080000003d3c2c1f1e180b04080000003d3c1f1e18160b04080000007a3d3c212019100408000000663d3c212019100408000000603d3c2120191004080000003d3c2c2120191004080000003d3c2120191610040800000000007a65643d3c120600000000006665643d3c120600000000006564603d3c1206000000000065643d3c2c1206000000000065643d3c16120600000000007a6d6c3d3c140600000000006d6c663d3c140600000000006d6c603d3c140600000000006d6c3d3c2c140600000000006d6c3d3c16140600000000007a3d3a171104060000000000663d3a171104060000000000603d3a1711040600000000003d3a2c1711040600000000003d3a171611040600413b00ac892d16150d092700413b00ac892d16150d092700413b00ac892d16150d092700413b00ac892d16150d092797413b00ac892d16150d093700001c00a3877a3d1309051700001c00a387663d1309051700001c00a387603d1309051700001c00a3873d2c1309051700001c00a3873d16130905170000000000aa7a653d0c04060000000000aa66653d0c04060000000000aa65603d0c04060000000000aa653d2c0c04060000000000aa653d160c04060000000000ad7a6d3d0c04060000000000ad6d663d0c04060000000000ad6d603d0c04060000000000ad6d3d2c0c04060000000000ad6d3d160c0406000069a0977a3c16130c0418000069a097663c16130c0418000069a097603c16130c0418000069a0973c2c16130c041800006900a0973c16130c0417

def verify (x y n : ℕ) : Bool :=
  if n % 16 = 0 then
    [1,2,3,4,5].all fun p => slot p x y ((specials >>> (96*(5*(n/16)+p-1))) % 2^96)
  else slot 0 x y n

def checkRow (x w : ℕ) : Bool :=
  (List.range x).all fun y => verify x y ((w >>> (96*y)) % (2^96))
end Verify
end OL
