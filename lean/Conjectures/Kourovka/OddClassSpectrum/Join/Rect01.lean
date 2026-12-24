import Mathlib.Data.Nat.Bitwise
namespace OddSpectrum.Join

def v0 (v : Nat) : Nat := Nat.div v 81
def v1 (v : Nat) : Nat := Nat.mod (Nat.div v 27) 3
def v2 (v : Nat) : Nat := Nat.mod (Nat.div v 9) 3
def v3 (v : Nat) : Nat := Nat.mod (Nat.div v 3) 3
def v4 (v : Nat) : Nat := Nat.mod v 3

def mkVec (a b c d e : Nat) : Nat :=
  Nat.add (Nat.mul 81 (Nat.mod a 3))
    (Nat.add (Nat.mul 27 (Nat.mod b 3))
      (Nat.add (Nat.mul 9 (Nat.mod c 3))
        (Nat.add (Nat.mul 3 (Nat.mod d 3)) (Nat.mod e 3))))

def vecAdd (x y : Nat) : Nat :=
  mkVec (Nat.add (v0 x) (v0 y)) (Nat.add (v1 x) (v1 y))
    (Nat.add (v2 x) (v2 y)) (Nat.add (v3 x) (v3 y)) (Nat.add (v4 x) (v4 y))

def vecNeg (x : Nat) : Nat :=
  mkVec (Nat.mul 2 (v0 x)) (Nat.mul 2 (v1 x))
    (Nat.mul 2 (v2 x)) (Nat.mul 2 (v3 x)) (Nat.mul 2 (v4 x))

def vecDot (x y : Nat) : Nat :=
  Nat.mod (Nat.add (Nat.mul (v0 x) (v0 y))
    (Nat.add (Nat.mul (v1 x) (v1 y))
      (Nat.add (Nat.mul (v2 x) (v2 y))
        (Nat.add (Nat.mul (v3 x) (v3 y)) (Nat.mul (v4 x) (v4 y)))))) 3

def isRay5 (v : Nat) : Bool :=
  Nat.ble v 242 &&
  (let a := v0 v; let b := v1 v; let c := v2 v; let d := v3 v; let e := v4 v
   bif Nat.beq a 0 then
     bif Nat.beq b 0 then
       bif Nat.beq c 0 then
         bif Nat.beq d 0 then Nat.beq e 1 else Nat.beq d 1
       else Nat.beq c 1
     else Nat.beq b 1
   else Nat.beq a 1)

def vec2 (v : Nat) : Nat :=
  Nat.add (v0 v)
    (Nat.add (Nat.shiftLeft (v1 v) 2)
      (Nat.add (Nat.shiftLeft (v2 v) 4)
        (Nat.add (Nat.shiftLeft (v3 v) 6) (Nat.shiftLeft (v4 v) 8))))

def rays13 : List Nat := [1,3,4,5,9,10,11,12,13,14,15,16,17]

def radical5 (y : Nat) : Nat :=
  let u := Nat.div y 9
  let v := Nat.mod (Nat.div y 3) 3
  let w := Nat.mod y 3
  mkVec (Nat.mul u v) (Nat.mul u w) (Nat.mul v w)
    (Nat.add (Nat.mul u u) (Nat.mul 2 (Nat.mul v v)))
    (Nat.add (Nat.mul v v) (Nat.mul 2 (Nat.mul w w)))

def P0 : Nat := 0x2108210800000000
def P1 : Nat := 0x2080410082000000
def P2 : Nat := 0x1100410000010400
def P3 : Nat := 0x42110840
def P4 : Nat := 0x4000884000022

def rayRadCoord (k : Nat) : Nat :=
  rays13.foldr (fun y acc =>
    let g := radical5 y
    let c := match k with
      | 0 => v0 g | 1 => v1 g | 2 => v2 g | 3 => v3 g | _ => v4 g
    Nat.add c (Nat.shiftLeft acc 5)) 0

theorem P_spec :
    P0 = rayRadCoord 0 ∧ P1 = rayRadCoord 1 ∧ P2 = rayRadCoord 2 ∧
    P3 = rayRadCoord 3 ∧ P4 = rayRadCoord 4 := by
  decide +kernel

def trit (x k : Nat) : Nat := Nat.mod (Nat.land (Nat.shiftRight x (Nat.mul 5 k)) 31) 3

def chart (x : Nat) : Nat :=
  Nat.add (Nat.mul (v0 x) P0)
    (Nat.add (Nat.mul (v1 x) P1)
      (Nat.add (Nat.mul (v2 x) P2)
        (Nat.add (Nat.mul (v3 x) P3) (Nat.mul (v4 x) P4))))

def zCount (v : Nat) : Nat :=
  let vec := chart v
  Nat.rec (motive := fun _ => Nat) 0 (fun j r =>
    bif Nat.beq (trit vec j) 0 then Nat.add r 1 else r) 13

def rays121 : List Nat := [1,3,4,5,9,10,11,12,13,14,15,16,17,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161]

def rays121Mask : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun v acc =>
    bif isRay5 v then Nat.lor acc (Nat.shiftLeft 1 v) else acc) 243

def listBitMask (xs : List Nat) : Nat :=
  xs.foldr (fun v acc => Nat.lor (Nat.shiftLeft 1 v) acc) 0

theorem rays121_spec :
    Nat.beq rays121.length 121 && Nat.beq (listBitMask rays121) rays121Mask = true := by
  decide +kernel

def negMod3 (x : Nat) : Nat := Nat.mod (Nat.mul 2 x) 3

def packTail (h s : Nat) : Nat :=
  Nat.add (negMod3 (v0 h))
    (Nat.add (Nat.shiftLeft (negMod3 (v1 h)) 5)
      (Nat.add (Nat.shiftLeft (negMod3 (v2 h)) 10)
        (Nat.add (Nat.shiftLeft (negMod3 (v3 h)) 15)
          (Nat.add (Nat.shiftLeft (negMod3 (v4 h)) 20)
            (Nat.shiftLeft (Nat.mod s 3) 25)))))

structure Choices where
  h : Nat
  e : Nat
  init : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  signs : Nat

def signAt (b j : Nat) : Nat := Nat.add 1 (Nat.land (Nat.shiftRight b j) 1)

def packedLane (s : Choices) (i : Nat) : Nat :=
  Nat.add (Nat.shiftLeft s.init 25)
    (Nat.add (Nat.mul s.a (signAt i 0))
      (Nat.add (Nat.mul s.b (signAt i 1))
        (Nat.add (Nat.mul s.c (signAt i 2)) (Nat.mul s.d (signAt i 3)))))

def indexOf (t : Nat) : Nat :=
  Nat.add (Nat.mul 81 (trit t 0))
    (Nat.add (Nat.mul 27 (trit t 1))
      (Nat.add (Nat.mul 9 (trit t 2)) (Nat.add (Nat.mul 3 (trit t 3)) (trit t 4))))

def mark (t : Nat) : Nat := bif Nat.beq (Nat.mod t 3) 0 then 4096 else 4097

def cell (x phase col : Nat) : Nat :=
  Nat.shiftLeft (mark phase) (Nat.mul 24 (Nat.add (Nat.mul 3 col) (Nat.mod x 3)))

def entries (s : Choices) (vec phi j : Nat) : Nat :=
  let g := trit vec j
  let e := trit s.e j
  let h := trit s.h j
  Nat.add (cell (Nat.sub (Nat.add g 3) h) (Nat.add phi e) j)
          (cell (Nat.add g h) (Nat.sub (Nat.add phi 3) e) j)

def frequencies (s : Choices) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i z =>
    let u := packedLane s i
    let vec := chart (indexOf u)
    let phi := trit u 5
    Nat.add z (Nat.rec (motive := fun _ => Nat) 0
      (fun j r => Nat.add r (entries s vec phi j)) 13)) s.signs

def origin (s : Choices) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i z =>
    let u := packedLane s i
    Nat.add z (Nat.shiftLeft (Nat.mul 81 (mark (trit u 5))) (Nat.mul 24 (indexOf u)))) s.signs

def word24 (p j : Nat) : Nat := Nat.land (Nat.shiftRight p (Nat.mul 24 j)) 16777215

def runAt (weights orig v : Nat) : Nat :=
  let vec := chart v
  Nat.rec (motive := fun _ => Nat) (word24 orig v)
    (fun j r => Nat.add r (word24 weights (Nat.add (Nat.mul 3 j) (trit vec j)))) 13

structure TplSpec where
  is5 : Bool
  h4 : Nat
  s4 : Nat
  h5 : Nat
  s5 : Nat
  l0 : Nat
  l1 : Nat
  l2 : Nat
  evec : Nat
  hProj : Nat
  eProj : Nat
  k0 : Nat
  u0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat

def vecScale (s x : Nat) : Nat :=
  mkVec (Nat.mul s (v0 x)) (Nat.mul s (v1 x))
    (Nat.mul s (v2 x)) (Nat.mul s (v3 x)) (Nat.mul s (v4 x))

def evalLin (l0 l1 l2 y : Nat) : Nat :=
  vecAdd (vecScale (Nat.div y 9) l0)
    (vecAdd (vecScale (Nat.mod (Nat.div y 3) 3) l1) (vecScale (Nat.mod y 3) l2))

def dot3 (e y : Nat) : Nat :=
  Nat.mod (Nat.add (Nat.mul (Nat.div e 9) (Nat.div y 9))
    (Nat.add (Nat.mul (Nat.mod (Nat.div e 3) 3) (Nat.mod (Nat.div y 3) 3))
      (Nat.mul (Nat.mod e 3) (Nat.mod y 3)))) 3

def checkTplSpec (t : TplSpec) : Bool :=
  let hp := rays13.foldr (fun y acc =>
    Nat.add (vecDot (evalLin t.l0 t.l1 t.l2 y) (radical5 y)) (Nat.shiftLeft acc 5)) 0
  let ep := rays13.foldr (fun y acc =>
    Nat.add (dot3 t.evec y) (Nat.shiftLeft acc 5)) 0
  let k := Nat.rec (motive := fun _ => Nat) 0 (fun j r =>
    bif Nat.beq (trit hp j) 0 then Nat.add r 1 else r) 13
  let u := Nat.rec (motive := fun _ => Nat) 0 (fun j r =>
    bif Nat.beq (trit hp j) 0 && !(Nat.beq (trit ep j) 0) then Nat.add r 1 else r) 13
  Nat.ble t.h4 242 && Nat.ble t.s4 2 && Nat.ble t.h5 242 && Nat.ble t.s5 2 &&
  Nat.ble t.l0 242 && Nat.ble t.l1 242 && Nat.ble t.l2 242 && Nat.ble t.evec 26 &&
  Nat.ble t.r1 2 && Nat.ble t.r2 2 && Nat.ble t.r3 2 &&
  Nat.beq t.hProj hp && Nat.beq t.eProj ep && Nat.beq t.k0 k && Nat.beq t.u0 u

def tpl0 : TplSpec := ⟨false,3,0,0,0,119,64,192,3,0x200802000020,0x2108210800008420,9,6,0,0,0⟩
def tpl1 : TplSpec := ⟨true,42,1,42,1,119,64,192,4,0x200802000020,0x1008020882000821,9,6,0,0,0⟩
def tpl2 : TplSpec := ⟨true,42,0,42,0,18,131,177,4,0x8200044000020,0x1008020882000821,8,5,1,2,1⟩
def tpl3 : TplSpec := ⟨true,51,0,51,0,169,61,59,1,0x2084400844210041,0x2080410082010401,2,2,1,2,1⟩

theorem tpls_ok :
    checkTplSpec tpl0 && checkTplSpec tpl1 && checkTplSpec tpl2 && checkTplSpec tpl3 = true := by
  decide +kernel

def lowChoices1 (t : TplSpec) (h2 s2 h3 s3 s1 : Nat) : Choices :=
  bif t.is5 then
    ⟨t.hProj, t.eProj, s1, packTail h2 s2, packTail h3 s3, packTail t.h4 t.s4, packTail t.h5 t.s5, 16⟩
  else
    ⟨t.hProj, t.eProj, s1, packTail h2 s2, packTail h3 s3, packTail t.h4 t.s4, 0, 8⟩

def lowChoices2 (t : TplSpec) (h3 s3 s2 : Nat) : Choices :=
  bif t.is5 then
    ⟨t.hProj, t.eProj, s2, packTail h3 s3, packTail t.h4 t.s4, packTail t.h5 t.s5, 0, 8⟩
  else
    ⟨t.hProj, t.eProj, s2, packTail h3 s3, packTail t.h4 t.s4, 0, 0, 4⟩

def lowChoices3 (t : TplSpec) (s3 : Nat) : Choices :=
  bif t.is5 then
    ⟨t.hProj, t.eProj, s3, packTail t.h4 t.s4, packTail t.h5 t.s5, 0, 0, 4⟩
  else
    ⟨t.hProj, t.eProj, s3, packTail t.h4 t.s4, 0, 0, 0, 2⟩

def highChoices4 (t : TplSpec) : Choices :=
  bif t.is5 then
    ⟨t.hProj, t.eProj, t.s4, packTail t.h5 t.s5, 0, 0, 0, 2⟩
  else
    ⟨t.hProj, t.eProj, t.s4, 0, 0, 0, 0, 1⟩

def highChoices5 (t : TplSpec) : Choices :=
  ⟨t.hProj, t.eProj, t.s5, 0, 0, 0, 0, 1⟩

def placeC1 (cfg : Choices) (rem start acc pts n : Nat) : Nat :=
  bif Nat.beq n 0 then acc else
    let weights := frequencies cfg
    let orig := origin cfg
    Nat.rec (motive := fun _ => Nat) acc (fun j r =>
      let v := Nat.land (Nat.shiftRight pts (Nat.mul 8 j)) 255
      bif Nat.ble v 242 then
        let code := runAt weights orig v
        let p := Nat.shiftRight code 12
        let x := Nat.div p 3
        let y := Nat.land code 4095
        let a := Nat.mul 2 x
        let move := Nat.add (Nat.mul 2757 x) (Nat.add y 65)
        bif Nat.beq (Nat.mod p 3) rem && Nat.ble a (Nat.add y 65) &&
            Nat.ble y (Nat.add a 65) && Nat.ble start move then
          Nat.lor r (Nat.shiftLeft 1 (Nat.sub move start))
        else r
      else r) n

def placeD (b factor cap dMask hVec rem start : Nat) (cfg : Choices) (pts n : Nat) : Nat :=
  bif Nat.beq n 0 then 0 else
    let weights := frequencies cfg
    let orig := origin cfg
    Nat.rec (motive := fun _ => Nat) 0 (fun j r =>
      let d := Nat.land (Nat.shiftRight pts (Nat.mul 8 j)) 255
      bif Nat.beq (Nat.land (Nat.shiftRight dMask d) 1) 1 then
        let v := vecAdd hVec d
        let code := runAt weights orig v
        let p := Nat.shiftRight code 12
        let x := Nat.div p 3
        let y := Nat.land code 4095
        let a := Nat.mul 2 x
        let move := Nat.mul factor (Nat.add (Nat.mul 2757 x) (Nat.add y cap))
        bif Nat.beq (Nat.mod p 3) rem && Nat.ble a (Nat.add y cap) &&
            Nat.ble y (Nat.add a cap) && Nat.ble start move then
          Nat.lor r (Nat.shiftLeft b (Nat.sub move start))
        else r
      else r) n

structure LowPair where
  h2 : Nat
  s2 : Nat
  base1 : Nat
  base2 : Nat
  c10 : Nat
  n10 : Nat
  c11 : Nat
  n11 : Nat
  c12 : Nat
  n12 : Nat
  d2s : Nat
  n2 : Nat

structure LowCluster where
  h3 : Nat
  s3 : Nat
  init : Nat
  outerBase : Nat
  d3s : Nat
  n3 : Nat
  pairs : List LowPair

def pairBits (t : TplSpec) (maskA h3 s3 init outerBase : Nat) (p : LowPair) : Nat :=
  let sumBase := Nat.add (Nat.add p.base1 p.base2) outerBase
  bif Nat.ble p.h2 242 && Nat.ble p.s2 2 && Nat.ble init sumBase then
    let a0 := placeC1 (lowChoices1 t p.h2 p.s2 h3 s3 0) t.r1 p.base1 0 p.c10 p.n10
    let a1 := placeC1 (lowChoices1 t p.h2 p.s2 h3 s3 1) t.r1 p.base1 a0 p.c11 p.n11
    let a2 := placeC1 (lowChoices1 t p.h2 p.s2 h3 s3 2) t.r1 p.base1 a1 p.c12 p.n12
    let w := placeD a2 9 65 maskA p.h2 t.r2 p.base2 (lowChoices2 t h3 s3 p.s2) p.d2s p.n2
    Nat.shiftLeft w (Nat.sub sumBase init)
  else 0

def clusterBits (t : TplSpec) (maskA maskB : Nat) (c : LowCluster) : Nat :=
  bif Nat.ble c.h3 242 && Nat.ble c.s3 2 then
    let a := c.pairs.foldr (fun p r => Nat.lor (pairBits t maskA c.h3 c.s3 c.init c.outerBase p) r) 0
    let w := placeD a 81 9 maskB c.h3 t.r3 c.outerBase (lowChoices3 t c.s3) c.d3s c.n3
    Nat.shiftLeft w c.init
  else 0

def combineLow (t : TplSpec) (maskA maskB : Nat) (cs : List LowCluster) : Nat :=
  cs.foldr (fun c r => Nat.lor (clusterBits t maskA maskB c) r) 0

def lowMask (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

def rectangle (x yOff w h : Nat) : Nat :=
  let rep := Nat.div (lowMask (Nat.mul 2759 w)) (lowMask 2759)
  Nat.shiftLeft (Nat.mul (lowMask h) rep) (Nat.add (Nat.mul 2759 x) (Nat.add yOff 355))

def rectsMask (rs : List (Nat × Nat × Nat × Nat)) : Nat :=
  rs.foldr (fun r acc => Nat.lor (rectangle r.1 r.2.1 r.2.2.1 r.2.2.2) acc) 0

def encloses (bits mask : Nat) : Bool := Nat.beq (Nat.land bits mask) mask

def symMask (xs : List Nat) : Nat :=
  xs.foldr (fun d r => Nat.lor (Nat.lor (Nat.shiftLeft 1 d) (Nat.shiftLeft 1 (vecNeg d))) r) 0

def A0 : List Nat := [5,13,17,28,29,37,38,40,41,43,44,46,47,49,50,52,53,93,96,102,105,111,114,117,120,123,126,129,132,138,141,144,147,150,153,156,159]
def A1 : List Nat := [13,17,28,29,46,47,49,50,52,53,82,85,100,102,105,106,111,112,114,115,117,118,120,121,123,124,144,145,147,148,150,151,153,154,156,157,159,160]
def A3 : List Nat := [13,17,28,29,37,38,40,41,43,44,83,89,101,102,104,105,117,119,120,122,123,125,126,128,129,131,132,134,138,140,141,143,144,146,147,149,150,152]
def D4 : List Nat := [5,12,13,15,17,28,29,30,33,37,38,40,41,43,44,46,47,49,50,52,53,82,83,85,89,91,92,93,95,96,97,100,101,102,104,105,106,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161]
def AUnion : List Nat := [5,13,17,28,29,37,38,40,41,43,44,46,47,49,50,52,53,82,83,85,89,93,96,100,101,102,104,105,106,111,112,114,115,117,118,119,120,121,122,123,124,125,126,128,129,131,132,134,138,140,141,143,144,145,146,147,148,149,150,151,152,153,154,156,157,159,160]

def maskA0 : Nat := 0x12492482492490482400092492412492482412001b6db01b6db60344220a0
def maskA1 : Nat := 0x5b40168b6db4000036411b6db00001b6d8650002400db01b6c00034422000
def maskA3 : Nat := 0x36db6006d801b00065048016db45b6da003600209b60001801b6034422000
def maskD4 : Nat := 0x7fffff8ffffff0ee7745bfffffc7fffff8773ba2db6db13b6db627562b0a0

def allD4 (xs : List Nat) : Bool :=
  xs.all (fun d => isRay5 d && Nat.beq (zCount d) 4)

theorem A_sets_ok :
    allD4 A0 && allD4 A1 && allD4 A3 && allD4 D4 && allD4 AUnion &&
    Nat.beq maskA0 (symMask A0) && Nat.beq maskA1 (symMask A1) &&
    Nat.beq maskA3 (symMask A3) && Nat.beq maskD4 (symMask D4) = true := by
  decide +kernel

def coord2 (a i : Nat) : Nat := Nat.land (Nat.shiftRight a (Nat.mul 2 i)) 3
def fieldSub (x y : Nat) : Nat := Nat.mod (Nat.sub (Nat.add 6 x) y) 3

def det2 (a b i j : Nat) : Nat :=
  fieldSub (Nat.mul (coord2 a i) (coord2 b j)) (Nat.mul (coord2 b i) (coord2 a j))

def place2 (i x : Nat) : Nat := Nat.shiftLeft x (Nat.mul 2 i)

def column (a b i j q k : Nat) : Nat :=
  Nat.lor (place2 k q) (Nat.lor (place2 i (det2 a b j k)) (place2 j (det2 a b k i)))

def restricted (a b : Nat) : Nat :=
  let u := fieldSub (det2 a b 0 1) (det2 a b 2 4)
  let v := fieldSub (Nat.add (det2 a b 1 3) (det2 a b 1 4)) (det2 a b 0 2)
  let w := fieldSub (det2 a b 1 2) (det2 a b 0 3)
  Nat.add u (Nat.add (place2 1 v) (place2 2 w))

def determinant (a b c : Nat) : Nat :=
  Nat.mod (Nat.add (Nat.mul (coord2 a 0) (det2 b c 1 2))
    (Nat.add (Nat.mul (coord2 a 1) (det2 b c 2 0)) (Nat.mul (coord2 a 2) (det2 b c 0 1)))) 3

def digit3 (c d : Nat) : Nat := Nat.land (Nat.shiftRight c d) 7

def pivots10 : Nat := 0x1111b2228434d08620cc61168c111623284688

def checkWithPivot (a2 b2 idx : Nat) : Bool :=
  let p := Nat.shiftRight pivots10 (Nat.mul 15 idx)
  let i := digit3 p 0
  let j := digit3 p 3
  let q := det2 a2 b2 i j
  bif Nat.beq q 0 then false else
    let x := column a2 b2 i j q (digit3 p 6)
    let y := column a2 b2 i j q (digit3 p 9)
    let z := column a2 b2 i j q (digit3 p 12)
    let d := determinant (restricted x y) (restricted x z) (restricted y z)
    !(Nat.beq d 0)

def findPivot (a2 b2 : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 10 (fun idx acc =>
    bif Nat.ble acc 9 then acc else
      let p := Nat.shiftRight pivots10 (Nat.mul 15 idx)
      bif Nat.beq (det2 a2 b2 (digit3 p 0) (digit3 p 3)) 0 then 10 else idx) 10

def isCompat2 (a2 b2 : Nat) : Bool :=
  let idx := findPivot a2 b2
  bif Nat.ble idx 9 then checkWithPivot a2 b2 idx else false

def isCompat (a b : Nat) : Bool := isCompat2 (vec2 a) (vec2 b)

def rays121Vec2 : List Nat := rays121.map vec2

def compatRowAux (a2 : Nat) : List Nat -> Nat
  | [] => 0
  | b2 :: bs =>
    let rest := compatRowAux a2 bs
    Nat.add (bif isCompat2 a2 b2 then 1 else 0) (Nat.shiftLeft rest 1)

def compatRow (a : Nat) : Nat := compatRowAux (vec2 a) rays121Vec2

def compatRows : List Nat := [0x15eaf286bd5e50a8543ff50a87ffff7,
  0x1f5ddd7c5cc6740b98ce8eddf76ec6a,
  0xc6173a377f5afb185ce8bef6f6e2ea,
  0x1afb85c1ef98cc57dd0e8b7dbf31b7a,
  0x1987be62e1afb83a2bee86fb7ee1b7a,
  0x1f98e54b13fc551c5c9faeda577ded3,
  0x1fcc4aaa39f9a9390e3fabec8fecfb3,
  0xef628ae8deed4079e0feb7e0fdbf66,
  0xfb6350f31b7b80745ded7ee1776f7a,
  0x1b7cc5c18cfba18b83bedf58cfebafa,
  0x1eea36a18aef15bc03cfe6f8d5f7be6,
  0x71fd393f3528e62555fc4af6f7cfb3,
  0x152fcc73f471722ab13fc91df7eded3,
  0x1e7f3c1de2b62d1b51eec1dbfdbbe6,
  0x170dbe63da2e0ed0d8cfbc2bf777afa,
  0x2ef68776f70cc31a86fb19fafeaf7a,
  0x2b77b15fc1e786a28dee1ab7df7f66,
  0xf7b45a2d0f7b467f3f68d857f60efc,
  0xd8d7b635ed86c5deeed8afec360efc,
  0x1bb3675cd9bbeb9b0d86c5357ff2a69,
  0xcafacffeaca9fb2994caafa9bf2a69,
  0x35dbe0e8df6785dd8bf30f6a37dee6,
  0x1edf6a307b71ae7c57bdd407b7cfe6,
  0x1f92d533f929d1196f7ee5a347f5f35,
  0x1fa68ad3f34c2d22fbafe68ad3f5bd5,
  0x1f6a33c36e35c1b16eff3a33c3ecfe6,
  0xef6c5a3e6360db0f76fda2e1b7af7c,
  0x1b7c18d77c1ed40af3fbd7851bedee6,
  0x1bdc3515df686c0b7ebebc35177bafc,
  0x1524af5fedb738b9247e75554bf5f63,
  0x652d1ffdcef94ad299fcd1197cfee5,
  0x1238e4ff6fbec4a5554bf8e393f9f63,
  0x6cca6bff3e7b0b2a1afdca14f76bf9,
  0x1ecde153cd5e5f42be4fa2a7b379e67,
  0x1fab09b3770def584d9fa997e728fd9,
  0x99fd651fa53ef1b3f2cab0ccbf9bb9,
  0xf7fb6146743b831b6ff5b877b7cc6a,
  0xfe7b8b45b45b45a3bcfec33bfd786c,
  0xdbb9bd47e00fc6addcdb7aedb3bc70,
  0x1bb19e637c1ddbe145daf6377b31f6a,
  0x1ffff803fe00ff803ffff007ffffff0,
  0xc3f5da1fc1b77e1bbcd8618d9efeec,
  0x1f27d42abcbef36f0a9ec7d42be5e67,
  0x99fe328a7f5bf32933fcfce5264fd9,
  0x185fadc287f6dbb1866f7bf0bae1f6a,
  0x1ffff80001ffffffc01ffff803ffff0,
  0x1bed78cc3b85cc6dc5dbbbf663ecc6a,
  0x1aff730c36c36c5f9b1ee778d9fb86c,
  0x1b7fb1c52b52ebc8dc9e772473f9be3,
  0x1f95fa6595327b9b0a7eb29e5377e79,
  0x1bedbe2639239faa92abfa92abf5be3,
  0xfe77b45174ce7e88b5fa32e8bcefe5,
  0xbeaf799f5f28515379ecf615378be7,
  0x1eb86dfac3fc9932bf26c99587f9f59,
  0x1f529dfbf8996526595fcfcccb29eb9,
  0x1f6a1edfeb85b80cd8cf7ef31b31bea,
  0x1eea2bbc5afd6c0dafd681b30deefec,
  0x1ff007ffffff00003ffffff803ffff0,
  0x1850ee635fbe198bb6fbbef5c37c2ea,
  0x1c7007e2db9dd5bd5dd6ddb3d73a3f0,
  0xc30db63ddaf61b62fdee77e1bd636c,
  0x15ef32fb79ec2a7ca14fa853ebe4be7,
  0x10dddf7ac3fa361b2c3faca7e665eb9,
  0x14319dc3ecf7c2edd8df5cc5fbec2ea,
  0x14516da1eefe16f7ad0fe1b3bdfa36c,
  0x1ddf6dc67bbcc0bb0baf175fae1bea,
  0xfffffffff007fc01ff007ffffff0]

def checkCompatRowsAux : List Nat -> List Nat -> Bool
  | [], [] => true
  | a :: as, r :: rs => Nat.beq (compatRow a) r && checkCompatRowsAux as rs
  | _, _ => false

theorem compatRows_ok : checkCompatRowsAux AUnion compatRows = true := by
  decide +kernel

def compatCols0 : Nat := 0xf7ef8567b1ffcc03ff3416a1779c3efb79fd55f73e7b73a6942d2fcdfe67a9b3dbeefb6f1ba2b530baaafcef6f35d1f6dfef48b5a137b33c7f87f81ed77f33d1dca5316e99edf3dfcb6bdf71f6d175ad19e8696f3d995ceaf865ed8aa8a8a92b2eedc2e1766fcebe3c8e8c8c89a9ad581f19802aca3100f145c5ce060de9dfdb3eafa2fdff2c4c651bf4cfe0fe7e07bbeef332ba6d61179677bb7df365ea3ffeca3e67299d8597f9e689fdfce3303ff32a60a7b9fd98ddefe9aaeff9b6db0368b37cbc7bfd16df5dbeedf279532c3754cffac45ee60fb6ec2aca4a4666ac34fb715b3bbdd3e4ae43434332b98dd08f0082ee880664535363302b0da1da0218bedb38aa4892ae47cfba198b39b6511816a24892a3735a9f6ea3cefbccb794724c97924a6d03736021be1d278ab49245e07d0aefb0a7b459b300da0492543f1cdfb8da39b3c6ff7345a4927d24a3ab73f3b61fffffffffb6b6afffffffffffffef59dedce1b6b6affffe7bdd4fe06ef5d7c9c3b7b7ec3017eca639772e98d1bccc7ff300ffd0bd3593cd5aee9c6bb7e71981ffa775969bb975e2ab6ba00000ffffe8decae738aa797936bf83f9f81ef24657b25faccb578db8ff0ff03d9abd5753aea79ad56e000007ffffffffdf7feff7ffffefe3e3cdb68fbf7ffffdffffffbefe3e3e76da9558ef5d73b954fd759c00003cf0f16ef376b9afffffffd807ffe678ffddfffffb5ea6dadd9ff00f3f32ffffffdefffffffdfbe00000db79d8d80618f12127c9207ffffffffe4e4e01861
def compatCols1 : Nat := 0xffb35f8ad03ffc3f03cdbafb34b300fffbfe55117e1fcf94cbee26d31bf6dae54716ff95bd99ecb46de15ccf9f396d7302d9c3f984db88fdf3f03f00fffd91f7c43f7a4e161f73e5bb76af2b717c2f2dbb9ee850ea7edd4d9cadcfd524ab6aeac33be57f6f2b9915b7d91769edafa6b856af33cffdb31ccf03c2007030cfcb019f6cfdd6ead573ff3f6ba786e7bf3ffffffffff45db5ccfa1e7aadef3b7ce5fef17c4777e367ebebb2875b3dcfd991efff03c303ef2cda8533fdb03ef7abeed156f36efa4db6b32df9bf668bf9117d3b674b1eb3c6a527fb9f4794a334fb650ccba639acadbdb562945edc62e79aa6b6c5973c0cc023c80cf303802330c3ca30ad01b006d4b6253c9ceab8ce939cedfc28f68a6db4060404e9226338f7ee547bd47f5e161179e49124f4946dbb6fdda14ded4c4f53aeacaee34aef75b85601bb43d0209afae5c7e53dfabba2c5f3d5779b492927d4a36e763f670fd5fffcffefbefbbffffffffffffef52fe61b0efbefb7fffc9fcf5a70ed4ed6cf034d34de1801f73ba939c6d58bdcd9015541803d8ac635f263be1f15c6d55405000f6bd672ea799f9a3a96d0000000fff64b71cd77aecfd0ce6bfffffffffff2ad887977c7693ebbfc0fc03fffc97d6ceedf4cf253d7aaaaaa9fffdf7ffff7fedfffffff7f4aa1deda3f6edffffbfffdf7fefe8dfdd9ad4b3b9db85ce762cb72b3a28a2a2f0f21b97d2ecccfffffff622b777731fffcfffffb9bf2d335cdfd8ab93cbdffffefefffdf7fff7e28a2895bc79e7a2363c92492f6405555558ffc30c3f1830
def compatCols3 : Nat := 0x1e7f51b33dfffffffffeea26d7ef33ff957cfd4ff6deb5b927ba6d7bf1fdf05e367b779f3ef1ba3bbec1d5157ebebcd40ffe7dde91e6fb9eb300ffff0c0fcdcf7d64771aee3453347fe14bb6a7fe7ea68bdb9ce271a5f41764b9df7a278d8aab99a965973c54a3ed9beb51bbd1de983c139acf000f98013c330023c4cfc0c88c1f90547f3ebfb033ff96bc878d6d33f003ffc0f3d73fbe2bbbec7a94b3f951eebd979a9fde547727639f85bdf78510fefc3f003ffc99b871f73e58f018fe9b33f3e5b6ea09c67df3c87d1f2dbe5ed9f2f26e4eb623aa175f7aa7ba2bf7ba4559aebb856ad463fd8ad951fe7d72b83ceabde5703cfcc200b3f3f37b32c3ccc1ac0809e7904048b1ff1e8aa12b866e3e53f92a1ce670e4006d4c9ab2e673512f7625e7537eb7751c61618f494e4009fd021f58afd855bae1acf1f79151f64f6e7a79fdda2b8cbadb8ef551f2de6fea53dee8b61861bd4a3bbed4a1b0fffffffffefbbef7fffffff57cffdec7adf670efbbef7ffef5bd4d3c0f3fc6ce9c1c771ce1807d1e19b5dff1af89399fffffffffeb9fce81e6799f367aeff0fc00ffff67c65bbbbc6f702f5daaaaa97fff2b4dfc4e7939275f36950015a00f4b24acfc9533cbe371b015554003e539bdda9d9b25fb25b80000003ffffdf7ff7ffffe7ffff7a37d8aeda39ffe7fffb7dfffffeffd7a1f5ad46e78bf85cf8e6e4b2b3a2a8a12f0ce7b7b935c3ffffffff4aa7fde4f1ffcfcffffadd39272ec7f4a8adccbdfffdffdffffdffbfbca228a55bcd8b6d9363e18861f6405555568ffc3f0c31830

def colAt (cols w r : Nat) : Nat :=
  Nat.land (Nat.shiftRight cols (Nat.mul w r)) (lowMask w)

def findRow (a : Nat) : List Nat -> List Nat -> Nat
  | x :: xs, r :: rs => bif Nat.beq x a then r else findRow a xs rs
  | _, _ => 0

def colsMatchRowsAux (cols w : Nat) : List Nat -> Nat -> Bool
  | [], _ => true
  | a :: as, i =>
    let row := findRow a AUnion compatRows
    let okRow := Nat.rec (motive := fun _ => Bool) true (fun r acc =>
      acc && Nat.beq (Nat.land (Nat.shiftRight (colAt cols w r) i) 1)
                     (Nat.land (Nat.shiftRight row r) 1)) 121
    okRow && colsMatchRowsAux cols w as (Nat.add i 1)

theorem compatCols_ok :
    colsMatchRowsAux compatCols0 37 A0 0 &&
    colsMatchRowsAux compatCols1 38 A1 0 &&
    colsMatchRowsAux compatCols3 38 A3 0 = true := by
  decide +kernel

def lowRects0 : List (Nat × Nat × Nat × Nat) := [(568,575,100,881),(571,641,260,767),(574,641,330,764),(690,630,150,775),(719,586,110,867)]
def lowRects1 : List (Nat × Nat × Nat × Nat) := [(820,745,820,601),(898,639,730,707),(924,639,600,734),(1074,595,450,778),(1091,559,350,814),(1108,595,520,751),(1166,513,250,860)]

def lowData0 : List LowCluster := [
⟨104,0,1330771,1117719,0x69d58278ae75b09fca99b5d66a9c65cdd364d0cf689d9e96a0bbc9,27,[
  ⟨154,0,38688,174375,0xccc6d1e5e8e7e2e1e0aeb3adabb8bbcdb4baa2f13beed938b9,25,0x0,0,0x797c768381867e97919c9f8b8e89605a676a6964cdccc7c6d4d2c5cae6e8e7e2e1efedf1f2ecaeb3adabb8b7b5b4d9a2282954eec07a221cd8cba046d3db6d4e4a483a3b3de95f38e5c98deb1696c419a6bf66b2b1d670e4d7e0ddb0dad595dfeacfc8bd1d88dea5bbd1aaaff0b9,110,0x471dcc445037c9b7416fc6846011329f0569edc066408deac39699b1d535d29c2f38,34⟩,
  ⟨154,1,38685,174411,0xc7ccd4e7e1f2b0aeb3adb7cdb4a6a24e3be9c938,20,0x0,0,0x797c82838186807e706d6c949c9f9b895a676a696458cbcdccc6d4d6d7d5c2bebde6e8e7e2e1f2ece0d9d8b0aeb3acadb7b4a6aaa8b529347a33d0ce22231c1dca4442478feecf3b39e3ed38e5eb16178c0308d152a7a1c76093a497e9db765f4fe4ddb1aff0b812bb5ebadaf1a0d275ead3de87373cbc0ca90ec4c9b24eef63b9,129,0x1d47504d4a11c9b7444137dedbd2e432250535ed96e79fd56f8d4060c3938a7226386984f09cc066,40⟩,
  ⟨154,2,38688,174420,0xc7c6bee8e7e2e1f1f2eceee0d8b0aeb2b3adb8b7bbcdb4d9a9a2503b38c4ac,31,0x0,0,0x7981807e6c94979ca0a19b8b8e89625a676a696451cacdc7c6d4d6d7c2bee8e7e2e1eff2f0ece9dbe0d9b0aeb2b3adb8b7bbb5b4a6a7a9a3a2d331f17122231c1d1b4344d59dc0de50a44aed3a3bc13d3c3738e5e6c411eb8d6e19561204d107088883acc5d8e4ee476dddaf34c9da93aadfceeac390d2875f5e789aabba7327bfbc,130,0xcfe184d2e4d56011c0666f69ccc649445dea96f09399299f38c9b78dedc39c05,32⟩,
  ⟨104,0,38686,174366,0xcaccc6d2c2c5c3e5e8ebddafaeb3b1acadabcdbf41c1eff2d1ecea37c73615b0080200,35,0x0,0,0x7a78768381867e6d9691909d9e9c9f9a8b8c8a8e8f885e5b5a676866646b545d5351cdceccc7d2d7cfc0c4c5c3bde5edf0ebeadcdbded8afaed1b3b1acabb8b5b4a3a4d52b2c7324efe9e87c6ce14041d44d4b4e497999e7cb3dc6373836bb161560b93c63b06a010200c87beee0a9df1dbc45e6aabad911f1e39587c16f23d3be61e2a2b7090e1ec9,137,0x2807052e31aec0349ceaf0cfcc43990d9f37669346b781c390d596e1e7c61c16,32⟩,
  ⟨104,1,38686,174393,0xcec7c0c5c3e5e8dde0afaeb3b1acada340de393815070802,24,0x0,0,0x797b768381847f7e707394919d9e9ca19f9a998b8a8e8f8d885e5b676866646b63545753cacdcec7c6d1c0c3e5e6e9f2ebeae0dedcafb0aeb3b1acabb4a8a4db2b246d35edc1a0211d8c404cf0d53e36b959046a08010200e889a3ccc8cb4bd24fc5ee96e4dff1a9daadb2623c6eaa58bbbc30bad9d4bf3f7ae3a7872aef43ecd7dd75d3be61b8e2b5e709c913,141,0x728312e3443401dd5256fe746119050934c7ed20d373816c3697229967599b105f08dcf7b78609f9ceac0dbc61c,46⟩,
  ⟨104,2,38688,174393,0xcac9cdceccc2c5c3e5e8afb0b3b1acadb8bbf2d1ecc7070802,25,0x0,0,0x779e8b8a8867666b63cacdceccd2d6d1c5c3c4e5e6e9f0afaeb2b3acb5a328d5d426317b231de87c6c47408f4d4b504ad73a3e37a1c70d110b16171a07080289210149eae4d004e70e58b4bc53d92aefe3aaed98d3be6283e2a259b7c81e00,95,0x999caec0cf4d609fc372d5edd2819050dbe1447e166925bac9381c1d0766,30⟩]⟩,
⟨104,1,1331038,1117962,0x697b78668d70d48275b0cad7d59dc6d6d0a09f9490c99679dc76eb9c99c78c9ed364cfe5c8,37,[
  ⟨130,0,38689,174402,0xc9c7c6bddfb3abdde8a9c8e94b3a3d3c37ed3b120800,22,0x0,0,0x7c72989f998f6267686b5654595755ccc7c6d3d4d5d0c3bebde9e7e2e3efedf2ebeaf1dfd9dab2b3c1b8bbc2dca6a9a8a2292aca2023c4e8af40418bd8c9393d3e385ae5181e22120461088800338e019e1b7ade179295506d4fb08db68c7497f0a5ba917bc036abe6aaeeecd185e025dd213bcb6090cfa1e40e6ab9bf,125,0x382f4c269cc032448d057b2eba75dbc9698ae4d5cfc311f0b193907e4de7d2ccc6961d81,36⟩,
  ⟨130,1,38689,174411,0xc9bee5dbdfdeafb3abb4a6a9a8a243e93ac73daa120200,23,0x0,0,0x7a766f74729c9f9a9b998b8f888e67686b655654595751c9c7c6d4d5bfbdf1f2dcddeadae6b3abb4a6a5a9a8e327be6ce8812023211c69e76abc4f50d73a393d3ed25a1033caed7519e4181314120403e9088202003bc3c20187cc41c0dbcd86c4b88c7ee549cfd9d37fd198cb97ec26e0628522eec8ebf03cdf1e0eb06def,127,0xc3cce7c0dec972ba2826ed434cd52ed2b7b19646e4cf11db318a34785dae602c668d819c3569937e4d,41⟩,
  ⟨130,2,38683,174393,0xcac9c6bebde8ede5f1b3abbba6a9a8b44b393d3e3c3b120200,25,0x0,0,0x7a7c76827f9ea19f9b8e888b5a6769545d5951c9c7d3d7d5d0c2c0c3d4bfbde8e3eff1ebeadcdbdfd9afb2b3abb8b7bbcfb5b4a6a7a5a9a8292a2481ca201e2223211ca046b6407b894fe63a3dd2ed36e5330c2e1913181204876a08020039e4bc0143decd0de2276db14962c497f0f2e72fe9ecd8e04a79c6c8aaeecb90773e9c2cdab9,132,0xe1cce7c3f0c6d5de2890cf9c72d2c99643057b38c035b75d69314184e42e7875252b50937e4c81376fdb608a1d,45⟩,
  ⟨140,0,44207,174420,0xced7c0bde4eeedf1f2f0ebecdcb3b5a9ae4342474540414b4ee2,26,0x0,0,0x797a7c7d7b767775837f746d6c93929d9a5f616f5c67696458ceccd6d5d0c5c3bde3eeedf1f2f0ebeadce1d8aeb2b3c0b8b7bbc8aaad2b6e243130332ebe201cd48bab4246474588c23fa1df954986996b3d816ae7afde9ee8899c9839d9358a8766d3efe428d7e2dab01134a9b5cda3ddbaecca5be57125c18fe9d2cb519fa63791c9e6a859bcc4,136,0x312e75404381937be1960d841c4c7e69aec6995dc0ed9f9ccc9007cfc92849c3b1ead28a7260,38⟩,
  ⟨140,1,44206,174366,0xcbceccc8d4d6c0bfe8e1edf1f2f0ebece4dedaaeb3b1adb7bbb5a9aaa8a34745413f4b02,36,0x0,0,0x797a7c7b767783817e746d6e6c9396929da18d885f676a6452ceccd3d6d0cfc2e5e3e1edf1f0ebeceadcdbd8b3c0b0b8bbb5badde6802b2c2526243132307d2ed41cd2e9474540c34c4d4bd9713a545e37a2012a98cbcdc5433e9a42ef759095e469aba95a6f5b5dbcdeb257118abfeef266e8a32829e24edf50af2099c60d3997aee70459a5d1c891c9,138,0xaec0b7d2c335b1e7d5dbf03138ccc95d34ed2fea41960de4cf7b759f3769e18d6f4f294a409c464499057293507e47c6902c4c28,52⟩,
  ⟨140,2,44207,174366,0xceccc6d6c0c3bfe6e8eeedf2ebeadbdee3aeb1adb7bba9aaa8a2424645404b4fd0be,34,0x0,0,0x7a7d7b779c5f5b5c67666b69ceccd6d7cfe5e6e9e2e3e1eeedf0ebeae4d9aeb2b3ddb7b5aa2b2c2679f2303389ab42474540e8b8d34f49d0110a15141201079899d88ac6a7eff17428d5daa9dea3bbcde7c92e768bcaba9580df8ccb8fbec8c1520f9ed291d1a8bc59c4,106,0xb7e7ae38d2c0b1e1ccdbba43cf264af09fea1a99c92c934c3575ed2e2f41071d1c4f7e5d374616908a2b605029493484,48⟩]⟩,
⟨104,2,1333790,1117962,0x474135493744aee2dbe0a3e6dfdceba09da6c98cd3d06ad19f94d4969bd676cac7cd,34,[
  ⟨15,0,33171,199215,0xb5a6a945e519b9,7,0x0,0,0x9f895f5c5659cdced4bde9efebdfd8bba9d628e33045a03d38ad0075513cb55de88da18cc1,37,0x26811a842b935d282c9032962960437bb1e19f4034,21⟩,
  ⟨15,1,33171,199224,0xecdabba645c73fc4420600,11,0x0,0,0x7a7d6c95975f61686659d4d1c2e6e9edeadfd8b2b9bba6a95ed0303320231b8d42454d4b4e3d360d0eb0bc0f96050340068800c5d3f0e0c19899f2a427aead6eba56b5b67732dcb82dda87d2cbd9efaf,80,0x387e4c93909ce7726f99d52fd25d2660e13496de84c3c01628b125,27⟩,
  ⟨15,2,33171,199215,0xd6e6bbb5a9454e3ed200,10,0x0,0,0x7c77746c885c59cec8d2d6d1efecdcd9dad8adbbb5a6a99b5a24234270413800d3eac7dbd7cc5ff053b8ca7ebd3a629f,48,0x2b32c041c3d21628e1d5999cae2572474a75b1268490937b604369db5d9f,30⟩,
  ⟨121,0,41443,174429,0xc0bdedde4346,6,0x0,0,0x7b7398918a8f8d8987626b65d1c0bebde9323546ddf1,22,0xea1aed7e2c72f0b1c0289f266fc341cc1d845d6035938ac9c6,25⟩,
  ⟨121,1,41444,174384,0xceccd4d7c1c0c3bebde04346473fe9391202,18,0x0,0,0x7391a18a8d8987719dd4d1c0c3bebdeff0ecdce0bca7743235ab4346a492e63de93909e305c8c6ddf170db2090aa1adfcc809fb4,52,0xd52c7b354432d247cc4178ed5d81756ff0b160c91190c38ac0c6,26⟩,
  ⟨121,2,41442,174393,0xcbc0bebdedf0dde0b9ab4346cf3c1200,16,0x0,0,0x7a7b8270739497918a8d89875e5bd1c0c3bebdb9292c3235460938e0c4acf1ef8b5f8517,36,0xea0731f0b132cf35ae7b5dc0d5b7d228c31c607e29ba44cc41c94a6f478ac6,31⟩]⟩,
⟨134,0,1308730,1117719,0x9cc2642c99609fcdc0979ec19dc5a1cac461a0ba9bc7d38b,24,[
  ⟨53,0,41449,149571,0xc8d4d1bee4d9a8de38dadfec02,13,0x0,0,0x7c847097969e8a8e896a91cbcdced2d1c2c0bebfe6e4e7eff1dcdbacd9b7a6a5d0a8a3ed29522a25ab2eb4d8d5eb41dee9a44b4f4ac6565a37386c7db5dfb3ee1ac813ece3d702e283b6f2f0dae5cceaae670c85a9d6cfe169587b,91,0x99cf668af09cd2cc16c98d46692bd590c6314f34,20⟩,
  ⟨53,1,41449,149562,0xd4d1bebff1dce0d0a84237ec1802,14,0x0,0,0x797a7876837071749791a09a9d8c8a8f88895c6e6b655558575251c7d4d2d5d1bebfe6e3dcdfd9aba6a5a8a4edc38d42ce853836931e13bcebe801026ccc0320c4bd84ae4a1dee39c825dae1b0e5b9d892c5f0ecf2d0f186333096cbc96aaf,95,0xcfd24a1ddb2f84de47e1e4999c78c6c946254ff07290c0492b349fcc,28⟩,
  ⟨53,2,41446,149580,0xc8d4d5bebfbde4e7d0caa83702,13,0x0,0,0x78837071737495979892a09b8c8e88625c6b6e57cbc7d4d5d1c2c0bebfe6eeeff2ebecafc8a5a8a4ed29b7a6332e8d6fad428a56e5caab1eb351ac96695e8702ccc425c337ea21b98fd0f0b4bcc57ae2df93d784d2dae9b00d,89,0xe4b7668ad25dc099db9640f037cfde477e602e2b349c84,23⟩,
  ⟨113,0,49721,174366,0xeef1e84e4bce1812d9,9,0x0,0,0x7a7d978d6863cceec4eaabe1b4dcd8e82430f2cbf0429db0584cdf4f499248e4c0d538ec0cdb09bdc818c58512eba929e382d2efce2cbeb8da961bbf87e767a3d9,65,0x4346402e34693796909f9cc693498125cce14c,19⟩,
  ⟨113,1,49723,174384,0xeef1eb1812,5,0x0,0,0x7a787d9690a08f74699dceeef1aae8f03379ed99984b864c0c63c5d7091918611208e9ebb495b5ec9ff2cba8c8cc2bd3808cdce2ade0decde6c2c6dd93d4dfe1c7e5,66,0x1c402e2c46787b4935370d509c1aed8a8d4f25b1c36f7229664c90cfd5dbc92884e496,35⟩,
  ⟨113,2,49733,174420,0xf11812,3,0x0,0,0x7a7dcbeef12c350c09180812,12,0x69ae1a8d60967bdb8a9fe4c3c62981269099789cd5cc283231,25⟩]⟩,
⟨134,1,1328264,1117962,0x9c5d996f5291b664609f85b9978ab1bb8281a1cec49dc5c1a0,25,[
  ⟨134,0,41445,174411,0xcac9cdc7d6c5e8e7e2dfe0d9b4ec42e94bc149e3e138bea9c3b1,26,0x0,0,0x7a768283857f80716f6e97919ca19f998b8a8e8f885e5d676454585253d4d6d5c1c5c3e4e8e7e2e3e1eddbdab1adabcfa6a8a3a4a2b32b2a25249333c622de1ccdeb424b4fbd5bb44c78399b360c0a6cf0c8be04c008eae6ccecceddc266f2f11955dfbfb8b72884c4b9e5d977afd88969acd2b6bce020d7ee95a9dcd392c9bb41e963,131,0x494c4f8d8ae1321c9c9f07aed293759969357eb7cc66c9d596782f37c3c0c6b13134,34⟩,
  ⟨134,1,41444,174375,0xc9cdccc7d6d1c0c5c3bfe6e8e2e1edebecdbd9d8b0b3adabbaa7aaa3df424bc149e348d53738dc15a90802,43,0x0,0,0x7c76838480716f726e6c909ca0a19f8b8a8d885e5d606a6b646355545953d4cfc5c3c1e8e2e3e1eeedecdfd9afaeb3e6b8b7bfa3a4a6295ab426249333d5d1221c1d42f2dd4b4a4c3b3936340c0af02119bee9820885d679dbcbc2cc8750dc99f13eea57ada8513cc415e768e5b97f9156c989d7ac17de816646c6c8a920dabb41c0bc,131,0xbab7c6c92649ed9ce4b14d252b2f9f4c07ea506647759978378d7e8105cf2c90d2960d35348ac0446f1a38,43⟩,
  ⟨134,2,41445,174375,0xcacdccc6d6d1c0c3bfbde4e8e7e2e1ebecedd9afb0acadb9b7bcbab4a8a24b48d537c71508,37,0x0,0,0x7c7783817f80726e9b8b8d5e5a6b6465679fcaccd4d6d7d1c1cfc5c3e4e8e7e2e3eceadbb3b1e6b7bab6b4a6ded929c0e193592e1da24b4f87494aa59ccd3844d3f01918eed58e8a02a47bc2f1c6e057af90dd51c8d884bfaaf2b5b853dcda1721d2e9b9bc2b85bd2589b0aca90978df34bb46055dab,118,0xccba6026b7dbc9d5c3e1b1462f4c8dd2377eea9044699c1a4981052b3235344dc096999f,36⟩,
  ⟨121,0,35928,174411,0xdbde421714,5,0x0,0,0x6f726c9b8a8d5b63d3d6bfe8e2f1dbdeafaceeca10700a171314b166c1a1,30,0x269096eac0298d4311f0b17e818a78ccc6ae0544e184411d,24⟩,
  ⟨121,1,35930,174420,0xccc6d2c2bebfe6e4e7dbdeecb0acb9b7bcbaa8b4f0f14a3c1714c402,28,0x0,0,0x7c7681857f6f72938e88895e87606a6559c8d4d2bebfbde6e8e3efdbdfdedaafd8bba2f1c02e1fe17aa0c44b4f5c8f4c3738100a1714adb30102ec9ca44ab090e0b1f0f2e9b6cb67d7eb6484217db7e57082e4c2,84,0xb7c0c981ccbaae96ead24f1c1169b14990e12846447b5d8d431d05,27⟩,
  ⟨121,2,35927,174375,0xc9bfe4dcdbdfdeb4a8454a381714,14,0x0,0,0x76857172886bd3d4d6d0d7cfbfe8dcdbdeefb7c2a93035ac211c4fe5b238100a171314b302ccaaeeb4f00da3afeb757db8,49,0xc9ccdec0e7c6d2269f29815d789c44e17b8d4396ea848a1d75,25⟩]⟩,
⟨134,2,1534959,1341198,0x292c34c34626e7cddfc1d682e4b59dc5c49f,18,[
  ⟨115,0,52486,174393,0xf0eaaa1619,5,0x0,0,0x786df0eab30e111619dbb9c3,12,0x1a6f41f044d2de99844d4a9f,12⟩,
  ⟨115,1,46966,174402,0xc9d4c2c5e6edf2f0eadaad4345e94f1619b40600,20,0x0,0,0x7875979667c2d3e9e2f0eab0aa2829d130772e744459a17fe048d50e11195ae608988800db7e4ebc79d2dde76dab625513b941a74ad986dc5690d0e1,60,0x50114307937edeaeba9fd5f04a,13⟩,
  ⟨115,2,46964,199224,0xc2eaddb3a244474b4fd73c16190708,15,0x0,0,0x787580935ee8f0eceaa7d12432a5dae0390ee416190800d2811bd06d9290834849648c68e1bc,38,0x7c6509cdb8a4c7e41f0ae499fde8d,15⟩,
  ⟨147,0,55237,174393,0xa7aa,2,0x0,0,0x58a7aa2c2e4dde,7,0x50467b1cc9,5⟩,
  ⟨147,1,44207,174384,0xc6eff0ec4748c73600,9,0x0,0,0x7c906b5558bfe6e7eeefebeca7aa29b747ac9f4de4e1c1cceac7dc08d66c9ee576a9d9afeddbd7a57fcd5e24dedaaef12386b2b8c5be25f0,56,0x2b46c6d21c3875c9,8⟩,
  ⟨147,2,44208,149553,0xeeefebd8b1a7aa4748,9,0x0,0,0x8d58d2ecd8a72924aa2ef04741db90bfcce695ea92864a9153df55bce4de6d66e05fd7daba6c,38,0x168140466f4a2bcfc0ed38c91ce475,15⟩]⟩,
⟨37,0,1311515,1117719,0x907e7a81938496c7cb26928386,13,[
  ⟨112,0,44207,149589,0xd3e6e1dfded9b3b1aee5bcd436,13,0x0,0,0x7b9597666963d3d5d0cfe8e9e3f1ebafd6aeb1abb8e5bced1bcad7cc60c0e7ba0ff2ee1ae49173d164c555b6a8eabeaaec48e1c1c8b5e2c499c7,58,0xde2cd59fcf4735d29c969075115d99,15⟩,
  ⟨112,1,49727,149562,0xd6d8af,3,0x0,0,0x7d98908669d3d2eedbafaec9d49977537341480d941a7108d6015ce1dd64c663e8ca83f1edcd25a8babdce7ef0ea9193,48,0xeac9cf9075d211,7⟩,
  ⟨112,2,49732,149562,0xb3,1,0x0,0,0x7d7fa16963d3d7aeab1beb2199d050dfd5f1e0bd7475,22,0x41d24c281c2e11,7⟩,
  ⟨47,0,46967,149589,0xd0acadb5bf4a393dec171ab6,12,0x0,0,0x8b668a659ec9d2d6d0c1bde5e1e2aae4a61e21f1dcbbb48c4f494a99393d380d10ed171ab268e86fb3c44de3d5a9e9da504ee7a5ad,53,0x41401d99c3259c8d842ec9,11⟩,
  ⟨47,1,52492,149562,0x3917,2,0x0,0,0xd0dc1e21390d1017,8,0xc340e7de602e8d,7⟩,
  ⟨47,2,63512,149562,0x39171a,3,0x0,0,0xd6211017,4,0x408d84602ede,6⟩]⟩,
⟨37,1,1309434,1118448,0xb5bbdfc7f2aacad6,8,[
  ⟨85,0,49725,224055,0xeef019,3,0x0,0,0x7899eef0ebb825e828cf4043dd4a0e23049800d6efcadedcb73ad9d5d2bccbbef2c75ea4e5,37,0x8d69667b60cc90169fed,10⟩,
  ⟨85,1,49717,224019,0xc9c6d6eeebabf10600,9,0x0,0,0x787d779f6bc6d7e6e3eeedebeabdaba7a2dae79ba3a6ec7622decf4a8c8fddf2bbd2dbba63c81f75a9c1e0e4bfb1cb,47,0x9cdb05edc099b14375d27edecc90c38d314d,18⟩,
  ⟨85,2,66271,273672,0xeeedeb,3,0x0,0,0x7d9f99c9c6c0eeb19c,9,0x8a25ed167e43f040314f90c3,12⟩,
  ⟨93,0,41451,149535,0xc1bfdeb9b7bc,6,0x0,0,0x7d7f73989e8a8f895b5f686b56d4d6d7d1bee6e3f0c5aaefa42be8341fa7414ab0111e0a77c020d2d0374b4e3d58da7ac88dc7ec,52,0x35b7ba2f471c329f49c9cc054411286f29408a438d,21⟩,
  ⟨93,1,58011,199206,0xc1c5be,3,0x0,0,0x857f8b8889c1bee65c2cddee,12,0x58d264c1c43e129,8⟩,
  ⟨93,2,41445,248850,0xd2c1e6e3b2b1b6aceb,9,0x0,0,0x8572885e52c1bee6e3943ad4eeb01640df211ec7a7eaef,23,0x1d4d690581e4263229c0,10⟩]⟩,
⟨37,2,1309457,1118448,0x907e8193719e287a842683bb,12,[
  ⟨149,0,49727,248841,0xda43ce4f,4,0x0,0,0x755f69638cc5dddaaebd2842f03c2d9f08cae94bab23a8c6ef39c8e21adb,30,0x46d57890cf,5⟩,
  ⟨149,1,46967,174384,0xe8afaeab4615,6,0x0,0,0x736d9960686b63d5b0aeb9f2409c007eb8e8ed0fe287af,23,0x463544311a385d60d2dbd5784ccf1d,15⟩,
  ⟨149,2,82833,248913,0xab,1,0x0,0,0x7363daab00,5,0xd5939fb19cd21dc0cf78,10⟩,
  ⟨122,0,44207,149535,0xc9c1afb2171208c400,9,0x0,0,0x70739f9a996f5b64c9c6282cc1e79de8040801ab9c7cd3ede2,25,0x3407f093e1edea7b,8⟩,
  ⟨122,1,41444,149616,0xc9c6a7361208,6,0x0,0,0x9958c6a7244c4d040507,10,0x74c9f7bedf093ea38,9⟩,
  ⟨122,2,41447,149562,0xc9c6c1c4e5eeacb9a7a445eb1900,14,0x0,0,0x7498996b65c1b0dea7a4c5e79d31d3e850cf3be3a026af92f02757e44fe2bdb7b88ee6f1158246c364dfef5cddb6d0eaed05,50,0xf05078cc3807ea93,8⟩]⟩,
⟨112,0,1303202,1117719,0x97d55f5594529ed7,8,[
  ⟨126,0,46967,149571,0xc7ebba4041cde417f214,10,0x0,0,0x779e9fa06559caccc7c0c3e3edebeaddabe1bda324332e2f1f1e75c8884344b346474041e9910d100a17991472d8e298b7ecce20667db2dfef00,58,0xc03134c6edc9e12e43818d60,12⟩,
  ⟨126,1,35930,149553,0xf11714,3,0x0,0,0x6f7f59c6d5d6bdf0ebdbd8abc0b4e0be2a30342e2f434641694e9abf1714718fcc01efe287da49e9b59dafe4ce0d,46,0x3431c6ba296f432ec0e160,11⟩,
  ⟨126,2,46965,149589,0xc8e7ebdabcdf481714,9,0x0,0,0x7a7f9b8a87c8d5d0eea3be2b48cd03ed1fafccf2df839dc67daa,26,0xc3ea6f8a602e31,7⟩,
  ⟨100,0,46972,149571,0xd7d14b,3,0x0,0,0x787b89be824b560d46,9,0x4d507266d544,6⟩,
  ⟨100,1,46963,149589,0xc6b4a2,3,0x0,0,0x92d7e3e0a24448478c89,10,0x99ea4735db44e1,7⟩,
  ⟨100,2,60766,224109,0x0,0,0x0,0,0x94919d2acc,5,0x1c7b49d566,5⟩]⟩,
⟨112,1,1532299,1341279,0x975594858cae,6,[
  ⟨100,0,46962,149562,0xd1f0a24b48,5,0x0,0,0x7b91d124c44348e5a6,9,0x50d2d59344e1,6⟩,
  ⟨100,1,41451,149580,0xccc6d1e4eef0ba43424b48,11,0x0,0,0x919b6889ced7d1e8eeeff1baa52a24344b482fe2801ae731e10b,26,0x9093997eea25d260f0db4a9c476f664407d5,18⟩,
  ⟨100,2,41449,149571,0xd7d1e4e8e2eee04b4ee3483d37bedf06,16,0x0,0,0x7d8491909b999fd7d1e7efd8aeadb62a2434c5483de5e4d6431db2e168bf8dc9,32,0x162b1c72502e8a07d28d44,11⟩,
  ⟨153,0,58007,149562,0x0,0,0x0,0,0x8e8d885e5f676a6453c7eef1b5b6a9e4a8a332762f22c3404cd0a6ac0d490901549a,34,0x168df07ee134961ac693,10⟩,
  ⟨153,1,63518,199215,0xb54640,3,0x0,0,0x5fbbb5324017d3f0,8,0x493716e128609fcf1cc6,10⟩,
  ⟨153,2,60759,199215,0xbbb5,2,0x0,0,0x5c67464009,5,0x3228ae4c44ea66ccc6,9⟩]⟩,
⟨112,2,1675641,1341198,0x210fd038,4,[
  ⟨149,0,60759,373050,0xcdbef1f0ebacd34b4f48,10,0x0,0,0xd4d2c0c3f0dcaeb2b3eb28d33433beb04bddc9e784e5912f89c7bae4bc87e0789c,33,0x939684,3⟩,
  ⟨149,1,60771,273672,0xc0e7ddd8aeb44649cf,9,0x0,0,0x98cad5cdf1aedca2282b43e54f50c0d7d148cfe480bdb092,24,0x32759693,4⟩,
  ⟨149,2,82831,323316,0xafab,2,0x0,0,0x800,2,0x32442f,3⟩,
  ⟨144,0,66274,273690,0x0,0,0x0,0,0x464f,2,0xded2,2⟩,
  ⟨144,1,149076,348264,0x0,0,0x0,0,0x68,1,0xde,1⟩,
  ⟨144,2,88353,348165,0x4f,1,0x0,0,0x408,2,0x312c28,3⟩]⟩,
⟨89,0,1541311,1342008,0x5dc9,2,[
  ⟨44,0,140798,348201,0x0,0,0x0,0,0x7cec,2,0xd2,1⟩,
  ⟨44,1,49722,149589,0x0,0,0x0,0,0xc905,2,0x4978,2⟩,
  ⟨44,2,49732,149571,0x0,0,0x0,0,0x1,1,0x49,1⟩,
  ⟨47,0,49720,149589,0x0,0,0x0,0,0xb3,1,0x16,1⟩,
  ⟨47,1,49733,149571,0x0,0,0x0,0,0x67,1,0x43,1⟩,
  ⟨47,2,77325,149571,0x0,0,0x0,0,0x5c,1,0x46,1⟩]⟩,
⟨89,1,1534954,1341198,0x5d6f9cc8,4,[
  ⟨93,0,55237,149562,0xb33f1a14,4,0x0,0,0x67e8b31f0a1a8ee2cf,9,0x9c9f4434b7,5⟩,
  ⟨93,1,135201,199215,0x1a14,2,0x0,0,0x0,0,0x439f44c0,4⟩,
  ⟨93,2,44212,149544,0xb3,1,0x0,0,0x827e8a67cac3e8e7b7148e87e4bdb82881ba8cedd2,21,0x7243e4b7,4⟩,
  ⟨157,0,140797,348183,0xed4d,2,0x0,0,0xf0,1,0x4799b7,3⟩,
  ⟨157,1,135205,348246,0x4d4a,2,0x0,0,0xed,1,0xd5c02c,3⟩,
  ⟨157,2,60753,298503,0xf04d,2,0x0,0,0x787bc7251e4ab9ae17,9,0xd2d5e4b7cf47dec3b1,9⟩]⟩,
⟨89,2,1568201,1341279,0x1a4629f0,4,[
  ⟨30,0,140719,348183,0x0,0,0x0,0,0x8f89,2,0x8d44,2⟩,
  ⟨30,1,60768,248949,0x0,0,0x0,0,0xef,1,0x99,1⟩,
  ⟨53,0,135207,348210,0x0,0,0x0,0,0x7f,1,0xe4,1⟩,
  ⟨53,1,140724,199215,0x0,0,0x0,0,0xd2,1,0x2e,1⟩,
  ⟨53,2,77315,149607,0x4800,2,0x0,0,0xe648bc,3,0x1c6f,2⟩]⟩,
⟨27,0,1278631,1117962,0x9a76709d7e,5,[
  ⟨29,0,35929,124740,0xaca2eef0a3,5,0x0,0,0x1bee3ee7bfcee9cc,8,0xc3e17ef038,5⟩,
  ⟨29,1,154516,298485,0x0,0,0x0,0,0x7,1,0xc6,1⟩,
  ⟨29,2,71801,124749,0xb8,1,0x0,0,0x0,0,0x38,1⟩,
  ⟨161,0,35930,248949,0x484e36ee18,5,0x0,0,0x65,1,0xd2b735,3⟩,
  ⟨161,1,77317,124749,0x4a02,2,0x0,0,0x68,1,0x9fc9,2⟩,
  ⟨161,2,138043,273753,0xe2ac,2,0x0,0,0xe8,1,0x2b4331,3⟩]⟩,
⟨27,1,1554272,1341198,0xe3a4e9,3,[
  ⟨153,0,44205,174384,0xec,1,0x0,0,0x0,0,0x26,1⟩,
  ⟨153,1,82833,373032,0x0,1,0x0,0,0x66,1,0xd2cf,2⟩,
  ⟨153,2,149001,348174,0xe7,1,0x0,0,0xe7,1,0xb75d,2⟩,
  ⟨126,0,38690,174384,0x0,0,0x0,0,0x7be3,2,0xea41,2⟩,
  ⟨126,1,160034,323343,0xb1,1,0x0,0,0xaeb1,2,0x848af0,3⟩,
  ⟨126,2,148997,323361,0xc9,1,0x0,0,0x69b1,2,0x78e784,3⟩]⟩,
⟨27,2,1570961,1341279,0x9a709d5b8a32aa,7,[
  ⟨111,0,41448,248850,0xa5,1,0x0,0,0x9451a5a248,5,0x34463540d243c99c,8⟩,
  ⟨111,1,55244,174438,0xbd,1,0x0,0,0x5751e5e3ebb51adec2e2,10,0x9350b7c6e4699fd5,8⟩,
  ⟨111,2,157274,323352,0xa2,1,0x0,0,0x0,0,0x7884,2⟩,
  ⟨92,0,143478,348174,0xd6ee,2,0x0,0,0xd3d6,2,0x6f60,2⟩,
  ⟨92,1,143480,348255,0xee,1,0x0,0,0xd3,1,0x34,1⟩,
  ⟨92,2,143482,348192,0x0,0,0x0,0,0x98d3eef1,4,0x344743,3⟩]⟩,
⟨48,0,1541315,1342008,0x8e8576ef7921,6,[
  ⟨141,0,49727,149580,0xecd841,3,0x0,0,0x61c0e17da7cf,6,0x432f3137661a,6⟩,
  ⟨141,1,77315,348246,0xeaae00,3,0x0,0,0x65dbf0,3,0xccc66643,4⟩,
  ⟨141,2,55243,174429,0xea,1,0x0,0,0x59,1,0xd550,2⟩,
  ⟨126,0,82835,397872,0xdb,1,0x0,0,0x0,0,0x9c,1⟩,
  ⟨126,1,82841,397908,0x0,0,0x0,0,0x72,1,0xed,1⟩]⟩,
⟨48,1,1703305,1341279,0xf2efc51618ae,6,[
  ⟨155,0,63514,298512,0xb7,1,0x0,0,0x716e975cd5cfe1efd9b3b5b9b40e38d751a7c481be7f,22,0x4d84504a49,5⟩,
  ⟨155,1,58006,348237,0xb8,1,0x0,0,0x71df98e716d8b9dd9cbe,10,0x4d784a1d0d,5⟩,
  ⟨155,2,143484,348174,0x0,0,0x0,0,0xd9,1,0x28,1⟩]⟩,
⟨48,2,1537716,1341198,0x8e7c,2,[
  ⟨123,0,63521,422685,0x0,0,0x0,0,0x749396d63532c9e4a5,9,0x778,2⟩,
  ⟨123,1,63521,422694,0x0,0,0x0,0,0xb0bb,2,0x778,2⟩,
  ⟨125,0,69034,422676,0xb1,1,0x0,0,0x49,1,0x78,1⟩,
  ⟨125,1,46965,149553,0xd748,2,0x0,0,0x51e1d8e7a4d1871d405048380b14b6bf3e3fd2d7,20,0xcc05,2⟩,
  ⟨125,2,82833,422739,0x0,0,0x0,0,0x41,1,0x5,1⟩]⟩,
⟨51,1,1728203,1564758,0xefc2,2,[
  ⟨97,1,46963,124722,0xd3,1,0x0,0,0x791cb84e40,5,0x9f07,2⟩,
  ⟨97,2,38687,124758,0xb440,2,0x0,0,0xcec2,2,0x2f4007,3⟩]⟩,
⟨51,2,1748128,1565406,0x8b84,2,[
  ⟨124,1,58009,124713,0xd9eeaf00,4,0x0,0,0xf2bc438f0800d75c,8,0xba9072,3⟩,
  ⟨106,2,58003,149544,0x0,0,0x0,0,0xb7e213bb,4,0xd5,1⟩]⟩
]

theorem low0_ok : encloses (combineLow tpl0 maskA0 maskD4 lowData0) (rectsMask lowRects0) = true := by
  decide +kernel

def lowData1 : List LowCluster := [
⟨85,0,1805726,1341603,0x47ced1914346a4ea35cc6f769a1d1addb19c732f9464f0979d409978c670edd77c52a0691675c9b06acf909fd5db,46,[
  ⟨153,0,93867,373014,0xbee8e2f2ecdfe0d8afacb8bc46d345d04c4e4a483c3836e31202d7,27,0x0,0,0x78778385716e949c9f9b8b89688e55c8c6d6d0bee6e8e3e1ebeadcdfded9aeb2b8b9b6a5a9f0eca2272bc435332e2f2d23211c1bc24245f13f4c4f4ab0393c38cc0c920f17156a124dcf2501025ac9997511d2a7c3c0cbbab7ce2288a8c5e5d4efaf8262e4c186e9e073bfd8d1f2ddd7dbd59a961e2ce229e748985d95dad33072ed36467e,133,0xe0ec9d64415294b1461c0daab0a0ded1475576407269cea49043dbd5167399f096979acbf27c34d4c9ea931a6a9fef91c8d29c7b44d7c6,55⟩,
  ⟨153,1,93864,373041,0xc8d3d0e5e8eab2b8aaf246453f4d4f4e4a48393c3836b01202,25,0x0,0,0x7983717294908b9b895f689159cbc7c6d4d1cfc0bebff2ebecdbdfafadb8e5bce6a7a5aaa8ce29ea2b2c2524323060332d1f1e211c1b4246453f4d4f994a4839923810a13c1813bd1204f0080102c9d54c96abb7889fc59876ef86c1b2d3e9dae495c4e37fddd7a0d8e070b39a17e2d9d231e7ccf1d015dced36e854a4,125,0xb0526411b11c7369aa2e3776407c9744cbf0efd243d50da0d49c32ea551ace9146db1634d19ac97bdd6af266c8ae9d79cc479478d7ec70ad9f7590cf31ed9972c696,66⟩,
  ⟨153,2,93867,373095,0xc7c6d4f2eceae0b8b647413f4fbe483612,17,0x0,0,0x787071735f605b9f54587ecec7c8d1c4beeff2eceadddfd9b2b1b8b7bbbab6b4a7a9a82c83336ed41ebc211c1bb9f14d4f994a4869923c380c10240b093018b06a2d890102c611d2ad17f077e2d6e6dc04e91fc9db8ecc62ebd3e3e47fe166e5e84cbd9ae74531bf3fc168af39ed368232aa29de,116,0x46a0389441ec439d97e0cbdb7cb01def9031d4ed2f44ddf2a4d2cfde349c47996a96c82e5279cc7b9369ad9f6f91b11c37c9767840d770f0aace66d5649ac675,64⟩,
  ⟨105,0,91109,373014,0xcac7d3d7cfbebfe8e9eff2f0dcdbe0d9b3acb8ccc54640413f4c4e393d3e381ac642,34,0x0,0,0x787c778283706f74726e6c9495919e9f9b9988895fa06162607964655668cacdccc7c8c6d6d0d1c0bebfbde6e8f2ecdce0dedad8afaeacadb8b9cbb7a7a5ef272b2432302e2d1f20231c43df465e41454db151984e493d36ee290c1159a3168769a605ce06bc0200db9cd9b26626d47fe9c2c3d3c59734739ac9b33c54d7f0bb07a180a9eac1287eb671dde4d2f1a4eb536acf38edb08fd52f039d,155,0xd4389dcb94343243a0ec72cc2e460d70f0c8d5972f99addd781cedea52a4906acf9f7655aa649cd193c6f240b1d27b739a96d779b0c9ce916fae,58⟩,
  ⟨105,1,91109,373041,0xcbc8c6d3d7d1cfbee8e1f2ecdcdbe0d9daafd4b3acadabb8cdbbb4e6caba424645b6c7de4c4f4e3b393d3e38d216a9c1ce06,50,0x0,0,0x797a7c77838580716f73726c94959397919e9ca09f9a9b8b8d89875d6162605a67686b6964547552cacbc7c8d6d7d0d1c0c5bebde6e8e2eff1f2eadcdddfe0ded9dad8afaeb2b3b1acadb8b9b7cdb6b4a6a7edaaa8a4278aa32624323034352e201e221c9d44424645a1413f4c4d4b4f984e483a3b393d380d2911590b168e1a187d5303070806ce2fc9cc66e7e3848f4aa5c2e1abd358c6db3cf0bfee49e4cfeceb3e6a0cd5b0e978ba042d,172,0x9d4194e00d384752aa99ea11f2ec70ed7655a09190cfd71c46971ace9c6fad79932e32b173649ad19fb0ccc97cd47bde667834c6d56a7275,56⟩,
  ⟨105,2,91110,373095,0xcbccc7d3d4d1e8eef2dcdbdfdaafacadb8b9bbb4c54246414b4f4e3dbeab161a14120600,36,0x0,0,0x8374726e6c949791929d9ca0a19b89875f5d6167657552c9cdcec7c8d4d2d7d1bebfe8eeedf1f2eceadcdbdfe0d9dad8afb2b3d6abb8b9b7bbc6b4a6efa8e2d0e1272c24322ede20ae51434442466f413f4f984eaae3483a7b933d380c111c7e821880050306ca30b6cc342aad788b9626857fe984c24bd3885870dd9a9f3ca7acf0715ee7c03e8e35074073c1e4c5eb4c6aa9362369d5c3b0cb0204,156,0x32cb2e7cd4cc341cf2761a72d778d547aa9164ded1dd40ce739a6f7544b0ea46ef7b9979edc60d97b141909cad9f939d7066,50⟩]⟩,
⟨85,1,1808412,1341522,0xd4e091ddf244649a704743343799d246c8cec9eaf01deda0969066b173a42f94c6decc9d93cf699fd51c9cd1d77cae78,48,[
  ⟨153,0,93860,373077,0xc8c6e5e1f1f2ead8b0b4aa4247413f4f483c36151208,22,0x0,0,0x7a836d929f8a895d7cc9c8c6d1c0c3e5e6e4f2eadcdfe0dedad2abeccaa5aaa8272b2a252430cc331f201eb0211c651bed42ba3fe84d4b4f754a483e3cac710ddb0cd40f31392d04a708f001029d5517c7d9cfcea22c3b8752be88d5efb8f19cd78b68e3c1bce1ebdd43c2cb46e29a32e74598bfb562d047b16136e97e29a4,127,0x9db073999369c6b1461cde979aec7290dbd57b7640d770f0aa9691c8d243cf7ca0d19c1d9444cb6aad66f2d4c9551a9fef,49⟩,
  ⟨153,1,93861,373050,0xc8e6e8eadfafabb9bbbae04240413f4f483c3836e5181208,24,0x0,0,0x716e919b8a898d675859cbc7c8c6c3bee6e1eadddfe0dedac5abb8b4a7c9f0a427832530331f1ee9211c1be542e83fca4f4e4a483e3c3836db0c20390915182d4dcf08900102a8d9d2efd5c0ed32e22a557c3dd0e4c18668cc70bfa9d1f273ebc27a2ca19a4c45d4e7c4f16d24b17f7e29ec,114,0x5237dbd12ff09f66d2cf416ff2b1d5a038781add6996ae3479c9cc44ecad75c8430d3197d49c7bea99d735aac62e7cb09d9a76409372ce91461694cb6aef90,63⟩,
  ⟨153,2,93867,373023,0xd0d8afade9f0ce473f483c3618,13,0x0,0,0x7a778471929f8960676665ced1bebdf2eadfb8baa5cfa8272b25243233d41ea6211c1bf13fa9c64d48e238360c0f096e3018bc03080102754217efa76185b4b16ad2ede604e3c9c5b9e151c1ebd7e962cc86d3c48be5d5d94ce8874f9ae74598cae4686b39dc883c46f029ad,108,0xdbd1375278ec9f9d93dd6f66d2cf641a72f0f246b0a0ed38cc419190d57cded49a55994470adc696b1431c979c9440cb6ace75c82e7bd769ef,57⟩,
  ⟨13,0,93868,373077,0xcacbc7c8d4d7d0c0c5bde5e6e7f1f2ebe0ded9d8b0aeb1ccb7bcbab6a9aa434442b5cddf4cd250494aa33b39b336d61a18efe307b402,54,0x0,0,0x797a7d77818070716f736d6e6c9796929d9e9ca09a9b8b8e8f8d875e5f5d61605b5c5a666a5857cbc9cdc7c8d4d2d7cfc1c2c0c4c5e6e7edf1ecdcdfe0ded9d8b0b1b7bbbcbab6a7d3a9aaa228d62bbd26303533ce2da61e2221b2d04344424647b440413f4c4d493b555968b3670d1feae4e9ad3e1ae3040507083401029faca3aed1f26948eb8c7891efe176a8ccddda95b950ee32c6a1863c9464f0842a4bb574,162,0x6f94c8f235ae79d1dd1a66389c97b0d778739f6a2eeff055e041d4a096909911c9349dedce76aa69373170cceccb,46⟩,
  ⟨13,1,93868,373050,0xcacbc7d2d7d0c0c3e7e1eeeff1f0ebe0ded9dad8aeb3b1bbbcb6c6aa424645dfbd4d4f5049a8393c171514070200,46,0x0,0,0x7a78817f706d6e969ea0a19a9b8e8d5e5d61605b67666955585251cbcdcec7c8d2c0e7e1efedf2dcded9dab1b7bbbcb5b4a9d3a4bf2bbd263230b6332e2f711e22aa1cb2425a459ddf874dea4991957ed0a7d4d6e4e9d14b1597c1c2d8074401749fbae0dd46d77bc448b0eb852a8cf179ec9c73c5cf7519cc02c964a34304c6408688eef08b29e65994e3345c,141,0x7be09073ef94c8ad966678697cc6dd41d46f91def0a0996437389c97edcc55431af22f9ad1b016d535dbcbd7,44⟩,
  ⟨13,2,93868,373023,0xcbcdc7c6d4cfc2c0c5bde7e1eef1f2f0dcddded9dad8b0aeb3b1b7bcb5c8b4a3424640df4cea49aaa436e512070802bb,48,0x0,0,0x797a787c7d857f80716f736d6c92a09b8a8e8d875e9e61605b5c5a6768666a695859528fcbcdcec8c4e6e7eef2ecdcdfe0ded9dad8d0c0b9b7bbbcb6a6a7d3aaa22bbd263132332e2f1fd421b0b2a443424645ba413f4c4d494a3a393e3cc536d70c10e9edf164541a18d1531204050307b40102009da1ccac81978be1c3eb8cc29188769075e4dd9fea0b9a47c69970d28684a87bc1d694a9f022ad3def,158,0xc8737b79b1e09011f0d140ad2f6991de35efc6b0966f99327c0dedd5f2d7789accce1ad4669c97dbeccb,42⟩]⟩,
⟨85,2,1805581,1341441,0xa4d11db1f0d273ce442fb035ccad966ff2c9ea70de41433490469c94916a979da0169fd51ce09ac693,41,[
  ⟨83,0,91106,373059,0xcec8d4d1cfc3bebfe4e8e9e7e1f1eceadddbd9daafd3add0b8b9bac7b6b4a4a243bcca45403f4bd6373836dfdcd8,46,0x0,0,0x797d7b767782817e716f74726d6e6c959391909d9ca0a19a9b8c8a5d6162605b5c5a676a8f6455545852cacbcdcec7c8d4d0cfd3c0c4c3bfe5e8e9e7e3eeefedecdcdddbdfdad8b0b3b1acadb8b9b7bcbab4a6a7a8a3a4af56eb2a259e7030332e2d22f21d1b43444540413f4c4d8384e28d3a3bb2c53736680cd70f0b94151914be0403080601b69fd9ab59d239881ae646b5f153ccdee1d1a217e073428ebdd5e4ae13d6ea5138972b230a0e66c9,175,0x7541721d9fd5d4c673dd389dcf969070d2cbc8cca47b44a09a64949c93d7ae79d16ace7cc937db664797,42⟩,
  ⟨83,1,91108,373032,0xcacbcec7c8d5d0c5bfe9eff1dfd9dad8e1abb8b9a4ad43bc47454be84acf37a3363c18e3120802,39,0x0,0,0x7c7d7775828671747294969da0a19a9b8f885f6f5b5a675552c9cec7c8d0cfc1c2c0c3bfe5e4e8e9e2eeefedf1f2ecdcdddbdfdab0aeb3c4b8b9b5cdb4e1a7aaa4a2b2a8249e5e3034ca891d1b4344474570b74d4f4e4a3a3bd6373836d797161412040308d8e0609cd21792698a4c1cabc5e3d1d37639d9bad5ada368de5c738d8564416c62ccebbdafe783ea519115b1069f,147,0x93db9f47aaed7b901dd2ce3441726611ae9a912e7cf29cd738e0c6f073c91c1a699655d4b1cc446fa07697314316a43775ddd5b0ec6acb4064eacf32d1700d9d,64⟩,
  ⟨83,2,91111,373059,0xcbceccc7c8d4d2d5c3bebfe4e7e2e1eadddbdfdedaafb9b5b4a9aaa4a2d8424745403f4bd037383608dc0200,44,0x0,0,0x7c826f746d9495939d9ca09a9b8a885d61a15a55549152cacec8d4d2d6d5d0c1cfc3bebfe8e9e7e2e3e1edf1dcdddbdfdaaeabb8b9b7bcbab5b6b4aaa4a2af83258c9e30332e2d20231dd847456c3f4c4b4e4f69b139a9ebc53738368e22d1d70f0a0b09b017972bee1271037206019f4143d9a3ac920c81c0e6a81b4defc28566ade0cd76e52c6ae4ccde5fcba6f2a7c97042b2bd8f2a90eaecb389137fd3,159,0xd235dbd49347ce6f2fed94759c6611dd559146c97bd5ecaacb7c9df2d790b09a7064ef9f69ad79e0973141721aded176c60df0c843a41c374496a01d6acc,62⟩,
  ⟨92,0,93864,397854,0xc8d2c2c5bfbde6e2e3eeedf2dcd9d8afdbc7d0b9bbb6a7a446b83fb538c6,30,0x0,0,0x828573746e94929c9f9b8b8e885e5d5b686356917553cbc9c8d4d2d6d0d1c2c5bfe5e6e2e3efedf1f2ecdcdbdfd8d3b2b1acadabb8b9b7bce0b6caa7a5a4c0252624591e224344d9c3e44d674fb53a3c450d0e0c6516bdbe180541a3f0d5b0b45aa28cc439ccdde99ee195ee9709cd70ebd7e884bb76493ba0eae7c7da772e239d1f1487c12978,135,0x4175cf9996cccbd4d194c6adc955640d9a9c9f7b97916693ce70aea0799d7cd77852,34⟩,
  ⟨92,1,93867,397872,0xcad2c5bebde6e3edf1dddfe0eec7c8b7e9b6a7aaa442463f4dc6d7d13bd6e8,31,0x0,0,0x7d75827f806e9491a09b8c8e885e615b839e74cdc7d6d0d1c2c4bfe6e8e9e3f1f2ecdcdddbedd8b1b9bcb6caa7b5abe26020cbe5c6acbe4c4d50494889eb3c38111cb4c3daa865d7b2cec8b78bbb5876efe1d40e5546a5d3d5ccd9f04e33ee29e00dbd12ad5ceaa918e795b88a45448f84c1343b1fc9,118,0xe0d7edde1a969f786672ecaa2fc9413832d5a4ae9179739c9344ceddf2ea432e11dbb1cb1c354697a076550d75efd4cc40b037349a7bc8d19d,57⟩,
  ⟨92,2,93867,397872,0xcac6d3d2c5bfe2e1edf0dcccb5b6a6aa463fd148,20,0x0,0,0x78857498919c8b8a5d616793645859c8d1c5bfe6e4e9eddce0d9d8acb6a7eca2c02526bd334286894ec9380e0c50d6ce778ed5bcf2b05b3fe36324ab15b268f1dbd3ccd23ebbc28fee84c7f081eab7c302da,82,0xc9d7edcb6632781a44cf99e093759fefaa1c0d3572adccd279949acea091b09c967bf26a7c413811d5ddc8642eea,46⟩]⟩,
⟨15,0,1990423,1564920,0xc999ed4678ad4491aa66f29f6f930d9cefb1cb79372e34a4a0c89616cc,29,[
  ⟨38,0,77314,348201,0xcac9cdc7c6d6d0c5bebfbde6ecdcdfd9dad8b1b8bcb5b4aaacadab4540b94b4ed1483eb23836161914070200,44,0x0,0,0x7a7677758283746e6c9495929ea0a18b8c88617267666a5557cdc8c6d1c4c3e5e6e4e8e9e7e1eeedf1ebeadcdfd9dad8afaeb2b3b1b8b9b7bbb5b4a5acbaef27bfbd2a2524313034332fbe1f63a64246d0ab86b04c4d4bad4e49e348593e99ec360c0ade1619145d07bc0102009faad2d67dce39609791db93caf20ec9cce0cf6b3c068fdd9ba980c7d3cbf02196d5c55e6989a80f1cb62603,153,0x4076529178111cadc9c6d5b1413164f07c553293d1ce90799aa06a702fcb75d46feacf943444cc993572479f1d7b96ded2979cd7c8,53⟩,
  ⟨38,1,77311,348192,0xcacbc7d6cfc4bde5e6e7e2e1f1ebecdad8b3b1abbbdfb4a6a9a247454cd24bd94e483c38361619181407080200,45,0x0,0,0x7a7876778180706f74726d6c93909ea0a18c8d975d6162825b5a67666a716995565451cdc7d1bde5e6e7e3e1eef1f2f0ebeceadcd9dab0b3b1acd5abb7b5b6b4d0cad727d82c2a252624313234331e1c63447545404d4b4e4a483a3ec638a20e0c10420f0a16e21918146e03bc01009f5c1daaa77d94cee8d2edbee9bba4dfc9cfaf3cc4e4877fc5ddc892a3e01fd3cb2f21ef5e493fa6b2a891de06,156,0x763231409d709178d1ea1c7c934175d490799ac9cf947344edccd5aa973547ef1dad966faede46f0a02fcb99729fced766c8dd6ad2b0e09c,56⟩,
  ⟨38,2,77317,348219,0xcacbc7d6bebfe5e9e7e2f2ebecdfd9daafb3b1acabe0bbbcb5b4f1aaf0a3a24447454b4ed148a63c361615191814e10806,49,0x0,0,0x7a78767775807e716f74726d9796929d9ea19f9b8b8c895e5d625c5a6768666555565753cacdc8d6d0d1c3bfe8e9e7e3e1eeefedf1f2ebeceadfe4d9dad8afb0b2b3acabb9b7bbb5b6b4a6a7a9c4a4a2ba272b2a25262431325134332f2dc71e231c1d63594246584083bd4b7c504e494a483abe3e3738450e0c10110f0ade16e2191814db9194bc06610299aaf07ddc6ecee67fe5adc995cf883cb82cc5dd70d3cb86ae87d28407c6a8d700,172,0x3755117952aa383444a09dcbb132e069c9404616f06ad570917899979fceddcf73c6cc2fecdbb01aef7bd766d4969aaeed7cd272939c90,55⟩,
  ⟨97,0,80070,348201,0xcaccc6d7cfc2c0c4bfbde6e1eef1f2f0ebecead9d8afb0ddb9bab4a6a7a9a844424745d550393d363b1a3c02,44,0x0,0,0x7d7782847e6f6e6c9498998a8d61605a6654ccc7c8c6d3cfc0bfbde5e4f1f2d9b1adb9e7bab5b4a6a7a5a9aaa8a2e67231307a1f1e221c1b434247456450db3a803e360d0c15192e128f05650100c3b6e97febeedeb2d88bdd2388c1,92,0xb046c6cb7978979a76aed164cc41d59c900d471dc86a7096de6f9f757c9dd73873ea66c952d2a09993,41⟩,
  ⟨97,1,80073,348192,0xcdc6d3d7d0c0c5bebfe5e6e8e3e1eef2f0eadbdfe0d9d8bab5b4aa43474550d64a393616151a140200,41,0x0,0,0x7d7b7775847e70716e6c94989691929a998b8c8a8e8d895e5d615a6b6455545857ccc8c6d3d5d1c2c0c5bfe5e6e4e9e1eef2ebeadcdfe0d9afb0aeb2b9bab6b4a6a7a5a9a87827ad74313035332f2dd21d1b434446474541664b4f3a3b393e360d0e0f091688811f04e802004a7ac3825fd0a3cdde6a906895a0f1be17aab842dddb692337cb76b112e28665,140,0x4479f0f2b0943555469cc8d71cae9f0d471d979dec6a919aea66d5db69787ce0ad6496169093732fa075,42⟩,
  ⟨97,2,80074,348219,0xcacbc7c6d3d0c5bebde5e9e1eef2eceadddfe0d8acb8b9bcbab5b4a7a8a243464745413f4cd250e84a373616153c120200,49,0x0,0,0x7a7d77847e7094989192909ea19a9b998a8e8d89878b61605c5a7364555457cdc8c6d3d6d1c0c4bfbde6e4e9e7e3eeedf1f2eceadfe0d8afb0b2b1adb9bae1a9aaa8a3cf5b2c793034332d1f22e81c1d1b4246474540b84b4f933a3b3d3e6636a06c09161715191203ab0100eb375dd983c3d0c2f0882a6881443f4ddd20cb76b723,130,0xd135c647de31e0cb767897b0cc461690759dd2941ccf349f931d7c410d,29⟩]⟩,
⟨15,1,1993182,1564920,0x9990eae0759dcccbd1c9cf979316471c46d5a09af06a2e2fef767894a4ce34,31,[
  ⟨128,0,77319,472401,0xc5bfe6e9e8e3e1efece0d8b0adb9bcbbb6b4a4a243444645d44bd54ed1483e3619141207470602,39,0x0,0,0x79787c7d7782838185847f80706f73729497969e9ca08b8c8889875e5d615b5c5a6766649f55575351cacbcdccd3d4d2c1c2c0c4c5bebde5e6e4e9e7e2e3e1eeefedf2eadddbe0afb0aeb2b3b1adabb8b9b7bbbcbab6b4d1a3a4a2289327d8aa2a243132303435332f1f2223e81c1d1b43444645d74d4bd550f058483a3b393e3cec360e0c100a0b0916a715196a12040506010200d08eb54cc690ce426edadf25c9cf5fded9eb7562c892600d1e1141693f689aa80f2e18,184,0x649a667b31ed6a709135d7f21dce99699f96d5c6739dcbd26fa097797232c9d49075f0ef,36⟩,
  ⟨128,1,77311,472356,0xcecdcfbfbde5e8e3efdad8afb0b3c6abbcb4aaa9a24344e946453f4bd54e483617191a1814060200,40,0x0,0,0x7d7b7677838186847f807e7179949796909d9e9ca09a5d61605b5c5a68666a6b69646354585251cdc8d3d4d2d5d0c0c4bebde8e9e2e3e1eeefedf2f0ebeadddbdfded9d8afb3adabb8b9b7bcbaa5a3c2a229272b2a92323034332e2d1fb01e2221b11b42cb4740bf4d4b4f504e49a8483aae393d3e3cb245430c25110a0b09162615191ab41412050307d10698aa00919f2c6ec3e6b6da6fcaecc9e0cf706287e5cce4572f4c6c411344e7c6550f24d7a7,177,0xb0463779737c0dcc94526ac831ceefdee06941753416d47091901c7838cb76ad722feaaa406f9f96d7c69dd235f0f2,47⟩,
  ⟨128,2,77309,472356,0xcdc8c6bfbde5e9e3e1f2ece0d8afb0b3b2adabb9bcb6b4a9a2434442454b4e483e3c383616191a14070600,43,0x0,0,0x7976778586847f807e706f736e6c97909ea09f8e895e5f615c5a6768666964635558525351ccc8c6d3d4d2d7d5d1c1c2c4bfbde5e6e4e9e3e1eeefedf0eadbdfe0ded8afb0b2b1adabb7bbbcb5cda7a228292b2c2aca303435332f1fe822231c1d1b4344424645404d4b4f504e483a3b393d88ebec360e0ca90b15191a181424940307060100c3bedac9dd62a3cb540d210241170fb409269a,153,0x31cc799a707b167c0db0461d2e2f75aeded1909f55c8404152b134c6d26a69916f44addddbc9,38⟩,
  ⟨122,0,80070,348192,0xcdcecccfc3bfe8e1efedafadabbca942453f494abd393d3c361412080616,30,0x0,0,0x82838496929e9f995e677a595351cdced3d4d2d7d0d5bfbde9eeeff1e0b2b3b1b6b4a5a9a8a428272a26243035332d221b474b504e494a48403c450c69b56f1a18134f050806017846aeeba13b1994c860be09b0e7ecdd977bd9c5cfe1a39cdef02c297c0f3f,102,0x4697730dcb5576a06694ed419cc6b0ce6f407bcfe09f1adbd7ef69,27⟩,
  ⟨122,1,80070,348246,0xcdc8d7d0bde8edf1f0ebe0afb0ccbc424540413fb450494a48393d3cad3616171a14070800,37,0x0,0,0x7a7d70716f72949891909f8e5b7367666a63555653c9cdced2d0c2c4c5bebde5e6e4e7eff1f2dbdfd9d4c6d8bcb4a6a9a8a428292b2a252624cad73034332e2d1f201e231c1b434246414c494a9e3a3b3d40ec450dd53f1109191a13140450070806e1020062935ec0967bc84d8c6d2ccfe9b3e8dd9b694ecb4f7cb80fc318eeaf,129,0x2e0d467b942fd2cc9a52aa55b14140439fefce6fc9ea7591909c6ad5dbddcb,31⟩,
  ⟨122,2,80069,348219,0xcec7d3d2bde9edb3b2adb9bab6b4aaa44245404c4b4f494a48393836afe8e312080600,35,0x0,0,0x79787d76758381709d9ea19b8c8d8889615a6768645351cdced3d4c0bfe5e7e1eeefedf0ecddd9dad8afb0b2b3adb7bab6a8a3282725243130332f2d201e211b4344424c4d4b4f4e494a48393cc6450dc20b09a6a71a3f12290503080659b500c9bd9c8bebe4aa85d21c6b69a5b977de14a4b4b80f0c,118,0x2e1cd25273761666cb649f916f90efa455a07541f2ce,22⟩]⟩,
⟨15,2,1996296,1565244,0xd57243de6f312fd4ccb1c9f069911c46960d3473,20,[
  ⟨131,0,80072,497169,0xcbccc8d4c3cebde4e8e2ebecdfe0daedafb3abb8b9bcb4aaa4a2444240413fd24ed0393738361617151a181208,45,0x0,0,0x818074726d979691909d9ca09f8c8a8e8889875e5f62825c5a676b56595752cacec6d2c2c5c3bee4e8e9e2e1f0ebecdce0daafd1b3abdbb5bca7aaa8a4a227ed58256a24313235332e2d1f201e211c1d1b4344424745bd414c664ba64e4948613b393d3e3c3738f20d0cd4110f161a181319126f03de08010200a530dd54e65db85b8d71d5e3e5efd6c877c9f1bbc1a993461775cca155ae92bfdf3fe7d0d7065178,162,0x55d232cb9476ea669ccc6a73a09a1c1697967bedef692ff29dce9fd5c693647079c9,34⟩,
  ⟨131,1,80069,472338,0xcacbc9cec6d4c3bebde5e6e8e2efedf1f0ebece0d8b3b1adb8dfbcbbaaa4a2444647c8413f4c4ed148393d3c37383616191a420806,53,0x0,0,0x7a7c7677758384807071746d6c959796929f9b8b8c8a8f8889875e615a67666b64656355949952cacbc9ceccc6d2d6d1cfbee6e4e8e2e3e1efedf0eceadcebdedad8afb0adabb8b9b7bbbcbac5c3a7a9a8a4a227b1e7ac24313230332e2ddb201e22211c1d1b444246414c4d4ba64eae4a7239bf3e3c3738f20dd411161715811a141243a008060102009caaf1ddc05d62e9d0c2e5c89ad7b39140c18e564fbd7ba1d5073b13df47583f29905178,174,0xd55c9ad43cbdd6a44646638a476b1111a6fce9feccf97ed91697534d5ea1d479c7b313793d4907079d11c467cd2732ef0d796ef2ff2,54⟩,
  ⟨131,2,80069,472383,0xcac9cebee6e9eff0ebeceae0dab3adabb8bbb4a4a2bd414ed0393738c8163c12c70806,35,0x0,0,0x7c7b7775949d9b8e895e5c5a67666554ced6cfc2bebfe4e9eff0dcded8afdaacb8b9b4a9a4a26a24332ebd2d8283219a4246458741cc4e483d37380d0cd416191a1493a603060102002cbc884a844dd7e3a04bd56b12321e9ca797a525435178,96,0x762ec99190641d9cd26fceb1a0db16464375349f9638119344737079cb1c9731d4a455e0cf4735c6,40⟩,
  ⟨161,0,82833,348219,0xc6c0bf483b3e37070812,10,0x0,0,0x7782909c5e6152cdd4d6d1e9e7def1cba928302f2d1d453f4f4a390ce406d388d2cc8eb4811b4b,39,0x6af0adce7c406670961d9a784469b1ccf2736475a052d7ed,24⟩,
  ⟨161,1,82829,348246,0xcacec0bebfefebd1ab43403f504e3e3c153912074802,22,0x0,0,0x7c829388896acacbced6cfc5bebfdbded7b2e9b9c6a4272b2a26302e1b4540414b4e49d439dc3ef0e00e0f233c5a12040708020051c9e2f1b8d987e39addeb344c281778e1,69,0x409137ad9da0f09911cc799cc8ed73647278d131,20⟩,
  ⟨161,2,82834,373014,0x45,1,0x0,0,0xa2ed2a25302d1b454b5049360e561205ef29,18,0x7ca04090c8cc442fe0f2,10⟩]⟩,
⟨89,0,1893869,1564920,0x4364c694cb119d79cfb070e0c8,13,[
  ⟨151,0,80072,248877,0xcbd4d1c5bde5e1ebecdce0d8b3b5c7f0ab464745d34bee4908070200,28,0x0,0,0x7877756d979891929da09ba18c8f61676a695654589465c9d4d6d1e1f0dfb0b3b8b9b7b6a5a9ede92ae82b1d46403f4d4b7df13710aa0a0ba71519140500ad25c5efe7dd42dae3ec222fdbcfd2887bae23d7265539,85,0x94669faaea479dedf05597efe0d4a49cdd7c38,19⟩,
  ⟨151,1,80072,248904,0xcbc9cdc8d4d1c0c4c5e2eeeff2f0ecdcdddfded9dad8b3abdbb7bbbcbab5b6a7a9aa4344464740d24bd64c39a4e8060200,49,0x0,0,0x7d7586807e737494959798919da0a19f9a9b998c8f8d895f5d6e605b6455565458cacbcdceccc7c6d4d2d7cfc1bebde5e2e1edf0eadcdddbe0dad8b0b3b9dfbaaaa8acabc2272b2ac532309e34351f2321521d1b44424745403f4b4e823ef23a83110b09d1a73971050708010200ecb12659e970af763c7b8e96b885a990b2de6ce3f149aee750e8ef1218130e06d9,143,0xaec96a66db6473ea76b016dd7be0d4,15⟩,
  ⟨151,2,80069,248904,0xcacbcdd3c1c4c5bde6e7e2e1eef1f0ebeadde0ded9d8aebbbab5b6a6a9aab244403f4cd24b50d63b393ea436e81918c7080600,51,0x0,0,0x7877838586806f736d6e97929da0a19f8c8f5f5d6162605b686a6554585752cacbceccc7c8c6d3d4d2d1cfc1c0c4bde5e9e2e1eeedf0eadcdddbe0b0b3b1b9b7bbbcbab6a5a9a8ac28942c26c531342f221d1b4344424d4bc24e7fe73a3e3cec0c10151914050772026cad81ab8d957be32703d993763bb24056704caea71f,127,0xea949f9973a0c8d2ddaab0d4,12⟩,
  ⟨149,0,93869,522081,0xaba3443fd1cfa41a1202,10,0x0,0,0x756f7472929e5e5b6766cacdccd5c3e7eff1f0eceadedad8abb8322d1d44403f4d0408e00102003bf2b36c4381db,46,0x96a43891efce9f,7⟩,
  ⟨149,1,96621,497241,0xccc6bde0b0b2abb8b9bcb4a23e161208,16,0x0,0,0x78777e93929d9b875d666b6997c9c8d6d0e6dfdab6a9a4e852434289277d056ce4d18a2f,36,0xceaa11aee00d6aef,8⟩,
  ⟨149,2,93867,522090,0xc9ccc7d6c0c4c3bfe5e6eff1f0eadbdfded9daafb0b2b3b1b9bcb4a8a2444047d2d74ecf381ae107,40,0x0,0,0x7c778186847e716f7374726e9892909e9ca19a9b8b8c8e885e6162605a6b6496cac9ceccc7c8d3d6d7d1c0c3e5e6e4e7e3eeedf1dcddd9b0aeeab9b7bcc6e0b6b4e8a5a9aaa3a4a22829273435332e2fda911e52443f4dd4693a5849f0630cbd59c5eb1a7db1c4ec050307a006d80200416cb254e1a851ade92b4f76ac4e329f70b8568d7a1ddb6d464221d52c4c89a6f20defbe484acbde,152,0xf0deef919699,6⟩]⟩,
⟨89,1,2172949,1565406,0x37649a96e0911c52d1cff0,11,[
  ⟨30,0,107667,720648,0xbfdeb3bccbc7ab40414d4fe81a,13,0x0,0,0x7e6c9489605d56d1bfe8efbbbce427313543466d373d070297f2e16bda3449b3e6,33,0x1a461d16,4⟩,
  ⟨30,1,85588,521955,0xcad1bfe7e2e1ebeceadaadbeb8c943424c4d50494ab3e81a180802,27,0x0,0,0x7c77716c97885f576bcacbc8c6bde4e8eadfafb0acbfa7eba4a229272b25263033b48322211d1b43bc42453f674a3a37b34ce216aa1a7b04050708060102dee3e6ed3bc3efe173be95ba4bc14146405e54e7284fd6c2b8,87,0xd1cb557c94434416dd1a,10⟩,
  ⟨30,2,85592,521955,0xcabfe1ecdab1adabb8b9b6a244413f4c4d4f4e4a4836e8080200,26,0x0,0,0x79828172949796a19f875e5d5a555654575251cacbccc6d4d0bed2e8e9e3dddfdad8aff0acb8dbbcb4a5a9a429272b2532332e2d83221d1b4344426d4540413f4c4d50494aa63be72c7b241639e41804050308958b8a1773356334ee2fa73828b1ef12,99,0x641ad1ec4355ad161d1c,10⟩,
  ⟨132,0,115942,720648,0xeee043,3,0x0,0,0x9a58393e0100,6,0xefce,2⟩,
  ⟨132,1,107658,571644,0xd0e0acada24a38141208,10,0x0,0,0x7c82817e5f655553cad1c1c2eeede0a731b9473a3b390405019332,27,0x9135c8e01c37d7,7⟩,
  ⟨132,2,129731,621432,0xeb,1,0x0,0,0x7068efadb9a31422ee7956,11,0x475291d7ce,5⟩]⟩,
⟨89,2,2351704,2011716,0x737c97d2344043c8,8,[
  ⟨144,0,93871,273708,0xc9c6d2c2bee8e2e3e1eef1eadeadbacd4647d400,20,0x0,0,0x78767783817f716f7296919da0a19f9b8e5b9365595251caccd7d1c0c3bee8f0e0b0b1b8c8bab5a5aaeed655a83233d34645da49e258160403df5cd58d4f739934dd6d6b7bbbc7847ef292eb5397d0d99a,81,0x69939acbed78ef976479c9dec8eca094f0f2387cd796d2,23⟩,
  ⟨144,1,91111,248877,0xcbc7bee1dedaaeabc8a8464745a9,14,0x0,0,0x7c7e6f919d9e8e8977669453cacbcecdd2cfc2e6e8e2e1f1ecdfadb7a7a9444246454c0e8a97b009aa6e019adac9b59cae817d4f2902eb59eeb684f0f298e41d395518ed6b,69,0x91a46f432f78ecaed1b1cb0dcfce7baa,16⟩,
  ⟨144,2,96631,248877,0xc2e2f1ebeedbd8aba44647b300,13,0x0,0,0x836c8a895952c2c5e2d8b1abb5232168aa580a7d8f563cc4,24,0x7844c99190119fcfaa73f2ce,12⟩,
  ⟨12,0,85583,571653,0xc9c8d6c5f0dab3cbb4474d4b4c483b3c36160806,20,0x0,0,0x787681856f74726d93979ea0a19f9b998a8e895f5d625b54588d57cac9cdc7c8c6d4d6cfc5c3bfe6e9e7e2e3e1f1f0ecdcdddbe0dedad8aebbb6dfc0ebaa29272b2c2a253230351f201e231c43ce474540413f4c4f4e4a48ee3d3e7bab5017d013040503070806010200cbd5a3e8a9a4eaa5af55bab9adef87c11db8cc70d1f2d7e4719d2d4d3849103abd26be0fa2edc2469a,147,0xedc63197936611353832,10⟩,
  ⟨12,1,110422,497160,0xc5e2f2f0ebeae0deb3bddfbf434447414d4f4a460800,22,0x0,0,0x82746d6c97969987726295c9d0eddedab8dbdfbca7a8292b253120dc464740414c4b4f494a8338d40b50ee3a0507080102c68bbdabe8a9e11fc5e971e4c7cce69cc38e28bee723e304,73,0xdb97936f7537f0352e380dd131,13⟩,
  ⟨12,2,85604,521973,0xc9bd413f,4,0x0,0,0x72978a5f5d61cedadfb6251e0405082c02,17,0x75ea6fdb9796,6⟩]⟩,
⟨102,0,1728717,1341846,0x72d573ae96cce0556aaa2f7b66,13,[
  ⟨118,0,91114,298521,0xc8d4bebfe9f1ece0d9daafb1acadbdb4a242474541db484902,25,0x0,0,0x7a7c8270736d6e6c949da087686a56cacbd3d4d1e9e7dcdbe1deb0b2b9b7baa22b2c2a2430332f1f1eac1b4540413f4c4b4e49483e380d0ced0915ebeca5b39506a9d5a8e60ec9ae21dda1b581c2e0a7d0772e90,84,0xad41767566ce32cbc83870971a43477991ec52,19⟩,
  ⟨118,1,91113,323361,0xc4dce0dab1b2a6435049483936cb1a0200,17,0x0,0,0x7a7c777e6f6d6e9861666465556aceccd4d2d7d5d1c0c4d6e3e1eddcd9d8b2b1ada5a8a4a926c23145414e9d383692110b791a52010076964d9bb67115c7e6e01e97493f,68,0x1aceaa1d41479143759d5297cbae6a,15⟩,
  ⟨118,2,91113,298548,0xc8d4c4c5bde8f1ead8afb2b1abb6a6424540414c4bcb151ad3,25,0x0,0,0x7a75826f726d6c9498a08c8a8e885e605b6759cdccc8d7cfc4e5e7e3e1f1f0eae9dfdad8afb3b1b9b7b5cba3a228be24332e2dc71e31434647458641d14948e4a4360dba0b091a35c5c990a6b474b65073dd8bcaf2c65597089bd0cede5c,94,0x35ad4147a01a9d5291409770,12⟩,
  ⟨50,0,88350,298521,0xd5c3e1f2f0dbdeafb0aea840dca4adac,16,0x0,0,0x786f72915b695752ced5e6f2dbdeafaeb5a8d6f0741e95dc370ccf987b,29,0x6a3473697876cfd5db9aefde46,13⟩,
  ⟨50,1,88356,323361,0xc6cfe2eadcdeace1a93ed0,11,0x0,0,0x7e9956c4e1ead8b2b6a7341f8b3f3ed3ac5fba12b5dd,22,0x7016a4d7de46d5,7⟩,
  ⟨50,2,88359,298548,0xc6c2bee8e1efeddcdab0aecc42d648a415c102,19,0x0,0,0x797c8371729f8c895752d6d5cfc4e6e8efedeadcdddbdfafaeb8a7a5a42774ce2f1cb345543a3c373810b667d07a1ea96acb46111896ac,55,0x6a791cd5efcf46,7⟩]⟩,
⟨102,1,2197781,1788804,0xaeed93d7c9ec469166,9,[
  ⟨33,0,85589,323388,0xcbd3d4d7c1c3bee4e8e7eff2dfd9afb0aeb3abb8b4a6f0a4a2434442c8bf45413f4be24839ac16171a120700,44,0x0,0,0x797a8070716f74726d94939798969d9c8b8c8a8f5f62609084676b6463555658595251cbceccc8d4d1c4c5c3bfe5e4e7e2f1f2f0ebecdcdddbded9b0aeb3b1efabb8b9b7b4a6a7a5a9aaa4ed3130a22fafca81211c1b4442ee4745413f884e483a783ed538360d0ebe099e176c1a131266050307612a2899c23bb57d9b08d39a2d6976acbd6adab2954c87bb4acf1110a0402ce3cdd2d889df18c1bc0cd02606e9,161,0x72d51acc16aa9c99961cd46fc6cf379a47b09790b1d7dde0cb7655409d94,30⟩,
  ⟨33,1,85599,323379,0xc8c6d4d7c1c5c3bebde9e7e2edf1f2f0ebecdbd9daafaeb2b3e0b9bba7a5aaa24442464740453f4c4dcb4ecf39a937171a12070600,53,0x0,0,0x797a848076726d93929ca09a9b8c889661605a6a6b696563565857525351cbcec8c6d0cfc5c3bde4e9edf1f2ebecdcdbdfded9daafc4d6abb8b9b7bbcda5a9aaa3a4a227bfe531ee33342d1fca8122f01b43428b474540413f4c4d4b5be2593a3dd53766360c10d2099e8f120405030d98001528023b681ca6e6b407efdd3e49ace8cce3b511b2a17f19bc441826c155bed8e7298e,149,0x666a7b556997d572cc3146e09c78a0769034deb19396f2cbeff035d279aa73,31⟩,
  ⟨33,2,85592,323397,0xc8c6d7c3bfe4e9e7edf1f2f0dab3a7a5a244424540413fd34d4b393e151a120600,33,0x0,0,0x79787d8671939798929a998a8e5f5a6769585951cec8d2c4c3bfe8e9e7e2edf1f2f0ebecdddad8afb3abb8d3b7bbbcb4a7a5a9a22b331f8123c68f43444288414c4b4f4ea63a393dd5370c0912c50615aa050fd740e0e38ca302909e682dc11853,97,0x2f411d7838c9c86f35527944a055c69ad1ec9c99407c311ad2cfeadd73ef9046,32⟩,
  ⟨29,0,85596,546804,0xcdc6d2e6eedc4447b2f2a3e4,12,0x0,0,0x79787b70749f9a5c5a6863585953cacdd3d4c3eddcdfd9d8b2b3bbbcb4a6a72b2a8dc533222321e74246477341483aaa37980ebfb715c42d3f174de3272f90e500d2eec786c69b85a24c8bddd707d0eb80a387608897e166c99906,91,0xd770a49aa0ce9c3716461c995597,14⟩,
  ⟨29,1,107670,521991,0xbfbddabcca4247dc4c4d161715dd,14,0x0,0,0x70989c885e5fcbcce7e3dcd8b2bca7d47f941cb646473fed9736bf114db109161753d167e6cdc222ee51d985c7bd736807ebc8a38b44c6c5,56,0xad64551d789c319a7b327516,12⟩,
  ⟨29,2,85593,348192,0xbf424745ee1715df,8,0x0,0,0x7d74885e635853e6e7dbe0b0abbcbadca7a9aa2b31324794e4483bbf20171545c28c900d81d01d99,40,0x76de7b3440319fc8f09aa016461c9c37d41d,18⟩]⟩,
⟨102,2,2407003,2011797,0x75eaccec,4,[
  ⟨160,0,96622,298584,0xd4e5e1dca6a446b116,9,0x0,0,0x7e6d5a6b6e52cdd2c5bcaaacc6355542944bd00dd4101104c050a076e1c440cb,32,0x46a0e0d16ac9976f,8⟩,
  ⟨160,1,93871,323424,0xc6cfecadab41483912,9,0x0,0,0x676a6b57aa311b50110b,10,0x4170e09d43,5⟩,
  ⟨160,2,113171,373095,0xb43e,2,0x0,0,0x7fe6f0a42971cb,7,0x1a766691,4⟩,
  ⟨159,0,124236,298584,0x0,0,0x0,0,0x806654c1b43ed8,7,0x3734,2⟩,
  ⟨159,1,110434,348237,0xe2bb,2,0x0,0,0x6228474b,4,0xea3444,3⟩,
  ⟨159,2,118695,323424,0x0,0,0x0,0,0xb488,2,0x31,1⟩]⟩,
⟨131,0,2246947,1788318,0x347cf2,3,[
  ⟨144,0,110419,348210,0xcaecba42413fae1a,8,0x0,0,0x7a85809ea05e5ad7efecbcf0adab352e3caf3e76c45968,23,0xe04399f0d1,5⟩,
  ⟨144,1,149055,795195,0x0,0,0x0,0,0x33,1,0xb0,1⟩,
  ⟨144,2,124214,348192,0xcabe,2,0x0,0,0xcdc7dc76427359e0,8,0x78f0d1,3⟩,
  ⟨156,0,138007,820026,0xd300,2,0x0,0,0x687353ceeeb9cd304537109db2,13,0x37,1⟩,
  ⟨156,1,162847,795195,0x0,0,0x0,0,0x98ef,2,0xa4,1⟩,
  ⟨156,2,151807,820035,0x45,1,0x0,0,0xee173788,4,0x31,1⟩]⟩,
⟨131,1,2506183,2011716,0x7943d77c949d,6,[
  ⟨97,0,107664,521973,0xbfebea4e08,5,0x0,0,0x74a1eeea31120540e5,9,0x91d596,3⟩,
  ⟨97,1,96622,397845,0xc6,1,0x0,0,0x7b918fd928111e6d,8,0x919aae69dbd7d5cc,8⟩,
  ⟨97,2,113177,546813,0x0,0,0x0,0,0x7792dfda,4,0x16ea11,3⟩,
  ⟨114,0,85590,621306,0xc64b3c36,4,0x0,0,0x7e989d9f99e3e1eedcdab2b9b6cd1f1e22454e3a3b3e370c1519053017e9331baeddf03223,37,0x7cada49f75d7dd,7⟩,
  ⟨114,1,107670,646146,0xc0e0afb9,4,0x0,0,0x5ec8e9eeb33143bad4,9,0xe0f29d799f4034,7⟩,
  ⟨114,2,107663,646128,0xeb47,2,0x0,0,0xd3e99f430c830713,8,0x9f5244ad75,5⟩]⟩,
⟨131,2,2768266,2235195,0x9a9137,3,[
  ⟨158,0,85591,447480,0xcac6e1ecb3cdad48a81a08,11,0x0,0,0x7775836c919c5f5851c2bee2f0dcdfa5a9a229c0349e2043e13eb84b09a8a7ddc9667a5956cbe40e14,41,0xf072f21ad7ed3796d4,9⟩,
  ⟨158,1,102138,596457,0xcfbfbdeeecdb46,7,0x0,0,0xa1d4eba6a5a2c84b955039101700a9,15,0xae94936fc9cb3137,8⟩,
  ⟨158,2,104907,596466,0xcea6,2,0x0,0,0x7de0a3a855,5,0xec2fc6,3⟩,
  ⟨104,0,96637,646119,0xafb2,2,0x0,0,0xe6b2b5a604e2,6,0xd51a7b,3⟩,
  ⟨104,1,96629,621324,0xe5,1,0x0,0,0x1e,1,0x78c9,2⟩,
  ⟨104,2,121454,646137,0x0,0,0x0,0,0xe6,1,0x99,1⟩]⟩
]

theorem low1_ok : encloses (combineLow tpl1 maskA1 maskA1 lowData1) (rectsMask lowRects1) = true := by
  decide +kernel

end OddSpectrum.Join
