
namespace GZ02

def unit (n : Nat) := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 17 (Nat.add n 1))) 1) 131071

def nz (g x : Nat) :=
  Nat.land g (Nat.shiftRight (Nat.add x (Nat.mul g 65535)) 16)

def take1 (g x f : Nat) := nz g (Nat.land x (Nat.mul g f))

def low (g m x h f : Nat) :=
  bif Nat.beq (Nat.mod h 131071) m then h else Nat.sub g (take1 g x f)

def touch (g k z x : Nat) :=
  nz g (Nat.land (Nat.mul g 65535) (Nat.shiftRight (Nat.mul x z) k))

def slack (d a b u v : Nat) :=
  Nat.sub (Nat.add (Nat.mul d 65536) (Nat.mul a b)) (Nat.mul u v)

def tight (d w : Nat) :=
  Nat.sub d (Nat.land d (Nat.shiftRight (Nat.sub w d) 16))

def bans (g k t s a u f h : Nat) :=
  Nat.lor
    (Nat.mul (Nat.lor u (Nat.land a (touch g k t a))) f)
    (Nat.mul (Nat.land (Nat.sub g u) (touch g k s u)) h)

def cut (x mask : Nat) := Nat.xor x (Nat.land x mask)

def sieve (n m x : Nat) :=
  let g := unit n
  let d := unit (Nat.add n n)
  let dh := Nat.mul d 65536
  let k := Nat.mul 17 n
  let a := take1 g x 0xff00
  bif Nat.blt (Nat.mod a 131071) m then 0 else
  let b := take1 g x 0xf0f0
  let uu := take1 g x 0xcccc
  bif Nat.blt (Nat.mod uu 131071) m then 0 else
  let vv := take1 g x 0xaaaa
  let u := low g m x uu 0x3333
  let v := low g m x vv 0x5555
  let w := slack d a b u v
  bif Nat.beq (Nat.land w dh) dh then
    let aa := low g m x a 0xff
    let bb := low g m x b 0xf0f
    let ww := slack d uu vv aa bb
    bif Nat.beq (Nat.land ww dh) dh then
      let t := tight d w
      let s := tight d ww
      let f := Nat.lor (bans g k t s a aa 0xff 0xff00)
                       (bans g k t s b bb 0xf0f 0xf0f0)
      let h := Nat.lor (bans g k s t uu u 0x3333 0xcccc)
                       (bans g k s t vv v 0x5555 0xaaaa)
      let y := cut x (Nat.lor f h)
      bif Nat.beq (nz g y) g then y else 0
    else 0
  else 0

def pre (x k : Nat) := Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.mul k 17)) 1)
def discrepancy (n i j r x : Nat) :=
  let g := unit n
  let m := Nat.add (Nat.add i j) r
  let z := cut x (Nat.sub x g)
  let a := take1 g z 0xff00
  let b := take1 g z 0xf0f0
  let u := take1 g z 0xcccc
  let v := take1 g z 0xaaaa
  let pa := pre a (Nat.add i r)
  let pu := pre u (Nat.add i r)
  let qb := pre b (Nat.add j r)
  let qu := pre u (Nat.add j r)
  let tt := pre u r
  let neg := Nat.add (Nat.add (Nat.mul pa qu) (Nat.mul pu qb)) (Nat.mul tt (pre (Nat.add u v) m))
  let pos := Nat.add (Nat.add (Nat.mul pa qb) (Nat.mul pu qu)) (Nat.mul tt (pre (Nat.add a b) m))
  Nat.land 131071 (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul (unit (Nat.add n n)) 1024) neg) pos) (Nat.mul 17 m))
def valid (x k f : Nat) := Nat.land (Nat.shiftRight x (Nat.mul k 17)) f
def clip (n k f h : Nat) :=
  cut (Nat.mul (unit n) 65535) (Nat.lor (Nat.shiftLeft (Nat.xor 65535 f) (Nat.mul 17 k))
    (Nat.shiftLeft (Nat.xor 65535 h) (Nat.mul 17 (Nat.sub n k))))
def tryC (n k x d : Nat) (go : Nat → Bool) : Bool :=
  Nat.blt d 1022 ||
  let mask := Nat.land 65535 (Nat.shiftRight 0x10006110866108860008 (Nat.mul 16 (Nat.sub d 1022)))
  Nat.beq (valid x k mask) 0 || go (Nat.land x (clip n k mask mask))
def step (n k x f h d : Nat) (go : Nat → Nat → Bool) : Bool :=
  Nat.beq (valid x k f) 0 || go (Nat.land x (clip n k f h)) d
def test3 (n k x d a b f h g l t w : Nat) (go : Nat → Nat → Bool) : Bool :=
  step n k x f h (Nat.sub (Nat.add d a) 1) go &&
  step n k x g l d go &&
  step n k x t w (Nat.sub (Nat.add d b) 1) go

end GZ02

namespace GZ02

def mixedGap (d a b u v p q : Nat) :=
  let ab := Nat.mul a b
  let uv := Nat.mul u v
  let nn := Nat.mul (Nat.land a u) (Nat.land b v)
  let jj := Nat.mul (Nat.sub a p) (Nat.sub b q)
  Nat.sub (Nat.add (Nat.mul d 65536) (Nat.add ab nn)) (Nat.add uv jj)

def mixedBan (g k t a u p m left right : Nat) :=
  let l := Nat.land a u
  let h := Nat.land p (touch g k t (Nat.sub a p))
  let S := Nat.lor h
    (Nat.lor (Nat.land a (touch g k t p)) (Nat.land l (touch g k t l)))
  let R := Nat.lor (Nat.land (Nat.sub g u)
    (Nat.lor (Nat.land (Nat.sub g a) (touch g k t l)) (touch g k t (Nat.sub u l)))) h
  Nat.lor (Nat.mul (Nat.lor m S) left) (Nat.mul R right)

def joint (x y : Nat) := Nat.add x (Nat.mul y 256)
def together (g k bias t x : Nat) :=
  Nat.land (Nat.mul g 257) (Nat.shiftRight (Nat.add (Nat.mul x t) bias) k)

def jointMask (g x left right : Nat) :=
  Nat.lor (Nat.mul (Nat.land g x) left) (Nat.mul (Nat.shiftRight (Nat.land (Nat.mul g 256) x) 8) right)

def togetherBan (g k bias t a b u v p q m n left right rleft rright : Nat) :=
  let a := joint a b
  let u := joint u v
  let p := joint p q
  let m := joint m n
  let jj := Nat.mul g 257
  let l := Nat.land a u
  let h := Nat.land p (together g k bias t (Nat.sub a p))
  let S := Nat.lor h
    (Nat.lor (Nat.land a (together g k bias t p)) (Nat.land l (together g k bias t l)))
  let R := Nat.lor (Nat.land (Nat.sub jj u)
    (Nat.lor (Nat.land (Nat.sub jj a) (together g k bias t l)) (together g k bias t (Nat.sub u l)))) h
  Nat.lor (jointMask g (Nat.lor m S) left rleft) (jointMask g R right rright)

def frontier (n m x : Nat) :=
  let g := unit n
  let d := unit (Nat.add n n)
  let dh := Nat.mul d 65536
  let k := Nat.add (Nat.mul 17 n) 7
  let bias := Nat.mul (unit (Nat.add n (Nat.add n n))) 32639
  let a := take1 g x 0xff00
  bif Nat.blt (Nat.mod a 131071) m then 0 else
  let b := take1 g x 0xf0f0
  let u := Nat.sub g (take1 g x 0x3333)
  let v := Nat.sub g (take1 g x 0x5555)
  let p := take1 g x 0x3300
  let q := take1 g x 0x5050
  let w := mixedGap d a b u v p q
  bif Nat.beq (Nat.land w dh) dh then
    let aa := bif Nat.beq (Nat.mod a 131071) m then a else 0
    let bb := bif Nat.beq (Nat.mod b 131071) m then b else 0
    let t := tight d w
    let f := togetherBan g k bias t a b u v p q aa bb 0xff 0xcccc 0xf0f 0xaaaa
    let y := cut x f
    bif Nat.beq (nz g y) g then y else 0
  else 0

def rear (n m x : Nat) :=
  let g := unit n
  let d := unit (Nat.add n n)
  let dh := Nat.mul d 65536
  let k := Nat.add (Nat.mul 17 n) 7
  let bias := Nat.mul (unit (Nat.add n (Nat.add n n))) 32639
  let a := take1 g x 0xcccc
  let b := take1 g x 0xaaaa
  let u := Nat.sub g (take1 g x 0xff)
  let v := Nat.sub g (take1 g x 0xf0f)
  let p := take1 g x 0xcc
  let q := take1 g x 0xa0a
  let w := mixedGap d a b u v p q
  bif Nat.beq (Nat.land w dh) dh then
    let t := tight d w
    let f := togetherBan g k bias t a b u v p q 0 0 0x3333 0xff00 0x5555 0xf0f0
    let y := cut x f
    bif Nat.beq (nz g y) g then y else 0
  else 0

def dualBans (g k bias t a b u v p q m n left right rleft rright : Nat) :=
  let a := (Nat.add a (Nat.mul b 256))
  let u := (Nat.add u (Nat.mul v 256))
  let p := (Nat.add p (Nat.mul q 256))
  let m := (Nat.add m (Nat.mul n 256))
  let jj := Nat.mul g 257
  let l := Nat.land a u
  let h := Nat.land p ((Nat.land jj (Nat.shiftRight (Nat.add (Nat.mul (Nat.sub a p) t) bias) k)))
  let S := Nat.lor h
    (Nat.lor (Nat.land a ((Nat.land jj (Nat.shiftRight (Nat.add (Nat.mul p t) bias) k)))) (Nat.land l ((Nat.land jj (Nat.shiftRight (Nat.add (Nat.mul l t) bias) k)))))
  let R := Nat.lor (Nat.land (Nat.sub jj u)
    (Nat.lor (Nat.land (Nat.sub jj a) ((Nat.land jj (Nat.shiftRight (Nat.add (Nat.mul l t) bias) k)))) ((Nat.land jj (Nat.shiftRight (Nat.add (Nat.mul (Nat.sub u l) t) bias) k))))) h
  Nat.lor (Nat.lor (Nat.mul (Nat.land g (Nat.lor m S)) left) (Nat.mul (Nat.shiftRight (Nat.land (Nat.mul g 256) (Nat.lor m S)) 8) rleft)) (Nat.lor (Nat.mul (Nat.land g R) right) (Nat.mul (Nat.shiftRight (Nat.land (Nat.mul g 256) R) 8) rright))

def sweepA (n m x : Nat) :=
  let g := unit n
  let d := unit (Nat.add n n)
  let dh := Nat.mul d 65536
  let k := Nat.add (Nat.mul 17 n) 7
  let bias := Nat.mul (unit (Nat.add n (Nat.add n n))) 32639
  let a := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0xff00)) (Nat.mul g 65535)) 16))
  bif Nat.blt (Nat.mod a 131071) m then 0 else
  let b := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0xf0f0)) (Nat.mul g 65535)) 16))
  let u := Nat.sub g ((Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0x3333)) (Nat.mul g 65535)) 16)))
  let v := Nat.sub g ((Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0x5555)) (Nat.mul g 65535)) 16)))
  let p := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0x3300)) (Nat.mul g 65535)) 16))
  let q := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0x5050)) (Nat.mul g 65535)) 16))
  let w := (Nat.sub (Nat.add (Nat.mul d 65536) (Nat.add (Nat.mul a b) (Nat.mul (Nat.land a u) (Nat.land b v)))) (Nat.add (Nat.mul u v) (Nat.mul (Nat.sub a p) (Nat.sub b q))))
  bif Nat.beq (Nat.land w dh) dh then
    let aa := bif Nat.beq (Nat.mod a 131071) m then a else 0
    let bb := bif Nat.beq (Nat.mod b 131071) m then b else 0
    let t := (Nat.sub d (Nat.land d (Nat.shiftRight (Nat.sub w d) 16)))
    let f := dualBans g k bias t a b u v p q aa bb 0xff 0xcccc 0xf0f 0xaaaa
    let y := (Nat.xor x (Nat.land x f))
    bif Nat.beq (Nat.land g (Nat.shiftRight (Nat.add y (Nat.mul g 65535)) 16)) g then y else 0
  else 0

def sweepU (n m x : Nat) :=
  let g := unit n
  let d := unit (Nat.add n n)
  let dh := Nat.mul d 65536
  let k := Nat.add (Nat.mul 17 n) 7
  let bias := Nat.mul (unit (Nat.add n (Nat.add n n))) 32639
  let a := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0xcccc)) (Nat.mul g 65535)) 16))
  let b := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0xaaaa)) (Nat.mul g 65535)) 16))
  let u := Nat.sub g ((Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0xff)) (Nat.mul g 65535)) 16)))
  let v := Nat.sub g ((Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0xf0f)) (Nat.mul g 65535)) 16)))
  let p := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0xcc)) (Nat.mul g 65535)) 16))
  let q := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land x (Nat.mul g 0xa0a)) (Nat.mul g 65535)) 16))
  let w := (Nat.sub (Nat.add (Nat.mul d 65536) (Nat.add (Nat.mul a b) (Nat.mul (Nat.land a u) (Nat.land b v)))) (Nat.add (Nat.mul u v) (Nat.mul (Nat.sub a p) (Nat.sub b q))))
  bif Nat.beq (Nat.land w dh) dh then
    let t := (Nat.sub d (Nat.land d (Nat.shiftRight (Nat.sub w d) 16)))
    let f := dualBans g k bias t a b u v p q 0 0 0x3333 0xff00 0x5555 0xf0f0
    let y := (Nat.xor x (Nat.land x f))
    bif Nat.beq (Nat.land g (Nat.shiftRight (Nat.add y (Nat.mul g 65535)) 16)) g then y else 0
  else 0

def fastSieve (n m x : Nat) :=
  let s0 := sweepA n m x
  bif Nat.beq s0 0 then 0 else
  let s1 := sweepU n m s0
  bif Nat.beq s1 0 then 0 else
  bif Nat.beq s1 s0 then s0 else
  let s2 := sweepA n m s1
  bif Nat.beq s2 0 then 0 else
  bif Nat.beq s2 s1 then s1 else
  let s3 := sweepU n m s2
  s3

theorem sweepA_eq : sweepA = frontier := rfl
theorem sweepU_eq : sweepU = rear := rfl

end GZ02

namespace GZ02.Cuts

def field (w x : Nat) := Nat.land x (Nat.sub (Nat.shiftLeft 1 w) 1)

def spread (n w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c+1, x =>
    let d := Nat.mod (Nat.land x 127) (Nat.add n 1)
    let s := Nat.mul (Nat.land 1 (Nat.shiftRight x 7)) 4097
    let a := field w (Nat.shiftRight x 8)
    let term := Nat.shiftLeft (Nat.add a (Nat.shiftLeft a (Nat.mul 34 d)))
      (Nat.add (Nat.mul 17 (Nat.sub n d)) s)
    Nat.add term (spread n w c (Nat.shiftRight x (Nat.add w 8)))

def nearby (n g w a : Nat) :=
  Nat.land (Nat.mul g 1023) (Nat.shiftRight (Nat.mul w a) (Nat.mul 17 n))

def score (n g a b l h p q : Nat) :=
  let x := nearby n g p l
  let y := nearby n g q l
  let r := Nat.add x (Nat.mul g a)
  let s := Nat.add y (Nat.mul g b)
  let diff := Nat.sub (Nat.add (Nat.mul g 2048) (Nat.add r (nearby n g p h))) (Nat.add s y)
  let good := Nat.land (Nat.sub h l) (Nat.shiftRight diff 11)
  let gain := Nat.mod (Nat.land (Nat.mul good 2047) diff) 131071
  let pos := Nat.mod (Nat.land (Nat.mul l 2047) r) 131071
  let neg := Nat.mod (Nat.land (Nat.mul l 2047) s) 131071
  Nat.sub (Nat.add (Nat.add 131072 gain) pos) neg

def test (n m y w : Nat) :=
  let g := unit n
  let h := Nat.land w 31
  let t := Nat.land (Nat.shiftRight w 5) 63
  let a := Nat.sub t 31
  let b := Nat.sub 31 t
  let width := Nat.land (Nat.shiftRight w 11) 7
  let len := Nat.land (Nat.shiftRight w 14) 63
  let v := spread n width len (Nat.shiftRight w 20)
  let p := field 4097 v
  let q := Nat.shiftRight v 4097
  Nat.ble (Nat.add (Nat.mod p 131071) (Nat.mod q 131071)) 510 &&
    Nat.blt
      (Nat.add
        (score n g (Nat.add h a) b (Nat.sub g (take1 g y 0xff)) (take1 g y 0xff00) p q)
        (score n g b a (Nat.sub g (take1 g y 0x3333)) (take1 g y 0xcccc) q p))
      (Nat.add 262144 (Nat.mul h m))

def probe (n m y code : Nat) :=
  bif Nat.beq code 0 then false else
  let k := Nat.land code 255
  let z := Nat.mod y (Nat.land (Nat.shiftRight code 8) 16777215)
  let w := Nat.shiftRight code (Nat.add 32 (Nat.mul (Nat.mod z k) 16))
  let idx := Nat.land w 4095
  bif Nat.beq idx 0 || !(Nat.beq (Nat.land (Nat.shiftRight w 12) 15) (Nat.land (Nat.div z k) 15))
  then false
  else test n m y (Nat.shiftRight code (Nat.mul idx 4))

end GZ02.Cuts

namespace GZ02

def expandSpec (n i j a b e r x : Nat) (go : Nat → Bool) :=
  let d := discrepancy n i j r x
  let cgo := tryC n (Nat.add (Nat.add i j) r) (go:=go)
  let pgo (z v : Nat) :=
    bif Nat.beq (valid z (Nat.add i r) 0x33cc) 0 then cgo z v else
    test3 n (Nat.add i r) z v b (Nat.sub 2 b)
      0xcc 0xa0a 0xcc33 0xa5a5 0x3300 0x5050 cgo
  let qgo (z v : Nat) :=
    bif Nat.beq (valid z (Nat.add j r) 0x3c3c) 0 then pgo z v else
    test3 n (Nat.add j r) z v a (Nat.sub 2 a)
      0xc0c 0xaa 0xc3c3 0xaa55 0x3030 0x5500 pgo
  bif Nat.beq (valid x r 0xcccc) 0 then qgo x d else
  step n r x 0x3333 0x5555 d qgo &&
  step n r x 0xcccc 0xaaaa (Nat.sub (Nat.add d e) 1) qgo

def readDelta (n i j r x : Nat) :=
  let g := unit n
  let m := Nat.add (Nat.add i j) r
  let z := (Nat.xor x (Nat.land x (Nat.sub x g)))
  let a := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land z (Nat.mul g 0xff00)) (Nat.mul g 65535)) 16))
  let b := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land z (Nat.mul g 0xf0f0)) (Nat.mul g 65535)) 16))
  let u := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land z (Nat.mul g 0xcccc)) (Nat.mul g 65535)) 16))
  let v := (Nat.land g (Nat.shiftRight (Nat.add (Nat.land z (Nat.mul g 0xaaaa)) (Nat.mul g 65535)) 16))
  let pa := (Nat.land a (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.add i r) 17)) 1))
  let pu := (Nat.land u (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.add i r) 17)) 1))
  let qb := (Nat.land b (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.add j r) 17)) 1))
  let qu := (Nat.land u (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.add j r) 17)) 1))
  let tt := (Nat.land u (Nat.sub (Nat.shiftLeft 1 (Nat.mul r 17)) 1))
  let neg := Nat.add (Nat.add (Nat.mul pa qu) (Nat.mul pu qb)) (Nat.mul tt ((Nat.land (Nat.add u v) (Nat.sub (Nat.shiftLeft 1 (Nat.mul m 17)) 1))))
  let pos := Nat.add (Nat.add (Nat.mul pa qb) (Nat.mul pu qu)) (Nat.mul tt ((Nat.land (Nat.add a b) (Nat.sub (Nat.shiftLeft 1 (Nat.mul m 17)) 1))))
  Nat.land 131071 (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul (unit (Nat.add n n)) 1024) neg) pos) (Nat.mul 17 m))

def expand (n i j a b e r x : Nat) (go : Nat → Bool) :=
  let d := readDelta n i j r x
  let cgo (z v : Nat) :=
    let k := Nat.add (Nat.add i j) r
    Nat.blt v 1022 ||
    let mask := Nat.land 65535 (Nat.shiftRight 0x10006110866108860008 (Nat.mul 16 (Nat.sub v 1022)))
    Nat.beq (Nat.land (Nat.shiftRight z (Nat.mul k 17)) mask) 0 || go (Nat.land z (clip n k mask mask))
  let pgo (z v : Nat) :=
    bif Nat.beq (valid z (Nat.add i r) 0x33cc) 0 then cgo z v else
    (Nat.beq (Nat.land (Nat.shiftRight z (Nat.mul (Nat.add i r) 17)) 0xcc) 0 || cgo (Nat.land z (clip n (Nat.add i r) 0xcc 0xa0a)) (Nat.sub (Nat.add v b) 1)) &&
      (Nat.beq (Nat.land (Nat.shiftRight z (Nat.mul (Nat.add i r) 17)) 0xcc33) 0 || cgo (Nat.land z (clip n (Nat.add i r) 0xcc33 0xa5a5)) v) &&
      (Nat.beq (Nat.land (Nat.shiftRight z (Nat.mul (Nat.add i r) 17)) 0x3300) 0 || cgo (Nat.land z (clip n (Nat.add i r) 0x3300 0x5050)) (Nat.sub (Nat.add v (Nat.sub 2 b)) 1))
  let qgo (z v : Nat) :=
    bif Nat.beq (valid z (Nat.add j r) 0x3c3c) 0 then pgo z v else
    (Nat.beq (Nat.land (Nat.shiftRight z (Nat.mul (Nat.add j r) 17)) 0xc0c) 0 || pgo (Nat.land z (clip n (Nat.add j r) 0xc0c 0xaa)) (Nat.sub (Nat.add v a) 1)) &&
      (Nat.beq (Nat.land (Nat.shiftRight z (Nat.mul (Nat.add j r) 17)) 0xc3c3) 0 || pgo (Nat.land z (clip n (Nat.add j r) 0xc3c3 0xaa55)) v) &&
      (Nat.beq (Nat.land (Nat.shiftRight z (Nat.mul (Nat.add j r) 17)) 0x3030) 0 || pgo (Nat.land z (clip n (Nat.add j r) 0x3030 0x5500)) (Nat.sub (Nat.add v (Nat.sub 2 a)) 1))
  bif Nat.beq (valid x r 0xcccc) 0 then qgo x d else
  (Nat.beq (Nat.land (Nat.shiftRight x (Nat.mul r 17)) 0x3333) 0 || qgo (Nat.land x (clip n r 0x3333 0x5555)) d) &&
      (Nat.beq (Nat.land (Nat.shiftRight x (Nat.mul r 17)) 0xcccc) 0 || qgo (Nat.land x (clip n r 0xcccc 0xaaaa)) (Nat.sub (Nat.add d e) 1))

theorem expand_eq : expand = expandSpec := rfl

def bump (code n m i j a b e r x : Nat) (go : Nat → Bool) :=
  let y := fastSieve n m x
  Nat.beq y 0 || Cuts.probe n m y code || expand n i j a b e r y go


def full (code n m i j a b e : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | d+1, r, x => bump code n m i j a b e r x (full code n m i j a b e d (Nat.add r 1))

def width (r : Nat) := Nat.shiftLeft 1 (Nat.mul 5 (Nat.sub 121 r))

def ord3 (x k f g : Nat) :=
  bif Nat.beq (valid x k f) 0 then
    bif Nat.beq (valid x k g) 0 then 2 else 1
  else 0

def tag (i j r x : Nat) :=
  let u := bif Nat.beq (valid x r 0x3333) 0 then 9 else 0
  let q := ord3 x (Nat.add j r) 0xc0c 0xc3c3
  let p := ord3 x (Nat.add i r) 0xcc 0xcc33
  Nat.add (Nat.add u (Nat.mul 3 q)) p

def off (i j r x : Nat) := Nat.mul (tag i j r x) (width (Nat.add r 1))

def visit (code n m i j a b e : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | d+1, r, x, lo, hi =>
    bif Nat.beq hi 0 || Nat.ble (width r) lo then true
    else bif Nat.beq lo 0 && Nat.ble (width r) hi then
      full code n m i j a b e (d+1) r x
    else bump code n m i j a b e r x (fun y =>
      visit code n m i j a b e d (Nat.add r 1) y (Nat.sub lo (off i j r y)) (Nat.sub hi (off i j r y)))

def choose3 (k f g h : Nat) := bif Nat.beq k 0 then f else bif Nat.beq k 1 then g else h

def ud (k : Nat) := bif Nat.beq k 0 then 0x3333 else 0xcccc
def ur (k : Nat) := bif Nat.beq k 0 then 0x5555 else 0xaaaa
def pd (k : Nat) := choose3 k 0xcc 0xcc33 0x3300
def pr (k : Nat) := choose3 k 0xa0a 0xa5a5 0x5050
def qd (k : Nat) := choose3 k 0xc0c 0xc3c3 0x3030
def qr (k : Nat) := choose3 k 0xaa 0xaa55 0x5500
def cd (k : Nat) := Nat.land 65535 (Nat.shiftRight 0x10006110866108860008 (Nat.mul 16 k))

def pin (n k x f h : Nat) := Nat.land x (clip n k f h)

end GZ02

namespace GZ02

def globalL : Nat := 0x1000080000000000000000000000000000000000000400000000000080000000000000000000040000000000008000000000001000080000000000010000000000000000000008000000000001000000000000200010000000000002000000000000400000001000080000000000000000000000002000000000000000000001000080000000200000000000040000000000008000400000000000000000000000010000000040000000000008000000000000000080000000000000000000040000000000000000400000000000000000000200000000000000002000000000000400000000000080000000200000000000000002000000000000400000001
def globalR : Nat := 0x1000000004000000000000800000000000000008000000020000000000004000000000000800000000000000008000000000000000000004000000000000000040000000000000000000020000000000000000200000000000040000000100000000000000000000000004000200000000000040000000000008000000020001000000000000000000000800000000000000000000000020001000000004000000000000800000000000100008000000000001000000000000200000000000000000000100000000000020001000000000000200000000000040000000000000000000020000000000004000000000000000000000000000000000000020001

def allowed (a : Nat) := !(Nat.beq (Nat.land 1 (Nat.shiftRight globalL (Nat.mul 17 a))) 0)

def crop (n a x : Nat) := Nat.land (unit n) (Nat.shiftRight x (Nat.mul 17 a))

def leftB (n a : Nat) := crop n a globalL
def rightB (n a : Nat) := crop n (Nat.sub 120 (Nat.add n a)) globalR

def region (n a : Nat) :=
  let u := unit n
  let x := Nat.mul u 65535
  let bad := Nat.lor (Nat.mul (Nat.sub u (leftB n a)) 0xff00)
    (Nat.mul (Nat.sub u (rightB n a)) 0xf0f0)
  cut x bad

def anchors (n a : Nat) :=
  let x := pin n 0 (region n a) 0x8000 0x8000
  bif Nat.beq (Nat.mod n 2) 0 then pin n (Nat.div n 2) x 0x9009 0x9009 else x

def lock (n x k f g : Nat) :=
  let d := unit (Nat.sub k 1)
  let p := Nat.mul d (Nat.xor 65535 f)
  let q := Nat.shiftLeft (Nat.mul d (Nat.xor 65535 g)) (Nat.mul 17 (Nat.sub (Nat.add n 1) k))
  cut x (Nat.lor p q)

def fixAt (n x k f g u v : Nat) :=
  pin n k (lock n x k f g) u v

def init (n d i j a b e : Nat) :=
  let x := fixAt n (anchors n d) i (pd 1) (pr 1) (pd a) (pr a)
  let y := fixAt n x j (qd 1) (qr 1) (qd b) (qr b)
  let w := cd (Nat.sub 3 e)
  fixAt n y (Nat.add i j) (cd 2) (cd 2) w w

def demand (_i : Nat) := 22
def cross (a b : Nat) := bif Nat.beq a b then 2 else 0

def trial (code n d i j a b lo hi : Nat) :=
  let e := cross a b
  let g := unit n
  let x := init n d i j a b e
  bif Nat.beq (nz g x) g then
    visit code n (demand i) i j a b e (Nat.sub n (Nat.add i j)) 1 x lo hi
  else true

def each (g : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => g k && each g k

def skip (bits k lo hi : Nat) (g : Nat → Nat → Bool) :=
  let b := Nat.shiftLeft k bits
  bif Nat.ble hi b || Nat.ble (Nat.add b (Nat.shiftLeft 1 bits)) lo then true
  else g (Nat.sub lo b) (Nat.sub hi b)

def scan (s bits lo hi : Nat) (job : Nat → Nat → Nat → Bool) :=
  each (fun k => skip bits k lo hi (job k)) s

def signs (code n d i j lo hi : Nat) :=
  scan 2 601 lo hi fun p u v =>
    scan 2 600 u v fun q => trial code n d i j (Nat.mul 2 p) (Nat.mul 2 q)

def depths (code n d lo hi : Nat) :=
  scan 60 608 lo hi fun i u v =>
    bif Nat.ble i 1 || Nat.ble n (Nat.mul 2 i) then true else
    scan i 602 u v fun j l h =>
      bif Nat.beq j 0 || Nat.blt n (Nat.mul 2 (Nat.add i j)) then true else
      signs code n d i j l h

def check (code lo hi : Nat) :=
  scan 121 621 lo hi fun d u v =>
    bif allowed d then
      scan 121 614 u v fun b l h =>
        bif Nat.ble b d || !(allowed b) then true else
        let n := Nat.sub b d
        bif Nat.blt (Nat.mod (leftB n d) 131071) 22 then true else depths code n d l h
    else true

end GZ02

namespace GZ02

def Gap (id : Nat) := ∀ code lo hi : Nat, lo ≤ id → id < hi → check code lo hi = true → False
def Closed (lo hi : Nat) := ∀ id, Gap id → lo ≤ id → id < hi → False

theorem doneBlock {code lo hi : Nat} (h : check code lo hi = true) : Closed lo hi :=
  fun _ e hl hr => e code lo hi hl hr h

theorem chain {lo mid hi : Nat} (f : Closed lo mid) (g : Closed mid hi) : Closed lo hi :=
  fun id e hl hr => if h : id < mid then f id e hl h else g id e (Nat.le_of_not_lt h) hr

abbrev key (v shift : Nat) := Nat.shiftLeft v shift

end GZ02

namespace GZ02

theorem slab (code lo l hi h : Nat) (e : check code (key lo l) (key hi h) = true) :
    Closed (key lo l) (key hi h) := doneBlock e

end GZ02
