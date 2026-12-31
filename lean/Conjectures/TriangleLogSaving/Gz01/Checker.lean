namespace Gz01

def I128 : Nat := 0xffffffffffffffffffffffffffffffff
def M1 : Nat := 0x55555555555555555555555555555555
def M2 : Nat := 0x33333333333333333333333333333333
def M4 : Nat := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f

def B128 : Nat := 0xc02424c84992c10d260a44221125128
def U128 : Nat := 0xd82524c86992c30d264a44b29165128

def Blist : List Nat :=
  [3, 5, 8, 12, 14, 17, 20, 24, 29, 33, 38, 42, 45, 47, 53, 54, 57, 60, 62, 63,
   68, 74, 75, 77, 80, 83, 84, 87, 90, 95, 98, 99, 102, 105, 110, 113, 122, 123]

def Ulist : List Nat :=
  [3, 5, 8, 12, 14, 17, 18, 20, 24, 27, 29, 32, 33, 35, 38, 42, 45, 47, 50, 53,
   54, 57, 60, 62, 63, 68, 69, 74, 75, 77, 80, 83, 84, 87, 89, 90, 95, 98, 99,
   102, 105, 108, 110, 113, 119, 120, 122, 123]

def msub (a b : Nat) : Nat := Nat.sub a (Nat.land a b)

def bitAt (k : Nat) : Nat := Nat.shiftLeft 1 k

def hasBit (m k : Nat) : Bool := !(Nat.beq (Nat.land m (bitAt k)) 0)

def sh128 (m : Nat) (neg : Bool) (k : Nat) : Nat :=
  if neg then Nat.shiftRight m k else Nat.land (Nat.shiftLeft m k) I128

def sh128Off (m u : Nat) : Nat :=
  if Nat.blt u 127 then Nat.shiftRight m (Nat.sub 127 u)
  else Nat.land (Nat.shiftLeft m (Nat.sub u 127)) I128

def intMask (lo hi : Nat) : Nat :=
  if Nat.blt hi lo then 0
  else Nat.land (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.add (Nat.sub hi lo) 1)) 1) lo) I128

def pop128 (x : Nat) : Nat :=
  let x := Nat.add (Nat.land x M1) (Nat.land (Nat.shiftRight x 1) M1)
  let x := Nat.add (Nat.land x M2) (Nat.land (Nat.shiftRight x 2) M2)
  let x := Nat.land (Nat.add x (Nat.shiftRight x 4)) M4
  let x := Nat.add x (Nat.shiftRight x 8)
  let x := Nat.add x (Nat.shiftRight x 16)
  let x := Nat.add x (Nat.shiftRight x 32)
  let x := Nat.add x (Nat.shiftRight x 64)
  Nat.land x 255

def rmMask (Wc Ac : Nat) (shNeg : Bool) (shAbs u : Nat) : Nat × Nat :=
  if shNeg then
    if Nat.blt 254 (Nat.add shAbs u) then (0, 255)
    else
      let u2 := Nat.sub (Nat.sub 254 shAbs) u
      (Nat.land Ac (sh128Off Wc (Nat.sub 254 u2)), u2)
  else
    if Nat.blt u shAbs then (0, 255)
    else
      let u2 := Nat.sub (Nat.add 254 shAbs) u
      if Nat.blt 254 u2 then (0, 255)
      else (Nat.land Ac (sh128Off Wc (Nat.sub 254 u2)), u2)

structure St where
  Wi : Nat
  Wc : Nat
  Ai : Nat
  Ac : Nat

def cleanD (shNeg : Bool) (shAbs : Nat) (Wi Wc Ai Ac : Nat) : Option St :=
  let forbW := Nat.lor Ai (sh128 Ai shNeg shAbs)
  if !(Nat.beq (Nat.land Wi forbW) 0) then none
  else
    let Wc := msub Wc forbW
    let forbA := Nat.lor (Nat.lor Wi (sh128 Wi (!shNeg) shAbs))
                         (Nat.lor (sh128 Ai shNeg shAbs) (sh128 Ai (!shNeg) shAbs))
    if !(Nat.beq (Nat.land Ai forbA) 0) then none
    else
      let Ac := msub Ac forbA
      if !(Nat.beq (msub Wi Wc) 0) || !(Nat.beq (msub Ai Ac) 0) then none
      else some ⟨Wi, Wc, Ai, Ac⟩

def safeCheck (mode : Nat) (shNeg : Bool) (shAbs : Nat) (st : St) : Bool :=
  let Sc := Nat.lor st.Wc st.Ac
  let tot := pop128 Sc
  if Nat.beq mode 0 then Nat.ble tot 18
  else if Nat.beq mode 1 then Nat.ble tot 21
  else
    if Nat.ble tot 12 then true
    else if Nat.blt 21 tot then false
    else
      let sOut := pop128 (msub (Nat.lor st.Wi st.Ai) B128)
      let tOut := pop128 (msub (Nat.lor st.Wi (sh128 st.Ai shNeg shAbs)) B128)
      let outIn := if Nat.ble tOut sOut then sOut else tOut
      if Nat.blt 2 outIn then true
      else
        let inBS := pop128 (Nat.land Sc B128)
        let Tc := Nat.lor st.Wc (sh128 st.Ac shNeg shAbs)
        let totT := pop128 Tc
        let inBT := pop128 (Nat.land Tc B128)
        let a2 := if Nat.ble tot (Nat.add inBS 2) then tot else Nat.add inBS 2
        let b2 := if Nat.ble totT (Nat.add inBT 2) then totT else Nat.add inBT 2
        if Nat.blt 18 (if Nat.ble a2 b2 then a2 else b2) then false
        else if Nat.blt 1 outIn then true
        else
          let a1 := if Nat.ble tot (Nat.add inBS 1) then tot else Nat.add inBS 1
          let b1 := if Nat.ble totT (Nat.add inBT 1) then totT else Nat.add inBT 1
          if Nat.blt 15 (if Nat.ble a1 b1 then a1 else b1) then false
          else if Nat.blt 0 outIn then true
          else
            let a0 := if Nat.ble tot inBS then tot else inBS
            let b0 := if Nat.ble totT inBT then totT else inBT
            Nat.ble (if Nat.ble a0 b0 then a0 else b0) 12

def lowBitTree : Nat → Nat → Nat → Nat
  | 0, _, lo => lo
  | d + 1, m, lo =>
    let half := Nat.shiftLeft 1 d
    let loMask := Nat.sub (Nat.shiftLeft 1 half) 1
    let mLo := Nat.land m loMask
    if Nat.beq mLo 0 then lowBitTree d (Nat.shiftRight m half) (Nat.add lo half)
    else lowBitTree d mLo lo

def lowBit (m : Nat) : Nat := lowBitTree 7 m 0

def highBitTree : Nat → Nat → Nat → Nat
  | 0, _, lo => lo
  | d + 1, m, lo =>
    let half := Nat.shiftLeft 1 d
    let mHi := Nat.shiftRight m half
    if Nat.beq mHi 0 then highBitTree d m lo
    else highBitTree d mHi (Nat.add lo half)

def highBit (m : Nat) : Nat := highBitTree 7 m 0

def checkRefl (S T c : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok := if hasBit S k then Nat.ble k c && hasBit T (Nat.sub c k) else true
    ok && checkRefl S T c k

def isCong128 (shNeg : Bool) (shAbs : Nat) (st : St) : Bool :=
  let S := Nat.lor st.Wi st.Ai
  let T := Nat.lor st.Wi (sh128 st.Ai shNeg shAbs)
  if Nat.beq S 0 || Nat.beq T 0 then true
  else
    let minS := lowBit S
    let minT := lowBit T
    let trOk :=
      if Nat.ble minS minT then Nat.beq (sh128 S false (Nat.sub minT minS)) T
      else Nat.beq (sh128 S true (Nat.sub minS minT)) T
    if trOk then true
    else
      let maxT := highBit T
      checkRefl S T (Nat.add minS maxT) 128

inductive OpRes where
  | dead : OpRes
  | fail : OpRes
  | ok (curD : Nat) (st : St) : OpRes

def applyOp (shNeg : Bool) (shAbs w0 w1 a0 a1 maxD curD : Nat) (st : St) (tok : Nat) : OpRes :=
  if Nat.ble tok 255 then
    let u := Nat.sub tok 1
    let (rmm, _) := rmMask st.Wc st.Ac shNeg shAbs u
    if !(Nat.beq rmm 0) then OpRes.fail
    else if !(Nat.beq (Nat.land st.Ai (sh128Off st.Wi (Nat.sub 254 u))) 0) then OpRes.dead
    else
      let Wc := msub st.Wc (sh128Off st.Ai u)
      let Ac := msub st.Ac (sh128Off st.Wi (Nat.sub 254 u))
      if !(Nat.beq (msub st.Wi Wc) 0) || !(Nat.beq (msub st.Ai Ac) 0) then OpRes.dead
      else OpRes.ok curD ⟨st.Wi, Wc, st.Ai, Ac⟩
  else if Nat.ble tok 510 then
    let u := Nat.sub tok 256
    let lm := pop128 (Nat.land st.Ai (sh128Off st.Wi (Nat.sub 254 u)))
    let (rmm, u2) := rmMask st.Wc st.Ac shNeg shAbs u
    let rm := pop128 rmm
    if Nat.blt rm lm then OpRes.dead
    else if !(Nat.beq rm lm) then OpRes.fail
    else
      let Ai := if Nat.beq rmm 0 then st.Ai else Nat.lor st.Ai rmm
      let Wi := if Nat.beq rmm 0 then st.Wi else Nat.lor st.Wi (sh128Off rmm u2)
      let Wc := msub st.Wc (msub (sh128Off Ai u) Wi)
      let Ac := msub st.Ac (msub (sh128Off Wi (Nat.sub 254 u)) Ai)
      match cleanD shNeg shAbs Wi Wc Ai Ac with
      | none => OpRes.dead
      | some st2 => OpRes.ok curD st2
  else if Nat.ble tok 575 then
    let i := Nat.sub tok 512
    if Nat.beq i 0 || Nat.ble curD i then OpRes.fail
    else
      let bw1 := bitAt (Nat.add w0 i)
      let bw2 := bitAt (Nat.sub w1 i)
      let ba1 := bitAt (Nat.add a0 i)
      let ba2 := bitAt (Nat.sub a1 i)
      let Wi := if !(Nat.beq (Nat.land st.Wi (Nat.lor bw1 bw2)) 0) then Nat.lor st.Wi (Nat.lor bw1 bw2) else st.Wi
      let Wc := if Nat.beq (Nat.land st.Wc bw1) 0 || Nat.beq (Nat.land st.Wc bw2) 0 then msub st.Wc (Nat.lor bw1 bw2) else st.Wc
      let Ai := if !(Nat.beq (Nat.land st.Ai (Nat.lor ba1 ba2)) 0) then Nat.lor st.Ai (Nat.lor ba1 ba2) else st.Ai
      let Ac := if Nat.beq (Nat.land st.Ac ba1) 0 || Nat.beq (Nat.land st.Ac ba2) 0 then msub st.Ac (Nat.lor ba1 ba2) else st.Ac
      match cleanD shNeg shAbs Wi Wc Ai Ac with
      | none => OpRes.dead
      | some st2 => OpRes.ok curD st2
  else
    let d := Nat.sub tok 576
    if Nat.blt d curD || Nat.blt maxD d then OpRes.fail
    else
      let skipOk :=
        if Nat.ble d curD then true
        else
          Nat.beq (Nat.land st.Wc (intMask (Nat.add w0 curD) (Nat.sub (Nat.add w0 d) 1))) 0 &&
          Nat.beq (Nat.land st.Wc (intMask (Nat.add (Nat.sub w1 d) 1) (Nat.sub w1 curD))) 0 &&
          Nat.beq (Nat.land st.Ac (intMask (Nat.add a0 curD) (Nat.sub (Nat.add a0 d) 1))) 0 &&
          Nat.beq (Nat.land st.Ac (intMask (Nat.add (Nat.sub a1 d) 1) (Nat.sub a1 curD))) 0
      if !skipOk then OpRes.fail
      else
        let bw1 := bitAt (Nat.add w0 d)
        let bw2 := bitAt (Nat.sub w1 d)
        let ba1 := bitAt (Nat.add a0 d)
        let ba2 := bitAt (Nat.sub a1 d)
        let canPos := !(Nat.beq (Nat.land st.Wc bw1) 0) && Nat.beq (Nat.land st.Wi bw2) 0 &&
                      !(Nat.beq (Nat.land st.Ac ba1) 0) && Nat.beq (Nat.land st.Ai ba2) 0
        let canNeg := !(Nat.beq (Nat.land st.Wc bw2) 0) && Nat.beq (Nat.land st.Wi bw1) 0 &&
                      !(Nat.beq (Nat.land st.Ac ba2) 0) && Nat.beq (Nat.land st.Ai ba1) 0
        if canPos || canNeg then OpRes.fail
        else
          let Wi := if !(Nat.beq (Nat.land st.Wi (Nat.lor bw1 bw2)) 0) then Nat.lor st.Wi (Nat.lor bw1 bw2) else st.Wi
          let Wc := if Nat.beq (Nat.land st.Wc bw1) 0 || Nat.beq (Nat.land st.Wc bw2) 0 then msub st.Wc (Nat.lor bw1 bw2) else st.Wc
          let Ai := if !(Nat.beq (Nat.land st.Ai (Nat.lor ba1 ba2)) 0) then Nat.lor st.Ai (Nat.lor ba1 ba2) else st.Ai
          let Ac := if Nat.beq (Nat.land st.Ac ba1) 0 || Nat.beq (Nat.land st.Ac ba2) 0 then msub st.Ac (Nat.lor ba1 ba2) else st.Ac
          match cleanD shNeg shAbs Wi Wc Ai Ac with
          | none => OpRes.dead
          | some st2 => OpRes.ok (Nat.add d 1) st2

def runWord (shNeg : Bool) (shAbs w0 w1 a0 a1 maxD : Nat) : Nat → Nat → Nat → St → OpRes
  | 0, _, curD, st => OpRes.ok curD st
  | k + 1, w, curD, st =>
    if Nat.beq w 0 then OpRes.ok curD st
    else
      let tok := Nat.land w 1023
      match applyOp shNeg shAbs w0 w1 a0 a1 maxD curD st tok with
      | OpRes.dead => OpRes.dead
      | OpRes.fail => OpRes.fail
      | OpRes.ok curD' st' => runWord shNeg shAbs w0 w1 a0 a1 maxD k (Nat.shiftRight w 10) curD' st'

def runWords (shNeg : Bool) (shAbs w0 w1 a0 a1 maxD : Nat) : List Nat → Nat → St → OpRes
  | [], curD, st => OpRes.ok curD st
  | w :: ws, curD, st =>
    match runWord shNeg shAbs w0 w1 a0 a1 maxD 24 w curD st with
    | OpRes.dead => OpRes.dead
    | OpRes.fail => OpRes.fail
    | OpRes.ok curD' st' => runWords shNeg shAbs w0 w1 a0 a1 maxD ws curD' st'

inductive Cert where
  | E : Cert
  | L1 (w : Nat) : Cert
  | L (ops : List Nat) : Cert
  | B (ops : List Nat) (tag : Nat) (l r : Cert) : Cert
  | D (ops : List Nat) (d : Nat) (pos neg nxt : Cert) : Cert

def checkLeaf (mode : Nat) (shNeg : Bool) (shAbs w0 w1 a0 a1 maxD curD : Nat) (st : St) : Bool :=
  if safeCheck mode shNeg shAbs st then true
  else if Nat.blt maxD curD then true
  else if Nat.beq (Nat.land st.Wc (intMask (Nat.add w0 curD) (Nat.add w0 maxD))) 0 &&
          Nat.beq (Nat.land st.Wc (intMask (Nat.sub w1 maxD) (Nat.sub w1 curD))) 0 &&
          Nat.beq (Nat.land st.Ac (intMask (Nat.add a0 curD) (Nat.add a0 maxD))) 0 &&
          Nat.beq (Nat.land st.Ac (intMask (Nat.sub a1 maxD) (Nat.sub a1 curD))) 0 then true
  else if Nat.beq (msub st.Wc st.Wi) 0 && Nat.beq (msub st.Ac st.Ai) 0 then
    isCong128 shNeg shAbs st
  else false

def checkCert (mode : Nat) (shNeg : Bool) (shAbs w0 w1 a0 a1 maxD : Nat) : Nat → St → Cert → Bool
  | curD, st, Cert.E => checkLeaf mode shNeg shAbs w0 w1 a0 a1 maxD curD st
  | curD, st, Cert.L1 w =>
    match runWord shNeg shAbs w0 w1 a0 a1 maxD 24 w curD st with
    | OpRes.dead => true
    | OpRes.fail => false
    | OpRes.ok curD' st' => checkLeaf mode shNeg shAbs w0 w1 a0 a1 maxD curD' st'
  | curD, st, Cert.L ops =>
    match runWords shNeg shAbs w0 w1 a0 a1 maxD ops curD st with
    | OpRes.dead => true
    | OpRes.fail => false
    | OpRes.ok curD' st' => checkLeaf mode shNeg shAbs w0 w1 a0 a1 maxD curD' st'
  | curD, st, Cert.B ops btag l r =>
    match runWords shNeg shAbs w0 w1 a0 a1 maxD ops curD st with
    | OpRes.dead => true
    | OpRes.fail => false
    | OpRes.ok curD' st' =>
      if safeCheck mode shNeg shAbs st' then true
      else if Nat.blt btag 128 then
        let b := bitAt btag
        let ok1 := match cleanD shNeg shAbs st'.Wi st'.Wc (Nat.lor st'.Ai b) st'.Ac with
          | none => true
          | some st1 => checkCert mode shNeg shAbs w0 w1 a0 a1 maxD curD' st1 l
        let Ac2 := msub st'.Ac b
        ok1 && (if !(Nat.beq (msub st'.Ai Ac2) 0) then true
                else checkCert mode shNeg shAbs w0 w1 a0 a1 maxD curD' ⟨st'.Wi, st'.Wc, st'.Ai, Ac2⟩ r)
      else
        let b := bitAt (Nat.sub btag 128)
        let ok1 := match cleanD shNeg shAbs (Nat.lor st'.Wi b) st'.Wc st'.Ai st'.Ac with
          | none => true
          | some st1 => checkCert mode shNeg shAbs w0 w1 a0 a1 maxD curD' st1 l
        let Wc2 := msub st'.Wc b
        ok1 && (if !(Nat.beq (msub st'.Wi Wc2) 0) then true
                else checkCert mode shNeg shAbs w0 w1 a0 a1 maxD curD' ⟨st'.Wi, Wc2, st'.Ai, st'.Ac⟩ r)
  | curD, st, Cert.D ops d pos neg nxt =>
    match runWords shNeg shAbs w0 w1 a0 a1 maxD ops curD st with
    | OpRes.dead => true
    | OpRes.fail => false
    | OpRes.ok curD' st' =>
      if safeCheck mode shNeg shAbs st' then true
      else if Nat.blt d curD' || Nat.blt maxD d then false
      else
        let skipOk :=
          if Nat.ble d curD' then true
          else
            Nat.beq (Nat.land st'.Wc (intMask (Nat.add w0 curD') (Nat.sub (Nat.add w0 d) 1))) 0 &&
            Nat.beq (Nat.land st'.Wc (intMask (Nat.add (Nat.sub w1 d) 1) (Nat.sub w1 curD'))) 0 &&
            Nat.beq (Nat.land st'.Ac (intMask (Nat.add a0 curD') (Nat.sub (Nat.add a0 d) 1))) 0 &&
            Nat.beq (Nat.land st'.Ac (intMask (Nat.add (Nat.sub a1 d) 1) (Nat.sub a1 curD'))) 0
        if !skipOk then false
        else
          let bw1 := bitAt (Nat.add w0 d)
          let bw2 := bitAt (Nat.sub w1 d)
          let ba1 := bitAt (Nat.add a0 d)
          let ba2 := bitAt (Nat.sub a1 d)
          let okPos :=
            if !(Nat.beq (Nat.land st'.Wc bw1) 0) && Nat.beq (Nat.land st'.Wi bw2) 0 &&
               !(Nat.beq (Nat.land st'.Ac ba1) 0) && Nat.beq (Nat.land st'.Ai ba2) 0 then
              match cleanD shNeg shAbs (Nat.lor st'.Wi bw1) (msub st'.Wc bw2) (Nat.lor st'.Ai ba1) (msub st'.Ac ba2) with
              | none => true
              | some stp => checkCert mode shNeg shAbs w0 w1 a0 a1 maxD d stp pos
            else true
          let okNeg :=
            if okPos then
              if !(Nat.beq (Nat.land st'.Wc bw2) 0) && Nat.beq (Nat.land st'.Wi bw1) 0 &&
                 !(Nat.beq (Nat.land st'.Ac ba2) 0) && Nat.beq (Nat.land st'.Ai ba1) 0 then
                match cleanD shNeg shAbs (Nat.lor st'.Wi bw2) (msub st'.Wc bw1) (Nat.lor st'.Ai ba2) (msub st'.Ac ba1) with
                | none => true
                | some stn => checkCert mode shNeg shAbs w0 w1 a0 a1 maxD d stn neg
              else true
            else false
          if !okNeg then false
          else
            let Wi2 := if !(Nat.beq (Nat.land st'.Wi (Nat.lor bw1 bw2)) 0) then Nat.lor st'.Wi (Nat.lor bw1 bw2) else st'.Wi
            let Wc2 := if Nat.beq (Nat.land st'.Wc bw1) 0 || Nat.beq (Nat.land st'.Wc bw2) 0 then msub st'.Wc (Nat.lor bw1 bw2) else st'.Wc
            let Ai2 := if !(Nat.beq (Nat.land st'.Ai (Nat.lor ba1 ba2)) 0) then Nat.lor st'.Ai (Nat.lor ba1 ba2) else st'.Ai
            let Ac2 := if Nat.beq (Nat.land st'.Ac ba1) 0 || Nat.beq (Nat.land st'.Ac ba2) 0 then msub st'.Ac (Nat.lor ba1 ba2) else st'.Ac
            match cleanD shNeg shAbs Wi2 Wc2 Ai2 Ac2 with
            | none => true
            | some stx => checkCert mode shNeg shAbs w0 w1 a0 a1 maxD (Nat.add d 1) stx nxt

def initQuad (mode : Nat) (shNeg : Bool) (shAbs Wdom Adom w0 w1 a0 a1 : Nat) : Option St :=
  let a0s := if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs
  let a1s := if shNeg then Nat.sub a1 shAbs else Nat.add a1 shAbs
  if Nat.beq w0 a0 || Nat.beq w0 a1 || Nat.beq w1 a0 || Nat.beq w1 a1 ||
     Nat.beq w0 a0s || Nat.beq w0 a1s || Nat.beq w1 a0s || Nat.beq w1 a1s ||
     Nat.beq a0s a1 || Nat.beq a1s a0 then none
  else
    let Wb := Nat.land Wdom (intMask w0 w1)
    let Ab := Nat.land Adom (intMask a0 a1)
    let Wi0 := Nat.lor (bitAt w0) (bitAt w1)
    let Ai0 := Nat.lor (bitAt a0) (bitAt a1)
    match cleanD shNeg shAbs Wi0 Wb Ai0 Ab with
    | none => none
    | some st =>
      if safeCheck mode shNeg shAbs st then none
      else some st

def wPairsAcc (Wdom : Nat) (Wlist : List Nat) (cW a0 a1 : Nat)
    (acc : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat × Nat × Nat) :=
  Wlist.foldr (fun w0 ac =>
    if Nat.blt cW w0 then ac
    else
      let w1 := Nat.sub cW w0
      if Nat.blt w0 w1 && Nat.blt w1 128 && hasBit Wdom w1 &&
         !(Nat.beq (Nat.land Wdom (intMask (Nat.add w0 1) (Nat.sub w1 1))) 0) then
        (w0, w1, a0, a1) :: ac
      else ac) acc

def a1Acc (shNeg : Bool) (shAbs Wdom : Nat) (Wlist : List Nat) (a0 : Nat)
    (a1s : List Nat) (acc : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat × Nat × Nat) :=
  a1s.foldr (fun a1 ac =>
    let a0s := if shNeg then Nat.sub a0 shAbs else Nat.add a0 shAbs
    let a1s := if shNeg then Nat.sub a1 shAbs else Nat.add a1 shAbs
    if Nat.beq a0s a1 || Nat.beq a1s a0 then ac
    else
      let cA := Nat.add a0 a1
      let okCW := if shNeg then Nat.ble shAbs cA else Nat.ble (Nat.add cA shAbs) 254
      if !okCW then ac
      else
        let cW := if shNeg then Nat.sub cA shAbs else Nat.add cA shAbs
        wPairsAcc Wdom Wlist cW a0 a1 ac) acc

def aPairsAcc (shNeg : Bool) (shAbs Wdom : Nat) (Wlist : List Nat) :
    List Nat → List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat)
  | [], acc => acc
  | a0 :: rest, acc =>
    match rest with
    | [] => acc
    | _ :: tail =>
      a1Acc shNeg shAbs Wdom Wlist a0 tail (aPairsAcc shNeg shAbs Wdom Wlist rest acc)

def shiftQuads (shNeg : Bool) (shAbs Wdom Tdom : Nat) (Wlist : List Nat) : List (Nat × Nat × Nat × Nat) :=
  let Adom := Nat.land Wdom (sh128 Tdom (!shNeg) shAbs)
  if Nat.blt (pop128 Adom) 3 then []
  else
    let Alist := Wlist.filter (fun x => hasBit Adom x)
    aPairsAcc shNeg shAbs Wdom Wlist Alist []

def checkQuads (mode : Nat) (shNeg : Bool) (shAbs Wdom Adom : Nat) :
    List (Nat × Nat × Nat × Nat) → List Cert → Bool
  | [], [] => true
  | [], _ :: _ => false
  | (w0, w1, a0, a1) :: qs, cs =>
    match initQuad mode shNeg shAbs Wdom Adom w0 w1 a0 a1 with
    | none => checkQuads mode shNeg shAbs Wdom Adom qs cs
    | some st =>
      match cs with
      | [] => false
      | c :: cs' =>
        let dw := Nat.div (Nat.sub (Nat.sub w1 w0) 1) 2
        let da := Nat.div (Nat.sub (Nat.sub a1 a0) 1) 2
        let maxD := if Nat.ble dw da then dw else da
        checkCert mode shNeg shAbs w0 w1 a0 a1 maxD 1 st c &&
        checkQuads mode shNeg shAbs Wdom Adom qs cs'

def checkShift (mode : Nat) (Wdom Tdom : Nat) (Wlist : List Nat) (shNeg : Bool) (shAbs : Nat) (cs : List Cert) : Bool :=
  let Adom := Nat.land Wdom (sh128 Tdom (!shNeg) shAbs)
  checkQuads mode shNeg shAbs Wdom Adom (shiftQuads shNeg shAbs Wdom Tdom Wlist) cs

end Gz01
