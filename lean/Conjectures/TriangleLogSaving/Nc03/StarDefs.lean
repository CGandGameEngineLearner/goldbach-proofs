import Conjectures.TriangleLogSaving.Nc03.RawData

namespace NC03Core

def full171S : Nat := (1 <<< 171) - 1
def full175 : Nat := (1 <<< 175) - 1

def starRows (p : Nat) : Nat × Nat × Nat × Nat := if p < 42 then if p < 23 then if p < 7 then if p < 2 then if p == 0 then (78, 0, 2, 8) else (0,0,0,0) else if p < 3 then if p == 2 then (29, 2, 4, 10) else (0,0,0,0) else if p == 3 then (30, 3, 5, 11) else (0,0,0,0) else if p < 8 then if p == 7 then (31, 0, 5, 13) else (0,0,0,0) else if p < 9 then if p == 8 then (35, 1, 6, 7) else (0,0,0,0) else if p == 9 then (33, 7, 15, 23) else (0,0,0,0) else if p < 30 then if p < 25 then if p == 23 then (78, 13, 14, 22) else (0,0,0,0) else if p < 28 then if p == 25 then (29, 1, 14, 16) else (0,0,0,0) else if p == 28 then (30, 2, 15, 17) else (0,0,0,0) else if p < 32 then if p < 31 then if p == 30 then (31, 3, 16, 18) else (0,0,0,0) else if p == 31 then (75, 4, 17, 19) else (0,0,0,0) else if p < 40 then if p == 32 then (33, 5, 18, 20) else (0,0,0,0) else if p == 40 then (52, 6, 14, 19) else (0,0,0,0) else if p < 69 then if p < 51 then if p < 48 then if p == 42 then (28, 0, 15, 20) else (0,0,0,0) else if p < 49 then if p == 48 then (75, 10, 22, 23) else (0,0,0,0) else if p == 49 then (52, 11, 23, 24) else (0,0,0,0) else if p < 63 then if p < 60 then if p == 51 then (35, 12, 24, 25) else (0,0,0,0) else if p == 60 then (28, 0, 6, 12) else (0,0,0,0) else if p < 64 then if p == 63 then (29, 0, 1, 13) else (0,0,0,0) else if p == 64 then (30, 1, 2, 7) else (0,0,0,0) else if p < 81 then if p < 73 then if p == 69 then (31, 2, 3, 8) else (0,0,0,0) else if p < 77 then if p == 73 then (33, 5, 6, 11) else (0,0,0,0) else if p == 77 then (35, 7, 8, 13) else (0,0,0,0) else if p < 140 then if p < 108 then if p == 81 then (28, 8, 9, 10) else (0,0,0,0) else if p == 108 then (52, 4, 16, 24) else (0,0,0,0) else if p < 150 then if p == 140 then (75, 3, 19, 25) else (0,0,0,0) else if p == 150 then (78, 0, 6, 22) else (0,0,0,0)

def starPriv0 (p : Nat) : Nat := if p < 42 then if p < 23 then if p < 7 then if p < 2 then if p == 0 then 0x800200000788000a00000090000604000808c0 else 0 else if p < 3 then if p == 2 then 0x500080000580102800040210000201010405001 else 0 else if p == 3 then 0x420c00100002900209000080a00040402041004002 else 0 else if p < 8 then if p == 7 then 0xc00200000588000a0000001000060400080841 else 0 else if p < 9 then if p == 8 then 0x40180040000020080700000008000080802101802 else 0 else if p == 9 then 0x18204001010080020010120050420000008000100 else 0 else if p < 30 then if p < 25 then if p == 23 then 0x800200200002000401402802c220000004000080 else 0 else if p < 28 then if p == 25 then 0x101800400000a0080600000010000080000001902 else 0 else if p == 28 then 0x500080000180102000040200000200000005005 else 0 else if p < 32 then if p < 31 then if p == 30 then 0x420c0010000290020800008080000040000000400a else 0 else if p == 31 then 0x2804800000003801010000400800000800000040014 else 0 else if p < 40 then if p == 32 then 0x40200040090020400008100000040000000400a8 else 0 else if p == 40 then 0x60010008014400008012001010000000000170 else 0 else if p < 69 then if p < 51 then if p < 48 then if p == 42 then 0xc00200000388000200000080000200000008c1 else 0 else if p < 49 then if p == 48 then 0x101000000103200402180000000108004 else 0 else if p == 49 then 0x8000208000000807003002100000000020028 else 0 else if p < 63 then if p < 60 then if p == 51 then 0x8000000400010001016001023000000001200010 else 0 else if p == 60 then 0x800200000688000a0000008000020400080881 else 0 else if p < 64 then if p == 63 then 0x400200000588000a0000001000060400080041 else 0 else if p == 64 then 0x40080040000020080700000008000080802100802 else 0 else if p < 81 then if p < 73 then if p == 69 then 0x100080000080102800040010000201010401004 else 0 else if p < 77 then if p == 73 then 0x4000004021002060000800000004008008040080 else 0 else if p == 77 then 0x10004001010080020000000050400000008000200 else 0 else if p < 140 then if p < 108 then if p == 81 then 0x10008040500000040020280820000020000401 else 0 else if p == 108 then 0x2804800000003800004000000800000804084040014 else 0 else if p < 150 then if p == 140 then 0x420800000002900209000080a0004000004100000a else 0 else if p == 150 then 0x800000000688000a0000008000040400080880 else 0

def starPriv1 (p : Nat) : Nat := if p < 42 then if p < 23 then if p < 7 then if p < 2 then if p == 0 then 0x500080000080102800040010000201010405004 else 0 else if p < 3 then if p == 2 then 0x4800000006801014000400800000804084040010 else 0 else if p == 3 then 0x4020004021002060000810000004008108040080 else 0 else if p < 8 then if p == 7 then 0x4020004029002060000812000004008108040028 else 0 else if p < 9 then if p == 8 then 0x60010808014400048012001010010220000070 else 0 else if p == 9 then 0x2000010180240000080000100010040610080000 else 0 else if p < 30 then if p < 25 then if p == 23 then 0x30000048c0000000040000080004018222000000 else 0 else if p < 28 then if p == 25 then 0x30000048c0000102040040080004018220800000 else 0 else if p == 28 then 0x2000010180240208080080100010040600080200 else 0 else if p < 32 then if p < 31 then if p == 30 then 0x140000020300201010100400400000020c02100400 else 0 else if p == 31 then 0x300000040600402040800801000000081810402000 else 0 else if p < 40 then if p == 32 then 0x1200000082400004401008000020040203041008000 else 0 else if p == 40 then 0x30000040c0000102000040080004008002800000 else 0 else if p < 69 then if p < 51 then if p < 48 then if p == 42 then 0x2000010180200208000080100010000210000200 else 0 else if p < 49 then if p == 48 then 0x520044221000000102000040040000120000c00040 else 0 else if p == 49 then 0x2a00090448000000208000080080041080000000a00 else 0 else if p < 63 then if p < 60 then if p == 51 then 0x1000100a80004001010000400100002200000011400 else 0 else if p == 60 then 0x20010808004400048012000010010220000120 else 0 else if p < 64 then if p == 63 then 0x50100040000080080700000010000080800101102 else 0 else if p == 64 then 0x400080000500102800040200000201000404005 else 0 else if p < 81 then if p < 73 then if p == 69 then 0x42080010000280020900008080004040200100000a else 0 else if p < 77 then if p == 73 then 0x40010800014400048000001010010220000150 else 0 else if p == 77 then 0x10008040500000040200280880000020000401 else 0 else if p < 140 then if p < 108 then if p == 81 then 0x420000200080800000080000100000100000082002 else 0 else if p == 108 then 0x140000020300200000100000400000020c42100000 else 0 else if p < 150 then if p == 140 then 0x1000000002014008804020008000000014004020000 else 0 else if p == 150 then 0x20010808004400048012000010010220000130 else 0

def starPriv2 (p : Nat) : Nat := if p < 42 then if p < 23 then if p < 7 then if p < 2 then if p == 0 then 0x2100080400000000403200808a0000020000400 else 0 else if p < 3 then if p == 2 then 0x400100000000103200402181000000108000 else 0 else if p == 3 then 0x8800200000000807001002102000000030000 else 0 else if p < 8 then if p == 7 then 0x8002002000000004014028024220000004800000 else 0 else if p < 9 then if p == 8 then 0x8204001010000020010100040420000008000200 else 0 else if p == 9 then 0x2a00090448000000000000000080043080000000800 else 0 else if p < 30 then if p < 25 then if p == 23 then 0x520004221000000000000000040001120000400040 else 0 else if p < 28 then if p == 25 then 0x100000020300201010000400400000020440000400 else 0 else if p == 28 then 0x300000040600002040000801000000080880002000 else 0 else if p < 32 then if p < 31 then if p == 30 then 0x1200000082400004400008000020000201100008000 else 0 else if p == 31 then 0x5000000002010008800020008000000412000020000 else 0 else if p < 40 then if p == 32 then 0x400100c000050000080600000000000844000200000 else 0 else if p == 40 then 0x5000000102014008804020008000000406084020000 else 0 else if p < 69 then if p < 51 then if p < 48 then if p == 42 then 0x400100c0000700000a060000000000080c108200000 else 0 else if p < 49 then if p == 48 then 0x200090048000000208000080080042080000000a00 else 0 else if p == 49 then 0x1000100280004000010000400100008200000001400 else 0 else if p < 63 then if p < 60 then if p == 51 then 0x4000400500020002040000800400200400000006000 else 0 else if p == 60 then 0x88001000400000001016005022008000001200000 else 0 else if p < 64 then if p == 63 then 0x8002002000000004014028024220000004800000 else 0 else if p == 64 then 0x8204001010000020010120040420000008000200 else 0 else if p < 81 then if p < 73 then if p == 69 then 0x2100080400000000403200808a0000020000400 else 0 else if p < 77 then if p == 73 then 0x8800200000000807001002102000000030000 else 0 else if p == 77 then 0x200200002000400400802c200000004800080 else 0 else if p < 140 then if p < 108 then if p == 81 then 0x2800000400101000000102000402001000000108004 else 0 else if p == 108 then 0x1000100a80000000000000000100008200000011000 else 0 else if p < 150 then if p == 140 then 0x80001400020002040000804400208000000002000 else 0 else if p == 150 then 0x520004201000000102000040040001100000400000 else 0

def starUnion (p : Nat) : Nat := if p < 42 then if p < 23 then if p < 7 then if p < 2 then if p == 0 then 0x7d00a80405f89028e03602998a0261430c85cc5 else 0 else if p < 3 then if p == 2 then 0x2804d00480107d81116903640e1a181a0509654d015 else 0 else if p == 3 then 0x424c2890422b902269807893a1214640a1590740aa else 0 else if p < 8 then if p == 7 then 0xc0e202602907a8640b483a22d22406854c8c08e9 else 0 else if p < 9 then if p == 8 then 0x583e40518180b44a0758132059438090a2a101b72 else 0 else if p == 9 then 0x2a1a2944591902c02280901a21d04730c0718080b00 else 0 else if p < 30 then if p < 25 then if p == 23 then 0x52b0462278c00201060540680ec225138226c000c1 else 0 else if p < 28 then if p == 25 then 0x153180064bc02a11927404404980040b8e62901d06 else 0 else if p == 28 then 0x3025000d07807c234a8808c13100102c1e9048720d else 0 else if p < 32 then if p < 31 then if p == 30 then 0x1760c001a2702b05619108480e20040623d4310c48a else 0 else if p == 31 then 0x7b04800142617c0b854820c09800001c97894462014 else 0 else if p < 40 then if p == 32 then 0x520502c0864790064e1608812020044a4f1492482a8 else 0 else if p == 40 then 0x50030601168dc01dd0606805a08101641e2a6820170 else 0 else if p < 69 then if p < 51 then if p < 48 then if p == 42 then 0x40030cc0301f0278aa86a028010901086c718280ac1 else 0 else if p < 49 then if p == 48 then 0x2f200d476910100030a1032c04c21c31a0080d08a44 else 0 else if p == 49 then 0x3a00198ec820c00121880748318214b290000031e28 else 0 else if p < 63 then if p < 60 then if p == 51 then 0x5088501f80424013051016c2552320a600001217510 else 0 else if p == 60 then 0x880e1030c0807cc010fe21702b0180706212809f1 else 0 else if p < 64 then if p == 63 then 0x581c20620000f88847b402803d2200e0c069819c7 else 0 else if p == 64 then 0x587840c10105a01a2f1016025842028181a505b0f else 0 else if p < 81 then if p < 73 then if p == 69 then 0x420f10188042d8030b8403e0a908e060307140548f else 0 else if p < 77 then if p == 73 then 0x4068814a2901646084f8130031160183280703f8 else 0 else if p == 77 then 0x1821600b0505a00240543282fcea800002c800781 else 0 else if p < 140 then if p < 108 then if p == 81 then 0x2c202106081c1d000001c33207839a114002018a407 else 0 else if p == 108 then 0x3944900aa0307a01014100400d0000aa34cc6151414 else 0 else if p < 150 then if p == 140 then 0x54a0c0150203690aa4d02088ce002494160c502600a else 0 else if p == 150 then 0x5200e423180807cd020e8052049011170620c809f1 else 0


def replPts : Nat -> Nat × Nat × Nat
  | 28 => (42, 60, 81)
  | 29 => (2, 25, 63)
  | 30 => (3, 28, 64)
  | 31 => (7, 30, 69)
  | 33 => (9, 32, 73)
  | 35 => (8, 51, 77)
  | 52 => (40, 49, 108)
  | 75 => (31, 48, 140)
  | 78 => (0, 23, 150)
  | _ => (0, 0, 0)

def checkStarDef (p : Nat) : Bool :=
  let (r, b0, b1, b2) := starRows p
  let (a, b, c) := replPts r
  let mr := rowMask r
  let m0 := rowMask b0
  let m1 := rowMask b1
  let m2 := rowMask b2
  let un := mr ||| m0 ||| m1 ||| m2
  (p == a || p == b || p == c) &&
  (b0 < 28) && (b1 < 28) && (b2 < 28) &&
  (b0 != b1) && (b0 != b2) && (b1 != b2) &&
  mr.testBit p && m0.testBit p && m1.testBit p && m2.testBit p &&
  (starUnion p == un) &&
  (starPriv0 p == (m0 &&& (full171S ^^^ (mr ||| m1 ||| m2)))) &&
  (starPriv1 p == (m1 &&& (full171S ^^^ (mr ||| m0 ||| m2)))) &&
  (starPriv2 p == (m2 &&& (full171S ^^^ (mr ||| m0 ||| m1)))) &&
  (starPriv0 p != 0) && (starPriv1 p != 0) && (starPriv2 p != 0)

def allStarDefs : Bool :=
  replList.all (fun r =>
    let (a, b, c) := replPts r
    checkStarDef a && checkStarDef b && checkStarDef c)

-- Bitmask of rows in {r, b0, b1, b2}
def starKillMask (p : Nat) : Nat :=
  let (r, b0, b1, b2) := starRows p
  full175 ^^^ ((1 <<< r) ||| (1 <<< b0) ||| (1 <<< b1) ||| (1 <<< b2))

-- Given U and a repl row r, returns mask of e killed by big-star on r (0 if r mono or star fails)
def killedByRepl (U r : Nat) : Nat :=
  let (a, b, c) := replPts r
  let ba := U.testBit a
  let bb := U.testBit b
  let bc := U.testBit c
  if ba == bb && bb == bc then 0
  else
    let (p, Up) :=
      if ba != bb && ba != bc then (a, if ba then U else full171S ^^^ U)
      else if bb != ba && bb != bc then (b, if bb then U else full171S ^^^ U)
      else (c, if bc then U else full171S ^^^ U)
    let cUp := full171S ^^^ Up
    if (Up &&& (full171S ^^^ starUnion p) != 0) &&
       (starPriv0 p &&& cUp != 0) &&
       (starPriv1 p &&& cUp != 0) &&
       (starPriv2 p &&& cUp != 0)
    then starKillMask p
    else 0

-- Returns bitmask of e in 0..174 NOT killed by any big-star!
def uncoveredMask (U : Nat) : Nat :=
  let k := replList.foldl (fun acc r => acc ||| killedByRepl U r) 0
  full175 ^^^ k


def kills174Repl (U r : Nat) : Bool :=
  let (a, b, c) := replPts r
  let ba := U.testBit a
  let bb := U.testBit b
  let bc := U.testBit c
  if ba == bb && bb == bc then false
  else
    let (p, Up) :=
      if ba != bb && ba != bc then (a, if ba then U else full171S ^^^ U)
      else if bb != ba && bb != bc then (b, if bb then U else full171S ^^^ U)
      else (c, if bc then U else full171S ^^^ U)
    let cUp := full171S ^^^ Up
    (Up &&& (full171S ^^^ starUnion p) != 0) &&
    (starPriv0 p &&& cUp != 0) &&
    (starPriv1 p &&& cUp != 0) &&
    (starPriv2 p &&& cUp != 0)

def anyKills174 (U : Nat) : Bool :=
  kills174Repl U 28 || kills174Repl U 29 || kills174Repl U 30 ||
  kills174Repl U 31 || kills174Repl U 33 || kills174Repl U 35 ||
  kills174Repl U 52 || kills174Repl U 75 || kills174Repl U 78

def checkMask3 (j1 j2 j3 : Nat) : Bool :=
  if (j1 == 17 && j2 == 43 && j3 == 148) || (j1 == 76 && j2 == 120 && j3 == 121) then true
  else anyKills174 (colMask j1 ^^^ colMask j2 ^^^ colMask j3)

def checkNC03J1 (j1 : Nat) : Bool :=
  let u1 := colMask j1
  anyKills174 u1 &&
  rangeSliceAll (j1 + 1) (169 - (j1 + 1)) (fun j2 =>
    let u2 := u1 ^^^ colMask j2
    anyKills174 u2 &&
    rangeSliceAll (j2 + 1) (169 - (j2 + 1)) (fun j3 =>
      if (j1 == 17 && j2 == 43 && j3 == 148) || (j1 == 76 && j2 == 120 && j3 == 121) then true
      else anyKills174 (u2 ^^^ colMask j3)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_starDefs : allStarDefs = true := by decide +kernel

end NC03Core
