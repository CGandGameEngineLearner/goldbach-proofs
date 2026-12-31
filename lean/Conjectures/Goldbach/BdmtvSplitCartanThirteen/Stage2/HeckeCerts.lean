import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCore

-- SPDX-License-Identifier: Apache-2.0

universe u v

/-!
# Stage 2 Certificates: 10 Universal `T₂` Polynomial Identities via 1-Point Kronecker Reflection

Constructs polymorphic expressions over `Q3 S` and `ZPoly` for:
1. Primary chart incidence (`t2IncPolyZ_prem_zero`)
2. Global symmetric/antisymmetric conic triple (`t2Conic1/2/3_prem_zero`)
3. Symmetry of `T₂` (`t2SymmCubicZ_prem_zero`, `t2SymmYRelZ_prem_zero`)
4. Universal backup `W' = X' + Y' + Z'` chart (`t2ChartWzZ_prem_zero`, `t2ChartWyZ_prem_zero`)
5. Exact algebraic differential pullback trace (`diffTraceAll_eq_zero`)
6. Global `F₁ / σ(F₁)` norm identity on `Q_f` (`f1NormResidual_eq_zero`)

All 10 identities are certified by 1-point Kronecker kernel evaluation (`decide +kernel`) and
lifted universally via `RingOpsHom` and `HasPow10` bounds to `Polynomial ℤ` and any `CommRing R`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

/-! ## Section 1: Polymorphic Expressions for All `T₂` Universal Identities -/

def yNumZ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : List (Q3 S) :=
  [Q3.qNeg ops (t2P0Q ops ctx), Q3.qNeg ops (t2P1Q ops ctx), Q3.qNeg ops (t2P2Q ops ctx)]
def zVarZ {S : Type u} (ops : RingOps S) : List (Q3 S) := [Q3.zero ops, Q3.one ops]
def zVarZ2 {S : Type u} (ops : RingOps S) : List (Q3 S) := [Q3.zero ops, Q3.zero ops, Q3.one ops]
def zVarZ3 {S : Type u} (ops : RingOps S) : List (Q3 S) := [Q3.zero ops, Q3.zero ops, Q3.zero ops, Q3.one ops]
def zVarZ4 {S : Type u} (ops : RingOps S) : List (Q3 S) := [Q3.zero ops, Q3.zero ops, Q3.zero ops, Q3.zero ops, Q3.one ops]

def t2IncPolyZ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : List (Q3 S) :=
  Q3.bindQ3 ops (t2P3Q ops ctx) fun p3 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3 p3) fun p3_2 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3_2 p3) fun p3_3 =>
  Q3.bindList ops (yNumZ ops ctx) fun yn =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn yn) fun yn2 =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn2 yn) fun yn3 =>
  ZPoly.loAdd ops (ZPoly.loScale ops ctx p3_3 (zVarZ ops))
  (ZPoly.loAdd ops (ZPoly.loScale ops ctx (Q3.qNeg ops p3) yn2)
  (ZPoly.loAdd ops (ZPoly.loScale ops ctx (Q3.qScale ops (-3) p3_3) (zVarZ2 ops))
  (ZPoly.loAdd ops yn3
  (ZPoly.loAdd ops (ZPoly.loScale ops ctx (Q3.qScale ops 2 p3_2) (Q3.zero ops :: Q3.zero ops :: yn))
  (ZPoly.loAdd ops (ZPoly.loScale ops ctx p3_3 (zVarZ3 ops))
  (ZPoly.loAdd ops (ZPoly.loScale ops ctx p3 (Q3.zero ops :: Q3.zero ops :: yn2))
  (ZPoly.loAdd ops (ZPoly.loScale ops ctx (Q3.qScale ops (-3) p3_2) (Q3.zero ops :: Q3.zero ops :: Q3.zero ops :: yn))
    (ZPoly.loScale ops ctx p3_3 (zVarZ4 ops)))))))))

def biquadVP {S : Type u} (ops : RingOps S) (y y2 : S) : Fin 6 → Q3 S :=
  ![Q3.varX2 ops, ⟨ops.zero, y, ops.zero⟩, Q3.varX ops, ⟨y2, ops.zero, ops.zero⟩, Q3.varY ops y, Q3.one ops]

def biquadVQ {S : Type u} (ops : RingOps S) (p3_2 : Q3 S) (p3_yn yn2 : List (Q3 S)) : Fin 6 → List (Q3 S) :=
  ![[p3_2], p3_yn, [Q3.zero ops, p3_2], yn2, Q3.zero ops :: p3_yn, [Q3.zero ops, Q3.zero ops, p3_2]]

def putBiquadTerm {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (c : ℤ)
    (v : Q3 S) (w acc : List (Q3 S)) : List (Q3 S) :=
  if c == 0 then acc else ZPoly.loAdd ops acc (ZPoly.loScale ops ctx (Q3.qScale ops c v) w)

def evalBiquadAtT2Z {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (M : Matrix (Fin 6) (Fin 6) ℤ) : List (Q3 S) :=
  Q3.bindQ3 ops (t2P3Q ops ctx) fun p3 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3 p3) fun p3_2 =>
  Q3.bindList ops (yNumZ ops ctx) fun yn =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn yn) fun yn2 =>
  Q3.bindList ops (ZPoly.loScale ops ctx p3 yn) fun p3_yn =>
  ops.bind (ops.mul ctx.y ctx.y) fun y2 =>
  let vP := biquadVP ops ctx.y y2
  let vQ := biquadVQ ops p3_2 p3_yn yn2
  (List.finRange 6).foldl (fun acc i =>
    (List.finRange 6).foldl (fun acc2 j => putBiquadTerm ops ctx (M i j) (vP i) (vQ j) acc2) acc) []

def evalHom3FromPowers {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S)
    (p3 p3_2 p3_3 : Q3 S) (yn yn2 yn3 : List (Q3 S))
    (c300 c210 c201 c120 c111 c102 c030 c021 c012 c003 : ℤ) : List (Q3 S) :=
  let t0 := putBiquadTerm ops ctx c300 p3_3 [Q3.one ops] []
  let t1 := putBiquadTerm ops ctx c210 p3_2 yn t0
  let t2 := putBiquadTerm ops ctx c201 p3_3 (zVarZ ops) t1
  let t3 := putBiquadTerm ops ctx c120 p3 yn2 t2
  let t4 := putBiquadTerm ops ctx c111 p3_2 (Q3.zero ops :: yn) t3
  let t5 := putBiquadTerm ops ctx c102 p3_3 (zVarZ2 ops) t4
  let t6 := putBiquadTerm ops ctx c030 (Q3.one ops) yn3 t5
  let t7 := putBiquadTerm ops ctx c021 p3 (Q3.zero ops :: yn2) t6
  let t8 := putBiquadTerm ops ctx c012 p3_2 (Q3.zero ops :: Q3.zero ops :: yn) t7
  putBiquadTerm ops ctx c003 p3_3 (zVarZ3 ops) t8

def t2SymmCubicZ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : List (Q3 S) :=
  Q3.bindQ3 ops (t2P3Q ops ctx) fun p3 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3 p3) fun p3_2 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3_2 p3) fun p3_3 =>
  Q3.bindList ops (yNumZ ops ctx) fun yn =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn yn) fun yn2 =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn2 yn) fun yn3 =>
  let dQ := evalHom3FromPowers ops ctx p3 p3_2 p3_3 yn yn2 yn3 27 34 (-128) 28 (-148) 214 16 (-76) 156 (-118)
  let e1Q := evalHom3FromPowers ops ctx p3 p3_2 p3_3 yn yn2 yn3 0 54 (-136) 150 (-398) 419 48 (-284) 480 (-298)
  let e2Q := evalHom3FromPowers ops ctx p3 p3_2 p3_3 yn yn2 yn3 0 0 (-63) 90 (-174) 226 64 (-224) 294 (-178)
  let e3Q := evalHom3FromPowers ops ctx p3 p3_2 p3_3 yn yn2 yn3 0 0 (-4) 4 (-28) 26 24 (-42) 62 (-37)
  ZPoly.loSub ops (ZPoly.loAdd ops (ZPoly.loSub ops dQ (ZPoly.loScale ops ctx (Q3.varX ops) e1Q))
    (ZPoly.loScale ops ctx (Q3.varX2 ops) e2Q)) (ZPoly.loScale ops ctx ⟨ctx.c0_3, ctx.c1_3, ctx.c2_3⟩ e3Q)

def t2SymmYRelZ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : List (Q3 S) :=
  Q3.bindQ3 ops (t2P3Q ops ctx) fun p3 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3 p3) fun p3_2 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3_2 p3) fun p3_3 =>
  Q3.bindList ops (yNumZ ops ctx) fun yn =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn yn) fun yn2 =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn2 yn) fun yn3 =>
  let p0Q := evalHom3FromPowers ops ctx p3 p3_2 p3_3 yn yn2 yn3 0 0 (-1775) 1775 (-1937) 2897 162 (-734) 212 (-640)
  let p1Q := evalHom3FromPowers ops ctx p3 p3_2 p3_3 yn yn2 yn3 0 (-1225) 4290 (-4424) 7984 (-7677) (-162) 1868 (-3463) 2905
  let p2Q := evalHom3FromPowers ops ctx p3 p3_2 p3_3 yn yn2 yn3 1225 134 (-3766) 1459 (-2871) 4425 162 (-410) 1020 (-1402)
  let p3Q := evalHom3FromPowers ops ctx p3 p3_2 p3_3 yn yn2 yn3 0 0 1212 13 (-942) (-790) (-162) (-238) 1120 (-181)
  ZPoly.loAdd ops (ZPoly.loAdd ops (ZPoly.loScale ops ctx (Q3.varX2 ops) p0Q) (ZPoly.loScale ops ctx (Q3.varX ops) p1Q))
    (ZPoly.loAdd ops p2Q (ZPoly.loScale ops ctx ⟨ops.zero, ctx.y, ops.zero⟩ p3Q))

def t2ChartWzZ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : List (Q3 S) :=
  Q3.bindQ3 ops (t2P3Q ops ctx) fun p3 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3 p3) fun p3_2 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3_2 p3) fun p3_3 =>
  Q3.bindList ops (yNumZ ops ctx) fun yn =>
  Q3.bindList ops (ZPoly.loAdd ops [p3, p3] yn) fun wn =>
  Q3.bindList ops (ZPoly.loMul ops ctx wn wn) fun wn2 =>
  Q3.bindList ops (ZPoly.loMul ops ctx wn2 wn) fun wn3 =>
  ZPoly.loSub ops (ZPoly.loAdd ops
    (ZPoly.loSub ops (ZPoly.loScale ops ctx (t2DenWQ ops ctx) [Q3.zero ops, Q3.zero ops, Q3.zero ops, p3_3])
      (ZPoly.loScale ops ctx (t2E1wQ ops ctx) (ZPoly.loMul ops ctx wn [Q3.zero ops, Q3.zero ops, p3_2])))
    (ZPoly.loScale ops ctx (t2E2wQ ops ctx) (ZPoly.loMul ops ctx wn2 [Q3.zero ops, p3])))
    (ZPoly.loScale ops ctx (t2E3wQ ops ctx) wn3)

def t2ChartWyZ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : List (Q3 S) :=
  Q3.bindQ3 ops (t2P3Q ops ctx) fun p3 =>
  Q3.bindList ops (yNumZ ops ctx) fun yn =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn yn) fun yn2 =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn2 yn) fun yn3 =>
  Q3.bindList ops (ZPoly.loAdd ops [p3, p3] yn) fun wn =>
  Q3.bindList ops (ZPoly.loMul ops ctx wn wn) fun wn2 =>
  Q3.bindList ops (ZPoly.loMul ops ctx wn2 wn) fun wn3 =>
  ZPoly.loSub ops (ZPoly.loAdd ops
    (ZPoly.loSub ops (ZPoly.loScale ops ctx (t2DenWQ ops ctx) yn3)
      (ZPoly.loScale ops ctx (t2E1ywQ ops ctx) (ZPoly.loMul ops ctx wn yn2)))
    (ZPoly.loScale ops ctx (t2E2ywQ ops ctx) (ZPoly.loMul ops ctx wn2 yn)))
    (ZPoly.loScale ops ctx (t2E3ywQ ops ctx) wn3)

def qfDxQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx 1 2 0 1 (-6) 0 (-2) 3 0 0
def qfDyQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx (-3) 2 0 0 2 0 3 0 (-2) 0
def t2DenDxQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx 214 (-148) 28 0 (-256) 68 0 81 0 0
def t2E1zDxQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx 419 (-398) 150 0 (-272) 108 0 0 0 0
def t2E2zDxQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx 226 (-174) 90 0 (-126) 0 0 0 0 0
def t2E3zDxQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx 26 (-28) 4 0 (-8) 0 0 0 0 0
def t2DenDyQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx 156 (-152) 48 0 (-148) 56 0 34 0 0
def t2E1zDyQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx 480 (-568) 144 0 (-398) 300 0 54 0 0
def t2E2zDyQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx 294 (-448) 192 0 (-174) 180 0 0 0 0
def t2E3zDyQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx 62 (-84) 72 0 (-28) 8 0 0 0 0

def numDZ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : List (Q3 S) :=
  let fX := [Q3.qNeg ops (t2E3zDxQ ops ctx), t2E2zDxQ ops ctx, Q3.qNeg ops (t2E1zDxQ ops ctx), t2DenDxQ ops ctx]
  let fY := [Q3.qNeg ops (t2E3zDyQ ops ctx), t2E2zDyQ ops ctx, Q3.qNeg ops (t2E1zDyQ ops ctx), t2DenDyQ ops ctx]
  ZPoly.loSub ops (ZPoly.loScale ops ctx (qfDxQ ops ctx) fY) (ZPoly.loScale ops ctx (qfDyQ ops ctx) fX)

def qyAtQZ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : List (Q3 S) :=
  Q3.bindQ3 ops (t2P3Q ops ctx) fun p3 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3 p3) fun p3_2 =>
  Q3.bindList ops (yNumZ ops ctx) fun yn =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn yn) fun yn2 =>
  ZPoly.loAdd ops (ZPoly.loScale ops ctx (Q3.qScale ops (-2) p3) yn)
  (ZPoly.loAdd ops (ZPoly.loScaleInt ops 3 yn2)
  (ZPoly.loAdd ops (ZPoly.loScale ops ctx (Q3.qScale ops 2 p3_2) (zVarZ2 ops))
  (ZPoly.loAdd ops (ZPoly.loScale ops ctx (Q3.qScale ops 2 p3) (Q3.zero ops :: Q3.zero ops :: yn))
    (ZPoly.loScale ops ctx (Q3.qScale ops (-3) p3_2) (zVarZ3 ops)))))

def mulZScale {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (den e1 e2 e3 : Q3 S)
    (v : Q3 S × Q3 S × Q3 S) : Q3 S × Q3 S × Q3 S :=
  (Q3.qMul ops ctx v.2.2 e3,
   Q3.qSub ops (Q3.qMul ops ctx den v.1) (Q3.qMul ops ctx v.2.2 e2),
   Q3.qAdd ops (Q3.qMul ops ctx den v.2.1) (Q3.qMul ops ctx v.2.2 e1))

def qDet2 {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (a b c d : Q3 S) : Q3 S :=
  Q3.qSub ops (Q3.qMul ops ctx a d) (Q3.qMul ops ctx b c)

def qyInvTuple {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : (Q3 S × Q3 S × Q3 S) × Q3 S :=
  Q3.bindQ3 ops (t2DenQ ops ctx) fun den => Q3.bindQ3 ops (t2E1zQ ops ctx) fun e1 =>
  Q3.bindQ3 ops (t2E2zQ ops ctx) fun e2 => Q3.bindQ3 ops (t2E3zQ ops ctx) fun e3 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx den den) fun d2 =>
  Q3.bindTriple ops (ZPoly.premHorner ops ctx (qyAtQZ ops ctx)) fun qyR =>
  Q3.bindTriple ops (Q3.qMul ops ctx d2 qyR.1, Q3.qMul ops ctx d2 qyR.2.1, Q3.qMul ops ctx d2 qyR.2.2) fun c0 =>
  Q3.bindTriple ops (mulZScale ops ctx den e1 e2 e3 qyR) fun qz1 =>
  Q3.bindTriple ops (Q3.qMul ops ctx den qz1.1, Q3.qMul ops ctx den qz1.2.1, Q3.qMul ops ctx den qz1.2.2) fun c1 =>
  Q3.bindTriple ops (mulZScale ops ctx den e1 e2 e3 qz1) fun c2 =>
  Q3.bindQ3 ops (qDet2 ops ctx c1.2.1 c2.2.1 c1.2.2 c2.2.2) fun v0 =>
  Q3.bindQ3 ops (Q3.qNeg ops (qDet2 ops ctx c0.2.1 c2.2.1 c0.2.2 c2.2.2)) fun v1 =>
  Q3.bindQ3 ops (qDet2 ops ctx c0.2.1 c1.2.1 c0.2.2 c1.2.2) fun v2 =>
  Q3.bindQ3 ops (Q3.qAdd ops (Q3.qAdd ops (Q3.qMul ops ctx c0.1 v0) (Q3.qMul ops ctx c1.1 v1)) (Q3.qMul ops ctx c2.1 v2)) fun det =>
  ((v0, v1, v2), det)

def diffTraceAll {S : Type u} (ops : RingOps S) (y : S) : Q3 S × Q3 S × Q3 S :=
  Q3.bindCtx ops (Q3.mkCtx ops y) fun ctx =>
  Q3.bindQ3 ops (t2DenQ ops ctx) fun den =>
  Q3.bindQ3 ops (Q3.qMul ops ctx den den) fun d2 =>
  Q3.bindQ3 ops (t2P3Q ops ctx) fun p3 =>
  Q3.bindList ops (numDZ ops ctx) fun ndPoly =>
  Q3.bindTriple ops (ZPoly.premHorner ops ctx ndPoly) fun nd =>
  let ndL := [nd.1, nd.2.1, nd.2.2]
  match qyInvTuple ops ctx with
  | ((v0, v1, v2), det) =>
    let invL := [v0, v1, v2]
    Q3.bindList ops (ZPoly.loMul ops ctx (ZPoly.loScale ops ctx p3 ndL) invL) fun m0 =>
    Q3.bindTriple ops (ZPoly.premHorner ops ctx m0) fun pr0 =>
    Q3.bindQ3 ops (Q3.qAdd ops (Q3.qMul ops ctx p3 pr0.2.2) (Q3.qNeg ops det)) fun r0 =>
    Q3.bindList ops (ZPoly.loMul ops ctx (yNumZ ops ctx) ndL) fun m1a =>
    Q3.bindTriple ops (ZPoly.premHorner ops ctx m1a) fun t1 =>
    Q3.bindList ops (ZPoly.loMul ops ctx [t1.1, t1.2.1, t1.2.2] invL) fun m1b =>
    Q3.bindTriple ops (ZPoly.premHorner ops ctx m1b) fun pr1 =>
    let targ1 := Q3.qSub ops (Q3.qSub ops (Q3.varX ops) (Q3.qScale ops 2 (Q3.varY ops y))) (Q3.one ops)
    Q3.bindQ3 ops (Q3.qAdd ops (Q3.qMul ops ctx p3 pr1.2.2) (Q3.qMul ops ctx (Q3.qMul ops ctx d2 det) targ1)) fun r1 =>
    Q3.bindList ops (ZPoly.loMul ops ctx [Q3.zero ops, p3] ndL) fun m2a =>
    Q3.bindTriple ops (ZPoly.premHorner ops ctx m2a) fun t2 =>
    Q3.bindList ops (ZPoly.loMul ops ctx [t2.1, t2.2.1, t2.2.2] invL) fun m2b =>
    Q3.bindTriple ops (ZPoly.premHorner ops ctx m2b) fun pr2 =>
    (r0, r1, Q3.qAdd ops (Q3.qMul ops ctx p3 pr2.2.2) (Q3.qMul ops ctx (Q3.qMul ops ctx den det) (Q3.qNeg ops (Q3.varY ops y))))

def f1RedYCoeffsA0 : List ℤ := [-6150934, -82232413, 273739459, -18165251, -258789496, -115252361, 150557402, 32058176, -21439923, -3192785, 126438]
def f1RedYCoeffsA1 : List ℤ := [43118775, 75922513, -480735519, 214092762, 319393301, -78163651, -145296329, 50157811, 10084107, -379314]
def f1RedYCoeffsA2 : List ℤ := [-36092829, -35002869, 257338031, -162468450, 21188562, 30715468, -29089873, -2939909, 126438]
def f1RedYCoeffsB0 : List ℤ := [3075467, 31549348, -97345067, -64776353, 268115790, -133035394, 11652898, 20456521, -16162846, -2463470, 97260]
def f1RedYCoeffsB1 : List ℤ := [-20021654, -22952218, 179028083, -44769233, -213926646, 174643262, -97755657, 37564798, 7779450, -291780]
def f1RedYCoeffsB2 : List ℤ := [17602446, -2488930, -48311447, -34159932, 49568901, 20157289, -22062386, -2268950, 97260]

def buildF1PartFromPowers {S : Type u} (ops : RingOps S)
    (p3_2 : Q3 S) (p3_yn yn2 : List (Q3 S)) (r0 r1 r2 : List ℤ) : List (Q3 S) :=
  ZPoly.loAdd ops (ZPoly.loAdd ops (r0.map (fun k => Q3.qScale ops k p3_2)) (ZPoly.loMulInt ops r1 p3_yn))
    (ZPoly.loMulInt ops r2 yn2)

def eval22Q {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (x5 x6 : Q3 S)
    (y1 y2 y3 y4 y5 y6 : S)
    (c00 c01 c02 c03 c04 c05 c06 c10 c11 c12 c13 c14 c15 c20 c21 c22 c23 c24 c33 c42 c51 c60 : ℤ) : Q3 S :=
  let yq (s : S) : Q3 S := ⟨s, ops.zero, ops.zero⟩
  let s0 := Q3.qAdd ops (Q3.qAdd ops (Q3.qAdd ops (Q3.ofInt ops c00) (Q3.qScale ops c01 (yq y1)))
              (Q3.qAdd ops (Q3.qScale ops c02 (yq y2)) (Q3.qScale ops c03 (yq y3))))
            (Q3.qAdd ops (Q3.qScale ops c04 (yq y4)) (Q3.qAdd ops (Q3.qScale ops c05 (yq y5)) (Q3.qScale ops c06 (yq y6))))
  let s1 := Q3.qMul ops ctx (Q3.varX ops) (Q3.qAdd ops (Q3.qAdd ops (Q3.qAdd ops (Q3.ofInt ops c10) (Q3.qScale ops c11 (yq y1)))
              (Q3.qAdd ops (Q3.qScale ops c12 (yq y2)) (Q3.qScale ops c13 (yq y3))))
            (Q3.qAdd ops (Q3.qScale ops c14 (yq y4)) (Q3.qScale ops c15 (yq y5))))
  let s2 := Q3.qMul ops ctx (Q3.varX2 ops) (Q3.qAdd ops (Q3.qAdd ops (Q3.ofInt ops c20) (Q3.qScale ops c21 (yq y1)))
              (Q3.qAdd ops (Q3.qScale ops c22 (yq y2)) (Q3.qAdd ops (Q3.qScale ops c23 (yq y3)) (Q3.qScale ops c24 (yq y4)))))
  let s3 := Q3.qAdd ops (Q3.qAdd ops (Q3.qScale ops c33 (Q3.qMul ops ctx ⟨ctx.c0_3, ctx.c1_3, ctx.c2_3⟩ (yq y3)))
              (Q3.qScale ops c42 (Q3.qMul ops ctx ⟨ctx.c0_4, ctx.c1_4, ctx.c2_4⟩ (yq y2))))
            (Q3.qAdd ops (Q3.qScale ops c51 (Q3.qMul ops ctx x5 (yq y1))) (Q3.qScale ops c60 x6))
  Q3.qAdd ops (Q3.qAdd ops s0 s1) (Q3.qAdd ops s2 s3)

def f1AtPQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S × Q3 S :=
  let x4 : Q3 S := ⟨ctx.c0_4, ctx.c1_4, ctx.c2_4⟩
  Q3.bindQ3 ops (Q3.qMul ops ctx x4 (Q3.varX ops)) fun x5 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx x4 (Q3.varX2 ops)) fun x6 =>
  let y1 := ctx.y
  ops.bind (ops.mul y1 y1) fun y2 => ops.bind (ops.mul y2 y1) fun y3 =>
  ops.bind (ops.mul y2 y2) fun y4 => ops.bind (ops.mul y4 y1) fun y5 =>
  ops.bind (ops.mul y3 y3) fun y6 =>
  (eval22Q ops ctx x5 x6 y1 y2 y3 y4 y5 y6 (-84256810) 372457151 (-405348208) 36886429 3085006 4077851 126438
     (-150600652) 134779292 250579290 (-200319394) 84425303 7834211
     192266708 (-433375849) 313115144 (-115418936) (-83883162) 158154926 (-118325242) 43118775 (-6150934),
   eval22Q ops ctx x5 x6 y1 y2 y3 y4 y5 y6 52711983 (-232682751) 283149665 (-79379649) 1794787 3144290 97260
     65350956 (-29108362) (-172821799) 141132060 (-50217023) 5088693
     (-99974252) 215760328 (-150786698) 49867016 17766265 (-54501566) 49151794 (-20021654) 3075467)

def kAdd {S : Type u} (ops : RingOps S) (a b : Q3 S × Q3 S) : Q3 S × Q3 S := (Q3.qAdd ops a.1 b.1, Q3.qAdd ops a.2 b.2)
def kSub {S : Type u} (ops : RingOps S) (a b : Q3 S × Q3 S) : Q3 S × Q3 S := (Q3.qSub ops a.1 b.1, Q3.qSub ops a.2 b.2)
def kMulQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (s : Q3 S) (a : Q3 S × Q3 S) : Q3 S × Q3 S :=
  (Q3.qMul ops ctx s a.1, Q3.qMul ops ctx s a.2)
def kMul {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (a b : Q3 S × Q3 S) : Q3 S × Q3 S :=
  Q3.bindQ3 ops (Q3.qMul ops ctx a.2 b.2) fun bb =>
  (Q3.qAdd ops (Q3.qMul ops ctx a.1 b.1) (Q3.qScale ops 3 bb),
   Q3.qAdd ops (Q3.qAdd ops (Q3.qMul ops ctx a.1 b.2) (Q3.qMul ops ctx a.2 b.1)) bb)
def kDet2 {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (a b c d : Q3 S × Q3 S) : Q3 S × Q3 S :=
  kSub ops (kMul ops ctx a d) (kMul ops ctx b c)
def bindKTriple {S : Type u} {α : Type u} (ops : RingOps S)
    (t : (Q3 S × Q3 S) × (Q3 S × Q3 S) × (Q3 S × Q3 S))
    (k : (Q3 S × Q3 S) × (Q3 S × Q3 S) × (Q3 S × Q3 S) → α) : α :=
  Q3.bindPair ops t.1 fun a => Q3.bindPair ops t.2.1 fun b => Q3.bindPair ops t.2.2 fun c => k (a, b, c)
theorem bindKTriple_eq {S : Type u} {α : Type u} (ops : RingOps S)
    (hb : ∀ {β : Type u} (x : S) (f : S → β), ops.bind x f = f x)
    (t : (Q3 S × Q3 S) × (Q3 S × Q3 S) × (Q3 S × Q3 S))
    (k : (Q3 S × Q3 S) × (Q3 S × Q3 S) × (Q3 S × Q3 S) → α) : bindKTriple ops t k = k t := by
  rcases t with ⟨a, b, c⟩; simp only [bindKTriple, Q3.bindPair_eq ops hb]

def f1NormQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S × Q3 S :=
  Q3.bindQ3 ops (t2DenQ ops ctx) fun den => Q3.bindQ3 ops (t2E1zQ ops ctx) fun e1 =>
  Q3.bindQ3 ops (t2E2zQ ops ctx) fun e2 => Q3.bindQ3 ops (t2E3zQ ops ctx) fun e3 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx den den) fun d2 => Q3.bindQ3 ops (t2P3Q ops ctx) fun p3 =>
  Q3.bindQ3 ops (Q3.qMul ops ctx p3 p3) fun p3_2 =>
  Q3.bindList ops (yNumZ ops ctx) fun yn => Q3.bindList ops (ZPoly.loScale ops ctx p3 yn) fun p3_yn =>
  Q3.bindList ops (ZPoly.loMul ops ctx yn yn) fun yn2 =>
  Q3.bindList ops (buildF1PartFromPowers ops p3_2 p3_yn yn2 f1RedYCoeffsA0 f1RedYCoeffsA1 f1RedYCoeffsA2) fun polyA =>
  Q3.bindList ops (buildF1PartFromPowers ops p3_2 p3_yn yn2 f1RedYCoeffsB0 f1RedYCoeffsB1 f1RedYCoeffsB2) fun polyB =>
  match ZPoly.premHornerAux ops ctx den e1 e2 e3 polyA with
  | (ra0, ra1, ra2, _) =>
    match ZPoly.premHornerAux ops ctx den e1 e2 e3 polyB with
    | (rb0, rb1, rb2, _) =>
      Q3.bindPair ops (ra0, rb0) fun f0 => Q3.bindPair ops (ra1, rb1) fun f1 => Q3.bindPair ops (ra2, rb2) fun f2 =>
      let mz (v0 v1 v2 : Q3 S × Q3 S) :=
        (kMulQ ops ctx e3 v2, kSub ops (kMulQ ops ctx den v0) (kMulQ ops ctx e2 v2),
         kAdd ops (kMulQ ops ctx den v1) (kMulQ ops ctx e1 v2))
      bindKTriple ops (kMulQ ops ctx d2 f0, kMulQ ops ctx d2 f1, kMulQ ops ctx d2 f2) fun c0 =>
      bindKTriple ops (mz f0 f1 f2) fun z1 =>
      bindKTriple ops (kMulQ ops ctx den z1.1, kMulQ ops ctx den z1.2.1, kMulQ ops ctx den z1.2.2) fun c1 =>
      bindKTriple ops (mz z1.1 z1.2.1 z1.2.2) fun c2 =>
      Q3.bindPair ops (kDet2 ops ctx c1.2.1 c2.2.1 c1.2.2 c2.2.2) fun d0 =>
      Q3.bindPair ops (kDet2 ops ctx c2.2.1 c0.2.1 c2.2.2 c0.2.2) fun d1 =>
      Q3.bindPair ops (kDet2 ops ctx c0.2.1 c1.2.1 c0.2.2 c1.2.2) fun d2_ =>
      kAdd ops (kAdd ops (kMul ops ctx c0.1 d0) (kMul ops ctx c1.1 d1)) (kMul ops ctx c2.1 d2_)

def f1NormResidual {S : Type u} (ops : RingOps S) (y : S) : Q3 S :=
  Q3.bindCtx ops (Q3.mkCtx ops y) fun ctx =>
  Q3.bindPair ops (f1NormQ ops ctx) fun nF => Q3.bindPair ops (f1AtPQ ops ctx) fun fP =>
  Q3.bindPair ops (kMul ops ctx fP fP) fun fP2 => Q3.bindPair ops (kMul ops ctx fP2 fP) fun fP3 =>
  Q3.bindPair ops (kMul ops ctx nF fP3) fun prod =>
  Q3.qAdd ops (Q3.qScale ops 360 prod.1) (Q3.qScale ops 829 prod.2)

/-! ## Section 2: 1-Point Kronecker Kernel Checks (`decide +kernel`) -/

theorem t2_incidence_check : isZeroTripleZ (evalPremOne zOps (t2IncPolyZ zOps) (Int.ofNat (Nat.pow 10 60))) = true := by decide +kernel
theorem t2_conic1_check : isZeroTripleZ (evalPremOne zOps (fun ctx => evalBiquadAtT2Z zOps ctx t2SymMat1) (Int.ofNat (Nat.pow 10 80))) = true := by decide +kernel
theorem t2_conic2_check : isZeroTripleZ (evalPremOne zOps (fun ctx => evalBiquadAtT2Z zOps ctx t2SymMat2) (Int.ofNat (Nat.pow 10 80))) = true := by decide +kernel
theorem t2_conic3_check : isZeroTripleZ (evalPremOne zOps (fun ctx => evalBiquadAtT2Z zOps ctx t2AntiMat) (Int.ofNat (Nat.pow 10 80))) = true := by decide +kernel
theorem t2_symm_cubic_check : isZeroTripleZ (evalPremOne zOps (t2SymmCubicZ zOps) (Int.ofNat (Nat.pow 10 75))) = true := by decide +kernel
theorem t2_symm_yrel_check : isZeroTripleZ (evalPremOne zOps (t2SymmYRelZ zOps) (Int.ofNat (Nat.pow 10 75))) = true := by decide +kernel
theorem t2_chartWz_check : isZeroTripleZ (evalPremOne zOps (t2ChartWzZ zOps) (Int.ofNat (Nat.pow 10 75))) = true := by decide +kernel
theorem t2_chartWy_check : isZeroTripleZ (evalPremOne zOps (t2ChartWyZ zOps) (Int.ofNat (Nat.pow 10 75))) = true := by decide +kernel
theorem t2_diff_trace_all_check : isZeroTripleZ (diffTraceAll zOps (Int.ofNat (Nat.pow 10 180))) = true := by decide +kernel
theorem t2_F1_norm_check : (f1NormResidual zOps (Int.ofNat (Nat.pow 10 415)) == Q3.zero zOps) = true := by decide +kernel

/-! ## Section 3: Universal `RingOpsHom` Lifting and Exported Zero Theorems -/

section MapSection
variable {S : Type u} {T : Type v} {ops₁ : RingOps S} {ops₂ : RingOps T} {φ : S → T}

theorem mapList_yNumZ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    ZPoly.mapList φ (yNumZ ops₁ ctx) = yNumZ ops₂ (Q3.mapCtx φ ctx) := by
  simp only [yNumZ, ZPoly.mapList_cons, ZPoly.mapList_nil, Q3.map_qNeg hφ, t2P0Q, t2P1Q, t2P2Q, map_mkQ3Deg3 hφ]

theorem mapList_putBiquadTerm (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) (c : ℤ)
    (v : Q3 S) (w acc : List (Q3 S)) :
    ZPoly.mapList φ (putBiquadTerm ops₁ ctx c v w acc) =
      putBiquadTerm ops₂ (Q3.mapCtx φ ctx) c (Q3.map φ v) (ZPoly.mapList φ w) (ZPoly.mapList φ acc) := by
  unfold putBiquadTerm; by_cases hc : (c == 0) = true <;>
    simp [hc, ZPoly.mapList_loAdd hφ, ZPoly.mapList_loScale hφ, Q3.map_qScale hφ]

theorem mapList_t2IncPolyZ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    ZPoly.mapList φ (t2IncPolyZ ops₁ ctx) = t2IncPolyZ ops₂ (Q3.mapCtx φ ctx) := by
  dsimp only [t2IncPolyZ]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.bindList_eq ops₁ hφ.bind_eq₁, Q3.bindList_eq ops₂ hφ.bind_eq₂,
    ZPoly.mapList_loAdd hφ, ZPoly.mapList_loScale hφ, ZPoly.mapList_loMul hφ,
    ZPoly.mapList_cons, ZPoly.mapList_nil, mapList_yNumZ hφ,
    Q3.map_zero hφ, Q3.map_one hφ, Q3.map_qNeg hφ, Q3.map_qScale hφ, Q3.map_qMul hφ,
    t2P3Q, map_mkQ3Deg3 hφ, zVarZ, zVarZ2, zVarZ3, zVarZ4]

theorem mapList_evalBiquadAtT2Z (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) (M : Matrix (Fin 6) (Fin 6) ℤ) :
    ZPoly.mapList φ (evalBiquadAtT2Z ops₁ ctx M) = evalBiquadAtT2Z ops₂ (Q3.mapCtx φ ctx) M := by
  dsimp only [evalBiquadAtT2Z]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.bindList_eq ops₁ hφ.bind_eq₁, Q3.bindList_eq ops₂ hφ.bind_eq₂, hφ.bind_eq₁, hφ.bind_eq₂]
  have hfold : ∀ {α : Type} (l : List α) (f₁ : List (Q3 S) → α → List (Q3 S))
      (f₂ : List (Q3 T) → α → List (Q3 T)),
      (∀ acc x, ZPoly.mapList φ (f₁ acc x) = f₂ (ZPoly.mapList φ acc) x) →
      ∀ init, ZPoly.mapList φ (l.foldl f₁ init) = l.foldl f₂ (ZPoly.mapList φ init) := by
    intro α l f₁ f₂ hf; induction l with
    | nil => intro _; rfl | cons a as ih => intro init; simp only [List.foldl_cons, ih, hf]
  have hvP : ∀ i : Fin 6, Q3.map φ (biquadVP ops₁ ctx.y (ops₁.mul ctx.y ctx.y) i) =
      biquadVP ops₂ (Q3.mapCtx φ ctx).y (ops₂.mul (Q3.mapCtx φ ctx).y (Q3.mapCtx φ ctx).y) i := by
    intro i; fin_cases i <;> simp [biquadVP, Q3.map_varX2 hφ, Q3.map_varX hφ, Q3.map_varY hφ,
      Q3.map_one hφ, Q3.map_mk, Q3.mapCtx, hφ.map_zero, hφ.map_mul]
  have hvQ : ∀ j : Fin 6, ZPoly.mapList φ (biquadVQ ops₁ (Q3.qMul ops₁ ctx (t2P3Q ops₁ ctx) (t2P3Q ops₁ ctx))
      (ZPoly.loScale ops₁ ctx (t2P3Q ops₁ ctx) (yNumZ ops₁ ctx))
      (ZPoly.loMul ops₁ ctx (yNumZ ops₁ ctx) (yNumZ ops₁ ctx)) j) =
      biquadVQ ops₂ (Q3.qMul ops₂ (Q3.mapCtx φ ctx) (t2P3Q ops₂ (Q3.mapCtx φ ctx)) (t2P3Q ops₂ (Q3.mapCtx φ ctx)))
      (ZPoly.loScale ops₂ (Q3.mapCtx φ ctx) (t2P3Q ops₂ (Q3.mapCtx φ ctx)) (yNumZ ops₂ (Q3.mapCtx φ ctx)))
      (ZPoly.loMul ops₂ (Q3.mapCtx φ ctx) (yNumZ ops₂ (Q3.mapCtx φ ctx)) (yNumZ ops₂ (Q3.mapCtx φ ctx))) j := by
    intro j; fin_cases j <;> simp [biquadVQ, ZPoly.mapList_cons, ZPoly.mapList_nil, Q3.map_zero hφ,
      Q3.map_qMul hφ, ZPoly.mapList_loScale hφ, ZPoly.mapList_loMul hφ, mapList_yNumZ hφ, t2P3Q, map_mkQ3Deg3 hφ]
  exact hfold (List.finRange 6) _ _ (fun acc i => hfold (List.finRange 6) _ _ (fun acc2 j => by
    rw [mapList_putBiquadTerm hφ, hvP i, hvQ j]) acc) []

theorem mapList_evalHom3FromPowers (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S)
    (p3 p3_2 p3_3 : Q3 S) (yn yn2 yn3 : List (Q3 S))
    (c300 c210 c201 c120 c111 c102 c030 c021 c012 c003 : ℤ) :
    ZPoly.mapList φ (evalHom3FromPowers ops₁ ctx p3 p3_2 p3_3 yn yn2 yn3 c300 c210 c201 c120 c111 c102 c030 c021 c012 c003) =
      evalHom3FromPowers ops₂ (Q3.mapCtx φ ctx) (Q3.map φ p3) (Q3.map φ p3_2) (Q3.map φ p3_3)
        (ZPoly.mapList φ yn) (ZPoly.mapList φ yn2) (ZPoly.mapList φ yn3)
        c300 c210 c201 c120 c111 c102 c030 c021 c012 c003 := by
  dsimp only [evalHom3FromPowers]
  simp only [mapList_putBiquadTerm hφ, ZPoly.mapList_cons, ZPoly.mapList_nil,
    Q3.map_zero hφ, Q3.map_one hφ, zVarZ, zVarZ2, zVarZ3]

theorem mapList_t2SymmCubicZ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    ZPoly.mapList φ (t2SymmCubicZ ops₁ ctx) = t2SymmCubicZ ops₂ (Q3.mapCtx φ ctx) := by
  dsimp only [t2SymmCubicZ]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.bindList_eq ops₁ hφ.bind_eq₁, Q3.bindList_eq ops₂ hφ.bind_eq₂,
    ZPoly.mapList_loSub hφ, ZPoly.mapList_loAdd hφ, ZPoly.mapList_loScale hφ,
    mapList_evalHom3FromPowers hφ, ZPoly.mapList_loMul hφ, mapList_yNumZ hφ,
    Q3.map_qMul hφ, Q3.map_varX hφ, Q3.map_varX2 hφ, t2P3Q, map_mkQ3Deg3 hφ, Q3.map_mk, Q3.mapCtx]

theorem mapList_t2SymmYRelZ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    ZPoly.mapList φ (t2SymmYRelZ ops₁ ctx) = t2SymmYRelZ ops₂ (Q3.mapCtx φ ctx) := by
  dsimp only [t2SymmYRelZ]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.bindList_eq ops₁ hφ.bind_eq₁, Q3.bindList_eq ops₂ hφ.bind_eq₂,
    ZPoly.mapList_loAdd hφ, ZPoly.mapList_loScale hφ, mapList_evalHom3FromPowers hφ,
    ZPoly.mapList_loMul hφ, mapList_yNumZ hφ, Q3.map_qMul hφ, Q3.map_varX hφ, Q3.map_varX2 hφ,
    t2P3Q, map_mkQ3Deg3 hφ, Q3.map_mk, Q3.mapCtx, hφ.map_zero]

theorem mapList_t2ChartWzZ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    ZPoly.mapList φ (t2ChartWzZ ops₁ ctx) = t2ChartWzZ ops₂ (Q3.mapCtx φ ctx) := by
  dsimp only [t2ChartWzZ]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.bindList_eq ops₁ hφ.bind_eq₁, Q3.bindList_eq ops₂ hφ.bind_eq₂,
    ZPoly.mapList_loSub hφ, ZPoly.mapList_loAdd hφ, ZPoly.mapList_loScale hφ, ZPoly.mapList_loMul hφ,
    ZPoly.mapList_cons, ZPoly.mapList_nil, mapList_yNumZ hφ, Q3.map_zero hφ, Q3.map_qMul hφ,
    t2P3Q, map_mkQ3Deg3 hφ, t2DenWQ, t2E1wQ, t2E2wQ, t2E3wQ, map_mkQ3Deg4 hφ]

theorem mapList_t2ChartWyZ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    ZPoly.mapList φ (t2ChartWyZ ops₁ ctx) = t2ChartWyZ ops₂ (Q3.mapCtx φ ctx) := by
  dsimp only [t2ChartWyZ]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.bindList_eq ops₁ hφ.bind_eq₁, Q3.bindList_eq ops₂ hφ.bind_eq₂,
    ZPoly.mapList_loSub hφ, ZPoly.mapList_loAdd hφ, ZPoly.mapList_loScale hφ, ZPoly.mapList_loMul hφ,
    ZPoly.mapList_cons, ZPoly.mapList_nil, mapList_yNumZ hφ,
    t2P3Q, map_mkQ3Deg3 hφ, t2DenWQ, t2E1ywQ, t2E2ywQ, t2E3ywQ, map_mkQ3Deg4 hφ]

theorem mapList_numDZ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    ZPoly.mapList φ (numDZ ops₁ ctx) = numDZ ops₂ (Q3.mapCtx φ ctx) := by
  dsimp only [numDZ]
  simp only [ZPoly.mapList_loSub hφ, ZPoly.mapList_loScale hφ, ZPoly.mapList_cons, ZPoly.mapList_nil,
    Q3.map_qNeg hφ, qfDxQ, qfDyQ, t2DenDxQ, t2E1zDxQ, t2E2zDxQ, t2E3zDxQ,
    t2DenDyQ, t2E1zDyQ, t2E2zDyQ, t2E3zDyQ, map_mkQ3Deg3 hφ]

theorem mapList_qyAtQZ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    ZPoly.mapList φ (qyAtQZ ops₁ ctx) = qyAtQZ ops₂ (Q3.mapCtx φ ctx) := by
  dsimp only [qyAtQZ]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.bindList_eq ops₁ hφ.bind_eq₁, Q3.bindList_eq ops₂ hφ.bind_eq₂,
    ZPoly.mapList_loAdd hφ, ZPoly.mapList_loScale hφ, ZPoly.mapList_loScaleInt hφ, ZPoly.mapList_loMul hφ,
    ZPoly.mapList_cons, ZPoly.mapList_nil, mapList_yNumZ hφ, Q3.map_zero hφ, Q3.map_one hφ,
    Q3.map_qScale hφ, Q3.map_qMul hφ, t2P3Q, map_mkQ3Deg3 hφ, zVarZ2, zVarZ3]

theorem map_t2DenQ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    Q3.map φ (t2DenQ ops₁ ctx) = t2DenQ ops₂ (Q3.mapCtx φ ctx) := map_mkQ3Deg3 hφ ctx _ _ _ _ _ _ _ _ _ _
theorem map_t2E1zQ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    Q3.map φ (t2E1zQ ops₁ ctx) = t2E1zQ ops₂ (Q3.mapCtx φ ctx) := map_mkQ3Deg3 hφ ctx _ _ _ _ _ _ _ _ _ _
theorem map_t2E2zQ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    Q3.map φ (t2E2zQ ops₁ ctx) = t2E2zQ ops₂ (Q3.mapCtx φ ctx) := map_mkQ3Deg3 hφ ctx _ _ _ _ _ _ _ _ _ _
theorem map_t2E3zQ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    Q3.map φ (t2E3zQ ops₁ ctx) = t2E3zQ ops₂ (Q3.mapCtx φ ctx) := map_mkQ3Deg3 hφ ctx _ _ _ _ _ _ _ _ _ _
theorem map_t2P3Q (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    Q3.map φ (t2P3Q ops₁ ctx) = t2P3Q ops₂ (Q3.mapCtx φ ctx) := map_mkQ3Deg3 hφ ctx _ _ _ _ _ _ _ _ _ _

theorem map_qyInvTuple (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    let t := qyInvTuple ops₁ ctx
    ((Q3.map φ t.1.1, Q3.map φ t.1.2.1, Q3.map φ t.1.2.2), Q3.map φ t.2) = qyInvTuple ops₂ (Q3.mapCtx φ ctx) := by
  dsimp only [qyInvTuple]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.bindTriple_eq ops₁ hφ.bind_eq₁, Q3.bindTriple_eq ops₂ hφ.bind_eq₂,
    mulZScale, qDet2, Q3.map_qNeg hφ, Q3.map_qAdd hφ, Q3.map_qSub hφ, Q3.map_qMul hφ,
    map_t2DenQ hφ, map_t2E1zQ hφ, map_t2E2zQ hφ, map_t2E3zQ hφ]
  have hpr := ZPoly.map_premHorner hφ ctx (qyAtQZ ops₁ ctx); dsimp only at hpr; rw [mapList_qyAtQZ hφ] at hpr
  rcases h1 : ZPoly.premHorner ops₁ ctx (qyAtQZ ops₁ ctx) with ⟨a0, a1, a2⟩
  rcases h2 : ZPoly.premHorner ops₂ (Q3.mapCtx φ ctx) (qyAtQZ ops₂ (Q3.mapCtx φ ctx)) with ⟨b0, b1, b2⟩
  rw [h1, h2] at hpr; simp only [Prod.mk.injEq] at hpr; rcases hpr with ⟨rfl, rfl, rfl⟩
  rfl

theorem map_diffTraceAll (hφ : RingOpsHom ops₁ ops₂ φ) (y : S) :
    let t := diffTraceAll ops₁ y
    (Q3.map φ t.1, Q3.map φ t.2.1, Q3.map φ t.2.2) = diffTraceAll ops₂ (φ y) := by
  dsimp only [diffTraceAll]
  simp only [Q3.bindCtx_eq ops₁ hφ.bind_eq₁, Q3.bindCtx_eq ops₂ hφ.bind_eq₂,
    Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.bindList_eq ops₁ hφ.bind_eq₁, Q3.bindList_eq ops₂ hφ.bind_eq₂,
    Q3.bindTriple_eq ops₁ hφ.bind_eq₁, Q3.bindTriple_eq ops₂ hφ.bind_eq₂]
  set ctx := Q3.mkCtx ops₁ y
  have hctx : Q3.mapCtx φ ctx = Q3.mkCtx ops₂ (φ y) := Q3.mapCtx_mkCtx hφ y
  have hnd := ZPoly.map_premHorner hφ ctx (numDZ ops₁ ctx); dsimp only at hnd; rw [mapList_numDZ hφ, hctx] at hnd
  have hinv := map_qyInvTuple hφ ctx; dsimp only at hinv; rw [hctx] at hinv
  rcases hinv1 : qyInvTuple ops₁ ctx with ⟨⟨v0, v1, v2⟩, det⟩
  rcases hinv2 : qyInvTuple ops₂ (Q3.mkCtx ops₂ (φ y)) with ⟨⟨v0', v1', v2'⟩, det'⟩
  rw [hinv1, hinv2] at hinv; simp only [Prod.mk.injEq] at hinv; rcases hinv with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  rcases hnd1 : ZPoly.premHorner ops₁ ctx (numDZ ops₁ ctx) with ⟨nd0, nd1, nd2⟩
  rcases hnd2 : ZPoly.premHorner ops₂ (Q3.mkCtx ops₂ (φ y)) (numDZ ops₂ (Q3.mkCtx ops₂ (φ y))) with ⟨nd0', nd1', nd2'⟩
  rw [hnd1, hnd2] at hnd; simp only [Prod.mk.injEq] at hnd; rcases hnd with ⟨rfl, rfl, rfl⟩
  have hpr : ∀ p, let r := ZPoly.premHorner ops₁ ctx p
      (Q3.map φ r.1, Q3.map φ r.2.1, Q3.map φ r.2.2) = ZPoly.premHorner ops₂ (Q3.mkCtx ops₂ (φ y)) (ZPoly.mapList φ p) :=
    fun p => by have := ZPoly.map_premHorner hφ ctx p; rwa [hctx] at this
  have h0 := hpr (ZPoly.loMul ops₁ ctx (ZPoly.loScale ops₁ ctx (t2P3Q ops₁ ctx) [nd0, nd1, nd2]) [v0, v1, v2])
  have ht1 := hpr (ZPoly.loMul ops₁ ctx (yNumZ ops₁ ctx) [nd0, nd1, nd2])
  have ht2 := hpr (ZPoly.loMul ops₁ ctx [Q3.zero ops₁, t2P3Q ops₁ ctx] [nd0, nd1, nd2])
  dsimp only at h0 ht1 ht2
  simp only [ZPoly.mapList_loMul hφ, ZPoly.mapList_loScale hφ, mapList_yNumZ hφ,
    ZPoly.mapList_cons, ZPoly.mapList_nil, Q3.map_zero hφ, map_t2P3Q hφ, hctx] at h0 ht1 ht2
  rcases hr1a : ZPoly.premHorner ops₁ ctx (ZPoly.loMul ops₁ ctx (yNumZ ops₁ ctx) [nd0, nd1, nd2]) with ⟨a0, a1, a2⟩
  rcases hr2a : ZPoly.premHorner ops₁ ctx (ZPoly.loMul ops₁ ctx [Q3.zero ops₁, t2P3Q ops₁ ctx] [nd0, nd1, nd2]) with ⟨b0, b1, b2⟩
  rw [hr1a] at ht1; rw [hr2a] at ht2
  have hpr1 := hpr (ZPoly.loMul ops₁ ctx [a0, a1, a2] [v0, v1, v2])
  have hpr2 := hpr (ZPoly.loMul ops₁ ctx [b0, b1, b2] [v0, v1, v2])
  dsimp only at hpr1 hpr2
  simp only [ZPoly.mapList_loMul hφ, ZPoly.mapList_cons, ZPoly.mapList_nil, hctx] at hpr1 hpr2
  have hpr0_2 : Q3.map φ (ZPoly.premHorner ops₁ ctx (ZPoly.loMul ops₁ ctx (ZPoly.loScale ops₁ ctx (t2P3Q ops₁ ctx) [nd0, nd1, nd2]) [v0, v1, v2])).2.2 =
      (ZPoly.premHorner ops₂ (Q3.mkCtx ops₂ (φ y)) (ZPoly.loMul ops₂ (Q3.mkCtx ops₂ (φ y))
        (ZPoly.loScale ops₂ (Q3.mkCtx ops₂ (φ y)) (t2P3Q ops₂ (Q3.mkCtx ops₂ (φ y)))
          [Q3.map φ nd0, Q3.map φ nd1, Q3.map φ nd2]) [Q3.map φ v0, Q3.map φ v1, Q3.map φ v2])).2.2 :=
    congrArg (fun t => t.2.2) h0
  have hpr1_2 : Q3.map φ (ZPoly.premHorner ops₁ ctx (ZPoly.loMul ops₁ ctx [a0, a1, a2] [v0, v1, v2])).2.2 =
      (ZPoly.premHorner ops₂ (Q3.mkCtx ops₂ (φ y)) (ZPoly.loMul ops₂ (Q3.mkCtx ops₂ (φ y))
        [Q3.map φ a0, Q3.map φ a1, Q3.map φ a2] [Q3.map φ v0, Q3.map φ v1, Q3.map φ v2])).2.2 :=
    congrArg (fun t => t.2.2) hpr1
  have hpr2_2 : Q3.map φ (ZPoly.premHorner ops₁ ctx (ZPoly.loMul ops₁ ctx [b0, b1, b2] [v0, v1, v2])).2.2 =
      (ZPoly.premHorner ops₂ (Q3.mkCtx ops₂ (φ y)) (ZPoly.loMul ops₂ (Q3.mkCtx ops₂ (φ y))
        [Q3.map φ b0, Q3.map φ b1, Q3.map φ b2] [Q3.map φ v0, Q3.map φ v1, Q3.map φ v2])).2.2 :=
    congrArg (fun t => t.2.2) hpr2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Q3.map_qAdd hφ, Q3.map_qNeg hφ, Q3.map_qMul hφ, hpr0_2, hctx, map_t2P3Q hφ]
  · simp only [Q3.map_qAdd hφ, Q3.map_qSub hφ, Q3.map_qScale hφ, Q3.map_qMul hφ, Q3.map_varX hφ,
      Q3.map_varY hφ, Q3.map_one hφ, hpr1_2, ← ht1, hctx, map_t2DenQ hφ, map_t2P3Q hφ]
  · simp only [Q3.map_qAdd hφ, Q3.map_qNeg hφ, Q3.map_qMul hφ, Q3.map_varY hφ,
      hpr2_2, ← ht2, hctx, map_t2DenQ hφ, map_t2P3Q hφ]

theorem map_eval22Q (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) (x5 x6 : Q3 S) (y1 y2 y3 y4 y5 y6 : S)
    (c00 c01 c02 c03 c04 c05 c06 c10 c11 c12 c13 c14 c15 c20 c21 c22 c23 c24 c33 c42 c51 c60 : ℤ) :
    Q3.map φ (eval22Q ops₁ ctx x5 x6 y1 y2 y3 y4 y5 y6 c00 c01 c02 c03 c04 c05 c06 c10 c11 c12 c13 c14 c15 c20 c21 c22 c23 c24 c33 c42 c51 c60) =
      eval22Q ops₂ (Q3.mapCtx φ ctx) (Q3.map φ x5) (Q3.map φ x6) (φ y1) (φ y2) (φ y3) (φ y4) (φ y5) (φ y6)
        c00 c01 c02 c03 c04 c05 c06 c10 c11 c12 c13 c14 c15 c20 c21 c22 c23 c24 c33 c42 c51 c60 := by
  dsimp only [eval22Q]
  simp only [Q3.map_qAdd hφ, Q3.map_qScale hφ, Q3.map_qMul hφ, Q3.map_ofInt hφ,
    Q3.map_varX hφ, Q3.map_varX2 hφ, Q3.map_mk, Q3.mapCtx, hφ.map_zero]

theorem map_f1AtPQ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    let r := f1AtPQ ops₁ ctx; (Q3.map φ r.1, Q3.map φ r.2) = f1AtPQ ops₂ (Q3.mapCtx φ ctx) := by
  dsimp only [f1AtPQ]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂, hφ.bind_eq₁, hφ.bind_eq₂,
    map_eval22Q hφ, Q3.map_qMul hφ, Q3.map_varX hφ, Q3.map_varX2 hφ, Q3.map_mk, Q3.mapCtx, hφ.map_mul]

theorem map_f1NormQ (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) :
    let r := f1NormQ ops₁ ctx; (Q3.map φ r.1, Q3.map φ r.2) = f1NormQ ops₂ (Q3.mapCtx φ ctx) := by
  dsimp only [f1NormQ]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.bindList_eq ops₁ hφ.bind_eq₁, Q3.bindList_eq ops₂ hφ.bind_eq₂,
    Q3.bindPair_eq ops₁ hφ.bind_eq₁, Q3.bindPair_eq ops₂ hφ.bind_eq₂,
    bindKTriple_eq ops₁ hφ.bind_eq₁, bindKTriple_eq ops₂ hφ.bind_eq₂]
  set p3_2 := Q3.qMul ops₁ ctx (t2P3Q ops₁ ctx) (t2P3Q ops₁ ctx)
  set p3_yn := ZPoly.loScale ops₁ ctx (t2P3Q ops₁ ctx) (yNumZ ops₁ ctx)
  set yn2 := ZPoly.loMul ops₁ ctx (yNumZ ops₁ ctx) (yNumZ ops₁ ctx)
  set ctx2 := Q3.mapCtx φ ctx
  set p3_2' := Q3.qMul ops₂ ctx2 (t2P3Q ops₂ ctx2) (t2P3Q ops₂ ctx2)
  set p3_yn' := ZPoly.loScale ops₂ ctx2 (t2P3Q ops₂ ctx2) (yNumZ ops₂ ctx2)
  set yn2' := ZPoly.loMul ops₂ ctx2 (yNumZ ops₂ ctx2) (yNumZ ops₂ ctx2)
  have hbuild : ∀ (r0 r1 r2 : List ℤ),
      ZPoly.mapList φ (buildF1PartFromPowers ops₁ p3_2 p3_yn yn2 r0 r1 r2) =
      buildF1PartFromPowers ops₂ p3_2' p3_yn' yn2' r0 r1 r2 := by
    intro r0 r1 r2; dsimp only [buildF1PartFromPowers]
    simp only [ZPoly.mapList_loAdd hφ, ZPoly.mapList_loMulInt hφ, p3_2, p3_yn, yn2, p3_2', p3_yn', yn2',
      ZPoly.mapList_loScale hφ, ZPoly.mapList_loMul hφ, mapList_yNumZ hφ, map_t2P3Q hφ, ctx2]
    congr 2; simp only [ZPoly.mapList, List.map_map]; congr 1; funext k
    simp only [Function.comp_apply, Q3.map_qScale hφ, Q3.map_qMul hφ, map_t2P3Q hφ]
  have ha := ZPoly.map_premHornerAux hφ ctx (t2DenQ ops₁ ctx) (t2E1zQ ops₁ ctx) (t2E2zQ ops₁ ctx) (t2E3zQ ops₁ ctx)
    (buildF1PartFromPowers ops₁ p3_2 p3_yn yn2 f1RedYCoeffsA0 f1RedYCoeffsA1 f1RedYCoeffsA2)
  have hb := ZPoly.map_premHornerAux hφ ctx (t2DenQ ops₁ ctx) (t2E1zQ ops₁ ctx) (t2E2zQ ops₁ ctx) (t2E3zQ ops₁ ctx)
    (buildF1PartFromPowers ops₁ p3_2 p3_yn yn2 f1RedYCoeffsB0 f1RedYCoeffsB1 f1RedYCoeffsB2)
  dsimp only at ha hb; simp only [hbuild, t2DenQ, t2E1zQ, t2E2zQ, t2E3zQ, map_mkQ3Deg3 hφ] at ha hb
  rcases h1a : ZPoly.premHornerAux ops₁ ctx (t2DenQ ops₁ ctx) (t2E1zQ ops₁ ctx) (t2E2zQ ops₁ ctx) (t2E3zQ ops₁ ctx)
      (buildF1PartFromPowers ops₁ p3_2 p3_yn yn2 f1RedYCoeffsA0 f1RedYCoeffsA1 f1RedYCoeffsA2) with ⟨ra0, ra1, ra2, rad⟩
  rcases h2a : ZPoly.premHornerAux ops₂ ctx2 (t2DenQ ops₂ ctx2) (t2E1zQ ops₂ ctx2) (t2E2zQ ops₂ ctx2) (t2E3zQ ops₂ ctx2)
      (buildF1PartFromPowers ops₂ p3_2' p3_yn' yn2' f1RedYCoeffsA0 f1RedYCoeffsA1 f1RedYCoeffsA2) with ⟨ra0', ra1', ra2', rad'⟩
  rcases h1b : ZPoly.premHornerAux ops₁ ctx (t2DenQ ops₁ ctx) (t2E1zQ ops₁ ctx) (t2E2zQ ops₁ ctx) (t2E3zQ ops₁ ctx)
      (buildF1PartFromPowers ops₁ p3_2 p3_yn yn2 f1RedYCoeffsB0 f1RedYCoeffsB1 f1RedYCoeffsB2) with ⟨rb0, rb1, rb2, rbd⟩
  rcases h2b : ZPoly.premHornerAux ops₂ ctx2 (t2DenQ ops₂ ctx2) (t2E1zQ ops₂ ctx2) (t2E2zQ ops₂ ctx2) (t2E3zQ ops₂ ctx2)
      (buildF1PartFromPowers ops₂ p3_2' p3_yn' yn2' f1RedYCoeffsB0 f1RedYCoeffsB1 f1RedYCoeffsB2) with ⟨rb0', rb1', rb2', rbd'⟩
  simp only [t2DenQ, t2E1zQ, t2E2zQ, t2E3zQ, ctx2] at h1a h2a h1b h2b
  rw [h1a, h2a] at ha; rw [h1b, h2b] at hb; simp only [Prod.mk.injEq] at ha hb
  rcases ha with ⟨rfl, rfl, rfl, _⟩; rcases hb with ⟨rfl, rfl, rfl, _⟩
  simp only [kAdd, kSub, kMulQ, kDet2, kMul, Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
    Q3.map_qAdd hφ, Q3.map_qSub hφ, Q3.map_qScale hφ, Q3.map_qMul hφ, t2DenQ, t2E1zQ, t2E2zQ, t2E3zQ, map_mkQ3Deg3 hφ, ctx2]

theorem map_f1NormResidual (hφ : RingOpsHom ops₁ ops₂ φ) (y : S) :
    Q3.map φ (f1NormResidual ops₁ y) = f1NormResidual ops₂ (φ y) := by
  dsimp only [f1NormResidual]
  simp only [Q3.bindCtx_eq ops₁ hφ.bind_eq₁, Q3.bindCtx_eq ops₂ hφ.bind_eq₂,
    Q3.bindPair_eq ops₁ hφ.bind_eq₁, Q3.bindPair_eq ops₂ hφ.bind_eq₂]
  have hn := map_f1NormQ hφ (Q3.mkCtx ops₁ y); have hf := map_f1AtPQ hφ (Q3.mkCtx ops₁ y)
  dsimp only at hn hf; rw [Q3.mapCtx_mkCtx hφ y] at hn hf
  rcases hn1 : f1NormQ ops₁ (Q3.mkCtx ops₁ y) with ⟨n0, n1⟩
  rcases hf1 : f1AtPQ ops₁ (Q3.mkCtx ops₁ y) with ⟨f0, f1⟩
  rw [hn1] at hn; rw [hf1] at hf
  rw [← hn, ← hf]
  simp only [Q3.map_qAdd hφ, Q3.map_qScale hφ, kMul, Q3.bindQ3_eq ops₁ hφ.bind_eq₁,
    Q3.bindQ3_eq ops₂ hφ.bind_eq₂, Q3.map_qMul hφ, Q3.mapCtx_mkCtx hφ y]

end MapSection

/-! ## Section 4: `HasPow10` Bounds and Exported Universal Zero Theorems -/

private lemma bindQ3_p {α : Type} (a : Q3 (Polynomial ℤ)) (k : Q3 (Polynomial ℤ) → α) : Q3.bindQ3 pOps a k = k a :=
  Q3.bindQ3_eq pOps (fun _ _ => rfl) a k
private lemma bindList_p {α : Type} (p : List (Q3 (Polynomial ℤ))) (k : List (Q3 (Polynomial ℤ)) → α) : Q3.bindList pOps p k = k p :=
  Q3.bindList_eq pOps (fun _ _ => rfl) p k
private lemma bindPair_p {α : Type} (a : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)) (k : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ) → α) : Q3.bindPair pOps a k = k a :=
  Q3.bindPair_eq pOps (fun _ _ => rfl) a k
private lemma bindTriple_p {α : Type} (a : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ))
    (k : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ) → α) : Q3.bindTriple pOps a k = k a :=
  Q3.bindTriple_eq pOps (fun _ _ => rfl) a k
private lemma bindCtx_p {α : Type} (c : Q3Ctx (Polynomial ℤ)) (k : Q3Ctx (Polynomial ℤ) → α) : Q3.bindCtx pOps c k = k c :=
  Q3.bindCtx_eq pOps (fun _ _ => rfl) c k
private lemma bindKTriple_p {α : Type} (t : (Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)) × (Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)) × (Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)))
    (k : (Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)) × (Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)) × (Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)) → α) : bindKTriple pOps t k = k t :=
  bindKTriple_eq pOps (fun _ _ => rfl) t k
private lemma bind_p {α : Type} (x : Polynomial ℤ) (k : Polynomial ℤ → α) : pOps.bind x k = k x := rfl

private lemma mapCtx_evalZ (k : ℤ) : Q3.mapCtx (Polynomial.evalRingHom k) pCtx = Q3.mkCtx zOps k := by
  have := Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X; simpa using this

private lemma hpl_loMul {e1 e2 n : ℕ} {p q : List (Q3 (Polynomial ℤ))}
    (hp : ZPoly.HasPow10List e1 p) (hq : ZPoly.HasPow10List e2 q) (hn : p.length ≤ n) :
    ZPoly.HasPow10List (e1 + e2 + 2 + n) (ZPoly.loMul pOps pCtx p q) :=
  (hp.loMul hq).mono (by omega)
private lemma hpl_loMulInt {ep ez n : ℕ} {zs : List ℤ} (hz : ∀ k ∈ zs, k.natAbs ≤ 10 ^ ez)
    {p : List (Q3 (Polynomial ℤ))} (hp : ZPoly.HasPow10List ep p) (hn : zs.length ≤ n) :
    ZPoly.HasPow10List (ez + ep + n) (ZPoly.loMulInt pOps zs p) :=
  (ZPoly.HasPow10List.loMulInt zs hz hp).mono (by omega)
private lemma hpl_premHorner {e n : ℕ} {p : List (Q3 (Polynomial ℤ))}
    (hp : ZPoly.HasPow10List e p) (hn : p.length ≤ n) :
    let r := ZPoly.premHorner pOps pCtx p
    Q3.HasPow10 (e + 6 * (n - 3)) r.1 ∧ Q3.HasPow10 (e + 6 * (n - 3)) r.2.1 ∧
    Q3.HasPow10 (e + 6 * (n - 3)) r.2.2 := by
  have h := ZPoly.HasPow10List.premHorner hp
  exact ⟨h.1.mono (by omega), h.2.1.mono (by omega), h.2.2.mono (by omega)⟩
private lemma hpl_premHornerAux {e n : ℕ} {p : List (Q3 (Polynomial ℤ))}
    (hp : ZPoly.HasPow10List e p) (hn : p.length ≤ n) :
    let r := ZPoly.premHornerAux pOps pCtx (t2DenQ pOps pCtx) (t2E1zQ pOps pCtx) (t2E2zQ pOps pCtx) (t2E3zQ pOps pCtx) p
    Q3.HasPow10 (e + 6 * (n - 3)) r.1 ∧ Q3.HasPow10 (e + 6 * (n - 3)) r.2.1 ∧
    Q3.HasPow10 (e + 6 * (n - 3)) r.2.2.1 ∧ Q3.HasPow10 (6 * (n - 3)) r.2.2.2 := by
  have h := ZPoly.HasPow10List.premHornerAux hp
  exact ⟨h.1.mono (by omega), h.2.1.mono (by omega), h.2.2.1.mono (by omega), h.2.2.2.mono (by omega)⟩

private lemma len_yNumZ : (yNumZ pOps pCtx).length = 3 := rfl
private lemma len_yn2_le : (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)).length ≤ 5 :=
  (len_loMul_tight pOps pCtx _ _ (by simp [yNumZ])).trans (by rw [len_yNumZ])
private lemma len_yn3_le :
    (ZPoly.loMul pOps pCtx (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)) (yNumZ pOps pCtx)).length ≤ 7 :=
  (len_loMul_tight pOps pCtx _ _ (by simp [yNumZ])).trans (by have := len_yn2_le; rw [len_yNumZ]; omega)

private lemma hasPow10_yNumZ : ZPoly.HasPow10List 5 (yNumZ pOps pCtx) :=
  ZPoly.HasPow10List.cons ((hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)).qNeg
  (ZPoly.HasPow10List.cons ((hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)).qNeg
  (ZPoly.HasPow10List.cons ((hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)).qNeg (ZPoly.HasPow10List.nil 5)))
private lemma hasPow10_yn2 : ZPoly.HasPow10List 15 (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)) :=
  hpl_loMul hasPow10_yNumZ hasPow10_yNumZ (by rw [len_yNumZ])
private lemma hasPow10_yn3 :
    ZPoly.HasPow10List 27 (ZPoly.loMul pOps pCtx (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)) (yNumZ pOps pCtx)) :=
  hpl_loMul hasPow10_yn2 hasPow10_yNumZ len_yn2_le

private lemma hasPow10_zVar (p : List (Q3 (Polynomial ℤ)))
    (h : p = zVarZ pOps ∨ p = zVarZ2 pOps ∨ p = zVarZ3 pOps ∨ p = zVarZ4 pOps) : ZPoly.HasPow10List 0 p := by
  rcases h with rfl | rfl | rfl | rfl <;>
  · simp only [zVarZ, zVarZ2, zVarZ3, zVarZ4]
    repeat (first | exact ZPoly.HasPow10List.nil 0 | (apply ZPoly.HasPow10List.cons; · exact Q3.HasPow10.zero) | (apply ZPoly.HasPow10List.cons; · exact Q3.HasPow10.one))

lemma len_putBiquadTerm_le {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (c : ℤ)
    (v : Q3 S) (w acc : List (Q3 S)) (n : ℕ) (ha : acc.length ≤ n) (hw : w.length ≤ n) :
    (putBiquadTerm ops ctx c v w acc).length ≤ n := by
  unfold putBiquadTerm; split
  · exact ha
  · have := len_loAdd_le ops acc (ZPoly.loScale ops ctx (Q3.qScale ops c v) w); rw [len_loScale] at this; omega

lemma t2IncPolyZ_len_le : (t2IncPolyZ pOps pCtx).length ≤ 7 := by
  have l1 := len_yNumZ; have l2 := len_yn2_le; have l3 := len_yn3_le
  have hA : ∀ (a b : List (Q3 (Polynomial ℤ))), a.length ≤ 7 → b.length ≤ 7 → (ZPoly.loAdd pOps a b).length ≤ 7 :=
    fun a b ha hb => (len_loAdd_le pOps a b).trans (by omega)
  dsimp only [t2IncPolyZ]; simp only [bindQ3_p, bindList_p]
  apply hA; · simp only [len_loScale, zVarZ, List.length_cons, List.length_nil]; omega
  apply hA; · simp only [len_loScale]; omega
  apply hA; · simp only [len_loScale, zVarZ2, List.length_cons, List.length_nil]; omega
  apply hA; · exact l3
  apply hA; · simp only [len_loScale, List.length_cons]; omega
  apply hA; · simp only [len_loScale, zVarZ3, List.length_cons, List.length_nil]; omega
  apply hA; · simp only [len_loScale, List.length_cons]; omega
  apply hA; · simp only [len_loScale, List.length_cons]; omega
  simp only [len_loScale, zVarZ4, List.length_cons, List.length_nil]; omega

theorem t2IncPolyZ_prem_zero :
    ZPoly.premHorner pOps pCtx (t2IncPolyZ pOps pCtx) = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) := by
  have hp3 := hasPow10_t2P3Q; have hp3_2 : Q3.HasPow10 10 _ := hp3.qMul hp3; have hp3_3 : Q3.HasPow10 16 _ := hp3_2.qMul hp3
  have hyn := hasPow10_yNumZ; have hyn2 := hasPow10_yn2; have hyn3 := hasPow10_yn3
  have hpow : ZPoly.HasPow10List 36 (t2IncPolyZ pOps pCtx) := by
    dsimp only [t2IncPolyZ]; simp only [bindQ3_p, bindList_p]
    have h0 := (ZPoly.HasPow10List.loScale hp3_3 (hasPow10_zVar _ (Or.inl rfl))).mono (show 18 ≤ 27 by omega)
    have h1 := (ZPoly.HasPow10List.loScale hp3.qNeg hyn2).mono (show 21 ≤ 27 by omega)
    have h2 := (ZPoly.HasPow10List.loScale (hp3_3.qScale (-3) (by decide : (-3 : ℤ).natAbs ≤ 10 ^ 1)) (hasPow10_zVar _ (Or.inr (Or.inl rfl)))).mono (show 19 ≤ 27 by omega)
    have h4 := (ZPoly.HasPow10List.loScale (hp3_2.qScale 2 (by decide : (2 : ℤ).natAbs ≤ 10 ^ 1))
      (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) hyn))).mono (show 18 ≤ 27 by omega)
    have h5 := (ZPoly.HasPow10List.loScale hp3_3 (hasPow10_zVar _ (Or.inr (Or.inr (Or.inl rfl))))).mono (show 18 ≤ 27 by omega)
    have h6 := (ZPoly.HasPow10List.loScale hp3 (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) hyn2))).mono (show 21 ≤ 27 by omega)
    have h7 := (ZPoly.HasPow10List.loScale (hp3_2.qScale (-3) (by decide : (-3 : ℤ).natAbs ≤ 10 ^ 1))
      (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega))
        (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) hyn)))).mono (show 18 ≤ 27 by omega)
    have h8 := (ZPoly.HasPow10List.loScale hp3_3 (hasPow10_zVar _ (Or.inr (Or.inr (Or.inr rfl))))).mono (show 18 ≤ 27 by omega)
    exact (h0.loAdd (h1.loAdd (h2.loAdd (hyn3.loAdd (h4.loAdd (h5.loAdd (h6.loAdd (h7.loAdd h8)))))))).mono (by omega)
  exact premOne_poly_eq_zero _ _ (fun k => by
    have := mapList_t2IncPolyZ (ringOpsHom_evalZ k) pCtx; rwa [mapCtx_evalZ] at this)
    36 hpow 60 (by have := t2IncPolyZ_len_le; omega) t2_incidence_check

lemma evalBiquadAtT2Z_len_le (M : Matrix (Fin 6) (Fin 6) ℤ) : (evalBiquadAtT2Z pOps pCtx M).length ≤ 5 := by
  dsimp only [evalBiquadAtT2Z]; simp only [bindQ3_p, bindList_p, bind_p]
  have hfl : ∀ {α : Type} (l : List α) (f : List (Q3 (Polynomial ℤ)) → α → List (Q3 (Polynomial ℤ))) (init : List (Q3 (Polynomial ℤ))),
      init.length ≤ 5 → (∀ acc u, acc.length ≤ 5 → (f acc u).length ≤ 5) → (l.foldl f init).length ≤ 5 := by
    intro α l f; induction l with | nil => intro _ hi _; exact hi | cons a as ih => intro init hi hf; exact ih _ (hf _ _ hi) hf
  have l1 := len_yNumZ; have hyn2 := len_yn2_le
  have hvQ : ∀ j : Fin 6, (biquadVQ pOps (Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx))
      (ZPoly.loScale pOps pCtx (t2P3Q pOps pCtx) (yNumZ pOps pCtx))
      (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)) j).length ≤ 5 := by
    intro j; fin_cases j
    · simp [biquadVQ]
    · dsimp [biquadVQ]; rw [len_loScale, l1]; omega
    · simp [biquadVQ]
    · dsimp [biquadVQ]; exact hyn2
    · dsimp [biquadVQ]; rw [len_loScale, l1]; omega
    · simp [biquadVQ]
  exact hfl (List.finRange 6) _ [] (by simp) fun acc i ha => hfl (List.finRange 6) _ acc ha fun acc2 j ha2 =>
    len_putBiquadTerm_le pOps pCtx _ _ _ acc2 5 ha2 (hvQ j)

private lemma biquad_prem_zero (M : Matrix (Fin 6) (Fin 6) ℤ) (hM : ∀ i j, (M i j).natAbs ≤ 10 ^ 2)
    (hchk : isZeroTripleZ (evalPremOne zOps (fun ctx => evalBiquadAtT2Z zOps ctx M) (Int.ofNat (Nat.pow 10 80))) = true) :
    ZPoly.premHorner pOps pCtx (evalBiquadAtT2Z pOps pCtx M) = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) := by
  have hp3 := hasPow10_t2P3Q; have hp3_2 : Q3.HasPow10 10 _ := hp3.qMul hp3
  have hyn := hasPow10_yNumZ; have hyn2 := hasPow10_yn2
  have hp3_yn : ZPoly.HasPow10List 11 _ := ZPoly.HasPow10List.loScale hp3 hyn
  have hvP : ∀ i : Fin 6, Q3.HasPow10 0 (biquadVP pOps pCtx.y (pOps.mul pCtx.y pCtx.y) i) := by
    intro i; fin_cases i
    · dsimp [biquadVP]; exact Q3.HasPow10.varX2
    · dsimp [biquadVP]; exact ⟨by simp [pOps, ringOps, Q3.polyL1_zero], by show Q3.polyL1 Polynomial.X ≤ 1; simp [Q3.polyL1_X], by simp [pOps, ringOps, Q3.polyL1_zero]⟩
    · dsimp [biquadVP]; exact Q3.HasPow10.varX
    · dsimp [biquadVP]; exact ⟨polyL1_X2, by simp [pOps, ringOps, Q3.polyL1_zero], by simp [pOps, ringOps, Q3.polyL1_zero]⟩
    · dsimp [biquadVP]; exact Q3.HasPow10.varY
    · dsimp [biquadVP]; exact Q3.HasPow10.one
  have hvQ : ∀ j : Fin 6, ZPoly.HasPow10List 15 (biquadVQ pOps (Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx))
      (ZPoly.loScale pOps pCtx (t2P3Q pOps pCtx) (yNumZ pOps pCtx)) (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)) j) := by
    intro j; fin_cases j
    · exact ZPoly.HasPow10List.cons (hp3_2.mono (by omega)) (ZPoly.HasPow10List.nil 15)
    · exact hp3_yn.mono (by omega)
    · exact ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons (hp3_2.mono (by omega)) (ZPoly.HasPow10List.nil 15))
    · exact hyn2
    · exact ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (hp3_yn.mono (by omega))
    · exact ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega))
        (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons (hp3_2.mono (by omega)) (ZPoly.HasPow10List.nil 15)))
  have hput : ∀ {e : ℕ} {acc : List (Q3 (Polynomial ℤ))} (i j : Fin 6), ZPoly.HasPow10List e acc →
      ZPoly.HasPow10List (max e 19 + 1) (putBiquadTerm pOps pCtx (M i j) (biquadVP pOps pCtx.y (pOps.mul pCtx.y pCtx.y) i)
        (biquadVQ pOps (Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx))
          (ZPoly.loScale pOps pCtx (t2P3Q pOps pCtx) (yNumZ pOps pCtx))
          (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)) j) acc) := by
    intro e acc i j ha; unfold putBiquadTerm; split
    · exact ha.mono (by omega)
    · exact ha.loAdd (ZPoly.HasPow10List.loScale ((hvP i).qScale (M i j) (hM i j)) (hvQ j))
  have hfold_p : ∀ {α : Type} (l : List α) (f : List (Q3 (Polynomial ℤ)) → α → List (Q3 (Polynomial ℤ))) (d : ℕ)
      (init : List (Q3 (Polynomial ℤ))) (e0 : ℕ), ZPoly.HasPow10List e0 init →
      (∀ e acc x, ZPoly.HasPow10List e acc → ZPoly.HasPow10List (max e 19 + d) (f acc x)) →
      ZPoly.HasPow10List (max e0 19 + d * l.length) (l.foldl f init) := by
    intro α l f d; induction l with
    | nil => intro _ _ h0 _; exact h0.mono (by omega)
    | cons a as ih => intro init e0 h0 hf; simp only [List.foldl_cons, List.length_cons]
                      exact (ih _ (max e0 19 + d) (hf e0 init a h0) hf).mono (by rw [Nat.mul_add, Nat.mul_one]; omega)
  have hpow : ZPoly.HasPow10List 62 (evalBiquadAtT2Z pOps pCtx M) := by
    dsimp only [evalBiquadAtT2Z]; simp only [bindQ3_p, bindList_p, bind_p]
    have hfin := hfold_p (List.finRange 6) _ 6 [] 0 (ZPoly.HasPow10List.nil 0) (fun e acc i ha =>
      (hfold_p (List.finRange 6) _ 1 acc e ha (fun e2 acc2 j ha2 => hput i j ha2)).mono (by simp))
    simp only [List.length_finRange] at hfin; exact hfin.mono (by omega)
  exact premOne_poly_eq_zero _ _ (fun k => by
    have := mapList_evalBiquadAtT2Z (ringOpsHom_evalZ k) pCtx M; rwa [mapCtx_evalZ] at this)
    62 hpow 80 (by have := evalBiquadAtT2Z_len_le M; omega) hchk

theorem t2Conic1_prem_zero : ZPoly.premHorner pOps pCtx (evalBiquadAtT2Z pOps pCtx t2SymMat1) = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) :=
  biquad_prem_zero t2SymMat1 (by decide) t2_conic1_check
theorem t2Conic2_prem_zero : ZPoly.premHorner pOps pCtx (evalBiquadAtT2Z pOps pCtx t2SymMat2) = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) :=
  biquad_prem_zero t2SymMat2 (by decide) t2_conic2_check
theorem t2Conic3_prem_zero : ZPoly.premHorner pOps pCtx (evalBiquadAtT2Z pOps pCtx t2AntiMat) = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) :=
  biquad_prem_zero t2AntiMat (by decide) t2_conic3_check

private lemma hasPow10_len_evalHom3 (c300 c210 c201 c120 c111 c102 c030 c021 c012 c003 : ℤ)
    (hc : c300.natAbs ≤ 10 ^ 4 ∧ c210.natAbs ≤ 10 ^ 4 ∧ c201.natAbs ≤ 10 ^ 4 ∧ c120.natAbs ≤ 10 ^ 4 ∧
          c111.natAbs ≤ 10 ^ 4 ∧ c102.natAbs ≤ 10 ^ 4 ∧ c030.natAbs ≤ 10 ^ 4 ∧ c021.natAbs ≤ 10 ^ 4 ∧
          c012.natAbs ≤ 10 ^ 4 ∧ c003.natAbs ≤ 10 ^ 4) :
    let p3 := t2P3Q pOps pCtx; let p3_2 := Q3.qMul pOps pCtx p3 p3; let p3_3 := Q3.qMul pOps pCtx p3_2 p3
    let yn := yNumZ pOps pCtx; let yn2 := ZPoly.loMul pOps pCtx yn yn; let yn3 := ZPoly.loMul pOps pCtx yn2 yn
    ZPoly.HasPow10List 43 (evalHom3FromPowers pOps pCtx p3 p3_2 p3_3 yn yn2 yn3 c300 c210 c201 c120 c111 c102 c030 c021 c012 c003) ∧
    (evalHom3FromPowers pOps pCtx p3 p3_2 p3_3 yn yn2 yn3 c300 c210 c201 c120 c111 c102 c030 c021 c012 c003).length ≤ 7 := by
  have hp3 := hasPow10_t2P3Q; have hp3_2 : Q3.HasPow10 10 _ := hp3.qMul hp3; have hp3_3 : Q3.HasPow10 16 _ := hp3_2.qMul hp3
  have hyn := hasPow10_yNumZ; have hyn2 := hasPow10_yn2; have hyn3 := hasPow10_yn3
  have l1 := len_yNumZ; have l2 := len_yn2_le; have l3 := len_yn3_le
  have hput_p : ∀ {e es ep : ℕ} {acc p : List (Q3 (Polynomial ℤ))} {k : ℤ} {s : Q3 (Polynomial ℤ)},
      ZPoly.HasPow10List e acc → k.natAbs ≤ 10 ^ 4 → Q3.HasPow10 es s → ZPoly.HasPow10List ep p →
      es + ep + 6 ≤ 33 → ZPoly.HasPow10List (max e 33 + 1) (putBiquadTerm pOps pCtx k s p acc) := by
    intro e es ep acc p k s ha hk hs hp hle; unfold putBiquadTerm; split
    · exact ha.mono (by omega)
    · exact (ha.loAdd ((ZPoly.HasPow10List.loScale (hs.qScale k hk) hp).mono (show 4 + es + ep + 2 ≤ 33 by omega))).mono (by omega)
  have h00 := ZPoly.HasPow10List.nil 33
  have hz1 := ZPoly.HasPow10List.cons Q3.HasPow10.one (ZPoly.HasPow10List.nil 0)
  have hyn0 := ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) hyn
  have hyn00 := ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) hyn0
  have hyn20 := ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) hyn2
  rcases hc with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
  constructor
  · dsimp only [evalHom3FromPowers]
    exact (hput_p (hput_p (hput_p (hput_p (hput_p (hput_p (hput_p (hput_p (hput_p (hput_p h00 c0 hp3_3 hz1 (by omega))
      c1 hp3_2 hyn (by omega)) c2 hp3_3 (hasPow10_zVar _ (Or.inl rfl)) (by omega))
      c3 hp3 hyn2 (by omega)) c4 hp3_2 hyn0 (by omega)) c5 hp3_3 (hasPow10_zVar _ (Or.inr (Or.inl rfl))) (by omega))
      c6 Q3.HasPow10.one hyn3 (by omega)) c7 hp3 hyn20 (by omega)) c8 hp3_2 hyn00 (by omega))
      c9 hp3_3 (hasPow10_zVar _ (Or.inr (Or.inr (Or.inl rfl)))) (by omega)).mono (by omega)
  · dsimp only [evalHom3FromPowers]
    have hL : ∀ (c : ℤ) (v : Q3 (Polynomial ℤ)) (w acc : List (Q3 (Polynomial ℤ))),
        acc.length ≤ 7 → w.length ≤ 7 → (putBiquadTerm pOps pCtx c v w acc).length ≤ 7 :=
      fun c v w acc ha hw => len_putBiquadTerm_le pOps pCtx c v w acc 7 ha hw
    exact hL _ _ _ _ (hL _ _ _ _ (hL _ _ _ _ (hL _ _ _ _ (hL _ _ _ _ (hL _ _ _ _ (hL _ _ _ _ (hL _ _ _ _ (hL _ _ _ _ (hL _ _ _ _
      (by simp) (by simp)) (by omega)) (by simp [zVarZ])) (by omega))
      (by simp [List.length_cons]; omega)) (by simp [zVarZ2])) l3)
      (by simp [List.length_cons]; omega)) (by simp [List.length_cons]; omega)) (by simp [zVarZ3])

lemma t2SymmCubicZ_len_le : (t2SymmCubicZ pOps pCtx).length ≤ 7 := by
  have hd := (hasPow10_len_evalHom3 27 34 (-128) 28 (-148) 214 16 (-76) 156 (-118) (by decide)).2
  have h1 := (hasPow10_len_evalHom3 0 54 (-136) 150 (-398) 419 48 (-284) 480 (-298) (by decide)).2
  have h2 := (hasPow10_len_evalHom3 0 0 (-63) 90 (-174) 226 64 (-224) 294 (-178) (by decide)).2
  have h3 := (hasPow10_len_evalHom3 0 0 (-4) 4 (-28) 26 24 (-42) 62 (-37) (by decide)).2
  have hA : ∀ (a b : List (Q3 (Polynomial ℤ))), a.length ≤ 7 → b.length ≤ 7 → (ZPoly.loAdd pOps a b).length ≤ 7 :=
    fun a b ha hb => (len_loAdd_le pOps a b).trans (by omega)
  have hS : ∀ (a b : List (Q3 (Polynomial ℤ))), a.length ≤ 7 → b.length ≤ 7 → (ZPoly.loSub pOps a b).length ≤ 7 :=
    fun a b ha hb => (len_loSub_le pOps a b).trans (by omega)
  dsimp only [t2SymmCubicZ]; simp only [bindQ3_p, bindList_p]
  exact hS _ _ (hA _ _ (hS _ _ hd (by rw [len_loScale]; exact h1)) (by rw [len_loScale]; exact h2)) (by rw [len_loScale]; exact h3)

theorem t2SymmCubicZ_prem_zero :
    ZPoly.premHorner pOps pCtx (t2SymmCubicZ pOps pCtx) = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) := by
  have hd := (hasPow10_len_evalHom3 27 34 (-128) 28 (-148) 214 16 (-76) 156 (-118) (by decide)).1
  have h1 := (hasPow10_len_evalHom3 0 54 (-136) 150 (-398) 419 48 (-284) 480 (-298) (by decide)).1
  have h2 := (hasPow10_len_evalHom3 0 0 (-63) 90 (-174) 226 64 (-224) 294 (-178) (by decide)).1
  have h3 := (hasPow10_len_evalHom3 0 0 (-4) 4 (-28) 26 24 (-42) 62 (-37) (by decide)).1
  have hx3 : Q3.HasPow10 1 ⟨pCtx.c0_3, pCtx.c1_3, pCtx.c2_3⟩ :=
    ⟨Q3.ctxX_L1_c03.trans (by decide), Q3.ctxX_L1_c13.trans (by decide), Q3.ctxX_L1_c23.trans (by decide)⟩
  have hpow : ZPoly.HasPow10List 49 (t2SymmCubicZ pOps pCtx) := by
    dsimp only [t2SymmCubicZ]; simp only [bindQ3_p, bindList_p]
    exact (((hd.loSub (ZPoly.HasPow10List.loScale Q3.HasPow10.varX h1)).loAdd
      (ZPoly.HasPow10List.loScale Q3.HasPow10.varX2 h2)).loSub (ZPoly.HasPow10List.loScale hx3 h3)).mono (by omega)
  exact premOne_poly_eq_zero _ _ (fun k => by
    have := mapList_t2SymmCubicZ (ringOpsHom_evalZ k) pCtx; rwa [mapCtx_evalZ] at this)
    49 hpow 75 (by have := t2SymmCubicZ_len_le; omega) t2_symm_cubic_check

lemma t2SymmYRelZ_len_le : (t2SymmYRelZ pOps pCtx).length ≤ 7 := by
  have hp0 := (hasPow10_len_evalHom3 0 0 (-1775) 1775 (-1937) 2897 162 (-734) 212 (-640) (by decide)).2
  have hp1 := (hasPow10_len_evalHom3 0 (-1225) 4290 (-4424) 7984 (-7677) (-162) 1868 (-3463) 2905 (by decide)).2
  have hp2 := (hasPow10_len_evalHom3 1225 134 (-3766) 1459 (-2871) 4425 162 (-410) 1020 (-1402) (by decide)).2
  have hp3 := (hasPow10_len_evalHom3 0 0 1212 13 (-942) (-790) (-162) (-238) 1120 (-181) (by decide)).2
  have hA : ∀ (a b : List (Q3 (Polynomial ℤ))), a.length ≤ 7 → b.length ≤ 7 → (ZPoly.loAdd pOps a b).length ≤ 7 :=
    fun a b ha hb => (len_loAdd_le pOps a b).trans (by omega)
  dsimp only [t2SymmYRelZ]; simp only [bindQ3_p, bindList_p]
  exact hA _ _ (hA _ _ (by rw [len_loScale]; exact hp0) (by rw [len_loScale]; exact hp1))
    (hA _ _ hp2 (by rw [len_loScale]; exact hp3))

theorem t2SymmYRelZ_prem_zero :
    ZPoly.premHorner pOps pCtx (t2SymmYRelZ pOps pCtx) = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) := by
  have hp0 := (hasPow10_len_evalHom3 0 0 (-1775) 1775 (-1937) 2897 162 (-734) 212 (-640) (by decide)).1
  have hp1 := (hasPow10_len_evalHom3 0 (-1225) 4290 (-4424) 7984 (-7677) (-162) 1868 (-3463) 2905 (by decide)).1
  have hp2 := (hasPow10_len_evalHom3 1225 134 (-3766) 1459 (-2871) 4425 162 (-410) 1020 (-1402) (by decide)).1
  have hp3 := (hasPow10_len_evalHom3 0 0 1212 13 (-942) (-790) (-162) (-238) 1120 (-181) (by decide)).1
  have hxy : Q3.HasPow10 0 ⟨pOps.zero, pCtx.y, pOps.zero⟩ :=
    ⟨by simp [pOps, ringOps, Q3.polyL1_zero], by show Q3.polyL1 Polynomial.X ≤ 1; simp [Q3.polyL1_X], by simp [pOps, ringOps, Q3.polyL1_zero]⟩
  have hpow : ZPoly.HasPow10List 48 (t2SymmYRelZ pOps pCtx) := by
    dsimp only [t2SymmYRelZ]; simp only [bindQ3_p, bindList_p]
    exact (((ZPoly.HasPow10List.loScale Q3.HasPow10.varX2 hp0).loAdd (ZPoly.HasPow10List.loScale Q3.HasPow10.varX hp1)).loAdd
      (hp2.loAdd (ZPoly.HasPow10List.loScale hxy hp3))).mono (by omega)
  exact premOne_poly_eq_zero _ _ (fun k => by
    have := mapList_t2SymmYRelZ (ringOpsHom_evalZ k) pCtx; rwa [mapCtx_evalZ] at this)
    48 hpow 75 (by have := t2SymmYRelZ_len_le; omega) t2_symm_yrel_check

private lemma len_wn_bounds :
    let wn := ZPoly.loAdd pOps [t2P3Q pOps pCtx, t2P3Q pOps pCtx] (yNumZ pOps pCtx)
    let wn2 := ZPoly.loMul pOps pCtx wn wn
    wn.length ≤ 3 ∧ wn2.length ≤ 5 ∧ (ZPoly.loMul pOps pCtx wn2 wn).length ≤ 7 ∧ wn ≠ [] := by
  set wn := ZPoly.loAdd pOps [t2P3Q pOps pCtx, t2P3Q pOps pCtx] (yNumZ pOps pCtx)
  have hwn_ne : wn ≠ [] := by simp [wn, ZPoly.loAdd, yNumZ]
  have l1 : wn.length ≤ 3 := (len_loAdd_le pOps _ _).trans (by simp [yNumZ])
  have l2 : (ZPoly.loMul pOps pCtx wn wn).length ≤ 5 := (len_loMul_tight pOps pCtx wn wn hwn_ne).trans (by omega)
  have l3 : (ZPoly.loMul pOps pCtx (ZPoly.loMul pOps pCtx wn wn) wn).length ≤ 7 :=
    (len_loMul_tight pOps pCtx (ZPoly.loMul pOps pCtx wn wn) wn hwn_ne).trans (by omega)
  exact ⟨l1, l2, l3, hwn_ne⟩

lemma t2ChartWzZ_len_le : (t2ChartWzZ pOps pCtx).length ≤ 7 := by
  have ⟨l1, l2, l3, _⟩ := len_wn_bounds
  have hA : ∀ (a b : List (Q3 (Polynomial ℤ))), a.length ≤ 7 → b.length ≤ 7 → (ZPoly.loAdd pOps a b).length ≤ 7 :=
    fun a b ha hb => (len_loAdd_le pOps a b).trans (by omega)
  have hS : ∀ (a b : List (Q3 (Polynomial ℤ))), a.length ≤ 7 → b.length ≤ 7 → (ZPoly.loSub pOps a b).length ≤ 7 :=
    fun a b ha hb => (len_loSub_le pOps a b).trans (by omega)
  dsimp only [t2ChartWzZ]; simp only [bindQ3_p, bindList_p]
  apply hS
  · apply hA
    · apply hS
      · rw [len_loScale]; simp
      · rw [len_loScale]; have := len_loMul_tight pOps pCtx (ZPoly.loAdd pOps [t2P3Q pOps pCtx, t2P3Q pOps pCtx] (yNumZ pOps pCtx)) [Q3.zero pOps, Q3.zero pOps, Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx)] (by simp); simp at this; omega
    · rw [len_loScale]; have := len_loMul_tight pOps pCtx (ZPoly.loMul pOps pCtx (ZPoly.loAdd pOps [t2P3Q pOps pCtx, t2P3Q pOps pCtx] (yNumZ pOps pCtx)) (ZPoly.loAdd pOps [t2P3Q pOps pCtx, t2P3Q pOps pCtx] (yNumZ pOps pCtx))) [Q3.zero pOps, t2P3Q pOps pCtx] (by simp); simp at this; omega
  · rw [len_loScale]; exact l3

theorem t2ChartWzZ_prem_zero :
    ZPoly.premHorner pOps pCtx (t2ChartWzZ pOps pCtx) = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) := by
  have ⟨l1, l2, _, _⟩ := len_wn_bounds
  have hp3 := hasPow10_t2P3Q; have hp3_2 : Q3.HasPow10 10 _ := hp3.qMul hp3; have hp3_3 : Q3.HasPow10 16 _ := hp3_2.qMul hp3
  have hwn : ZPoly.HasPow10List 6 _ := (ZPoly.HasPow10List.cons (hp3.mono (by omega)) (ZPoly.HasPow10List.cons (hp3.mono (by omega)) (ZPoly.HasPow10List.nil 5))).loAdd hasPow10_yNumZ
  have hwn2 : ZPoly.HasPow10List 17 _ := hpl_loMul hwn hwn l1
  have hwn3 : ZPoly.HasPow10List 30 _ := hpl_loMul hwn2 hwn l2
  have hdw : Q3.HasPow10 6 (t2DenWQ pOps pCtx) := (hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have he1 : Q3.HasPow10 6 (t2E1wQ pOps pCtx) := (hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have he2 : Q3.HasPow10 6 (t2E2wQ pOps pCtx) := (hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have he3 : Q3.HasPow10 6 (t2E3wQ pOps pCtx) := (hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have hpz1 : ZPoly.HasPow10List 4 [Q3.zero pOps, t2P3Q pOps pCtx] := ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons hp3 (ZPoly.HasPow10List.nil 4))
  have hpz2 : ZPoly.HasPow10List 10 [Q3.zero pOps, Q3.zero pOps, Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx)] :=
    ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons hp3_2 (ZPoly.HasPow10List.nil 10)))
  have hpz3 : ZPoly.HasPow10List 16 [Q3.zero pOps, Q3.zero pOps, Q3.zero pOps, Q3.qMul pOps pCtx (Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx)) (t2P3Q pOps pCtx)] :=
    ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons hp3_3 (ZPoly.HasPow10List.nil 16))))
  have hpow : ZPoly.HasPow10List 41 (t2ChartWzZ pOps pCtx) := by
    dsimp only [t2ChartWzZ]; simp only [bindQ3_p, bindList_p]
    have t0 := (ZPoly.HasPow10List.loScale hdw hpz3).mono (show 24 ≤ 38 by omega)
    have t1 := (ZPoly.HasPow10List.loScale he1 (hpl_loMul hwn hpz2 l1)).mono (show 29 ≤ 38 by omega)
    have t2 := (ZPoly.HasPow10List.loScale he2 (hpl_loMul hwn2 hpz1 l2)).mono (show 36 ≤ 38 by omega)
    exact (((t0.loSub t1).loAdd t2).loSub (ZPoly.HasPow10List.loScale he3 hwn3)).mono (by omega)
  exact premOne_poly_eq_zero _ _ (fun k => by
    have := mapList_t2ChartWzZ (ringOpsHom_evalZ k) pCtx; rwa [mapCtx_evalZ] at this)
    41 hpow 75 (by have := t2ChartWzZ_len_le; omega) t2_chartWz_check

lemma t2ChartWyZ_len_le : (t2ChartWyZ pOps pCtx).length ≤ 7 := by
  have ⟨l1, l2, l3, _⟩ := len_wn_bounds
  have ly1 := len_yNumZ; have ly2 := len_yn2_le; have ly3 := len_yn3_le
  have hyn2_ne : ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx) ≠ [] := by simp [ZPoly.loMul, ZPoly.loAdd, ZPoly.loScale, yNumZ]
  have hA : ∀ (a b : List (Q3 (Polynomial ℤ))), a.length ≤ 7 → b.length ≤ 7 → (ZPoly.loAdd pOps a b).length ≤ 7 :=
    fun a b ha hb => (len_loAdd_le pOps a b).trans (by omega)
  have hS : ∀ (a b : List (Q3 (Polynomial ℤ))), a.length ≤ 7 → b.length ≤ 7 → (ZPoly.loSub pOps a b).length ≤ 7 :=
    fun a b ha hb => (len_loSub_le pOps a b).trans (by omega)
  dsimp only [t2ChartWyZ]; simp only [bindQ3_p, bindList_p]
  apply hS
  · apply hA
    · apply hS
      · rw [len_loScale]; exact ly3
      · rw [len_loScale]; have := len_loMul_tight pOps pCtx (ZPoly.loAdd pOps [t2P3Q pOps pCtx, t2P3Q pOps pCtx] (yNumZ pOps pCtx)) (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)) hyn2_ne; omega
    · rw [len_loScale]; have := len_loMul_tight pOps pCtx (ZPoly.loMul pOps pCtx (ZPoly.loAdd pOps [t2P3Q pOps pCtx, t2P3Q pOps pCtx] (yNumZ pOps pCtx)) (ZPoly.loAdd pOps [t2P3Q pOps pCtx, t2P3Q pOps pCtx] (yNumZ pOps pCtx))) (yNumZ pOps pCtx) (by simp [yNumZ]); omega
  · rw [len_loScale]; exact l3

theorem t2ChartWyZ_prem_zero :
    ZPoly.premHorner pOps pCtx (t2ChartWyZ pOps pCtx) = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) := by
  have ⟨l1, l2, _, _⟩ := len_wn_bounds
  have hp3 := hasPow10_t2P3Q; have hyn := hasPow10_yNumZ; have hyn2 := hasPow10_yn2; have hyn3 := hasPow10_yn3
  have hwn : ZPoly.HasPow10List 6 _ := (ZPoly.HasPow10List.cons (hp3.mono (by omega)) (ZPoly.HasPow10List.cons (hp3.mono (by omega)) (ZPoly.HasPow10List.nil 5))).loAdd hyn
  have hwn2 : ZPoly.HasPow10List 17 _ := hpl_loMul hwn hwn l1
  have hwn3 : ZPoly.HasPow10List 30 _ := hpl_loMul hwn2 hwn l2
  have hdw : Q3.HasPow10 6 (t2DenWQ pOps pCtx) := (hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have he1 : Q3.HasPow10 6 (t2E1ywQ pOps pCtx) := (hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have he2 : Q3.HasPow10 6 (t2E2ywQ pOps pCtx) := (hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have he3 : Q3.HasPow10 6 (t2E3ywQ pOps pCtx) := (hasL1_mkQ3Deg4 _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide)
  have hpow : ZPoly.HasPow10List 41 (t2ChartWyZ pOps pCtx) := by
    dsimp only [t2ChartWyZ]; simp only [bindQ3_p, bindList_p]
    have t0 := (ZPoly.HasPow10List.loScale hdw hyn3).mono (show 35 ≤ 38 by omega)
    have t1 := (ZPoly.HasPow10List.loScale he1 (hpl_loMul hwn hyn2 l1)).mono (show 34 ≤ 38 by omega)
    have t2 := (ZPoly.HasPow10List.loScale he2 (hpl_loMul hwn2 hyn l2)).mono (show 37 ≤ 38 by omega)
    exact (((t0.loSub t1).loAdd t2).loSub (ZPoly.HasPow10List.loScale he3 hwn3)).mono (by omega)
  exact premOne_poly_eq_zero _ _ (fun k => by
    have := mapList_t2ChartWyZ (ringOpsHom_evalZ k) pCtx; rwa [mapCtx_evalZ] at this)
    41 hpow 75 (by have := t2ChartWyZ_len_le; omega) t2_chartWy_check

theorem diffTraceAll_eq_zero {R : Type u} [CommRing R] (y : R) :
    diffTraceAll (ringOps R) y = (Q3.zero (ringOps R), Q3.zero (ringOps R), Q3.zero (ringOps R)) := by
  have hpoly : diffTraceAll pOps Polynomial.X = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) := by
    have hden := hasPow10_t2DenQ; have he1 := hasPow10_t2E1zQ; have he2 := hasPow10_t2E2zQ; have he3 := hasPow10_t2E3zQ
    have hp3 := hasPow10_t2P3Q; have hyn := hasPow10_yNumZ; have hd2 : Q3.HasPow10 10 _ := hden.qMul hden
    have hdx : Q3.HasPow10 2 (qfDxQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
    have hdy : Q3.HasPow10 2 (qfDyQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
    have hnum : ZPoly.HasPow10List 9 (numDZ pOps pCtx) := by
      have hdx3 : Q3.HasPow10 4 (t2E3zDxQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
      have hdx2 : Q3.HasPow10 4 (t2E2zDxQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
      have hdx1 : Q3.HasPow10 4 (t2E1zDxQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
      have hdx0 : Q3.HasPow10 4 (t2DenDxQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
      have hdy3 : Q3.HasPow10 4 (t2E3zDyQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
      have hdy2 : Q3.HasPow10 4 (t2E2zDyQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
      have hdy1 : Q3.HasPow10 4 (t2E1zDyQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
      have hdy0 : Q3.HasPow10 4 (t2DenDyQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
      dsimp only [numDZ]
      have hx : ZPoly.HasPow10List 4 [Q3.qNeg pOps (t2E3zDxQ pOps pCtx), t2E2zDxQ pOps pCtx, Q3.qNeg pOps (t2E1zDxQ pOps pCtx), t2DenDxQ pOps pCtx] :=
        ZPoly.HasPow10List.cons hdx3.qNeg (ZPoly.HasPow10List.cons hdx2 (ZPoly.HasPow10List.cons hdx1.qNeg (ZPoly.HasPow10List.cons hdx0 (ZPoly.HasPow10List.nil 4))))
      have hy_ : ZPoly.HasPow10List 4 [Q3.qNeg pOps (t2E3zDyQ pOps pCtx), t2E2zDyQ pOps pCtx, Q3.qNeg pOps (t2E1zDyQ pOps pCtx), t2DenDyQ pOps pCtx] :=
        ZPoly.HasPow10List.cons hdy3.qNeg (ZPoly.HasPow10List.cons hdy2 (ZPoly.HasPow10List.cons hdy1.qNeg (ZPoly.HasPow10List.cons hdy0 (ZPoly.HasPow10List.nil 4))))
      exact (ZPoly.HasPow10List.loScale hdx hy_).loSub (ZPoly.HasPow10List.loScale hdy hx)
    have hnum_len : (numDZ pOps pCtx).length ≤ 4 := by
      dsimp only [numDZ]; exact (len_loSub_le pOps _ _).trans (by simp [len_loScale])
    have hnd := hpl_premHorner hnum hnum_len
    have hqy_p : ZPoly.HasPow10List 20 (qyAtQZ pOps pCtx) := by
      dsimp only [qyAtQZ]; simp only [bindQ3_p, bindList_p]
      have hp3_2 : Q3.HasPow10 10 _ := hp3.qMul hp3; have hyn2 := hasPow10_yn2
      have t0 := (ZPoly.HasPow10List.loScale (hp3.qScale (-2) (by decide : (-2 : ℤ).natAbs ≤ 10 ^ 1)) hyn).mono (show 12 ≤ 16 by omega)
      have t1 := ZPoly.HasPow10List.loScaleInt 3 (by decide : (3 : ℤ).natAbs ≤ 10 ^ 1) hyn2
      have t2 := (ZPoly.HasPow10List.loScale (hp3_2.qScale 2 (by decide : (2 : ℤ).natAbs ≤ 10 ^ 1)) (hasPow10_zVar _ (Or.inr (Or.inl rfl)))).mono (show 13 ≤ 16 by omega)
      have t3 := (ZPoly.HasPow10List.loScale (hp3.qScale 2 (by decide : (2 : ℤ).natAbs ≤ 10 ^ 1))
        (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) hyn))).mono (show 12 ≤ 16 by omega)
      have t4 := (ZPoly.HasPow10List.loScale (hp3_2.qScale (-3) (by decide : (-3 : ℤ).natAbs ≤ 10 ^ 1)) (hasPow10_zVar _ (Or.inr (Or.inr (Or.inl rfl))))).mono (show 13 ≤ 16 by omega)
      exact (t0.loAdd (t1.loAdd (t2.loAdd (t3.loAdd t4)))).mono (by omega)
    have hqy_len : (qyAtQZ pOps pCtx).length ≤ 5 := by
      have l1 := len_yNumZ; have l2 := len_yn2_le
      have l2s := len_loScaleInt_le pOps 3 (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx))
      have hA : ∀ (a b : List (Q3 (Polynomial ℤ))), a.length ≤ 5 → b.length ≤ 5 → (ZPoly.loAdd pOps a b).length ≤ 5 :=
        fun a b ha hb => (len_loAdd_le pOps a b).trans (by omega)
      dsimp only [qyAtQZ]; simp only [bindQ3_p, bindList_p]
      apply hA; · simp only [len_loScale]; omega
      apply hA; · omega
      apply hA; · simp only [len_loScale, zVarZ2, List.length_cons, List.length_nil]; omega
      apply hA; · simp only [len_loScale, List.length_cons]; omega
      simp only [len_loScale, zVarZ3, List.length_cons, List.length_nil]; omega
    have hqyR := hpl_premHorner hqy_p hqy_len
    have hqyR1 : Q3.HasPow10 32 (ZPoly.premHorner pOps pCtx (qyAtQZ pOps pCtx)).1 := hqyR.1
    have hqyR2 : Q3.HasPow10 32 (ZPoly.premHorner pOps pCtx (qyAtQZ pOps pCtx)).2.1 := hqyR.2.1
    have hqyR3 : Q3.HasPow10 32 (ZPoly.premHorner pOps pCtx (qyAtQZ pOps pCtx)).2.2 := hqyR.2.2
    have hmz : ∀ {e : ℕ} {v : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)},
        Q3.HasPow10 e v.1 → Q3.HasPow10 e v.2.1 → Q3.HasPow10 e v.2.2 →
        let w := mulZScale pOps pCtx (t2DenQ pOps pCtx) (t2E1zQ pOps pCtx) (t2E2zQ pOps pCtx) (t2E3zQ pOps pCtx) v
        Q3.HasPow10 (e + 7) w.1 ∧ Q3.HasPow10 (e + 7) w.2.1 ∧ Q3.HasPow10 (e + 7) w.2.2 := fun h0 h1 h2 =>
      ⟨(h2.qMul he3).mono (by omega), ((hden.qMul h0).qSub (h2.qMul he2)).mono (by omega), ((hden.qMul h1).qAdd (h2.qMul he1)).mono (by omega)⟩
    have hdet2 : ∀ {e : ℕ} {a b c d : Q3 (Polynomial ℤ)}, Q3.HasPow10 e a → Q3.HasPow10 e b → Q3.HasPow10 e c → Q3.HasPow10 e d →
        Q3.HasPow10 (2 * e + 3) (qDet2 pOps pCtx a b c d) := fun ha hb hc hd => ((ha.qMul hd).qSub (hb.qMul hc)).mono (by omega)
    have hinv : let t := qyInvTuple pOps pCtx; Q3.HasPow10 95 t.1.1 ∧ Q3.HasPow10 95 t.1.2.1 ∧ Q3.HasPow10 95 t.1.2.2 ∧ Q3.HasPow10 145 t.2 := by
      dsimp only [qyInvTuple]; simp only [bindQ3_p, bindTriple_p]
      have hc0_0 := (hd2.qMul hqyR1).mono (show 44 ≤ 46 by omega); have hc0_1 := (hd2.qMul hqyR2).mono (show 44 ≤ 46 by omega); have hc0_2 := (hd2.qMul hqyR3).mono (show 44 ≤ 46 by omega)
      have hqz1 := hmz hqyR1 hqyR2 hqyR3
      have hc1_0 := (hden.qMul hqz1.1).mono (show 45 ≤ 46 by omega); have hc1_1 := (hden.qMul hqz1.2.1).mono (show 45 ≤ 46 by omega); have hc1_2 := (hden.qMul hqz1.2.2).mono (show 45 ≤ 46 by omega)
      have hc2 := hmz hqz1.1 hqz1.2.1 hqz1.2.2
      have hv0 := hdet2 hc1_1 hc2.2.1 hc1_2 hc2.2.2; have hv1 := (hdet2 hc0_1 hc2.2.1 hc0_2 hc2.2.2).qNeg; have hv2 := hdet2 hc0_1 hc1_1 hc0_2 hc1_2
      exact ⟨hv0, hv1, hv2, (((hc0_0.qMul hv0).qAdd (hc1_0.qMul hv1)).qAdd (hc2.1.qMul hv2)).mono (by omega)⟩
    have hdt : let t := diffTraceAll pOps Polynomial.X; Q3.HasPow10 180 t.1 ∧ Q3.HasPow10 180 t.2.1 ∧ Q3.HasPow10 180 t.2.2 := by
      dsimp only [diffTraceAll]; simp only [bindCtx_p, bindQ3_p, bindList_p, bindTriple_p]
      rcases hinv_eq : qyInvTuple pOps pCtx with ⟨⟨v0, v1, v2⟩, det⟩; simp only [hinv_eq] at hinv; rcases hinv with ⟨hv0, hv1, hv2, hdet⟩
      set ndL := [(ZPoly.premHorner pOps pCtx (numDZ pOps pCtx)).1, (ZPoly.premHorner pOps pCtx (numDZ pOps pCtx)).2.1, (ZPoly.premHorner pOps pCtx (numDZ pOps pCtx)).2.2]
      have hndL : ZPoly.HasPow10List 15 ndL := ZPoly.HasPow10List.cons hnd.1
        (ZPoly.HasPow10List.cons hnd.2.1 (ZPoly.HasPow10List.cons hnd.2.2 (ZPoly.HasPow10List.nil 15)))
      have hinvL : ZPoly.HasPow10List 95 [v0, v1, v2] := ZPoly.HasPow10List.cons hv0 (ZPoly.HasPow10List.cons hv1 (ZPoly.HasPow10List.cons hv2 (ZPoly.HasPow10List.nil 95)))
      have hlm0 : (ZPoly.loMul pOps pCtx (ZPoly.loScale pOps pCtx (t2P3Q pOps pCtx) ndL) [v0, v1, v2]).length ≤ 5 :=
        (len_loMul_tight pOps pCtx _ _ (by simp)).trans (by rw [len_loScale]; simp [ndL])
      have hpr0 := hpl_premHorner (hpl_loMul (n := 3) (ZPoly.HasPow10List.loScale hp3 hndL) hinvL (by rw [len_loScale]; simp [ndL])) hlm0
      have hlm1a : (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) ndL).length ≤ 5 :=
        (len_loMul_tight pOps pCtx _ _ (by simp [ndL])).trans (by rw [len_yNumZ]; simp [ndL])
      have ht1 := hpl_premHorner (hpl_loMul (n := 3) hyn hndL (by rw [len_yNumZ])) hlm1a
      set t1L := [(ZPoly.premHorner pOps pCtx (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) ndL)).1,
                  (ZPoly.premHorner pOps pCtx (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) ndL)).2.1,
                  (ZPoly.premHorner pOps pCtx (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) ndL)).2.2]
      have ht1L : ZPoly.HasPow10List 37 t1L := ZPoly.HasPow10List.cons ht1.1
        (ZPoly.HasPow10List.cons ht1.2.1 (ZPoly.HasPow10List.cons ht1.2.2 (ZPoly.HasPow10List.nil 37)))
      have hlm1b : (ZPoly.loMul pOps pCtx t1L [v0, v1, v2]).length ≤ 5 := (len_loMul_tight pOps pCtx _ _ (by simp)).trans (by simp [t1L])
      have hpr1 := hpl_premHorner (hpl_loMul (n := 3) ht1L hinvL (by simp [t1L])) hlm1b
      have htarg1 : Q3.HasPow10 3 _ := ((Q3.HasPow10.varX.qSub (Q3.HasPow10.varY.qScale 2 (by decide : (2 : ℤ).natAbs ≤ 10 ^ 1))).qSub Q3.HasPow10.one).mono (by omega)
      have hlm2a : (ZPoly.loMul pOps pCtx [Q3.zero pOps, t2P3Q pOps pCtx] ndL).length ≤ 4 := (len_loMul_tight pOps pCtx _ _ (by simp [ndL])).trans (by simp [ndL])
      have ht2 := hpl_premHorner (hpl_loMul (n := 2) (ZPoly.HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ZPoly.HasPow10List.cons hp3 (ZPoly.HasPow10List.nil 4))) hndL (by simp)) hlm2a
      set t2L := [(ZPoly.premHorner pOps pCtx (ZPoly.loMul pOps pCtx [Q3.zero pOps, t2P3Q pOps pCtx] ndL)).1,
                  (ZPoly.premHorner pOps pCtx (ZPoly.loMul pOps pCtx [Q3.zero pOps, t2P3Q pOps pCtx] ndL)).2.1,
                  (ZPoly.premHorner pOps pCtx (ZPoly.loMul pOps pCtx [Q3.zero pOps, t2P3Q pOps pCtx] ndL)).2.2]
      have ht2L : ZPoly.HasPow10List 29 t2L := ZPoly.HasPow10List.cons ht2.1
        (ZPoly.HasPow10List.cons ht2.2.1 (ZPoly.HasPow10List.cons ht2.2.2 (ZPoly.HasPow10List.nil 29)))
      have hlm2b : (ZPoly.loMul pOps pCtx t2L [v0, v1, v2]).length ≤ 5 := (len_loMul_tight pOps pCtx _ _ (by simp)).trans (by simp [t2L])
      have hpr2 := hpl_premHorner (hpl_loMul (n := 3) ht2L hinvL (by simp [t2L])) hlm2b
      exact ⟨((hp3.qMul hpr0.2.2).qAdd hdet.qNeg).mono (by omega),
             ((hp3.qMul hpr1.2.2).qAdd ((hd2.qMul hdet).qMul htarg1)).mono (by omega),
             ((hp3.qMul hpr2.2.2).qAdd ((hden.qMul hdet).qMul Q3.HasPow10.varY.qNeg)).mono (by omega)⟩
    have hchk := t2_diff_trace_all_check; simp only [isZeroTripleZ, Bool.and_eq_true] at hchk
    have hev : ∀ k : ℤ, let r := diffTraceAll pOps Polynomial.X
        (Q3.map (Polynomial.evalRingHom k) r.1, Q3.map (Polynomial.evalRingHom k) r.2.1, Q3.map (Polynomial.evalRingHom k) r.2.2) = diffTraceAll zOps k :=
      fun k => by have := map_diffTraceAll (ringOpsHom_evalZ k) Polynomial.X; simpa using this
    exact Prod.ext (Q3.poly_eq_zero_of_kronecker _ (fun k => (diffTraceAll zOps k).1) (fun k => congrArg Prod.fst (hev k)) 180 hdt.1 hchk.1.1)
      (Prod.ext (Q3.poly_eq_zero_of_kronecker _ (fun k => (diffTraceAll zOps k).2.1) (fun k => congrArg (fun t => t.2.1) (hev k)) 180 hdt.2.1 hchk.1.2)
                (Q3.poly_eq_zero_of_kronecker _ (fun k => (diffTraceAll zOps k).2.2) (fun k => congrArg (fun t => t.2.2) (hev k)) 180 hdt.2.2 hchk.2))
  let φ := Polynomial.eval₂RingHom (Int.castRingHom R) y; have hφ := ringOpsHom_of_ringHom φ
  have hm := map_diffTraceAll hφ Polynomial.X; dsimp only at hm
  rw [hpoly, Q3.map_zero hφ, show φ Polynomial.X = y by simp [φ]] at hm; exact hm.symm

private lemma hasPow10_eval22Q (x5 x6 : Q3 (Polynomial ℤ)) (hx5 : Q3.HasPow10 4 x5) (hx6 : Q3.HasPow10 4 x6)
    (y1 y2 y3 y4 y5 y6 : Polynomial ℤ)
    (hy : Q3.polyL1 y1 ≤ 1 ∧ Q3.polyL1 y2 ≤ 1 ∧ Q3.polyL1 y3 ≤ 1 ∧ Q3.polyL1 y4 ≤ 1 ∧ Q3.polyL1 y5 ≤ 1 ∧ Q3.polyL1 y6 ≤ 1)
    (c00 c01 c02 c03 c04 c05 c06 c10 c11 c12 c13 c14 c15 c20 c21 c22 c23 c24 c33 c42 c51 c60 : ℤ)
    (hc : c00.natAbs ≤ 10 ^ 9 ∧ c01.natAbs ≤ 10 ^ 9 ∧ c02.natAbs ≤ 10 ^ 9 ∧ c03.natAbs ≤ 10 ^ 9 ∧
          c04.natAbs ≤ 10 ^ 9 ∧ c05.natAbs ≤ 10 ^ 9 ∧ c06.natAbs ≤ 10 ^ 9 ∧ c10.natAbs ≤ 10 ^ 9 ∧
          c11.natAbs ≤ 10 ^ 9 ∧ c12.natAbs ≤ 10 ^ 9 ∧ c13.natAbs ≤ 10 ^ 9 ∧ c14.natAbs ≤ 10 ^ 9 ∧
          c15.natAbs ≤ 10 ^ 9 ∧ c20.natAbs ≤ 10 ^ 9 ∧ c21.natAbs ≤ 10 ^ 9 ∧ c22.natAbs ≤ 10 ^ 9 ∧
          c23.natAbs ≤ 10 ^ 9 ∧ c24.natAbs ≤ 10 ^ 9 ∧ c33.natAbs ≤ 10 ^ 9 ∧ c42.natAbs ≤ 10 ^ 9 ∧
          c51.natAbs ≤ 10 ^ 9 ∧ c60.natAbs ≤ 10 ^ 9) :
    Q3.HasPow10 19 (eval22Q pOps pCtx x5 x6 y1 y2 y3 y4 y5 y6
      c00 c01 c02 c03 c04 c05 c06 c10 c11 c12 c13 c14 c15 c20 c21 c22 c23 c24 c33 c42 c51 c60) := by
  have hy0 : ∀ (p : Polynomial ℤ), Q3.polyL1 p ≤ 1 → Q3.HasPow10 0 ⟨p, pOps.zero, pOps.zero⟩ :=
    fun p hp => ⟨hp, by simp [pOps, ringOps, Q3.polyL1_zero], by simp [pOps, ringOps, Q3.polyL1_zero]⟩
  have hi : ∀ (k : ℤ), k.natAbs ≤ 10 ^ 9 → Q3.HasPow10 9 (Q3.ofInt pOps k) := fun k hk => Q3.HasL1.mono hk (Q3.HasL1.ofInt k)
  have hx3 : Q3.HasPow10 1 ⟨pCtx.c0_3, pCtx.c1_3, pCtx.c2_3⟩ := ⟨Q3.ctxX_L1_c03.trans (by decide), Q3.ctxX_L1_c13.trans (by decide), Q3.ctxX_L1_c23.trans (by decide)⟩
  have hx4 : Q3.HasPow10 2 ⟨pCtx.c0_4, pCtx.c1_4, pCtx.c2_4⟩ := ⟨Q3.ctxX_L1_c04.trans (by decide), Q3.ctxX_L1_c14.trans (by decide), Q3.ctxX_L1_c24.trans (by decide)⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩
  rcases hc with ⟨h00, h01, h02, h03, h04, h05, h06, h10, h11, h12, h13, h14, h15, h20, h21, h22, h23, h24, h33, h42, h51, h60⟩
  dsimp only [eval22Q]
  have hs0 : Q3.HasPow10 12 _ := ((((hi c00 h00).qAdd ((hy0 _ hy1).qScale c01 h01)).qAdd (((hy0 _ hy2).qScale c02 h02).qAdd ((hy0 _ hy3).qScale c03 h03))).qAdd
    (((hy0 _ hy4).qScale c04 h04).qAdd (((hy0 _ hy5).qScale c05 h05).qAdd ((hy0 _ hy6).qScale c06 h06)))).mono (by omega)
  have hs1 : Q3.HasPow10 14 _ := (Q3.HasPow10.varX.qMul (((((hi c10 h10).qAdd ((hy0 _ hy1).qScale c11 h11)).qAdd (((hy0 _ hy2).qScale c12 h12).qAdd ((hy0 _ hy3).qScale c13 h13))).qAdd
    (((hy0 _ hy4).qScale c14 h14).qAdd ((hy0 _ hy5).qScale c15 h15))).mono (by omega : max (max (max 9 9 + 1) (max 9 9 + 1) + 1) (max 9 9 + 1) + 1 ≤ 12))).mono (by omega)
  have hs2 : Q3.HasPow10 14 _ := (Q3.HasPow10.varX2.qMul ((((hi c20 h20).qAdd ((hy0 _ hy1).qScale c21 h21)).qAdd (((hy0 _ hy2).qScale c22 h22).qAdd (((hy0 _ hy3).qScale c23 h23).qAdd ((hy0 _ hy4).qScale c24 h24)))).mono (by omega : max (max 9 9 + 1) (max 9 (max 9 9 + 1) + 1) + 1 ≤ 12))).mono (by omega)
  have hs3 : Q3.HasPow10 17 _ := ((((hx3.qMul (hy0 _ hy3)).qScale c33 h33).qAdd ((hx4.qMul (hy0 _ hy2)).qScale c42 h42)).qAdd
    (((hx5.qMul (hy0 _ hy1)).qScale c51 h51).qAdd (hx6.qScale c60 h60))).mono (by omega)
  exact ((hs0.qAdd hs1).qAdd (hs2.qAdd hs3)).mono (by omega)

private lemma len_loMulInt_tight {S : Type u} (ops : RingOps S) (zs : List ℤ) (p : List (Q3 S)) (hp : p ≠ []) :
    (ZPoly.loMulInt ops zs p).length ≤ zs.length + p.length - 1 := by
  induction zs with
  | nil => simp [ZPoly.loMulInt]
  | cons k ks ih =>
    simp only [ZPoly.loMulInt]
    have h1 := len_loAdd_le ops (ZPoly.loScaleInt ops k p) (Q3.zero ops :: ZPoly.loMulInt ops ks p)
    have h2 := len_loScaleInt_le ops k p
    cases ks with
    | nil => simp only [ZPoly.loMulInt, List.length_nil, List.length_cons] at h1 ⊢; have := List.length_pos_of_ne_nil hp; omega
    | cons k2 ks2 => simp only [List.length_cons] at h1 ih ⊢; omega

theorem f1NormResidual_eq_zero {R : Type u} [CommRing R] (y : R) :
    f1NormResidual (ringOps R) y = Q3.zero (ringOps R) := by
  have hpoly : f1NormResidual pOps Polynomial.X = Q3.zero pOps := by
    have hden := hasPow10_t2DenQ; have he1 := hasPow10_t2E1zQ; have he2 := hasPow10_t2E2zQ; have he3 := hasPow10_t2E3zQ
    have hp3 := hasPow10_t2P3Q; have hyn := hasPow10_yNumZ; have hd2 : Q3.HasPow10 10 _ := hden.qMul hden
    have hp3_2 : Q3.HasPow10 10 _ := hp3.qMul hp3; have hp3_yn : ZPoly.HasPow10List 11 _ := ZPoly.HasPow10List.loScale hp3 hyn
    have hyn2 := hasPow10_yn2
    have hyn2_ne : ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx) ≠ [] := by simp [ZPoly.loMul, ZPoly.loAdd, ZPoly.loScale, yNumZ]
    have hkMul : ∀ {e1 e2 : ℕ} {a b : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)},
        Q3.HasPow10 e1 a.1 → Q3.HasPow10 e1 a.2 → Q3.HasPow10 e2 b.1 → Q3.HasPow10 e2 b.2 →
        let r := kMul pOps pCtx a b; Q3.HasPow10 (e1 + e2 + 4) r.1 ∧ Q3.HasPow10 (e1 + e2 + 4) r.2 := by
      intro e1 e2 a b ha1 ha2 hb1 hb2; dsimp only [kMul]; simp only [bindQ3_p]; have hbb := ha2.qMul hb2
      exact ⟨((ha1.qMul hb1).qAdd (hbb.qScale 3 (by decide : (3 : ℤ).natAbs ≤ 10 ^ 1))).mono (by omega),
             (((ha1.qMul hb2).qAdd (ha2.qMul hb1)).qAdd hbb).mono (by omega)⟩
    have hbuild : ∀ (r0 r1 r2 : List ℤ), (∀ k ∈ r0, k.natAbs ≤ 10 ^ 9) → (∀ k ∈ r1, k.natAbs ≤ 10 ^ 9) → (∀ k ∈ r2, k.natAbs ≤ 10 ^ 9) →
        r0.length ≤ 11 → r1.length ≤ 10 → r2.length ≤ 9 →
        ZPoly.HasPow10List 35 (buildF1PartFromPowers pOps (Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx))
          (ZPoly.loScale pOps pCtx (t2P3Q pOps pCtx) (yNumZ pOps pCtx)) (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)) r0 r1 r2) ∧
        (buildF1PartFromPowers pOps (Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx))
          (ZPoly.loScale pOps pCtx (t2P3Q pOps pCtx) (yNumZ pOps pCtx)) (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)) r0 r1 r2).length ≤ 13 := by
      intro r0 r1 r2 hr0 hr1 hr2 hl0 hl1 hl2; dsimp only [buildF1PartFromPowers]
      constructor
      · have h0 : ZPoly.HasPow10List 19 (r0.map (fun k => Q3.qScale pOps k (Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx)))) :=
          fun x hx => by rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact hp3_2.qScale k (hr0 k hk)
        have h1 := hpl_loMulInt hr1 hp3_yn hl1
        have h2 := hpl_loMulInt hr2 hyn2 hl2
        exact ((h0.loAdd h1).loAdd h2).mono (by omega)
      · have s1 := len_loAdd_le pOps (ZPoly.loAdd pOps (r0.map (fun k => Q3.qScale pOps k (Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx)))) (ZPoly.loMulInt pOps r1 (ZPoly.loScale pOps pCtx (t2P3Q pOps pCtx) (yNumZ pOps pCtx)))) (ZPoly.loMulInt pOps r2 (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)))
        have s2 := len_loAdd_le pOps (r0.map (fun k => Q3.qScale pOps k (Q3.qMul pOps pCtx (t2P3Q pOps pCtx) (t2P3Q pOps pCtx)))) (ZPoly.loMulInt pOps r1 (ZPoly.loScale pOps pCtx (t2P3Q pOps pCtx) (yNumZ pOps pCtx)))
        have s3 := len_loMulInt_le pOps r1 (ZPoly.loScale pOps pCtx (t2P3Q pOps pCtx) (yNumZ pOps pCtx))
        have s4 := len_loMulInt_tight pOps r2 (ZPoly.loMul pOps pCtx (yNumZ pOps pCtx) (yNumZ pOps pCtx)) hyn2_ne
        have ly1 : (ZPoly.loScale pOps pCtx (t2P3Q pOps pCtx) (yNumZ pOps pCtx)).length = 3 := by rw [len_loScale, len_yNumZ]
        have ly2 := len_yn2_le
        rw [List.length_map] at s2; omega
    have hA := hbuild f1RedYCoeffsA0 f1RedYCoeffsA1 f1RedYCoeffsA2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hB := hbuild f1RedYCoeffsB0 f1RedYCoeffsB1 f1RedYCoeffsB2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hnF : let r := f1NormQ pOps pCtx; Q3.HasPow10 338 r.1 ∧ Q3.HasPow10 338 r.2 := by
      dsimp only [f1NormQ]; simp only [bindQ3_p, bindList_p, bindPair_p, bindKTriple_p]
      have hra := hpl_premHornerAux hA.1 hA.2; have hrb := hpl_premHornerAux hB.1 hB.2
      rcases ha_eq : ZPoly.premHornerAux pOps pCtx _ _ _ _ _ with ⟨ra0, ra1, ra2, rad⟩
      rcases hb_eq : ZPoly.premHornerAux pOps pCtx _ _ _ _ _ with ⟨rb0, rb1, rb2, rbd⟩
      simp only [ha_eq] at hra; simp only [hb_eq] at hrb
      let f0 : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ) := (ra0, rb0)
      let f1 : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ) := (ra1, rb1)
      let f2 : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ) := (ra2, rb2)
      have hf0 : Q3.HasPow10 95 f0.1 ∧ Q3.HasPow10 95 f0.2 := ⟨hra.1, hrb.1⟩
      have hf1 : Q3.HasPow10 95 f1.1 ∧ Q3.HasPow10 95 f1.2 := ⟨hra.2.1, hrb.2.1⟩
      have hf2 : Q3.HasPow10 95 f2.1 ∧ Q3.HasPow10 95 f2.2 := ⟨hra.2.2.1, hrb.2.2.1⟩
      have hmq : ∀ {e1 e2 : ℕ} {s : Q3 (Polynomial ℤ)} {v : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)},
          Q3.HasPow10 e1 s → Q3.HasPow10 e2 v.1 → Q3.HasPow10 e2 v.2 →
          Q3.HasPow10 (e1 + e2 + 2) (kMulQ pOps pCtx s v).1 ∧ Q3.HasPow10 (e1 + e2 + 2) (kMulQ pOps pCtx s v).2 :=
        fun hs hv1 hv2 => ⟨hs.qMul hv1, hs.qMul hv2⟩
      have hkmz : ∀ {e : ℕ} {v0 v1 v2 : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)},
          Q3.HasPow10 e v0.1 → Q3.HasPow10 e v0.2 → Q3.HasPow10 e v1.1 → Q3.HasPow10 e v1.2 → Q3.HasPow10 e v2.1 → Q3.HasPow10 e v2.2 →
          Q3.HasPow10 (e + 7) (kMulQ pOps pCtx (t2E3zQ pOps pCtx) v2).1 ∧ Q3.HasPow10 (e + 7) (kMulQ pOps pCtx (t2E3zQ pOps pCtx) v2).2 ∧
          Q3.HasPow10 (e + 7) (kSub pOps (kMulQ pOps pCtx (t2DenQ pOps pCtx) v0) (kMulQ pOps pCtx (t2E2zQ pOps pCtx) v2)).1 ∧
          Q3.HasPow10 (e + 7) (kSub pOps (kMulQ pOps pCtx (t2DenQ pOps pCtx) v0) (kMulQ pOps pCtx (t2E2zQ pOps pCtx) v2)).2 ∧
          Q3.HasPow10 (e + 7) (kAdd pOps (kMulQ pOps pCtx (t2DenQ pOps pCtx) v1) (kMulQ pOps pCtx (t2E1zQ pOps pCtx) v2)).1 ∧
          Q3.HasPow10 (e + 7) (kAdd pOps (kMulQ pOps pCtx (t2DenQ pOps pCtx) v1) (kMulQ pOps pCtx (t2E1zQ pOps pCtx) v2)).2 :=
        fun a0 b0 a1 b1 a2 b2 => ⟨(he3.qMul a2).mono (by omega), (he3.qMul b2).mono (by omega),
          ((hden.qMul a0).qSub (he2.qMul a2)).mono (by omega), ((hden.qMul b0).qSub (he2.qMul b2)).mono (by omega),
          ((hden.qMul a1).qAdd (he1.qMul a2)).mono (by omega), ((hden.qMul b1).qAdd (he1.qMul b2)).mono (by omega)⟩
      have hkd2 : ∀ {e : ℕ} {a b c d : Q3 (Polynomial ℤ) × Q3 (Polynomial ℤ)},
          Q3.HasPow10 e a.1 → Q3.HasPow10 e a.2 → Q3.HasPow10 e b.1 → Q3.HasPow10 e b.2 →
          Q3.HasPow10 e c.1 → Q3.HasPow10 e c.2 → Q3.HasPow10 e d.1 → Q3.HasPow10 e d.2 →
          Q3.HasPow10 (2 * e + 5) (kDet2 pOps pCtx a b c d).1 ∧ Q3.HasPow10 (2 * e + 5) (kDet2 pOps pCtx a b c d).2 :=
        fun ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 => have h1 := hkMul ha1 ha2 hd1 hd2; have h2 := hkMul hb1 hb2 hc1 hc2
          ⟨(h1.1.qSub h2.1).mono (by omega), (h1.2.qSub h2.2).mono (by omega)⟩
      have hc00 := hmq hd2 hf0.1 hf0.2; have hc01 := hmq hd2 hf1.1 hf1.2; have hc02 := hmq hd2 hf2.1 hf2.2
      have hz1 := hkmz hf0.1 hf0.2 hf1.1 hf1.2 hf2.1 hf2.2
      have hc10 := hmq hden hz1.1 hz1.2.1; have hc11 := hmq hden hz1.2.2.1 hz1.2.2.2.1; have hc12 := hmq hden hz1.2.2.2.2.1 hz1.2.2.2.2.2
      have hc2 := hkmz hz1.1 hz1.2.1 hz1.2.2.1 hz1.2.2.2.1 hz1.2.2.2.2.1 hz1.2.2.2.2.2
      have hd0 := hkd2 (hc11.1.mono (show 108 ≤ 109 by decide)) (hc11.2.mono (show 108 ≤ 109 by decide)) hc2.2.2.1 hc2.2.2.2.1
        (hc12.1.mono (show 108 ≤ 109 by decide)) (hc12.2.mono (show 108 ≤ 109 by decide)) hc2.2.2.2.2.1 hc2.2.2.2.2.2
      have hd1 := hkd2 hc2.2.2.1 hc2.2.2.2.1 (hc01.1.mono (show 107 ≤ 109 by decide)) (hc01.2.mono (show 107 ≤ 109 by decide))
        hc2.2.2.2.2.1 hc2.2.2.2.2.2 (hc02.1.mono (show 107 ≤ 109 by decide)) (hc02.2.mono (show 107 ≤ 109 by decide))
      have hd2_ := hkd2 (hc01.1.mono (show 107 ≤ 109 by decide)) (hc01.2.mono (show 107 ≤ 109 by decide))
        (hc11.1.mono (show 108 ≤ 109 by decide)) (hc11.2.mono (show 108 ≤ 109 by decide))
        (hc02.1.mono (show 107 ≤ 109 by decide)) (hc02.2.mono (show 107 ≤ 109 by decide))
        (hc12.1.mono (show 108 ≤ 109 by decide)) (hc12.2.mono (show 108 ≤ 109 by decide))
      have ht0 := hkMul (hc00.1.mono (show 107 ≤ 109 by decide)) (hc00.2.mono (show 107 ≤ 109 by decide)) hd0.1 hd0.2
      have ht1 := hkMul (hc10.1.mono (show 108 ≤ 109 by decide)) (hc10.2.mono (show 108 ≤ 109 by decide)) hd1.1 hd1.2
      have ht2 := hkMul hc2.1 hc2.2.1 hd2_.1 hd2_.2
      exact ⟨((ht0.1.qAdd ht1.1).qAdd ht2.1).mono (by omega), ((ht0.2.qAdd ht1.2).qAdd ht2.2).mono (by omega)⟩
    have hfP : let r := f1AtPQ pOps pCtx; Q3.HasPow10 19 r.1 ∧ Q3.HasPow10 19 r.2 := by
      have hx4 : Q3.HasPow10 2 ⟨pCtx.c0_4, pCtx.c1_4, pCtx.c2_4⟩ := ⟨Q3.ctxX_L1_c04.trans (by decide), Q3.ctxX_L1_c14.trans (by decide), Q3.ctxX_L1_c24.trans (by decide)⟩
      have hy5 : Q3.polyL1 (((Polynomial.X * Polynomial.X) * (Polynomial.X * Polynomial.X)) * Polynomial.X) ≤ 1 :=
        (Q3.polyL1_mul_le _ _).trans (by rw [Q3.polyL1_X]; have := polyL1_X4; omega)
      have hy6 : Q3.polyL1 ((Polynomial.X * Polynomial.X * Polynomial.X) * (Polynomial.X * Polynomial.X * Polynomial.X)) ≤ 1 :=
        (Q3.polyL1_mul_le _ _).trans (Nat.mul_le_mul polyL1_X3 polyL1_X3)
      have hyAll : Q3.polyL1 pCtx.y ≤ 1 ∧ Q3.polyL1 (pOps.mul pCtx.y pCtx.y) ≤ 1 ∧ Q3.polyL1 (pOps.mul (pOps.mul pCtx.y pCtx.y) pCtx.y) ≤ 1 ∧
          Q3.polyL1 (pOps.mul (pOps.mul pCtx.y pCtx.y) (pOps.mul pCtx.y pCtx.y)) ≤ 1 ∧
          Q3.polyL1 (pOps.mul (pOps.mul (pOps.mul pCtx.y pCtx.y) (pOps.mul pCtx.y pCtx.y)) pCtx.y) ≤ 1 ∧
          Q3.polyL1 (pOps.mul (pOps.mul (pOps.mul pCtx.y pCtx.y) pCtx.y) (pOps.mul (pOps.mul pCtx.y pCtx.y) pCtx.y)) ≤ 1 :=
        ⟨by show Q3.polyL1 Polynomial.X ≤ 1; simp [Q3.polyL1_X], polyL1_X2, polyL1_X3, polyL1_X4, hy5, hy6⟩
      dsimp only [f1AtPQ]; simp only [bindQ3_p, bind_p]
      exact ⟨hasPow10_eval22Q _ _ (hx4.qMul Q3.HasPow10.varX) (hx4.qMul Q3.HasPow10.varX2) _ _ _ _ _ _ hyAll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide),
             hasPow10_eval22Q _ _ (hx4.qMul Q3.HasPow10.varX) (hx4.qMul Q3.HasPow10.varX2) _ _ _ _ _ _ hyAll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)⟩
    have hres : Q3.HasPow10 415 (f1NormResidual pOps Polynomial.X) := by
      dsimp only [f1NormResidual]; simp only [bindCtx_p, bindPair_p]
      have hfP2 := hkMul hfP.1 hfP.2 hfP.1 hfP.2; have hfP3 := hkMul hfP2.1 hfP2.2 hfP.1 hfP.2
      have hprod := hkMul hnF.1 hnF.2 hfP3.1 hfP3.2
      exact ((hprod.1.qScale 360 (by decide : (360 : ℤ).natAbs ≤ 10 ^ 3)).qAdd
        (hprod.2.qScale 829 (by decide : (829 : ℤ).natAbs ≤ 10 ^ 3))).mono (by omega)
    exact Q3.poly_eq_zero_of_kronecker _ (fun k => f1NormResidual zOps k)
      (fun k => by have := map_f1NormResidual (ringOpsHom_evalZ k) Polynomial.X; simpa using this) 415 hres t2_F1_norm_check
  let φ := Polynomial.eval₂RingHom (Int.castRingHom R) y
  have hm := map_f1NormResidual (ringOpsHom_of_ringHom φ) Polynomial.X
  rw [hpoly, Q3.map_zero (ringOpsHom_of_ringHom φ), show φ Polynomial.X = y by simp [φ]] at hm; exact hm.symm

end Stage2
end BdmtvSplitCartan13
