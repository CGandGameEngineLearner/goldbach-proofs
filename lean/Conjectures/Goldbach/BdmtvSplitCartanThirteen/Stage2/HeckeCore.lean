import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi

-- SPDX-License-Identifier: Apache-2.0

universe u v

/-!
# Stage 2 Core: Explicit `T₂`/`T₃` Correspondence Polynomials and 1-Point Kronecker Engine

Defines:
1. All explicit homogeneous polynomials for the Hecke correspondence `T₂` (primary chart
   `(z' = Z'/X', y' = Y'/X')`, global bidegree `(2, 2)` symmetric/antisymmetric conic triple,
   universal mod-7-clean backup chart `W' = X' + Y' + Z'`) and `T₃` (`t3Den..t3DiagG3`).
2. The polymorphic `RingOps S`, `Q3 S = S[X] / (Q_f(X, y, 1))`, `ZPoly` Horner pseudo-reduction,
   `L¹`-norm bounds (`polyL1`, `HasL1`, `HasPow10`, `HasPow10List`), and the 1-point Kronecker
   zero-test (`poly_eq_zero_of_eval_L1` and `poly_eq_zero_of_kronecker`).
-/

namespace BdmtvSplitCartan13
namespace Stage2

/-! ## Section 1: Explicit `T₂` and `T₃` Correspondence Polynomials -/

def t2Den {R : Type*} [CommRing R] (x y z : R) : R :=
  27 * x ^ 3 + 34 * x ^ 2 * y - 128 * x ^ 2 * z + 28 * x * y ^ 2
    - 148 * x * y * z + 214 * x * z ^ 2 + 16 * y ^ 3 - 76 * y ^ 2 * z
    + 156 * y * z ^ 2 - 118 * z ^ 3

def t2E1z {R : Type*} [CommRing R] (x y z : R) : R :=
  54 * x ^ 2 * y - 136 * x ^ 2 * z + 150 * x * y ^ 2 - 398 * x * y * z
    + 419 * x * z ^ 2 + 48 * y ^ 3 - 284 * y ^ 2 * z + 480 * y * z ^ 2 - 298 * z ^ 3

def t2E2z {R : Type*} [CommRing R] (x y z : R) : R :=
  -63 * x ^ 2 * z + 90 * x * y ^ 2 - 174 * x * y * z + 226 * x * z ^ 2
    + 64 * y ^ 3 - 224 * y ^ 2 * z + 294 * y * z ^ 2 - 178 * z ^ 3

def t2E3z {R : Type*} [CommRing R] (x y z : R) : R :=
  -4 * x ^ 2 * z + 4 * x * y ^ 2 - 28 * x * y * z + 26 * x * z ^ 2
    + 24 * y ^ 3 - 42 * y ^ 2 * z + 62 * y * z ^ 2 - 37 * z ^ 3

def t2Cubic {R : Type*} [CommRing R] (x y z z' : R) : R :=
  t2Den x y z * z' ^ 3 - t2E1z x y z * z' ^ 2 + t2E2z x y z * z' - t2E3z x y z

def t2CubicHom {R : Type*} [CommRing R] (x y z x' z' : R) : R :=
  t2Den x y z * z' ^ 3 - t2E1z x y z * x' * z' ^ 2
    + t2E2z x y z * x' ^ 2 * z' - t2E3z x y z * x' ^ 3

def t2P0 {R : Type*} [CommRing R] (x y z : R) : R :=
  -1775 * x ^ 2 * z + 1775 * x * y ^ 2 - 1937 * x * y * z + 2897 * x * z ^ 2
    + 162 * y ^ 3 - 734 * y ^ 2 * z + 212 * y * z ^ 2 - 640 * z ^ 3

def t2P1 {R : Type*} [CommRing R] (x y z : R) : R :=
  -1225 * x ^ 2 * y + 4290 * x ^ 2 * z - 4424 * x * y ^ 2 + 7984 * x * y * z
    - 7677 * x * z ^ 2 - 162 * y ^ 3 + 1868 * y ^ 2 * z - 3463 * y * z ^ 2 + 2905 * z ^ 3

def t2P2 {R : Type*} [CommRing R] (x y z : R) : R :=
  1225 * x ^ 3 + 134 * x ^ 2 * y - 3766 * x ^ 2 * z + 1459 * x * y ^ 2
    - 2871 * x * y * z + 4425 * x * z ^ 2 + 162 * y ^ 3 - 410 * y ^ 2 * z
    + 1020 * y * z ^ 2 - 1402 * z ^ 3

def t2P3 {R : Type*} [CommRing R] (x y z : R) : R :=
  1212 * x ^ 2 * z + 13 * x * y ^ 2 - 942 * x * y * z - 790 * x * z ^ 2
    - 162 * y ^ 3 - 238 * y ^ 2 * z + 1120 * y * z ^ 2 - 181 * z ^ 3

def t2YRel {R : Type*} [CommRing R] (x y z y' z' : R) : R :=
  t2P0 x y z + t2P1 x y z * z' + t2P2 x y z * z' ^ 2 + t2P3 x y z * y'

def t2YRelHom {R : Type*} [CommRing R] (x y z x' y' z' : R) : R :=
  t2P0 x y z * x' ^ 2 + t2P1 x y z * x' * z' + t2P2 x y z * z' ^ 2 + t2P3 x y z * x' * y'

def quadVec {R : Type*} [CommRing R] (x y z : R) : Fin 6 → R :=
  ![x ^ 2, x * y, x * z, y ^ 2, y * z, z ^ 2]

def t2SymMat1 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 0,   0,   5,  -5,   3,  -5;
      0,   2,  -1,  -6,  19, -10;
      5,  -1, -18,  18, -38,  23;
     -5,  -6,  18,  -4,  14, -14;
      3,  19, -38,  14, -42,  36;
     -5, -10,  23, -14,  36, -24]

def t2SymMat2 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![  0,   0,   1,  -1,  37, -23;
       0, -36,  34,  23, -28,  -1;
       1,  34, -61, -31, -29,  50;
      -1,  23, -31,  20, -48,  33;
      37, -28, -29, -48,  88, -20;
     -23,  -1,  50,  33, -20, -21]

def t2AntiMat : Matrix (Fin 6) (Fin 6) ℤ :=
  !![  0,   0,  13, -13,  13,  -1;
       0,   0, -23,  -2,  15,  -4;
     -13,  23,   0,  28, -54,  15;
      13,   2, -28,   0, -10,  18;
     -13, -15,  54,  10,   0, -22;
       1,   4, -15, -18,  22,   0]

def evalBiquad (M : Matrix (Fin 6) (Fin 6) ℤ) {R : Type*} [CommRing R]
    (x y z x' y' z' : R) : R :=
  ∑ i : Fin 6, ∑ j : Fin 6, (M i j : R) * quadVec x y z i * quadVec x' y' z' j

def t2Conic1 {R : Type*} [CommRing R] (x y z x' y' z' : R) : R := evalBiquad t2SymMat1 x y z x' y' z'
def t2Conic2 {R : Type*} [CommRing R] (x y z x' y' z' : R) : R := evalBiquad t2SymMat2 x y z x' y' z'
def t2Conic3 {R : Type*} [CommRing R] (x y z x' y' z' : R) : R := evalBiquad t2AntiMat x y z x' y' z'

/-- Global symmetric conic incidence ideal for `Γ_{T₂} ⊂ Q_f × Q_f`. -/
def InT2Conic {R : Type*} [CommRing R] (x y z x' y' z' : R) : Prop :=
  t2Conic1 x y z x' y' z' = 0 ∧ t2Conic2 x y z x' y' z' = 0 ∧ t2Conic3 x y z x' y' z' = 0

/-- Diagonal restrictions `t2Conic1(P, P)` and `t2Conic2(P, P)` cutting out `Γ_{T₂} ∩ Δ`. -/
def t2Diag1 {R : Type*} [CommRing R] (x y z : R) : R := t2Conic1 x y z x y z
def t2Diag2 {R : Type*} [CommRing R] (x y z : R) : R := t2Conic2 x y z x y z

def t2DenW {R : Type*} [CommRing R] (x y z : R) : R :=
  97 * x ^ 4 + 274 * x ^ 3 * y + 635 * x ^ 2 * y ^ 2 - 6539 * x ^ 2 * y * z
    + 4510 * x ^ 2 * z ^ 2 + 5393 * x * y ^ 3 - 16161 * x * y ^ 2 * z
    + 27004 * x * y * z ^ 2 - 16912 * x * z ^ 3 + 1921 * y ^ 4 - 7613 * y ^ 3 * z
    + 18380 * y ^ 2 * z ^ 2 - 23348 * y * z ^ 3 + 11863 * z ^ 4

def t2E1w {R : Type*} [CommRing R] (x y z : R) : R :=
  194 * x ^ 3 * y + 548 * x ^ 2 * y ^ 2 - 5690 * x ^ 2 * y * z + 5033 * x ^ 2 * z ^ 2
    + 4438 * x * y ^ 3 - 13944 * x * y ^ 2 * z + 24072 * x * y * z ^ 2 - 16383 * x * z ^ 3
    + 2244 * y ^ 4 - 8770 * y ^ 3 * z + 18505 * y ^ 2 * z ^ 2 - 22239 * y * z ^ 3 + 11272 * z ^ 4

def t2E2w {R : Type*} [CommRing R] (x y z : R) : R :=
  97 * x ^ 2 * y ^ 2 - 1279 * x ^ 2 * y * z + 1397 * x ^ 2 * z ^ 2 + 1165 * x * y ^ 3
    - 3793 * x * y ^ 2 * z + 6670 * x * y * z ^ 2 - 4824 * x * z ^ 3 + 850 * y ^ 4
    - 3187 * y ^ 3 * z + 6211 * y ^ 2 * z ^ 2 - 7052 * y * z ^ 3 + 3505 * z ^ 4

def t2E3w {R : Type*} [CommRing R] (x y z : R) : R :=
  -90 * x ^ 2 * y * z + 116 * x ^ 2 * z ^ 2 + 90 * x * y ^ 3 - 308 * x * y ^ 2 * z
    + 554 * x * y * z ^ 2 - 431 * x * z ^ 3 + 102 * y ^ 4 - 360 * y ^ 3 * z
    + 668 * y ^ 2 * z ^ 2 - 711 * y * z ^ 3 + 354 * z ^ 4

def t2E1yw {R : Type*} [CommRing R] (x y z : R) : R :=
  -194 * x ^ 3 * y + 1101 * x ^ 2 * y ^ 2 - 2162 * x ^ 2 * y * z + 2808 * x ^ 2 * z ^ 2
    + 2834 * x * y ^ 3 - 10531 * x * y ^ 2 * z + 11524 * x * y * z ^ 2 - 8440 * x * z ^ 3
    + 1955 * y ^ 4 - 3653 * y ^ 3 * z + 7048 * y ^ 2 * z ^ 2 - 6814 * y * z ^ 3 + 4540 * z ^ 4

def t2E2yw {R : Type*} [CommRing R] (x y z : R) : R :=
  -97 * x ^ 3 * y + 211 * x ^ 2 * y ^ 2 - 54 * x ^ 2 * y * z + 566 * x ^ 2 * z ^ 2
    + 207 * x * y ^ 3 - 1652 * x * y ^ 2 * z + 959 * x * y * z ^ 2 - 1420 * x * z ^ 3
    + 799 * y ^ 4 + 410 * y ^ 3 * z - 1095 * y ^ 2 * z ^ 2 + 1304 * y * z ^ 3 + 230 * z ^ 4

def t2E3yw {R : Type*} [CommRing R] (x y z : R) : R :=
  -26 * x ^ 2 * y * z + 52 * x ^ 2 * z ^ 2 - 71 * x * y ^ 3 + 14 * x * y ^ 2 * z
    - 8 * x * y * z ^ 2 - 104 * x * z ^ 3 + 119 * y ^ 4 + 260 * y ^ 3 * z
    - 482 * y ^ 2 * z ^ 2 + 410 * y * z ^ 3 - 52 * z ^ 4

def t2CubicW {R : Type*} [CommRing R] (x y z w' z' : R) : R :=
  t2DenW x y z * z' ^ 3 - t2E1w x y z * w' * z' ^ 2 + t2E2w x y z * w' ^ 2 * z' - t2E3w x y z * w' ^ 3

def t2CubicYW {R : Type*} [CommRing R] (x y z w' y' : R) : R :=
  t2DenW x y z * y' ^ 3 - t2E1yw x y z * w' * y' ^ 2 + t2E2yw x y z * w' ^ 2 * y' - t2E3yw x y z * w' ^ 3

/-! ### Explicit `T₃` Degree-4 Correspondence Polynomials -/

def t3Den {R : Type*} [CommRing R] (x y z : R) : R :=
  -5 * x ^ 4 - 348 * x ^ 3 * y + 2340 * x ^ 2 * y ^ 2 - 2982 * x ^ 2 * y * z
    + 1128 * x ^ 2 * z ^ 2 - 1914 * x * y ^ 3 + 27 * x * y ^ 2 * z + 4575 * x * y * z ^ 2
    - 1275 * x * z ^ 3 + 684 * y ^ 3 * z - 2400 * y ^ 2 * z ^ 2 + 1728 * y * z ^ 3 - 348 * z ^ 4

def t3E1z {R : Type*} [CommRing R] (x y z : R) : R :=
  15 * x ^ 3 * y + 1059 * x ^ 2 * y ^ 2 - 5046 * x ^ 2 * y * z + 2166 * x ^ 2 * z ^ 2
    - 855 * x * y ^ 3 + 5766 * x * y ^ 2 * z + 2190 * x * y * z ^ 2 - 1547 * x * z ^ 3
    - 3078 * y ^ 3 * z - 2544 * y ^ 2 * z ^ 2 + 5928 * y * z ^ 3 - 1194 * z ^ 4

def t3E2z {R : Type*} [CommRing R] (x y z : R) : R :=
  -30 * x ^ 2 * y ^ 2 - 2412 * x ^ 2 * y * z + 1902 * x ^ 2 * z ^ 2 + 249 * x * y ^ 3
    + 4176 * x * y ^ 2 * z - 303 * x * y * z ^ 2 - 1395 * x * z ^ 3 - 2565 * y ^ 3 * z
    - 2631 * y ^ 2 * z ^ 2 + 6021 * y * z ^ 3 - 1032 * z ^ 4

def t3E3z {R : Type*} [CommRing R] (x y z : R) : R :=
  -5 * x ^ 2 * y ^ 2 - 582 * x ^ 2 * y * z + 942 * x ^ 2 * z ^ 2 + 224 * x * y ^ 3
    + 75 * x * y ^ 2 * z + 946 * x * y * z ^ 2 - 1186 * x * z ^ 3 - 684 * y ^ 3 * z
    - 658 * y ^ 2 * z ^ 2 + 1509 * y * z ^ 3 - 31 * z ^ 4

def t3E4z {R : Type*} [CommRing R] (x y z : R) : R :=
  162 * x ^ 2 * z ^ 2 - 162 * x * y ^ 2 * z + 219 * x * y * z ^ 2 - 222 * x * z ^ 3
    - 57 * y ^ 3 * z - 45 * y ^ 2 * z ^ 2 + 150 * y * z ^ 3 + 10 * z ^ 4

def t3A0 {R : Type*} [CommRing R] (x y z : R) : R :=
  13 * x ^ 2 * y * z + 71 * x ^ 2 * z ^ 2 - 13 * x * y ^ 3 - 65 * x * y ^ 2 * z
    - 20 * x * y * z ^ 2 - 271 * x * z ^ 3 + 7 * y ^ 4 + 58 * y ^ 3 * z
    + 46 * y ^ 2 * z ^ 2 + 265 * y * z ^ 3 - 70 * z ^ 4

def t3A1 {R : Type*} [CommRing R] (x y z : R) : R :=
  -111 * x ^ 2 * y * z + 77 * x ^ 2 * z ^ 2 + 21 * x * y ^ 3 + 252 * x * y ^ 2 * z
    - 200 * x * y * z ^ 2 + 232 * x * z ^ 3 - 21 * y ^ 4 - 153 * y ^ 3 * z
    + 60 * y ^ 2 * z ^ 2 - 271 * y * z ^ 3 + 51 * z ^ 4

def t3A2 {R : Type*} [CommRing R] (x y z : R) : R :=
  -45 * x ^ 2 * y ^ 2 + 263 * x ^ 2 * y * z - 648 * x ^ 2 * z ^ 2 + 59 * x * y ^ 3
    - 111 * x * y ^ 2 * z + 549 * x * y * z ^ 2 + 964 * x * z ^ 3 - 14 * y ^ 4
    - 130 * y ^ 3 * z - 182 * y ^ 2 * z ^ 2 - 1088 * y * z ^ 3 + 404 * z ^ 4

def t3A3 {R : Type*} [CommRing R] (x y z : R) : R :=
  25 * x ^ 2 * y * z - 335 * x ^ 2 * z ^ 2 + 20 * x * y ^ 3 + 97 * x * y ^ 2 * z
    + 435 * x * y * z ^ 2 + 557 * x * z ^ 3 - 14 * y ^ 4 - 144 * y ^ 3 * z
    - 316 * y ^ 2 * z ^ 2 - 574 * y * z ^ 3 + 228 * z ^ 4

def t3A4 {R : Type*} [CommRing R] (x y z : R) : R :=
  729 * x ^ 2 * z ^ 2 - 45 * x * y ^ 3 - 359 * x * y ^ 2 * z - 1037 * x * y * z ^ 2
    - 1178 * x * z ^ 3 + 42 * y ^ 4 + 411 * y ^ 3 * z + 768 * y ^ 2 * z ^ 2
    + 1342 * y * z ^ 3 - 631 * z ^ 4

def t3QuarticHom {R : Type*} [CommRing R] (x y z x' z' : R) : R :=
  t3Den x y z * z' ^ 4 - t3E1z x y z * x' * z' ^ 3 + t3E2z x y z * x' ^ 2 * z' ^ 2
    - t3E3z x y z * x' ^ 3 * z' + t3E4z x y z * x' ^ 4

def t3YRelHom {R : Type*} [CommRing R] (x y z x' y' z' : R) : R :=
  t3A0 x y z * x' ^ 2 + t3A1 x y z * x' * z' + t3A2 x y z * z' ^ 2
    + t3A3 x y z * x' * y' + t3A4 x y z * y' * z'

def t3DiagF8 {R : Type*} [CommRing R] (x y z : R) : R := t3QuarticHom x y z x z
def t3DiagG3 {R : Type*} [CommRing R] (x y z : R) : R := t3YRelHom x y z x y z

/-! ## Section 2: `RingOps`, `Q3 S`, `L¹`-Norm Bounds, and 1-Point Kronecker Engine -/

def bindZ {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with | Int.ofNat n => k (Int.ofNat n) | Int.negSucc n => k (Int.negSucc n)

theorem bindZ_eq {α : Type} (x : ℤ) (k : ℤ → α) : bindZ x k = k x := by cases x <;> rfl

structure RingOps (S : Type u) where
  zero : S
  one : S
  ofInt : ℤ → S
  add : S → S → S
  sub : S → S → S
  mul : S → S → S
  neg : S → S
  bind : {α : Type u} → S → (S → α) → α := fun x k => k x

def ringOps (R : Type u) [CommRing R] : RingOps R where
  zero := 0; one := 1; ofInt := fun k => (k : R)
  add := (· + ·); sub := (· - ·); mul := (· * ·); neg := (- ·); bind := fun x k => k x

def zOps : RingOps ℤ where
  zero := 0; one := 1; ofInt := id
  add := Int.add; sub := Int.sub; mul := Int.mul; neg := Int.neg; bind := @bindZ

structure RingOpsHom {S : Type u} {T : Type v}
    (ops₁ : RingOps S) (ops₂ : RingOps T) (φ : S → T) : Prop where
  map_zero : φ ops₁.zero = ops₂.zero
  map_one : φ ops₁.one = ops₂.one
  map_ofInt : ∀ k : ℤ, φ (ops₁.ofInt k) = ops₂.ofInt k
  map_add : ∀ a b, φ (ops₁.add a b) = ops₂.add (φ a) (φ b)
  map_sub : ∀ a b, φ (ops₁.sub a b) = ops₂.sub (φ a) (φ b)
  map_mul : ∀ a b, φ (ops₁.mul a b) = ops₂.mul (φ a) (φ b)
  map_neg : ∀ a, φ (ops₁.neg a) = ops₂.neg (φ a)
  bind_eq₁ : ∀ {α : Type u} (x : S) (k : S → α), ops₁.bind x k = k x
  bind_eq₂ : ∀ {α : Type v} (x : T) (k : T → α), ops₂.bind x k = k x

theorem ringOpsHom_of_ringHom {S : Type u} {T : Type v} [CommRing S] [CommRing T]
    (φ : S →+* T) : RingOpsHom (ringOps S) (ringOps T) φ :=
  ⟨map_zero φ, map_one φ, map_intCast φ, map_add φ, map_sub φ, map_mul φ, map_neg φ,
   fun _ _ => rfl, fun _ _ => rfl⟩

theorem ringOpsHom_evalZ (k : ℤ) :
    RingOpsHom (ringOps (Polynomial ℤ)) zOps (Polynomial.evalRingHom k) :=
  ⟨by simp [ringOps, zOps], by simp [ringOps, zOps], fun _ => by simp [ringOps, zOps],
   fun _ _ => by simp [ringOps, zOps], fun _ _ => by simp [ringOps, zOps]; rfl,
   fun _ _ => by simp [ringOps, zOps], fun _ => by simp [ringOps, zOps]; rfl,
   fun _ _ => rfl, fun x f => bindZ_eq x f⟩

structure Q3 (S : Type u) where
  c0 : S
  c1 : S
  c2 : S
  deriving DecidableEq

theorem Q3.ext {S : Type u} {x y : Q3 S} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

structure Q3Ctx (S : Type u) where
  y : S
  c0_3 : S
  c1_3 : S
  c2_3 : S
  c0_4 : S
  c1_4 : S
  c2_4 : S

namespace Q3

def map {S : Type u} {T : Type v} (φ : S → T) (a : Q3 S) : Q3 T := ⟨φ a.c0, φ a.c1, φ a.c2⟩
def mapCtx {S : Type u} {T : Type v} (φ : S → T) (ctx : Q3Ctx S) : Q3Ctx T :=
  ⟨φ ctx.y, φ ctx.c0_3, φ ctx.c1_3, φ ctx.c2_3, φ ctx.c0_4, φ ctx.c1_4, φ ctx.c2_4⟩

theorem map_mk {S : Type u} {T : Type v} (φ : S → T) (a b c : S) :
    map φ ⟨a, b, c⟩ = ⟨φ a, φ b, φ c⟩ := rfl

def bindQ3 {S : Type u} {α : Type u} (ops : RingOps S) (a : Q3 S) (k : Q3 S → α) : α :=
  ops.bind a.c0 fun c0 => ops.bind a.c1 fun c1 => ops.bind a.c2 fun c2 => k ⟨c0, c1, c2⟩
def bindCtx {S : Type u} {α : Type u} (ops : RingOps S) (c : Q3Ctx S) (k : Q3Ctx S → α) : α :=
  ops.bind c.y fun y => ops.bind c.c0_3 fun a0 => ops.bind c.c1_3 fun a1 => ops.bind c.c2_3 fun a2 =>
  ops.bind c.c0_4 fun b0 => ops.bind c.c1_4 fun b1 => ops.bind c.c2_4 fun b2 =>
    k ⟨y, a0, a1, a2, b0, b1, b2⟩
def bindPair {S : Type u} {α : Type u} (ops : RingOps S) (a : Q3 S × Q3 S) (k : Q3 S × Q3 S → α) : α :=
  bindQ3 ops a.1 fun x => bindQ3 ops a.2 fun y => k (x, y)
def bindTriple {S : Type u} {α : Type u} (ops : RingOps S) (a : Q3 S × Q3 S × Q3 S)
    (k : Q3 S × Q3 S × Q3 S → α) : α :=
  bindQ3 ops a.1 fun x => bindQ3 ops a.2.1 fun y => bindQ3 ops a.2.2 fun z => k (x, y, z)
def bindList {S : Type u} {α : Type u} (ops : RingOps S) : List (Q3 S) → (List (Q3 S) → α) → α
  | [], k => k []
  | a :: as, k => bindQ3 ops a fun a' => bindList ops as fun as' => k (a' :: as')

theorem bindQ3_eq {S : Type u} {α : Type u} (ops : RingOps S)
    (hb : ∀ {β : Type u} (x : S) (f : S → β), ops.bind x f = f x) (a : Q3 S) (k : Q3 S → α) :
    bindQ3 ops a k = k a := by cases a; simp only [bindQ3, hb]
theorem bindCtx_eq {S : Type u} {α : Type u} (ops : RingOps S)
    (hb : ∀ {β : Type u} (x : S) (f : S → β), ops.bind x f = f x) (c : Q3Ctx S) (k : Q3Ctx S → α) :
    bindCtx ops c k = k c := by cases c; simp only [bindCtx, hb]
theorem bindPair_eq {S : Type u} {α : Type u} (ops : RingOps S)
    (hb : ∀ {β : Type u} (x : S) (f : S → β), ops.bind x f = f x) (a : Q3 S × Q3 S)
    (k : Q3 S × Q3 S → α) : bindPair ops a k = k a := by
  rcases a with ⟨x, y⟩; simp only [bindPair, bindQ3_eq ops hb]
theorem bindTriple_eq {S : Type u} {α : Type u} (ops : RingOps S)
    (hb : ∀ {β : Type u} (x : S) (f : S → β), ops.bind x f = f x) (a : Q3 S × Q3 S × Q3 S)
    (k : Q3 S × Q3 S × Q3 S → α) : bindTriple ops a k = k a := by
  rcases a with ⟨x, y, z⟩; simp only [bindTriple, bindQ3_eq ops hb]
theorem bindList_eq {S : Type u} {α : Type u} (ops : RingOps S)
    (hb : ∀ {β : Type u} (x : S) (f : S → β), ops.bind x f = f x) (p : List (Q3 S))
    (k : List (Q3 S) → α) : bindList ops p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a as ih => simp only [bindList, bindQ3_eq ops hb, ih]

def mkCtx {S : Type u} (ops : RingOps S) (y : S) : Q3Ctx S :=
  ops.bind (ops.mul y y) fun y2 =>
  ops.bind (ops.mul y2 y) fun y3 =>
  ops.bind (ops.sub (ops.sub (ops.mul (ops.ofInt 3) y) y2) ops.one) fun c03 =>
  ops.bind (ops.neg (ops.add (ops.add y3 (ops.mul (ops.ofInt 2) y)) ops.one)) fun c13 =>
  ops.bind (ops.add y2 (ops.ofInt 3)) fun c23 =>
    ⟨y, c03, c13, c23, ops.mul c23 c03, ops.add (ops.mul c23 c13) c03, ops.add (ops.mul c23 c23) c13⟩

def zero {S : Type u} (ops : RingOps S) : Q3 S := ⟨ops.zero, ops.zero, ops.zero⟩
def one {S : Type u} (ops : RingOps S) : Q3 S := ⟨ops.one, ops.zero, ops.zero⟩
def ofInt {S : Type u} (ops : RingOps S) (k : ℤ) : Q3 S := ⟨ops.ofInt k, ops.zero, ops.zero⟩
def varX {S : Type u} (ops : RingOps S) : Q3 S := ⟨ops.zero, ops.one, ops.zero⟩
def varX2 {S : Type u} (ops : RingOps S) : Q3 S := ⟨ops.zero, ops.zero, ops.one⟩
def varY {S : Type u} (ops : RingOps S) (y : S) : Q3 S := ⟨y, ops.zero, ops.zero⟩

def qNeg {S : Type u} (ops : RingOps S) (a : Q3 S) : Q3 S := ⟨ops.neg a.c0, ops.neg a.c1, ops.neg a.c2⟩
def qAdd {S : Type u} (ops : RingOps S) (a b : Q3 S) : Q3 S :=
  ⟨ops.add a.c0 b.c0, ops.add a.c1 b.c1, ops.add a.c2 b.c2⟩
def qSub {S : Type u} (ops : RingOps S) (a b : Q3 S) : Q3 S :=
  ⟨ops.sub a.c0 b.c0, ops.sub a.c1 b.c1, ops.sub a.c2 b.c2⟩
def qScale {S : Type u} (ops : RingOps S) (k : ℤ) (a : Q3 S) : Q3 S :=
  let ck := ops.ofInt k; ⟨ops.mul ck a.c0, ops.mul ck a.c1, ops.mul ck a.c2⟩

def qMul {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (a b : Q3 S) : Q3 S :=
  let p0 := ops.mul a.c0 b.c0
  let p1 := ops.add (ops.mul a.c0 b.c1) (ops.mul a.c1 b.c0)
  let p2 := ops.add (ops.add (ops.mul a.c0 b.c2) (ops.mul a.c1 b.c1)) (ops.mul a.c2 b.c0)
  ops.bind (ops.add (ops.mul a.c1 b.c2) (ops.mul a.c2 b.c1)) fun p3 =>
  ops.bind (ops.mul a.c2 b.c2) fun p4 =>
    ⟨ops.add (ops.add p0 (ops.mul p3 ctx.c0_3)) (ops.mul p4 ctx.c0_4),
     ops.add (ops.add p1 (ops.mul p3 ctx.c1_3)) (ops.mul p4 ctx.c1_4),
     ops.add (ops.add p2 (ops.mul p3 ctx.c2_3)) (ops.mul p4 ctx.c2_4)⟩

section Maps
variable {S : Type u} {T : Type v} {ops₁ : RingOps S} {ops₂ : RingOps T} {φ : S → T}
theorem mapCtx_mkCtx (hφ : RingOpsHom ops₁ ops₂ φ) (y : S) :
    mapCtx φ (mkCtx ops₁ y) = mkCtx ops₂ (φ y) := by
  simp only [mapCtx, mkCtx, hφ.bind_eq₁, hφ.bind_eq₂, hφ.map_add, hφ.map_sub, hφ.map_mul,
    hφ.map_neg, hφ.map_one, hφ.map_ofInt]
theorem map_zero (hφ : RingOpsHom ops₁ ops₂ φ) : map φ (zero ops₁) = zero ops₂ := by
  simp [map, zero, hφ.map_zero]
theorem map_one (hφ : RingOpsHom ops₁ ops₂ φ) : map φ (one ops₁) = one ops₂ := by
  simp [map, one, hφ.map_zero, hφ.map_one]
theorem map_ofInt (hφ : RingOpsHom ops₁ ops₂ φ) (k : ℤ) : map φ (ofInt ops₁ k) = ofInt ops₂ k := by
  simp [map, ofInt, hφ.map_zero, hφ.map_ofInt]
theorem map_varX (hφ : RingOpsHom ops₁ ops₂ φ) : map φ (varX ops₁) = varX ops₂ := by
  simp [map, varX, hφ.map_zero, hφ.map_one]
theorem map_varX2 (hφ : RingOpsHom ops₁ ops₂ φ) : map φ (varX2 ops₁) = varX2 ops₂ := by
  simp [map, varX2, hφ.map_zero, hφ.map_one]
theorem map_varY (hφ : RingOpsHom ops₁ ops₂ φ) (y : S) : map φ (varY ops₁ y) = varY ops₂ (φ y) := by
  simp [map, varY, hφ.map_zero]
theorem map_qNeg (hφ : RingOpsHom ops₁ ops₂ φ) (a : Q3 S) : map φ (qNeg ops₁ a) = qNeg ops₂ (map φ a) := by
  simp [map, qNeg, hφ.map_neg]
theorem map_qAdd (hφ : RingOpsHom ops₁ ops₂ φ) (a b : Q3 S) :
    map φ (qAdd ops₁ a b) = qAdd ops₂ (map φ a) (map φ b) := by simp [map, qAdd, hφ.map_add]
theorem map_qSub (hφ : RingOpsHom ops₁ ops₂ φ) (a b : Q3 S) :
    map φ (qSub ops₁ a b) = qSub ops₂ (map φ a) (map φ b) := by simp [map, qSub, hφ.map_sub]
theorem map_qScale (hφ : RingOpsHom ops₁ ops₂ φ) (k : ℤ) (a : Q3 S) :
    map φ (qScale ops₁ k a) = qScale ops₂ k (map φ a) := by simp [map, qScale, hφ.map_mul, hφ.map_ofInt]
theorem map_qMul (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) (a b : Q3 S) :
    map φ (qMul ops₁ ctx a b) = qMul ops₂ (mapCtx φ ctx) (map φ a) (map φ b) := by
  simp only [map, mapCtx, qMul, hφ.bind_eq₁, hφ.bind_eq₂, hφ.map_add, hφ.map_mul]
end Maps

def eval {R : Type u} [CommRing R] (a : Q3 R) (x : R) : R := a.c0 + a.c1 * x + a.c2 * x ^ 2

@[simp] theorem eval_zero {R : Type u} [CommRing R] (x : R) : eval (zero (ringOps R)) x = 0 := by simp [eval, zero, ringOps]
@[simp] theorem eval_one {R : Type u} [CommRing R] (x : R) : eval (one (ringOps R)) x = 1 := by simp [eval, one, ringOps]
@[simp] theorem eval_ofInt {R : Type u} [CommRing R] (k : ℤ) (x : R) : eval (ofInt (ringOps R) k) x = k := by simp [eval, ofInt, ringOps]
@[simp] theorem eval_varX {R : Type u} [CommRing R] (x : R) : eval (varX (ringOps R)) x = x := by simp [eval, varX, ringOps]
@[simp] theorem eval_varX2 {R : Type u} [CommRing R] (x : R) : eval (varX2 (ringOps R)) x = x ^ 2 := by simp [eval, varX2, ringOps]
@[simp] theorem eval_varY {R : Type u} [CommRing R] (x y : R) : eval (varY (ringOps R) y) x = y := by simp [eval, varY, ringOps]
@[simp] theorem eval_qNeg {R : Type u} [CommRing R] (a : Q3 R) (x : R) : eval (qNeg (ringOps R) a) x = -eval a x := by simp only [eval, qNeg, ringOps]; ring
@[simp] theorem eval_qAdd {R : Type u} [CommRing R] (a b : Q3 R) (x : R) : eval (qAdd (ringOps R) a b) x = eval a x + eval b x := by simp only [eval, qAdd, ringOps]; ring
@[simp] theorem eval_qSub {R : Type u} [CommRing R] (a b : Q3 R) (x : R) : eval (qSub (ringOps R) a b) x = eval a x - eval b x := by simp only [eval, qSub, ringOps]; ring
@[simp] theorem eval_qScale {R : Type u} [CommRing R] (k : ℤ) (a : Q3 R) (x : R) : eval (qScale (ringOps R) k a) x = (k : R) * eval a x := by simp only [eval, qScale, ringOps]; ring

theorem x_cube_red {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) :
    x ^ 3 = (mkCtx (ringOps R) y).c0_3 + (mkCtx (ringOps R) y).c1_3 * x
      + (mkCtx (ringOps R) y).c2_3 * x ^ 2 := by
  simp only [mkCtx, ringOps]; unfold qfPoly at hQ; linear_combination hQ

theorem x_fourth_red {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) :
    x ^ 4 = (mkCtx (ringOps R) y).c0_4 + (mkCtx (ringOps R) y).c1_4 * x
      + (mkCtx (ringOps R) y).c2_4 * x ^ 2 := by
  have h3 := x_cube_red hQ; simp only [mkCtx, ringOps] at h3 ⊢; linear_combination (x + (y * y + 3)) * h3

theorem eval_qMul {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) (a b : Q3 R) :
    eval (qMul (ringOps R) (mkCtx (ringOps R) y) a b) x = eval a x * eval b x := by
  have h3 := x_cube_red hQ; have h4 := x_fourth_red hQ
  simp only [eval, qMul, ringOps] at h3 h4 ⊢
  linear_combination -(a.c1 * b.c2 + a.c2 * b.c1) * h3 - (a.c2 * b.c2) * h4

/-! ### `L¹`-Norm Bounds & 1-Point Kronecker Zero-Test -/

open Polynomial

noncomputable def polyL1 (p : Polynomial ℤ) : ℕ := p.support.sum fun i => (p.coeff i).natAbs

theorem polyL1_eq_sum_of_subset (p : Polynomial ℤ) {s : Finset ℕ} (hs : p.support ⊆ s) :
    polyL1 p = s.sum fun i => (p.coeff i).natAbs := by
  unfold polyL1; apply Finset.sum_subset hs; intro i _ hi; rw [Polynomial.notMem_support_iff.mp hi]; rfl

theorem polyL1_zero : polyL1 0 = 0 := by simp [polyL1]
theorem polyL1_X : polyL1 X = 1 := by simp [polyL1]
theorem polyL1_monomial (n : ℕ) (a : ℤ) : polyL1 (monomial n a) = a.natAbs := by
  by_cases ha : a = 0 <;> simp [ha, polyL1, Polynomial.support_monomial]
theorem polyL1_C (k : ℤ) : polyL1 (C k) = k.natAbs := by rw [← Polynomial.monomial_zero_left, polyL1_monomial]
theorem polyL1_one : polyL1 1 = 1 := by rw [← Polynomial.C_1, polyL1_C]; rfl
theorem polyL1_intCast (k : ℤ) : polyL1 (k : Polynomial ℤ) = k.natAbs := by
  have h : (k : Polynomial ℤ) = C k := rfl; rw [h, polyL1_C]
theorem polyL1_neg (p : Polynomial ℤ) : polyL1 (-p) = polyL1 p := by simp [polyL1, Polynomial.support_neg]

theorem polyL1_add_le (p q : Polynomial ℤ) : polyL1 (p + q) ≤ polyL1 p + polyL1 q := by
  classical
  let s := p.support ∪ q.support
  rw [polyL1_eq_sum_of_subset (p + q) Polynomial.support_add,
    polyL1_eq_sum_of_subset p Finset.subset_union_left,
    polyL1_eq_sum_of_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem polyL1_sub_le (p q : Polynomial ℤ) : polyL1 (p - q) ≤ polyL1 p + polyL1 q := by
  rw [sub_eq_add_neg, ← polyL1_neg q]; exact polyL1_add_le p (-q)

theorem polyL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    polyL1 (s.sum f) ≤ s.sum (fun i => polyL1 (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyL1_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (polyL1_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem polyL1_mul_le (p q : Polynomial ℤ) : polyL1 (p * q) ≤ polyL1 p * polyL1 q := by
  conv_lhs => rw [p.as_sum_support, q.as_sum_support]
  rw [Finset.sum_mul]
  calc polyL1 (∑ i ∈ p.support, monomial i (p.coeff i) * ∑ j ∈ q.support, monomial j (q.coeff j))
      ≤ ∑ i ∈ p.support, polyL1 (monomial i (p.coeff i) * ∑ j ∈ q.support, monomial j (q.coeff j)) := polyL1_sum_le _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
        apply Finset.sum_le_sum; intro i _; rw [Finset.mul_sum]
        refine (polyL1_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [Polynomial.monomial_mul_monomial, polyL1_monomial, Int.natAbs_mul]
    _ = polyL1 p * polyL1 q := by simp only [polyL1, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm

/-- **1-Point Kronecker Zero-Test**: if `polyL1 p ≤ B` (`1 ≤ B`) and `p.eval B = 0`, then `p = 0`. -/
theorem poly_eq_zero_of_eval_L1 (p : Polynomial ℤ) (B : ℕ) (hB : 1 ≤ B)
    (hL : polyL1 p ≤ B) (heval : p.eval (B : ℤ) = 0) : p = 0 := by
  classical
  by_contra hp
  set d := p.natDegree
  have hcd : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hd_mem : d ∈ p.support := Polynomial.mem_support_iff.mpr hcd
  have hcd_pos : 1 ≤ (p.coeff d).natAbs := Int.natAbs_pos.mpr hcd
  have hsum : p.eval (B : ℤ) = ∑ i ∈ p.support, p.coeff i * (B : ℤ) ^ i := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hsplit := Finset.add_sum_erase p.support (fun i => p.coeff i * (B : ℤ) ^ i) hd_mem
  have heq : p.coeff d * (B : ℤ) ^ d = -∑ i ∈ p.support.erase d, p.coeff i * (B : ℤ) ^ i := by
    linarith [hsum, hsplit, heval]
  have hnat_eq : (p.coeff d).natAbs * B ^ d =
      (∑ i ∈ p.support.erase d, p.coeff i * (B : ℤ) ^ i).natAbs := by
    have h1 := congrArg Int.natAbs heq
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1; exact h1
  have hsum_abs : (∑ i ∈ p.support.erase d, p.coeff i * (B : ℤ) ^ i).natAbs ≤
      ∑ i ∈ p.support.erase d, (p.coeff i).natAbs * B ^ i := by
    induction (p.support.erase d) using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hrest_lt : ∑ i ∈ p.support.erase d, (p.coeff i).natAbs < B := by
    have hLsplit := Finset.add_sum_erase p.support (fun i => (p.coeff i).natAbs) hd_mem
    change (p.coeff d).natAbs + ∑ i ∈ p.support.erase d, (p.coeff i).natAbs = polyL1 p at hLsplit; omega
  by_cases hd0 : d = 0
  · have herase : p.support.erase d = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
      have := Finset.ne_of_mem_erase hi; omega
    rw [herase, Finset.sum_empty] at hnat_eq
    have : 0 < (p.coeff d).natAbs * B ^ d := Nat.mul_pos hcd_pos (Nat.pow_pos hB); omega
  · have hpow_le : ∑ i ∈ p.support.erase d, (p.coeff i).natAbs * B ^ i ≤
        (∑ i ∈ p.support.erase d, (p.coeff i).natAbs) * B ^ (d - 1) := by
      rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i hi
      have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
      have := Finset.ne_of_mem_erase hi
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by omega))
    have hlt : (∑ i ∈ p.support.erase d, (p.coeff i).natAbs) * B ^ (d - 1) < B ^ d := by
      have h1 := Nat.mul_lt_mul_of_pos_right hrest_lt (Nat.pow_pos hB (n := d - 1))
      have h2 : B * B ^ (d - 1) = B ^ d := by conv_rhs => rw [show d = d - 1 + 1 by omega, pow_succ, mul_comm]
      omega
    have hge : B ^ d ≤ (p.coeff d).natAbs * B ^ d := Nat.le_mul_of_pos_left _ hcd_pos
    omega

def HasL1 (M : ℕ) (a : Q3 (Polynomial ℤ)) : Prop :=
  polyL1 a.c0 ≤ M ∧ polyL1 a.c1 ≤ M ∧ polyL1 a.c2 ≤ M
def HasPow10 (e : ℕ) (a : Q3 (Polynomial ℤ)) : Prop := HasL1 (10 ^ e) a

theorem HasL1.mono {M1 M2 : ℕ} (h : M1 ≤ M2) {a : Q3 (Polynomial ℤ)} (ha : HasL1 M1 a) :
    HasL1 M2 a := ⟨ha.1.trans h, ha.2.1.trans h, ha.2.2.trans h⟩
theorem HasPow10.mono {e1 e2 : ℕ} (h : e1 ≤ e2) {a : Q3 (Polynomial ℤ)} (ha : HasPow10 e1 a) :
    HasPow10 e2 a := HasL1.mono (Nat.pow_le_pow_right (by omega) h) ha

theorem HasL1.zero : HasL1 0 (Q3.zero (ringOps (Polynomial ℤ))) := by simp [HasL1, Q3.zero, ringOps, polyL1_zero]
theorem HasL1.one : HasL1 1 (Q3.one (ringOps (Polynomial ℤ))) := by simp [HasL1, Q3.one, ringOps, polyL1_one, polyL1_zero]
theorem HasL1.ofInt (k : ℤ) : HasL1 k.natAbs (Q3.ofInt (ringOps (Polynomial ℤ)) k) := by
  simp [HasL1, Q3.ofInt, ringOps, polyL1_intCast, polyL1_zero]
theorem HasL1.varX : HasL1 1 (Q3.varX (ringOps (Polynomial ℤ))) := by simp [HasL1, Q3.varX, ringOps, polyL1_one, polyL1_zero]
theorem HasL1.varX2 : HasL1 1 (Q3.varX2 (ringOps (Polynomial ℤ))) := by simp [HasL1, Q3.varX2, ringOps, polyL1_one, polyL1_zero]
theorem HasL1.varY : HasL1 1 (Q3.varY (ringOps (Polynomial ℤ)) X) := by simp [HasL1, Q3.varY, ringOps, polyL1_X, polyL1_zero]

theorem HasPow10.zero : HasPow10 0 (Q3.zero (ringOps (Polynomial ℤ))) := HasL1.zero.mono (by omega)
theorem HasPow10.one : HasPow10 0 (Q3.one (ringOps (Polynomial ℤ))) := HasL1.one
theorem HasPow10.varX : HasPow10 0 (Q3.varX (ringOps (Polynomial ℤ))) := HasL1.varX
theorem HasPow10.varX2 : HasPow10 0 (Q3.varX2 (ringOps (Polynomial ℤ))) := HasL1.varX2
theorem HasPow10.varY : HasPow10 0 (Q3.varY (ringOps (Polynomial ℤ)) X) := HasL1.varY

theorem HasL1.qNeg {M : ℕ} {a : Q3 (Polynomial ℤ)} (ha : HasL1 M a) :
    HasL1 M (Q3.qNeg (ringOps (Polynomial ℤ)) a) := by simpa [HasL1, Q3.qNeg, ringOps, polyL1_neg] using ha
theorem HasL1.qAdd {M1 M2 : ℕ} {a b : Q3 (Polynomial ℤ)} (ha : HasL1 M1 a) (hb : HasL1 M2 b) :
    HasL1 (M1 + M2) (Q3.qAdd (ringOps (Polynomial ℤ)) a b) :=
  ⟨(polyL1_add_le _ _).trans (Nat.add_le_add ha.1 hb.1),
   (polyL1_add_le _ _).trans (Nat.add_le_add ha.2.1 hb.2.1),
   (polyL1_add_le _ _).trans (Nat.add_le_add ha.2.2 hb.2.2)⟩
theorem HasL1.qSub {M1 M2 : ℕ} {a b : Q3 (Polynomial ℤ)} (ha : HasL1 M1 a) (hb : HasL1 M2 b) :
    HasL1 (M1 + M2) (Q3.qSub (ringOps (Polynomial ℤ)) a b) :=
  ⟨(polyL1_sub_le _ _).trans (Nat.add_le_add ha.1 hb.1),
   (polyL1_sub_le _ _).trans (Nat.add_le_add ha.2.1 hb.2.1),
   (polyL1_sub_le _ _).trans (Nat.add_le_add ha.2.2 hb.2.2)⟩
theorem HasL1.qScale {M : ℕ} (k : ℤ) {a : Q3 (Polynomial ℤ)} (ha : HasL1 M a) :
    HasL1 (k.natAbs * M) (Q3.qScale (ringOps (Polynomial ℤ)) k a) := by
  have hm : ∀ p : Polynomial ℤ, polyL1 p ≤ M → polyL1 ((k : Polynomial ℤ) * p) ≤ k.natAbs * M :=
    fun p hp => (polyL1_mul_le _ _).trans (by rw [polyL1_intCast]; exact Nat.mul_le_mul_left _ hp)
  exact ⟨hm _ ha.1, hm _ ha.2.1, hm _ ha.2.2⟩

theorem ctxX_L1_c03 : polyL1 (mkCtx (ringOps (Polynomial ℤ)) X).c0_3 ≤ 5 := by
  simp only [mkCtx, ringOps]
  have h1 := polyL1_sub_le (((3 : ℤ) : Polynomial ℤ) * X - X * X) 1
  have h2 := polyL1_sub_le (((3 : ℤ) : Polynomial ℤ) * X) (X * X)
  have h3 := polyL1_mul_le ((3 : ℤ) : Polynomial ℤ) X
  have h4 := polyL1_mul_le (X : Polynomial ℤ) X
  simp only [polyL1_intCast, polyL1_X, polyL1_one] at h1 h2 h3 h4
  have : (3 : ℤ).natAbs = 3 := rfl; omega

theorem ctxX_L1_c13 : polyL1 (mkCtx (ringOps (Polynomial ℤ)) X).c1_3 ≤ 4 := by
  simp only [mkCtx, ringOps]; rw [polyL1_neg]
  have h1 := polyL1_add_le (X * X * X + ((2 : ℤ) : Polynomial ℤ) * X) 1
  have h2 := polyL1_add_le (X * X * X) (((2 : ℤ) : Polynomial ℤ) * X)
  have h3 := polyL1_mul_le (X * X) (X : Polynomial ℤ)
  have h4 := polyL1_mul_le (X : Polynomial ℤ) X
  have h5 := polyL1_mul_le ((2 : ℤ) : Polynomial ℤ) X
  simp only [polyL1_intCast, polyL1_X, polyL1_one] at h1 h2 h3 h4 h5
  have : (2 : ℤ).natAbs = 2 := rfl; omega

theorem ctxX_L1_c23 : polyL1 (mkCtx (ringOps (Polynomial ℤ)) X).c2_3 ≤ 4 := by
  simp only [mkCtx, ringOps]
  have h1 := polyL1_add_le (X * X) ((3 : ℤ) : Polynomial ℤ)
  have h2 := polyL1_mul_le (X : Polynomial ℤ) X
  simp only [polyL1_intCast, polyL1_X] at h1 h2
  have : (3 : ℤ).natAbs = 3 := rfl; omega

theorem ctxX_L1_c04 : polyL1 (mkCtx (ringOps (Polynomial ℤ)) X).c0_4 ≤ 20 := by
  have h23 := ctxX_L1_c23; have h03 := ctxX_L1_c03; simp only [mkCtx, ringOps] at h23 h03 ⊢
  exact (polyL1_mul_le _ _).trans (Nat.mul_le_mul h23 h03)

theorem ctxX_L1_c14 : polyL1 (mkCtx (ringOps (Polynomial ℤ)) X).c1_4 ≤ 21 := by
  have h23 := ctxX_L1_c23; have h13 := ctxX_L1_c13; have h03 := ctxX_L1_c03
  simp only [mkCtx, ringOps] at h23 h13 h03 ⊢
  exact (polyL1_add_le _ _).trans (Nat.add_le_add ((polyL1_mul_le _ _).trans (Nat.mul_le_mul h23 h13)) h03)

theorem ctxX_L1_c24 : polyL1 (mkCtx (ringOps (Polynomial ℤ)) X).c2_4 ≤ 20 := by
  have h23 := ctxX_L1_c23; have h13 := ctxX_L1_c13; simp only [mkCtx, ringOps] at h23 h13 ⊢
  exact (polyL1_add_le _ _).trans (Nat.add_le_add ((polyL1_mul_le _ _).trans (Nat.mul_le_mul h23 h23)) h13)

theorem HasL1.qMul {M1 M2 : ℕ} {a b : Q3 (Polynomial ℤ)} (ha : HasL1 M1 a) (hb : HasL1 M2 b) :
    HasL1 (31 * (M1 * M2)) (Q3.qMul (ringOps (Polynomial ℤ)) (mkCtx (ringOps (Polynomial ℤ)) X) a b) := by
  have hm : ∀ {p q : Polynomial ℤ}, polyL1 p ≤ M1 → polyL1 q ≤ M2 → polyL1 (p * q) ≤ M1 * M2 :=
    fun hp hq => (polyL1_mul_le _ _).trans (Nat.mul_le_mul hp hq)
  have hp0 : polyL1 (a.c0 * b.c0) ≤ M1 * M2 := hm ha.1 hb.1
  have hp1 : polyL1 (a.c0 * b.c1 + a.c1 * b.c0) ≤ 2 * (M1 * M2) :=
    (polyL1_add_le _ _).trans (by have := hm ha.1 hb.2.1; have := hm ha.2.1 hb.1; omega)
  have hp2 : polyL1 (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) ≤ 3 * (M1 * M2) := by
    have := hm ha.1 hb.2.2; have := hm ha.2.1 hb.2.1; have := hm ha.2.2 hb.1
    have := polyL1_add_le (a.c0 * b.c2 + a.c1 * b.c1) (a.c2 * b.c0)
    have := polyL1_add_le (a.c0 * b.c2) (a.c1 * b.c1); omega
  have hp3 : polyL1 (a.c1 * b.c2 + a.c2 * b.c1) ≤ 2 * (M1 * M2) :=
    (polyL1_add_le _ _).trans (by have := hm ha.2.1 hb.2.2; have := hm ha.2.2 hb.2.1; omega)
  have hp4 : polyL1 (a.c2 * b.c2) ≤ M1 * M2 := hm ha.2.2 hb.2.2
  have hc03 := ctxX_L1_c03; have hc13 := ctxX_L1_c13; have hc23 := ctxX_L1_c23
  have hc04 := ctxX_L1_c04; have hc14 := ctxX_L1_c14; have hc24 := ctxX_L1_c24
  simp only [HasL1, Q3.qMul, ringOps] at hc03 hc13 hc23 hc04 hc14 hc24 ⊢
  refine ⟨?_, ?_, ?_⟩
  · have h3 := (polyL1_mul_le _ _).trans (Nat.mul_le_mul hp3 hc03)
    have h4 := (polyL1_mul_le _ _).trans (Nat.mul_le_mul hp4 hc04)
    exact ((polyL1_add_le _ _).trans (Nat.add_le_add ((polyL1_add_le _ _).trans (Nat.add_le_add hp0 h3)) h4)).trans (by omega)
  · have h3 := (polyL1_mul_le _ _).trans (Nat.mul_le_mul hp3 hc13)
    have h4 := (polyL1_mul_le _ _).trans (Nat.mul_le_mul hp4 hc14)
    exact ((polyL1_add_le _ _).trans (Nat.add_le_add ((polyL1_add_le _ _).trans (Nat.add_le_add hp1 h3)) h4)).trans (by omega)
  · have h3 := (polyL1_mul_le _ _).trans (Nat.mul_le_mul hp3 hc23)
    have h4 := (polyL1_mul_le _ _).trans (Nat.mul_le_mul hp4 hc24)
    exact ((polyL1_add_le _ _).trans (Nat.add_le_add ((polyL1_add_le _ _).trans (Nat.add_le_add hp2 h3)) h4)).trans (by omega)

theorem HasPow10.qNeg {e : ℕ} {a : Q3 (Polynomial ℤ)} (ha : HasPow10 e a) :
    HasPow10 e (Q3.qNeg (ringOps (Polynomial ℤ)) a) := HasL1.qNeg ha
theorem HasPow10.qAdd {e1 e2 : ℕ} {a b : Q3 (Polynomial ℤ)} (ha : HasPow10 e1 a) (hb : HasPow10 e2 b) :
    HasPow10 (max e1 e2 + 1) (Q3.qAdd (ringOps (Polynomial ℤ)) a b) :=
  HasL1.mono (by rw [pow_succ]; omega)
    (HasL1.qAdd (HasPow10.mono (le_max_left e1 e2) ha) (HasPow10.mono (le_max_right e1 e2) hb))
theorem HasPow10.qSub {e1 e2 : ℕ} {a b : Q3 (Polynomial ℤ)} (ha : HasPow10 e1 a) (hb : HasPow10 e2 b) :
    HasPow10 (max e1 e2 + 1) (Q3.qSub (ringOps (Polynomial ℤ)) a b) :=
  HasL1.mono (by rw [pow_succ]; omega)
    (HasL1.qSub (HasPow10.mono (le_max_left e1 e2) ha) (HasPow10.mono (le_max_right e1 e2) hb))
theorem HasPow10.qScale {e ek : ℕ} (k : ℤ) (hk : k.natAbs ≤ 10 ^ ek) {a : Q3 (Polynomial ℤ)}
    (ha : HasPow10 e a) : HasPow10 (ek + e) (Q3.qScale (ringOps (Polynomial ℤ)) k a) :=
  HasL1.mono (by rw [pow_add]; exact Nat.mul_le_mul_right _ hk) (HasL1.qScale k ha)
theorem HasPow10.qMul {e1 e2 : ℕ} {a b : Q3 (Polynomial ℤ)} (ha : HasPow10 e1 a) (hb : HasPow10 e2 b) :
    HasPow10 (e1 + e2 + 2) (Q3.qMul (ringOps (Polynomial ℤ)) (mkCtx (ringOps (Polynomial ℤ)) X) a b) := by
  refine HasL1.mono ?_ (HasL1.qMul ha hb)
  rw [pow_add, pow_add, show (10 : ℕ) ^ 2 = 100 by decide]; set t := 10 ^ e1 * 10 ^ e2; omega

theorem poly_eq_zero_of_kronecker
    (E_poly : Q3 (Polynomial ℤ)) (E_int : ℤ → Q3 ℤ)
    (hspec : ∀ k : ℤ, map (evalRingHom k) E_poly = E_int k)
    (e : ℕ) (hpow : HasPow10 e E_poly)
    (hcheck : (E_int (Int.ofNat (Nat.pow 10 e)) == zero zOps) = true) :
    E_poly = zero (ringOps (Polynomial ℤ)) := by
  have h0 : map (evalRingHom ((10 ^ e : ℕ) : ℤ)) E_poly = zero zOps := by
    rw [show ((10 ^ e : ℕ) : ℤ) = Int.ofNat (Nat.pow 10 e) from rfl, hspec]; exact beq_iff_eq.mp hcheck
  have hB : 1 ≤ 10 ^ e := Nat.one_le_pow e 10 (by omega)
  apply Q3.ext
  · exact poly_eq_zero_of_eval_L1 _ (10 ^ e) hB hpow.1 (by have := congrArg Q3.c0 h0; simpa [map, zero, zOps] using this)
  · exact poly_eq_zero_of_eval_L1 _ (10 ^ e) hB hpow.2.1 (by have := congrArg Q3.c1 h0; simpa [map, zero, zOps] using this)
  · exact poly_eq_zero_of_eval_L1 _ (10 ^ e) hB hpow.2.2 (by have := congrArg Q3.c2 h0; simpa [map, zero, zOps] using this)

end Q3

/-! ## Section 3: `T₂` Polynomials Over `Q3` and Horner Pseudo-Reduction `ZPoly` -/

def mkQ3Deg3 {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S)
    (c00 c01 c02 c03 c10 c11 c12 c20 c21 c30 : ℤ) : Q3 S :=
  let y := ctx.y
  ops.bind (ops.mul y y) fun y2 =>
  ops.bind (ops.mul y2 y) fun y3 =>
  let base : Q3 S :=
    ⟨ops.add (ops.add (ops.add (ops.ofInt c00) (ops.mul (ops.ofInt c01) y))
        (ops.mul (ops.ofInt c02) y2)) (ops.mul (ops.ofInt c03) y3),
     ops.add (ops.add (ops.ofInt c10) (ops.mul (ops.ofInt c11) y)) (ops.mul (ops.ofInt c12) y2),
     ops.add (ops.ofInt c20) (ops.mul (ops.ofInt c21) y)⟩
  Q3.qAdd ops base (Q3.qScale ops c30 ⟨ctx.c0_3, ctx.c1_3, ctx.c2_3⟩)

def mkQ3Deg4 {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S)
    (c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00 : ℤ) : Q3 S :=
  let y := ctx.y
  ops.bind (ops.mul y y) fun y2 =>
  ops.bind (ops.mul y2 y) fun y3 =>
  ops.bind (ops.mul y2 y2) fun y4 =>
  let base : Q3 S :=
    ⟨ops.add (ops.add (ops.add (ops.add (ops.ofInt c00) (ops.mul (ops.ofInt c01) y))
        (ops.mul (ops.ofInt c02) y2)) (ops.mul (ops.ofInt c03) y3)) (ops.mul (ops.ofInt c04) y4),
     ops.add (ops.add (ops.add (ops.ofInt c10) (ops.mul (ops.ofInt c11) y))
        (ops.mul (ops.ofInt c12) y2)) (ops.mul (ops.ofInt c13) y3),
     ops.add (ops.add (ops.ofInt c20) (ops.mul (ops.ofInt c21) y)) (ops.mul (ops.ofInt c22) y2)⟩
  let t31 : Q3 S := Q3.qScale ops c31 ⟨ops.mul y ctx.c0_3, ops.mul y ctx.c1_3, ops.mul y ctx.c2_3⟩
  let t40 : Q3 S := Q3.qScale ops c40 ⟨ctx.c0_4, ctx.c1_4, ctx.c2_4⟩
  Q3.qAdd ops (Q3.qAdd ops base t31) t40

theorem map_mkQ3Deg3 {S : Type u} {T : Type v} {ops₁ : RingOps S} {ops₂ : RingOps T} {φ : S → T}
    (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) (c00 c01 c02 c03 c10 c11 c12 c20 c21 c30 : ℤ) :
    Q3.map φ (mkQ3Deg3 ops₁ ctx c00 c01 c02 c03 c10 c11 c12 c20 c21 c30) =
      mkQ3Deg3 ops₂ (Q3.mapCtx φ ctx) c00 c01 c02 c03 c10 c11 c12 c20 c21 c30 := by
  dsimp only [mkQ3Deg3]; simp only [hφ.bind_eq₁, hφ.bind_eq₂]
  rw [Q3.map_qAdd hφ, Q3.map_qScale hφ]; simp only [Q3.map_mk, Q3.mapCtx, hφ.map_add, hφ.map_mul, hφ.map_ofInt]

theorem map_mkQ3Deg4 {S : Type u} {T : Type v} {ops₁ : RingOps S} {ops₂ : RingOps T} {φ : S → T}
    (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S)
    (c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00 : ℤ) :
    Q3.map φ (mkQ3Deg4 ops₁ ctx c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00) =
      mkQ3Deg4 ops₂ (Q3.mapCtx φ ctx) c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00 := by
  dsimp only [mkQ3Deg4]; simp only [hφ.bind_eq₁, hφ.bind_eq₂]
  rw [Q3.map_qAdd hφ, Q3.map_qAdd hφ, Q3.map_qScale hφ, Q3.map_qScale hφ]
  simp only [Q3.map_mk, Q3.mapCtx, hφ.map_add, hφ.map_mul, hφ.map_ofInt]

theorem polyL1_X2 : Q3.polyL1 (Polynomial.X * Polynomial.X) ≤ 1 := by
  simpa [Q3.polyL1_X] using Q3.polyL1_mul_le Polynomial.X Polynomial.X
theorem polyL1_X3 : Q3.polyL1 (Polynomial.X * Polynomial.X * Polynomial.X) ≤ 1 := by
  have := Q3.polyL1_mul_le (Polynomial.X * Polynomial.X) Polynomial.X; have := polyL1_X2; rw [Q3.polyL1_X] at *; omega
theorem polyL1_X4 : Q3.polyL1 ((Polynomial.X * Polynomial.X) * (Polynomial.X * Polynomial.X)) ≤ 1 := by
  have h2 := polyL1_X2; exact (Q3.polyL1_mul_le _ _).trans (Nat.mul_le_mul h2 h2)
private lemma polyL1_add_of_le {p q : Polynomial ℤ} {a b : ℕ}
    (hp : Q3.polyL1 p ≤ a) (hq : Q3.polyL1 q ≤ b) : Q3.polyL1 (p + q) ≤ a + b :=
  (Q3.polyL1_add_le p q).trans (Nat.add_le_add hp hq)

theorem hasL1_mkQ3Deg3 (c00 c01 c02 c03 c10 c11 c12 c20 c21 c30 : ℤ) :
    Q3.HasL1
      (max (c00.natAbs + c01.natAbs + c02.natAbs + c03.natAbs + 5 * c30.natAbs)
        (max (c10.natAbs + c11.natAbs + c12.natAbs + 4 * c30.natAbs) (c20.natAbs + c21.natAbs + 4 * c30.natAbs)))
      (mkQ3Deg3 (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X)
        c00 c01 c02 c03 c10 c11 c12 c20 c21 c30) := by
  have hc03 := Q3.ctxX_L1_c03; have hc13 := Q3.ctxX_L1_c13; have hc23 := Q3.ctxX_L1_c23
  have hm : ∀ (k : ℤ) (p : Polynomial ℤ) (m : ℕ), Q3.polyL1 p ≤ m →
      Q3.polyL1 ((k : Polynomial ℤ) * p) ≤ k.natAbs * m := fun k p m hp =>
    (Q3.polyL1_mul_le _ _).trans (by rw [Q3.polyL1_intCast]; exact Nat.mul_le_mul_left _ hp)
  have hy : (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X).y = Polynomial.X := rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mkQ3Deg3, Q3.qAdd, Q3.qScale, ringOps] at hy hc03 ⊢; rw [hy]
    refine (polyL1_add_of_le (polyL1_add_of_le (polyL1_add_of_le (polyL1_add_of_le
      (le_of_eq (Q3.polyL1_intCast c00)) (hm c01 _ 1 (by rw [Q3.polyL1_X])))
      (hm c02 _ 1 polyL1_X2)) (hm c03 _ 1 polyL1_X3)) (hm c30 _ 5 hc03)).trans (by omega)
  · dsimp only [mkQ3Deg3, Q3.qAdd, Q3.qScale, ringOps] at hy hc13 ⊢; rw [hy]
    refine (polyL1_add_of_le (polyL1_add_of_le (polyL1_add_of_le
      (le_of_eq (Q3.polyL1_intCast c10)) (hm c11 _ 1 (by rw [Q3.polyL1_X])))
      (hm c12 _ 1 polyL1_X2)) (hm c30 _ 4 hc13)).trans (by omega)
  · dsimp only [mkQ3Deg3, Q3.qAdd, Q3.qScale, ringOps] at hy hc23 ⊢; rw [hy]
    refine (polyL1_add_of_le (polyL1_add_of_le
      (le_of_eq (Q3.polyL1_intCast c20)) (hm c21 _ 1 (by rw [Q3.polyL1_X])))
      (hm c30 _ 4 hc23)).trans (by omega)

theorem hasL1_mkQ3Deg4 (c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00 : ℤ) :
    Q3.HasL1
      (max (c00.natAbs + c01.natAbs + c02.natAbs + c03.natAbs + c04.natAbs + 5 * c31.natAbs + 20 * c40.natAbs)
        (max (c10.natAbs + c11.natAbs + c12.natAbs + c13.natAbs + 4 * c31.natAbs + 21 * c40.natAbs)
             (c20.natAbs + c21.natAbs + c22.natAbs + 4 * c31.natAbs + 20 * c40.natAbs)))
      (mkQ3Deg4 (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X)
        c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00) := by
  have hc03 := Q3.ctxX_L1_c03; have hc13 := Q3.ctxX_L1_c13; have hc23 := Q3.ctxX_L1_c23
  have hc04 := Q3.ctxX_L1_c04; have hc14 := Q3.ctxX_L1_c14; have hc24 := Q3.ctxX_L1_c24
  have hm : ∀ (k : ℤ) (p : Polynomial ℤ) (m : ℕ), Q3.polyL1 p ≤ m →
      Q3.polyL1 ((k : Polynomial ℤ) * p) ≤ k.natAbs * m := fun k p m hp =>
    (Q3.polyL1_mul_le _ _).trans (by rw [Q3.polyL1_intCast]; exact Nat.mul_le_mul_left _ hp)
  have hxm : ∀ (p : Polynomial ℤ) (m : ℕ), Q3.polyL1 p ≤ m → Q3.polyL1 (Polynomial.X * p) ≤ m :=
    fun p m hp => (Q3.polyL1_mul_le _ _).trans (by rw [Q3.polyL1_X, one_mul]; exact hp)
  have hy : (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X).y = Polynomial.X := rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mkQ3Deg4, Q3.qAdd, Q3.qScale, ringOps] at hy hc03 hc04 ⊢; rw [hy]
    refine (polyL1_add_of_le (polyL1_add_of_le (polyL1_add_of_le (polyL1_add_of_le
      (polyL1_add_of_le (polyL1_add_of_le (le_of_eq (Q3.polyL1_intCast c00))
      (hm c01 _ 1 (by rw [Q3.polyL1_X]))) (hm c02 _ 1 polyL1_X2))
      (hm c03 _ 1 polyL1_X3)) (hm c04 _ 1 polyL1_X4))
      (hm c31 _ 5 (hxm _ 5 hc03))) (hm c40 _ 20 hc04)).trans (by omega)
  · dsimp only [mkQ3Deg4, Q3.qAdd, Q3.qScale, ringOps] at hy hc13 hc14 ⊢; rw [hy]
    refine (polyL1_add_of_le (polyL1_add_of_le (polyL1_add_of_le (polyL1_add_of_le
      (polyL1_add_of_le (le_of_eq (Q3.polyL1_intCast c10))
      (hm c11 _ 1 (by rw [Q3.polyL1_X]))) (hm c12 _ 1 polyL1_X2))
      (hm c13 _ 1 polyL1_X3)) (hm c31 _ 4 (hxm _ 4 hc13))) (hm c40 _ 21 hc14)).trans (by omega)
  · dsimp only [mkQ3Deg4, Q3.qAdd, Q3.qScale, ringOps] at hy hc23 hc24 ⊢; rw [hy]
    refine (polyL1_add_of_le (polyL1_add_of_le (polyL1_add_of_le (polyL1_add_of_le
      (le_of_eq (Q3.polyL1_intCast c20)) (hm c21 _ 1 (by rw [Q3.polyL1_X])))
      (hm c22 _ 1 polyL1_X2)) (hm c31 _ 4 (hxm _ 4 hc23))) (hm c40 _ 20 hc24)).trans (by omega)

def t2DenQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx (-118) 156 (-76) 16 214 (-148) 28 (-128) 34 27
def t2E1zQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx (-298) 480 (-284) 48 419 (-398) 150 (-136) 54 0
def t2E2zQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx (-178) 294 (-224) 64 226 (-174) 90 (-63) 0 0
def t2E3zQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx (-37) 62 (-42) 24 26 (-28) 4 (-4) 0 0
def t2P0Q {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx (-640) 212 (-734) 162 2897 (-1937) 1775 (-1775) 0 0
def t2P1Q {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx 2905 (-3463) 1868 (-162) (-7677) 7984 (-4424) 4290 (-1225) 0
def t2P2Q {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx (-1402) 1020 (-410) 162 4425 (-2871) 1459 (-3766) 134 1225
def t2P3Q {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg3 ops ctx (-181) 1120 (-238) (-162) (-790) (-942) 13 1212 0 0
def t2DenWQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg4 ops ctx 97 274 635 (-6539) 4510 5393 (-16161) 27004 (-16912) 1921 (-7613) 18380 (-23348) 11863
def t2E1wQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg4 ops ctx 0 194 548 (-5690) 5033 4438 (-13944) 24072 (-16383) 2244 (-8770) 18505 (-22239) 11272
def t2E2wQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg4 ops ctx 0 0 97 (-1279) 1397 1165 (-3793) 6670 (-4824) 850 (-3187) 6211 (-7052) 3505
def t2E3wQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg4 ops ctx 0 0 0 (-90) 116 90 (-308) 554 (-431) 102 (-360) 668 (-711) 354
def t2E1ywQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg4 ops ctx 0 (-194) 1101 (-2162) 2808 2834 (-10531) 11524 (-8440) 1955 (-3653) 7048 (-6814) 4540
def t2E2ywQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg4 ops ctx 0 (-97) 211 (-54) 566 207 (-1652) 959 (-1420) 799 410 (-1095) 1304 230
def t2E3ywQ {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : Q3 S := mkQ3Deg4 ops ctx 0 0 0 (-26) 52 (-71) 14 (-8) (-104) 119 260 (-482) 410 (-52)

theorem eval_mkQ3Deg3 {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0)
    (c00 c01 c02 c03 c10 c11 c12 c20 c21 c30 : ℤ) :
    Q3.eval (mkQ3Deg3 (ringOps R) (Q3.mkCtx (ringOps R) y) c00 c01 c02 c03 c10 c11 c12 c20 c21 c30) x =
      c30 * x ^ 3 + c21 * x ^ 2 * y + c20 * x ^ 2 + c12 * x * y ^ 2 + c11 * x * y + c10 * x
        + c03 * y ^ 3 + c02 * y ^ 2 + c01 * y + c00 := by
  have h3 := Q3.x_cube_red hQ; have hy : (Q3.mkCtx (ringOps R) y).y = y := rfl
  simp only [mkQ3Deg3, Q3.qAdd, Q3.qScale, Q3.eval, ringOps] at h3 hy ⊢; rw [hy]; linear_combination -(c30 : R) * h3

theorem eval_mkQ3Deg4 {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0)
    (c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00 : ℤ) :
    Q3.eval (mkQ3Deg4 (ringOps R) (Q3.mkCtx (ringOps R) y) c40 c31 c22 c21 c20 c13 c12 c11 c10 c04 c03 c02 c01 c00) x =
      c40 * x ^ 4 + c31 * x ^ 3 * y + c22 * x ^ 2 * y ^ 2 + c21 * x ^ 2 * y + c20 * x ^ 2
        + c13 * x * y ^ 3 + c12 * x * y ^ 2 + c11 * x * y + c10 * x
        + c04 * y ^ 4 + c03 * y ^ 3 + c02 * y ^ 2 + c01 * y + c00 := by
  have h3 := Q3.x_cube_red hQ; have h4 := Q3.x_fourth_red hQ; have hy : (Q3.mkCtx (ringOps R) y).y = y := rfl
  simp only [mkQ3Deg4, Q3.qAdd, Q3.qScale, Q3.eval, ringOps] at h3 h4 hy ⊢; rw [hy]
  linear_combination -(c31 : R) * y * h3 - (c40 : R) * h4

theorem eval_t2DenQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2DenQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2Den x y 1 := by rw [t2DenQ, eval_mkQ3Deg3 hQ]; unfold t2Den; ring
theorem eval_t2E1zQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2E1zQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2E1z x y 1 := by rw [t2E1zQ, eval_mkQ3Deg3 hQ]; unfold t2E1z; ring
theorem eval_t2E2zQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2E2zQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2E2z x y 1 := by rw [t2E2zQ, eval_mkQ3Deg3 hQ]; unfold t2E2z; ring
theorem eval_t2E3zQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2E3zQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2E3z x y 1 := by rw [t2E3zQ, eval_mkQ3Deg3 hQ]; unfold t2E3z; ring
theorem eval_t2P0Q {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2P0Q (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2P0 x y 1 := by rw [t2P0Q, eval_mkQ3Deg3 hQ]; unfold t2P0; ring
theorem eval_t2P1Q {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2P1Q (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2P1 x y 1 := by rw [t2P1Q, eval_mkQ3Deg3 hQ]; unfold t2P1; ring
theorem eval_t2P2Q {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2P2Q (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2P2 x y 1 := by rw [t2P2Q, eval_mkQ3Deg3 hQ]; unfold t2P2; ring
theorem eval_t2P3Q {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2P3Q (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2P3 x y 1 := by rw [t2P3Q, eval_mkQ3Deg3 hQ]; unfold t2P3; ring
theorem eval_t2DenWQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2DenWQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2DenW x y 1 := by rw [t2DenWQ, eval_mkQ3Deg4 hQ]; unfold t2DenW; ring
theorem eval_t2E1wQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2E1wQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2E1w x y 1 := by rw [t2E1wQ, eval_mkQ3Deg4 hQ]; unfold t2E1w; ring
theorem eval_t2E2wQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2E2wQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2E2w x y 1 := by rw [t2E2wQ, eval_mkQ3Deg4 hQ]; unfold t2E2w; ring
theorem eval_t2E3wQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2E3wQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2E3w x y 1 := by rw [t2E3wQ, eval_mkQ3Deg4 hQ]; unfold t2E3w; ring
theorem eval_t2E1ywQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2E1ywQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2E1yw x y 1 := by rw [t2E1ywQ, eval_mkQ3Deg4 hQ]; unfold t2E1yw; ring
theorem eval_t2E2ywQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2E2ywQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2E2yw x y 1 := by rw [t2E2ywQ, eval_mkQ3Deg4 hQ]; unfold t2E2yw; ring
theorem eval_t2E3ywQ {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) : Q3.eval (t2E3ywQ (ringOps R) (Q3.mkCtx (ringOps R) y)) x = t2E3yw x y 1 := by rw [t2E3ywQ, eval_mkQ3Deg4 hQ]; unfold t2E3yw; ring

/-! ## Section 4: `ZPoly` Polynomials in `z'` over `Q3 S` and Horner Pseudo-Reduction -/

namespace ZPoly

def evalLo {R : Type u} [CommRing R] (x z' : R) : List (Q3 R) → R
  | [] => 0
  | a :: as => Q3.eval a x + z' * evalLo x z' as

def loAdd {S : Type u} (ops : RingOps S) : List (Q3 S) → List (Q3 S) → List (Q3 S)
  | [], b => b | a, [] => a | a :: as, b :: bs => Q3.qAdd ops a b :: loAdd ops as bs
def loSub {S : Type u} (ops : RingOps S) : List (Q3 S) → List (Q3 S) → List (Q3 S)
  | [], b => b.map (Q3.qNeg ops) | a, [] => a | a :: as, b :: bs => Q3.qSub ops a b :: loSub ops as bs
def loScale {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (s : Q3 S) (p : List (Q3 S)) : List (Q3 S) :=
  p.map (Q3.qMul ops ctx s)
def loScaleInt {S : Type u} (ops : RingOps S) (k : ℤ) (p : List (Q3 S)) : List (Q3 S) :=
  if k == 0 then [] else p.map (Q3.qScale ops k)
def loMul {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) : List (Q3 S) → List (Q3 S) → List (Q3 S)
  | [], _ => [] | a :: as, b => loAdd ops (loScale ops ctx a b) (Q3.zero ops :: loMul ops ctx as b)
def loMulInt {S : Type u} (ops : RingOps S) : List ℤ → List (Q3 S) → List (Q3 S)
  | [], _ => [] | k :: ks, b => loAdd ops (loScaleInt ops k b) (Q3.zero ops :: loMulInt ops ks b)
def mapList {S : Type u} {T : Type v} (φ : S → T) (p : List (Q3 S)) : List (Q3 T) := p.map (Q3.map φ)

theorem mapList_nil {S : Type u} {T : Type v} (φ : S → T) : mapList φ [] = [] := rfl
theorem mapList_cons {S : Type u} {T : Type v} (φ : S → T) (a : Q3 S) (as : List (Q3 S)) :
    mapList φ (a :: as) = Q3.map φ a :: mapList φ as := rfl

def premHornerAux {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S)
    (den e1 e2 e3 : Q3 S) : List (Q3 S) → Q3 S × Q3 S × Q3 S × Q3 S
  | [] => (Q3.zero ops, Q3.zero ops, Q3.zero ops, Q3.one ops)
  | [a0] => (a0, Q3.zero ops, Q3.zero ops, Q3.one ops)
  | [a0, a1] => (a0, a1, Q3.zero ops, Q3.one ops)
  | [a0, a1, a2] => (a0, a1, a2, Q3.one ops)
  | a :: b :: c :: d :: rest =>
    match premHornerAux ops ctx den e1 e2 e3 (b :: c :: d :: rest) with
    | (r0, r1, r2, dPow) =>
      Q3.bindQ3 ops (Q3.qMul ops ctx den dPow) fun dPow' =>
      Q3.bindQ3 ops (Q3.qAdd ops (Q3.qMul ops ctx dPow' a) (Q3.qMul ops ctx r2 e3)) fun s0 =>
      Q3.bindQ3 ops (Q3.qSub ops (Q3.qMul ops ctx den r0) (Q3.qMul ops ctx r2 e2)) fun s1 =>
      Q3.bindQ3 ops (Q3.qAdd ops (Q3.qMul ops ctx den r1) (Q3.qMul ops ctx r2 e1)) fun s2 =>
        (s0, s1, s2, dPow')

def premHorner {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (p : List (Q3 S)) : Q3 S × Q3 S × Q3 S :=
  Q3.bindQ3 ops (t2DenQ ops ctx) fun den => Q3.bindQ3 ops (t2E1zQ ops ctx) fun e1 =>
  Q3.bindQ3 ops (t2E2zQ ops ctx) fun e2 => Q3.bindQ3 ops (t2E3zQ ops ctx) fun e3 =>
    let r := premHornerAux ops ctx den e1 e2 e3 p; (r.1, r.2.1, r.2.2.1)

section Maps
variable {S : Type u} {T : Type v} {ops₁ : RingOps S} {ops₂ : RingOps T} {φ : S → T}
theorem mapList_loAdd (hφ : RingOpsHom ops₁ ops₂ φ) (p q : List (Q3 S)) :
    mapList φ (loAdd ops₁ p q) = loAdd ops₂ (mapList φ p) (mapList φ q) := by
  induction p generalizing q with
  | nil => simp [mapList_nil, loAdd]
  | cons a as ih => cases q with
    | nil => simp [mapList_nil, mapList_cons, loAdd]
    | cons b bs => simp only [loAdd, mapList_cons, Q3.map_qAdd hφ]; exact congrArg _ (ih bs)
theorem mapList_loSub (hφ : RingOpsHom ops₁ ops₂ φ) (p q : List (Q3 S)) :
    mapList φ (loSub ops₁ p q) = loSub ops₂ (mapList φ p) (mapList φ q) := by
  induction p generalizing q with
  | nil => simp only [mapList, loSub, List.map_nil, List.map_map]; congr 1; funext u; exact Q3.map_qNeg hφ u
  | cons a as ih => cases q with
    | nil => simp [mapList_nil, mapList_cons, loSub]
    | cons b bs => simp only [loSub, mapList_cons, Q3.map_qSub hφ]; exact congrArg _ (ih bs)
theorem mapList_loScale (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) (s : Q3 S) (p : List (Q3 S)) :
    mapList φ (loScale ops₁ ctx s p) = loScale ops₂ (Q3.mapCtx φ ctx) (Q3.map φ s) (mapList φ p) := by
  induction p with
  | nil => rfl
  | cons a as ih => simp only [loScale, mapList_cons, List.map_cons, Q3.map_qMul hφ] at ih ⊢; exact congrArg _ ih
theorem mapList_loScaleInt (hφ : RingOpsHom ops₁ ops₂ φ) (k : ℤ) (p : List (Q3 S)) :
    mapList φ (loScaleInt ops₁ k p) = loScaleInt ops₂ k (mapList φ p) := by
  unfold loScaleInt; by_cases hk : (k == 0) = true
  · simp [hk, mapList_nil]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, mapList, List.map_map]; congr 1; funext u; exact Q3.map_qScale hφ k u
theorem mapList_loMul (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) (p q : List (Q3 S)) :
    mapList φ (loMul ops₁ ctx p q) = loMul ops₂ (Q3.mapCtx φ ctx) (mapList φ p) (mapList φ q) := by
  induction p with
  | nil => rfl
  | cons a as ih => simp only [loMul, mapList_loAdd hφ, mapList_loScale hφ, mapList_cons, Q3.map_zero hφ, ih]
theorem mapList_loMulInt (hφ : RingOpsHom ops₁ ops₂ φ) (zs : List ℤ) (p : List (Q3 S)) :
    mapList φ (loMulInt ops₁ zs p) = loMulInt ops₂ zs (mapList φ p) := by
  induction zs with
  | nil => rfl
  | cons k ks ih => simp only [loMulInt, mapList_loAdd hφ, mapList_loScaleInt hφ, mapList_cons, Q3.map_zero hφ, ih]
theorem map_premHornerAux (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S)
    (den e1 e2 e3 : Q3 S) (p : List (Q3 S)) :
    let r := premHornerAux ops₁ ctx den e1 e2 e3 p
    (Q3.map φ r.1, Q3.map φ r.2.1, Q3.map φ r.2.2.1, Q3.map φ r.2.2.2) =
      premHornerAux ops₂ (Q3.mapCtx φ ctx) (Q3.map φ den) (Q3.map φ e1) (Q3.map φ e2)
        (Q3.map φ e3) (mapList φ p) := by
  induction p with
  | nil => simp [premHornerAux, mapList_nil, Q3.map_zero hφ, Q3.map_one hφ]
  | cons a rest ih =>
    rcases rest with _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩
    · simp [premHornerAux, mapList_cons, mapList_nil, Q3.map_zero hφ, Q3.map_one hφ]
    · simp [premHornerAux, mapList_cons, mapList_nil, Q3.map_zero hφ, Q3.map_one hφ]
    · simp [premHornerAux, mapList_cons, mapList_nil, Q3.map_one hφ]
    · dsimp only; conv_rhs => rw [mapList_cons, mapList_cons, mapList_cons, mapList_cons]
      rw [premHornerAux, premHornerAux]
      rcases h1 : premHornerAux ops₁ ctx den e1 e2 e3 (b :: c :: d :: tail) with ⟨r0, r1, r2, dPow⟩
      simp only [h1, mapList_cons] at ih ⊢; rw [← ih]
      simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂,
        Q3.map_qAdd hφ, Q3.map_qSub hφ, Q3.map_qMul hφ]
theorem map_premHorner (hφ : RingOpsHom ops₁ ops₂ φ) (ctx : Q3Ctx S) (p : List (Q3 S)) :
    let r := premHorner ops₁ ctx p
    (Q3.map φ r.1, Q3.map φ r.2.1, Q3.map φ r.2.2) = premHorner ops₂ (Q3.mapCtx φ ctx) (mapList φ p) := by
  dsimp only [premHorner]
  simp only [Q3.bindQ3_eq ops₁ hφ.bind_eq₁, Q3.bindQ3_eq ops₂ hφ.bind_eq₂]
  have haux := map_premHornerAux hφ ctx (t2DenQ ops₁ ctx) (t2E1zQ ops₁ ctx) (t2E2zQ ops₁ ctx) (t2E3zQ ops₁ ctx) p
  dsimp only at haux; simp only [t2DenQ, t2E1zQ, t2E2zQ, t2E3zQ, map_mkQ3Deg3 hφ] at haux
  rcases hL : premHornerAux ops₁ ctx (t2DenQ ops₁ ctx) (t2E1zQ ops₁ ctx) (t2E2zQ ops₁ ctx) (t2E3zQ ops₁ ctx) p with ⟨a0, a1, a2, ad⟩
  rcases hR : premHornerAux ops₂ (Q3.mapCtx φ ctx) (t2DenQ ops₂ (Q3.mapCtx φ ctx)) (t2E1zQ ops₂ (Q3.mapCtx φ ctx))
      (t2E2zQ ops₂ (Q3.mapCtx φ ctx)) (t2E3zQ ops₂ (Q3.mapCtx φ ctx)) (mapList φ p) with ⟨b0, b1, b2, bd⟩
  simp only [t2DenQ, t2E1zQ, t2E2zQ, t2E3zQ] at hL hR; rw [hL, hR] at haux
  simp only [Prod.mk.injEq] at haux ⊢; exact ⟨haux.1, haux.2.1, haux.2.2.1⟩
end Maps

theorem evalLo_add {R : Type u} [CommRing R] (x z' : R) (p q : List (Q3 R)) :
    evalLo x z' (loAdd (ringOps R) p q) = evalLo x z' p + evalLo x z' q := by
  induction p generalizing q with
  | nil => simp [loAdd, evalLo]
  | cons a as ih => cases q with | nil => simp [loAdd, evalLo] | cons b bs => simp only [loAdd, evalLo, Q3.eval_qAdd, ih]; ring
theorem evalLo_map_neg {R : Type u} [CommRing R] (x z' : R) (q : List (Q3 R)) :
    evalLo x z' (q.map (Q3.qNeg (ringOps R))) = -evalLo x z' q := by
  induction q with | nil => simp [evalLo] | cons b bs ih => simp only [List.map_cons, evalLo, Q3.eval_qNeg, ih]; ring
theorem evalLo_sub {R : Type u} [CommRing R] (x z' : R) (p q : List (Q3 R)) :
    evalLo x z' (loSub (ringOps R) p q) = evalLo x z' p - evalLo x z' q := by
  induction p generalizing q with
  | nil => simp [loSub, evalLo, evalLo_map_neg]
  | cons a as ih => cases q with | nil => simp [loSub, evalLo] | cons b bs => simp only [loSub, evalLo, Q3.eval_qSub, ih]; ring
theorem evalLo_scale {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0)
    (z' : R) (s : Q3 R) (p : List (Q3 R)) :
    evalLo x z' (loScale (ringOps R) (Q3.mkCtx (ringOps R) y) s p) = Q3.eval s x * evalLo x z' p := by
  induction p with
  | nil => simp [loScale, evalLo]
  | cons a as ih => simp only [loScale, List.map_cons, evalLo, Q3.eval_qMul hQ] at ih ⊢; rw [ih]; ring
theorem evalLo_scaleInt {R : Type u} [CommRing R] (x z' : R) (k : ℤ) (p : List (Q3 R)) :
    evalLo x z' (loScaleInt (ringOps R) k p) = (k : R) * evalLo x z' p := by
  unfold loScaleInt; by_cases hk : (k == 0) = true
  · have hk0 : k = 0 := beq_iff_eq.mp hk; simp [hk0, evalLo]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    induction p with | nil => simp [evalLo] | cons a as ih => simp only [List.map_cons, evalLo, Q3.eval_qScale, ih]; ring
theorem evalLo_mul {R : Type u} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0)
    (z' : R) (p q : List (Q3 R)) :
    evalLo x z' (loMul (ringOps R) (Q3.mkCtx (ringOps R) y) p q) = evalLo x z' p * evalLo x z' q := by
  induction p with
  | nil => simp [loMul, evalLo]
  | cons a as ih => simp only [loMul, evalLo_add, evalLo_scale hQ, evalLo, Q3.eval_zero, zero_add, ih]; ring

def evalIntList {R : Type u} [CommRing R] (z' : R) : List ℤ → R
  | [] => 0 | k :: ks => (k : R) + z' * evalIntList z' ks

theorem evalLo_mulInt {R : Type u} [CommRing R] (x z' : R) (zs : List ℤ) (p : List (Q3 R)) :
    evalLo x z' (loMulInt (ringOps R) zs p) = evalIntList z' zs * evalLo x z' p := by
  induction zs with
  | nil => simp [loMulInt, evalLo, evalIntList]
  | cons k ks ih => simp only [loMulInt, evalLo_add, evalLo_scaleInt, evalLo, evalIntList, Q3.eval_zero, zero_add, ih]; ring

theorem eval_premHornerAux {R : Type u} [CommRing R] {x y z' : R}
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (p : List (Q3 R)) :
    let ctx := Q3.mkCtx (ringOps R) y
    let r := premHornerAux (ringOps R) ctx (t2DenQ (ringOps R) ctx) (t2E1zQ (ringOps R) ctx)
      (t2E2zQ (ringOps R) ctx) (t2E3zQ (ringOps R) ctx) p
    Q3.eval r.1 x + Q3.eval r.2.1 x * z' + Q3.eval r.2.2.1 x * z' ^ 2 = Q3.eval r.2.2.2 x * evalLo x z' p ∧
    Q3.eval r.2.2.2 x = (t2Den x y 1) ^ (p.length - 3) := by
  induction p with
  | nil => simp [premHornerAux, evalLo]
  | cons a rest ih =>
    rcases rest with _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩
    · simp [premHornerAux, evalLo]
    · simp [premHornerAux, evalLo]; ring
    · simp [premHornerAux, evalLo]; ring
    · dsimp only [premHornerAux]
      rcases h1 : premHornerAux (ringOps R) (Q3.mkCtx (ringOps R) y)
          (t2DenQ (ringOps R) (Q3.mkCtx (ringOps R) y)) (t2E1zQ (ringOps R) (Q3.mkCtx (ringOps R) y))
          (t2E2zQ (ringOps R) (Q3.mkCtx (ringOps R) y)) (t2E3zQ (ringOps R) (Q3.mkCtx (ringOps R) y))
          (b :: c :: d :: tail) with ⟨r0, r1, r2, dPow⟩
      simp only [h1] at ih
      have hbind : ∀ (u : Q3 R) {α : Type u} (f : Q3 R → α), Q3.bindQ3 (ringOps R) u f = f u :=
        fun u _ f => Q3.bindQ3_eq (ringOps R) (fun _ _ => rfl) u f
      simp only [hbind, Q3.eval_qAdd, Q3.eval_qSub, Q3.eval_qMul hQ,
        eval_t2DenQ hQ, eval_t2E1zQ hQ, eval_t2E2zQ hQ, eval_t2E3zQ hQ]
      constructor
      · have hlo : evalLo x z' (a :: b :: c :: d :: tail) = Q3.eval a x + z' * evalLo x z' (b :: c :: d :: tail) := rfl
        rw [hlo]; have hC' : t2Den x y 1 * z' ^ 3 - t2E1z x y 1 * z' ^ 2 + t2E2z x y 1 * z' - t2E3z x y 1 = 0 := hC
        linear_combination t2Den x y 1 * z' * ih.1 - Q3.eval r2 x * hC'
      · rw [ih.2, show (a :: b :: c :: d :: tail).length - 3 = (b :: c :: d :: tail).length - 3 + 1 by simp, pow_succ]; ring

theorem eval_premHorner {R : Type u} [CommRing R] {x y z' : R}
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (p : List (Q3 R)) :
    let r := premHorner (ringOps R) (Q3.mkCtx (ringOps R) y) p
    Q3.eval r.1 x + Q3.eval r.2.1 x * z' + Q3.eval r.2.2 x * z' ^ 2 =
      (t2Den x y 1) ^ (p.length - 3) * evalLo x z' p := by
  have h := eval_premHornerAux hQ hC p
  have hbind : ∀ (a : Q3 R) {α : Type u} (f : Q3 R → α), Q3.bindQ3 (ringOps R) a f = f a :=
    fun a _ f => Q3.bindQ3_eq (ringOps R) (fun _ _ => rfl) a f
  dsimp only [premHorner]; simp only [hbind]; rw [h.1, h.2]

def HasPow10List (e : ℕ) (p : List (Q3 (Polynomial ℤ))) : Prop := ∀ a ∈ p, Q3.HasPow10 e a
theorem HasPow10List.mono {e1 e2 : ℕ} (h : e1 ≤ e2) {p : List (Q3 (Polynomial ℤ))} (hp : HasPow10List e1 p) :
    HasPow10List e2 p := fun a ha => (hp a ha).mono h
theorem HasPow10List.nil (e : ℕ) : HasPow10List e [] := by simp [HasPow10List]
theorem HasPow10List.cons {e : ℕ} {a : Q3 (Polynomial ℤ)} {as : List (Q3 (Polynomial ℤ))}
    (ha : Q3.HasPow10 e a) (has : HasPow10List e as) : HasPow10List e (a :: as) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hmem; exact ha; exact has x hmem
theorem HasPow10List.loAdd {e1 e2 : ℕ} {p q : List (Q3 (Polynomial ℤ))} (hp : HasPow10List e1 p) (hq : HasPow10List e2 q) :
    HasPow10List (max e1 e2 + 1) (ZPoly.loAdd (ringOps (Polynomial ℤ)) p q) := by
  induction p generalizing q with
  | nil => exact hq.mono (by omega)
  | cons a as ih => cases q with
    | nil => exact hp.mono (by omega)
    | cons b bs =>
      simp only [ZPoly.loAdd]
      exact HasPow10List.cons ((hp a (by simp)).qAdd (hq b (by simp)))
        (ih (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])))
theorem HasPow10List.loSub {e1 e2 : ℕ} {p q : List (Q3 (Polynomial ℤ))} (hp : HasPow10List e1 p) (hq : HasPow10List e2 q) :
    HasPow10List (max e1 e2 + 1) (ZPoly.loSub (ringOps (Polynomial ℤ)) p q) := by
  induction p generalizing q with
  | nil => intro x hx; simp only [ZPoly.loSub, List.mem_map] at hx; rcases hx with ⟨b, hb, rfl⟩; exact (hq b hb).qNeg.mono (by omega)
  | cons a as ih => cases q with
    | nil => exact hp.mono (by omega)
    | cons b bs =>
      simp only [ZPoly.loSub]
      exact HasPow10List.cons ((hp a (by simp)).qSub (hq b (by simp)))
        (ih (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])))
theorem HasPow10List.loScale {es ep : ℕ} {s : Q3 (Polynomial ℤ)} {p : List (Q3 (Polynomial ℤ))}
    (hs : Q3.HasPow10 es s) (hp : HasPow10List ep p) :
    HasPow10List (es + ep + 2) (ZPoly.loScale (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X) s p) := by
  intro x hx; simp only [ZPoly.loScale, List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩; exact hs.qMul (hp a ha)
theorem HasPow10List.loScaleInt {ep ek : ℕ} (k : ℤ) (hk : k.natAbs ≤ 10 ^ ek) {p : List (Q3 (Polynomial ℤ))}
    (hp : HasPow10List ep p) : HasPow10List (ek + ep) (ZPoly.loScaleInt (ringOps (Polynomial ℤ)) k p) := by
  unfold ZPoly.loScaleInt; by_cases h0 : (k == 0) = true
  · simp [h0, HasPow10List]
  · intro x hx; simp only [h0, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩; exact (hp a ha).qScale k hk
theorem HasPow10List.loMul {e1 e2 : ℕ} {p q : List (Q3 (Polynomial ℤ))} (hp : HasPow10List e1 p) (hq : HasPow10List e2 q) :
    HasPow10List (e1 + e2 + 2 + p.length)
      (ZPoly.loMul (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X) p q) := by
  induction p with
  | nil => exact HasPow10List.nil _
  | cons a as ih =>
    have h1 := (HasPow10List.loScale (hp a (by simp)) hq).mono (show e1 + e2 + 2 ≤ e1 + e2 + 2 + as.length by omega)
    have h2 : HasPow10List (e1 + e2 + 2 + as.length) (Q3.zero (ringOps (Polynomial ℤ)) ::
        ZPoly.loMul (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X) as q) :=
      HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ih (fun x hx => hp x (by simp [hx])))
    exact (h1.loAdd h2).mono (by simp)
theorem HasPow10List.loMulInt {ep ez : ℕ} (zs : List ℤ) (hz : ∀ k ∈ zs, k.natAbs ≤ 10 ^ ez)
    {p : List (Q3 (Polynomial ℤ))} (hp : HasPow10List ep p) :
    HasPow10List (ez + ep + zs.length) (ZPoly.loMulInt (ringOps (Polynomial ℤ)) zs p) := by
  induction zs with
  | nil => exact HasPow10List.nil _
  | cons k ks ih =>
    have h1 := (HasPow10List.loScaleInt k (hz k (by simp)) hp).mono (show ez + ep ≤ ez + ep + ks.length by omega)
    have h2 : HasPow10List (ez + ep + ks.length) (Q3.zero (ringOps (Polynomial ℤ)) ::
        ZPoly.loMulInt (ringOps (Polynomial ℤ)) ks p) :=
      HasPow10List.cons (Q3.HasPow10.zero.mono (by omega)) (ih (fun u hu => hz u (by simp [hu])))
    exact (h1.loAdd h2).mono (by simp)

private lemma hasL1_t2DenQ : Q3.HasL1 501 (t2DenQ (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X)) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
private lemma hasL1_t2E1zQ : Q3.HasL1 1110 (t2E1zQ (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X)) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
private lemma hasL1_t2E2zQ : Q3.HasL1 760 (t2E2zQ (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X)) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
private lemma hasL1_t2E3zQ : Q3.HasL1 165 (t2E3zQ (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X)) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)

theorem HasPow10List.premHornerAux {e : ℕ} {p : List (Q3 (Polynomial ℤ))} (hp : HasPow10List e p) :
    let ops := ringOps (Polynomial ℤ); let ctx := Q3.mkCtx ops Polynomial.X
    let r := ZPoly.premHornerAux ops ctx (t2DenQ ops ctx) (t2E1zQ ops ctx) (t2E2zQ ops ctx) (t2E3zQ ops ctx) p
    Q3.HasPow10 (e + 6 * (p.length - 3)) r.1 ∧ Q3.HasPow10 (e + 6 * (p.length - 3)) r.2.1 ∧
    Q3.HasPow10 (e + 6 * (p.length - 3)) r.2.2.1 ∧ Q3.HasPow10 (6 * (p.length - 3)) r.2.2.2 := by
  have hd := hasL1_t2DenQ; have h1 := hasL1_t2E1zQ; have h2 := hasL1_t2E2zQ; have h3 := hasL1_t2E3zQ
  induction p with
  | nil => exact ⟨Q3.HasPow10.zero.mono (by omega), Q3.HasPow10.zero.mono (by omega), Q3.HasPow10.zero.mono (by omega), Q3.HasPow10.one.mono (by omega)⟩
  | cons a rest ih =>
    rcases rest with _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩
    · exact ⟨hp a (by simp), Q3.HasPow10.zero.mono (by omega), Q3.HasPow10.zero.mono (by omega), Q3.HasPow10.one.mono (by omega)⟩
    · exact ⟨hp a (by simp), hp b (by simp), Q3.HasPow10.zero.mono (by omega), Q3.HasPow10.one.mono (by omega)⟩
    · exact ⟨hp a (by simp), hp b (by simp), hp c (by simp), Q3.HasPow10.one.mono (by omega)⟩
    · have ih' := ih (fun x hx => hp x (by simp [hx]))
      dsimp only [ZPoly.premHornerAux]
      rcases hrec : ZPoly.premHornerAux (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X)
          (t2DenQ (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X))
          (t2E1zQ (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X))
          (t2E2zQ (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X))
          (t2E3zQ (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X))
          (b :: c :: d :: tail) with ⟨r0, r1, r2, dPow⟩
      simp only [hrec] at ih'; rcases ih' with ⟨hr0, hr1, hr2, hdp⟩
      set k := (b :: c :: d :: tail).length - 3
      have hlen : (a :: b :: c :: d :: tail).length - 3 = k + 1 := by simp [k]
      have hdPow_raw := Q3.HasL1.qMul hd hdp
      have h10_6 : 10 ^ (6 * (k + 1)) = 1000000 * 10 ^ (6 * k) := by rw [Nat.mul_add, pow_add, mul_comm]; rfl
      have h10_e6 : 10 ^ (e + 6 * (k + 1)) = 1000000 * 10 ^ (e + 6 * k) := by
        rw [show e + 6 * (k + 1) = (e + 6 * k) + 6 by omega, pow_add, mul_comm]; rfl
      have hs0 := Q3.HasL1.qAdd (Q3.HasL1.qMul hdPow_raw (hp a (by simp))) (Q3.HasL1.qMul hr2 h3)
      have hs1 := Q3.HasL1.qSub (Q3.HasL1.qMul hd hr0) (Q3.HasL1.qMul hr2 h2)
      have hs2 := Q3.HasL1.qAdd (Q3.HasL1.qMul hd hr1) (Q3.HasL1.qMul hr2 h1)
      have hbind : ∀ (u : Q3 (Polynomial ℤ)) {α : Type} (f : Q3 (Polynomial ℤ) → α),
          Q3.bindQ3 (ringOps (Polynomial ℤ)) u f = f u := fun u _ f => Q3.bindQ3_eq (ringOps (Polynomial ℤ)) (fun _ _ => rfl) u f
      simp only [hbind]; rw [hlen]
      refine ⟨hs0.mono ?_, hs1.mono ?_, hs2.mono ?_, hdPow_raw.mono ?_⟩
      · rw [h10_e6, show 10 ^ (e + 6 * k) = 10 ^ (6 * k) * 10 ^ e by rw [pow_add, mul_comm]]
        set t := 10 ^ (6 * k) * 10 ^ e
        have h1' : 31 * (501 * 10 ^ (6 * k)) * 10 ^ e = 15531 * t := by ring
        rw [h1']; omega
      · rw [h10_e6]; set t := 10 ^ (e + 6 * k); omega
      · rw [h10_e6]; set t := 10 ^ (e + 6 * k); omega
      · rw [h10_6]; set t := 10 ^ (6 * k); omega

theorem HasPow10List.premHorner {e : ℕ} {p : List (Q3 (Polynomial ℤ))} (hp : HasPow10List e p) :
    let r := ZPoly.premHorner (ringOps (Polynomial ℤ)) (Q3.mkCtx (ringOps (Polynomial ℤ)) Polynomial.X) p
    Q3.HasPow10 (e + 6 * (p.length - 3)) r.1 ∧ Q3.HasPow10 (e + 6 * (p.length - 3)) r.2.1 ∧
    Q3.HasPow10 (e + 6 * (p.length - 3)) r.2.2 := by
  have h := HasPow10List.premHornerAux hp
  have hbind : ∀ (u : Q3 (Polynomial ℤ)) {α : Type} (f : Q3 (Polynomial ℤ) → α),
      Q3.bindQ3 (ringOps (Polynomial ℤ)) u f = f u := fun u _ f => Q3.bindQ3_eq (ringOps (Polynomial ℤ)) (fun _ _ => rfl) u f
  dsimp only [ZPoly.premHorner]; simp only [hbind]; exact ⟨h.1, h.2.1, h.2.2.1⟩

end ZPoly

/-! ## Section 5: Length Lemmas and 1-Point `evalPremOne` Bridge -/

noncomputable abbrev pOps : RingOps (Polynomial ℤ) := ringOps (Polynomial ℤ)
noncomputable abbrev pCtx : Q3Ctx (Polynomial ℤ) := Q3.mkCtx pOps Polynomial.X

theorem hasPow10_t2DenQ : Q3.HasPow10 4 (t2DenQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
theorem hasPow10_t2E1zQ : Q3.HasPow10 4 (t2E1zQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
theorem hasPow10_t2E2zQ : Q3.HasPow10 4 (t2E2zQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
theorem hasPow10_t2E3zQ : Q3.HasPow10 4 (t2E3zQ pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)
theorem hasPow10_t2P3Q : Q3.HasPow10 4 (t2P3Q pOps pCtx) := (hasL1_mkQ3Deg3 _ _ _ _ _ _ _ _ _ _).mono (by decide)

lemma len_loAdd_le {S : Type u} (ops : RingOps S) (p q : List (Q3 S)) : (ZPoly.loAdd ops p q).length ≤ max p.length q.length := by
  induction p generalizing q with | nil => simp [ZPoly.loAdd] | cons a as ih => cases q with | nil => simp [ZPoly.loAdd] | cons b bs => simp [ZPoly.loAdd]; have := ih bs; omega
lemma len_loSub_le {S : Type u} (ops : RingOps S) (p q : List (Q3 S)) : (ZPoly.loSub ops p q).length ≤ max p.length q.length := by
  induction p generalizing q with | nil => simp [ZPoly.loSub] | cons a as ih => cases q with | nil => simp [ZPoly.loSub] | cons b bs => simp [ZPoly.loSub]; have := ih bs; omega
lemma len_loScale {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (s : Q3 S) (p : List (Q3 S)) : (ZPoly.loScale ops ctx s p).length = p.length := List.length_map _
lemma len_loScaleInt_le {S : Type u} (ops : RingOps S) (k : ℤ) (p : List (Q3 S)) : (ZPoly.loScaleInt ops k p).length ≤ p.length := by unfold ZPoly.loScaleInt; split <;> simp
lemma len_loMul_tight {S : Type u} (ops : RingOps S) (ctx : Q3Ctx S) (a b : List (Q3 S)) (hb : b ≠ []) :
    (ZPoly.loMul ops ctx a b).length ≤ a.length + b.length - 1 := by
  induction a with
  | nil => simp [ZPoly.loMul]
  | cons x xs ih =>
    simp only [ZPoly.loMul]
    have h3 := len_loAdd_le ops (ZPoly.loScale ops ctx x b) (Q3.zero ops :: ZPoly.loMul ops ctx xs b)
    rw [len_loScale, List.length_cons] at h3
    cases xs with
    | nil =>
      simp only [ZPoly.loMul, List.length_nil, List.length_cons] at h3 ⊢
      have : 1 ≤ b.length := List.length_pos_of_ne_nil hb; omega
    | cons y ys => simp only [List.length_cons] at h3 ih ⊢; omega
lemma len_loMulInt_le {S : Type u} (ops : RingOps S) (zs : List ℤ) (p : List (Q3 S)) : (ZPoly.loMulInt ops zs p).length ≤ zs.length + p.length := by
  induction zs with | nil => simp [ZPoly.loMulInt] | cons k ks ih =>
    have h1 := len_loAdd_le ops (ZPoly.loScaleInt ops k p) (Q3.zero ops :: ZPoly.loMulInt ops ks p)
    have h2 := len_loScaleInt_le ops k p; simp only [ZPoly.loMulInt, List.length_cons] at h1 ⊢; omega

def evalPremOne {S : Type u} (ops : RingOps S) (F : Q3Ctx S → List (Q3 S)) (y : S) : Q3 S × Q3 S × Q3 S :=
  Q3.bindCtx ops (Q3.mkCtx ops y) fun ctx => Q3.bindList ops (F ctx) fun p => ZPoly.premHorner ops ctx p

def isZeroTripleZ (t : Q3 ℤ × Q3 ℤ × Q3 ℤ) : Bool :=
  t.1 == Q3.zero zOps && t.2.1 == Q3.zero zOps && t.2.2 == Q3.zero zOps

theorem premOne_poly_eq_zero
    (F_poly : List (Q3 (Polynomial ℤ))) (F_int : Q3Ctx ℤ → List (Q3 ℤ))
    (hspec : ∀ k : ℤ, ZPoly.mapList (Polynomial.evalRingHom k) F_poly = F_int (Q3.mkCtx zOps k))
    (e : ℕ) (hpow : ZPoly.HasPow10List e F_poly) (E : ℕ) (hE : e + 6 * (F_poly.length - 3) ≤ E)
    (hcheck : isZeroTripleZ (evalPremOne zOps F_int (Int.ofNat (Nat.pow 10 E))) = true) :
    ZPoly.premHorner pOps pCtx F_poly = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps) := by
  have hp := ZPoly.HasPow10List.premHorner hpow
  simp only [isZeroTripleZ, Bool.and_eq_true] at hcheck
  have hev : ∀ k : ℤ, let r := ZPoly.premHorner pOps pCtx F_poly
      (Q3.map (Polynomial.evalRingHom k) r.1, Q3.map (Polynomial.evalRingHom k) r.2.1,
       Q3.map (Polynomial.evalRingHom k) r.2.2) = evalPremOne zOps F_int k := fun k => by
    have hm := ZPoly.map_premHorner (ringOpsHom_evalZ k) pCtx F_poly
    dsimp only [evalPremOne] at hm ⊢; rw [Q3.bindCtx_eq zOps bindZ_eq, Q3.bindList_eq zOps bindZ_eq]
    have hctx : Q3.mapCtx (Polynomial.evalRingHom k) pCtx = Q3.mkCtx zOps k := by
      have := Q3.mapCtx_mkCtx (ringOpsHom_evalZ k) Polynomial.X; simpa using this
    rwa [hctx, hspec k] at hm
  exact Prod.ext (Q3.poly_eq_zero_of_kronecker _ (fun k => (evalPremOne zOps F_int k).1) (fun k => congrArg Prod.fst (hev k)) E (hp.1.mono hE) hcheck.1.1)
    (Prod.ext (Q3.poly_eq_zero_of_kronecker _ (fun k => (evalPremOne zOps F_int k).2.1) (fun k => congrArg (fun t => t.2.1) (hev k)) E (hp.2.1.mono hE) hcheck.1.2)
              (Q3.poly_eq_zero_of_kronecker _ (fun k => (evalPremOne zOps F_int k).2.2) (fun k => congrArg (fun t => t.2.2) (hev k)) E (hp.2.2.mono hE) hcheck.2))

theorem evalLo_zero_of_prem_poly_zero
    (F_poly : List (Q3 (Polynomial ℤ)))
    (h0 : ZPoly.premHorner pOps pCtx F_poly = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps))
    {R : Type u} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0)
    (F_R : List (Q3 R)) (hmap : F_R = ZPoly.mapList (Polynomial.eval₂RingHom (Int.castRingHom R) y) F_poly) :
    (t2Den x y 1) ^ (F_poly.length - 3) * ZPoly.evalLo x z' F_R = 0 := by
  let φ := Polynomial.eval₂RingHom (Int.castRingHom R) y; have hφ := ringOpsHom_of_ringHom φ
  have hpr := ZPoly.map_premHorner hφ pCtx F_poly; dsimp only at hpr
  have hctx : Q3.mapCtx φ pCtx = Q3.mkCtx (ringOps R) y := by have := Q3.mapCtx_mkCtx hφ Polynomial.X; simpa [φ] using this
  rw [h0, hctx, ← hmap, Q3.map_zero hφ] at hpr
  have hev := ZPoly.eval_premHorner hQ hC F_R; dsimp only at hev
  rw [← hpr, show F_R.length = F_poly.length by rw [hmap, ZPoly.mapList, List.length_map]] at hev
  simp only [Q3.eval_zero, zero_mul, add_zero] at hev
  exact hev.symm

end Stage2
end BdmtvSplitCartan13
