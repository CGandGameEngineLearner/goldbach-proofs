import Mathlib

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Zero-Coupling Contracts for `BdmtvSplitCartanThirteen`

Shared pure-Mathlib definitions for the smooth plane quartic model `Q_f` of `X_s^+(13)`,
its seven rational points `P_0, ..., P_6`, and the split Cartan 13-torsion predicate from the
official theorem statement. All four proof stages communicate strictly through these types.
-/

namespace BdmtvSplitCartan13

/-- The smooth plane quartic model `Q_f(X, Y, Z) = 0` of `X_s^+(13)` over `ℤ`
(Balakrishnan–Dogra–Müller–Tuitman–Vonk, Annals 2019). -/
def qfPoly {R : Type*} [CommRing R] (x y z : R) : R :=
  x ^ 3 * z - x ^ 2 * y ^ 2 - 3 * x ^ 2 * z ^ 2 + x * y ^ 3
    + 2 * x * y * z ^ 2 + x * z ^ 3 + y ^ 2 * z ^ 2 - 3 * y * z ^ 3 + z ^ 4

/-- Partial derivatives of `qfPoly`. -/
def qfDx {R : Type*} [CommRing R] (x y z : R) : R :=
  3 * x ^ 2 * z - 2 * x * y ^ 2 - 6 * x * z ^ 2 + y ^ 3 + 2 * y * z ^ 2 + z ^ 3

def qfDy {R : Type*} [CommRing R] (x y z : R) : R :=
  -2 * x ^ 2 * y + 3 * x * y ^ 2 + 2 * x * z ^ 2 + 2 * y * z ^ 2 - 3 * z ^ 3

def qfDz {R : Type*} [CommRing R] (x y z : R) : R :=
  x ^ 3 - 6 * x ^ 2 * z + 4 * x * y * z + 3 * x * z ^ 2 + 2 * y ^ 2 * z - 9 * y * z ^ 2 + 4 * z ^ 3

/-- Projective equality of triples `(x, y, z)` and `(a, b, c)` over a field `F`. -/
def ProjEq {F : Type*} [Field F] (x y z a b c : F) : Prop :=
  ∃ t : F, t ≠ 0 ∧ x = t * a ∧ y = t * b ∧ z = t * c

/-- The seven rational points of `Q_f(ℚ)` (one rational cusp `P_0` and six CM points `P_1..P_6`):
- `P_0 = (1 : 0 : 0)` (cusp)
- `P_1 = (0 : 1 : 0)` (`s = 3, h = 1`, `j = -884736000`)
- `P_2 = (1 : 1 : 0)` (`s = -7, h = -1`, `j = 54000`)
- `P_3 = (1 : 0 : 1)` (`s = -2, h = -1`, `j = -12288000`)
- `P_4 = (1 : 1 : 1)` (`s = -4, h = 1`, `j = 287496`)
- `P_5 = (1 : -1 : 1)` (`s = -6, h = -1`, `j = 1728`)
- `P_6 = (5 : 3 : 2)` (`s = -5, h = -1`, `j = 0`) -/
def IsSevenPt (x y z : ℚ) : Prop :=
  ProjEq x y z 1 0 0 ∨
  ProjEq x y z 0 1 0 ∨
  ProjEq x y z 1 1 0 ∨
  ProjEq x y z 1 0 1 ∨
  ProjEq x y z 1 1 1 ∨
  ProjEq x y z 1 (-1) 1 ∨
  ProjEq x y z 5 3 2

theorem qfPoly_P0 : qfPoly (1 : ℚ) 0 0 = 0 := by norm_num [qfPoly]
theorem qfPoly_P1 : qfPoly (0 : ℚ) 1 0 = 0 := by norm_num [qfPoly]
theorem qfPoly_P2 : qfPoly (1 : ℚ) 1 0 = 0 := by norm_num [qfPoly]
theorem qfPoly_P3 : qfPoly (1 : ℚ) 0 1 = 0 := by norm_num [qfPoly]
theorem qfPoly_P4 : qfPoly (1 : ℚ) 1 1 = 0 := by norm_num [qfPoly]
theorem qfPoly_P5 : qfPoly (1 : ℚ) (-1) 1 = 0 := by norm_num [qfPoly]
theorem qfPoly_P6 : qfPoly (5 : ℚ) 3 2 = 0 := by norm_num [qfPoly]

/-- Exact split Cartan normalizer hypothesis at `p = 13` matching the official statement. -/
noncomputable def HasSplitCartan13 (E : WeierstrassCurve ℚ) : Prop := by
  classical
  exact
    let p : ℕ := 13
    let K := AlgebraicClosure ℚ
    let T : AddSubgroup (E.toAffine.baseChange K).Point :=
      ((p : ℤ) • AddMonoidHom.id (E.toAffine.baseChange K).Point).ker
    let act (g : K ≃ₐ[ℚ] K) (P : T) : T :=
      let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
      ⟨h P.val, by
        change (p : ℤ) • h P.val = 0
        rw [← map_zsmul, show (p : ℤ) • P.val = 0 from P.property, map_zero]⟩
    ∃ (e : T ≃+ (Fin 2 → ZMod p)) (U V : Submodule (ZMod p) (Fin 2 → ZMod p)),
      U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V ∧
      ∀ g : K ≃ₐ[ℚ] K,
        let sends (D R : Submodule (ZMod p) (Fin 2 → ZMod p)) :=
          ∀ v ∈ D, e (act g (e.symm v)) ∈ R
        (sends U U ∧ sends V V) ∨ (sends U V ∧ sends V U)

end BdmtvSplitCartan13

end MergedPart0

section MergedPart1

/-!
# Stage 4 Foundation 2: Local `ψ₁, ψ₂` Polynomials, Vanishing Orders, and Global Height Forms

Defines the exact homogeneous polynomials `F4`, `G5`, and the `3 × 3` Hessian determinant
`hessQf` of `qfPoly` used in the two `p = 7` Quadratic Chabauty equations (`α₁ = 3*T₂ + 2`
and `α₂ = T₃ - T₂ = -T₂² - 3*T₂`).

Proves:
1. Exact values and local vanishing orders of `F4` and `G5` along `Q_f` at all seven rational
   points `P₀, …, P₆` (both direct evaluations and universal polynomial-identity local expansions).
2. Non-vanishing of `hessQf` at all seven rational points `P₀, …, P₆` (none is a flex).
3. Exact global height quadratic forms `globalQ1`, `globalQ2` modulo `7^5 = 16807` from the
   verified symmetric global height matrix `Gmat` and Hecke endomorphism `T2mat`, together with
   `T2mat^3 + 2 * T2mat^2 - T2mat - 1 = 0`, `trace(A1) = trace(A2) = 0`, and `7 ∣ Gmat i j`.
-/

namespace BdmtvSplitCartan13.Stage4

/-! ## Homogeneous Polynomials `F4`, `G5`, `hessQf`, and Auxiliary Linear Forms -/

/-- Homogeneous quartic `F4(X, Y, Z)` entering `ψ₁` and `ψ₂`. -/
def F4 {R : Type*} [CommRing R] (x y z : R) : R :=
  9 * x ^ 4 - 36 * x ^ 3 * y - 10 * x ^ 3 * z + 28 * x ^ 2 * y ^ 2
    + 36 * x ^ 2 * y * z + 21 * x ^ 2 * z ^ 2 - x * y ^ 3 - 9 * x * y ^ 2 * z
    + 7 * x * y * z ^ 2 - 64 * x * z ^ 3 - y ^ 2 * z ^ 2 - 6 * y * z ^ 3 + 26 * z ^ 4

/-- Homogeneous quintic `G5(X, Y, Z)` entering `ψ₂`. -/
def G5 {R : Type*} [CommRing R] (x y z : R) : R :=
  -4 * x ^ 4 * y + 16 * x ^ 3 * y ^ 2 + 17 * x ^ 3 * y * z - 16 * x ^ 3 * z ^ 2
    - 25 * x ^ 2 * y ^ 3 + 4 * x ^ 2 * y ^ 2 * z - 27 * x ^ 2 * y * z ^ 2
    + 32 * x ^ 2 * z ^ 3 + 13 * x * y ^ 4 - 16 * x * y ^ 3 * z
    - 2 * x * y ^ 2 * z ^ 2 - 15 * x * y * z ^ 3 - 4 * x * z ^ 4
    + 13 * y ^ 3 * z ^ 2 - 55 * y ^ 2 * z ^ 3 + 45 * y * z ^ 4

/-- Second coord derivatives of `qfPoly`. -/
def qfDxx {R : Type*} [CommRing R] (x y z : R) : R :=
  6 * x * z - 2 * y ^ 2 - 6 * z ^ 2

def qfDxy {R : Type*} [CommRing R] (x y z : R) : R :=
  -4 * x * y + 3 * y ^ 2 + 2 * z ^ 2

def qfDxz {R : Type*} [CommRing R] (x y z : R) : R :=
  3 * x ^ 2 - 12 * x * z + 4 * y * z + 3 * z ^ 2

def qfDyy {R : Type*} [CommRing R] (x y z : R) : R :=
  -2 * x ^ 2 + 6 * x * y + 2 * z ^ 2

def qfDyz {R : Type*} [CommRing R] (x y z : R) : R :=
  4 * x * z + 4 * y * z - 9 * z ^ 2

def qfDzz {R : Type*} [CommRing R] (x y z : R) : R :=
  -6 * x ^ 2 + 4 * x * y + 6 * x * z + 2 * y ^ 2 - 18 * y * z + 12 * z ^ 2

/-- The exact `3 × 3` Hessian matrix of `qfPoly`. -/
def hessQfMatrix {R : Type*} [CommRing R] (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![qfDxx x y z, qfDxy x y z, qfDxz x y z;
     qfDxy x y z, qfDyy x y z, qfDyz x y z;
     qfDxz x y z, qfDyz x y z, qfDzz x y z]

/-- Exact determinant of the `3 × 3` Hessian matrix of `qfPoly` (homogeneous sextic). -/
def hessQf {R : Type*} [CommRing R] (x y z : R) : R :=
  (hessQfMatrix x y z).det

/-- Auxiliary reference lines `L_0 = Y + 3Z` (through `P_0`) and `L_1 = X + Y + Z` (divisor at infinity). -/
def lineL0 {R : Type*} [CommRing R] (_x y z : R) : R := y + 3 * z
def lineL1 {R : Type*} [CommRing R] (x y z : R) : R := x + y + z

/-- Numerator and denominator of `ψ₁ = F4^3 * Q_X * L_0^13 / (Z^9 * hessQf * L_1^13)` (degree 28). -/
def psi1Num {R : Type*} [CommRing R] (x y z : R) : R :=
  (F4 x y z) ^ 3 * qfDx x y z * (lineL0 x y z) ^ 13

def psi1Den {R : Type*} [CommRing R] (x y z : R) : R :=
  z ^ 9 * hessQf x y z * (lineL1 x y z) ^ 13

/-- Numerator and denominator of `ψ₂ = G5 * (X - Y - Z) / (F4 * (X - Z) * Z)` (degree 6). -/
def psi2Num {R : Type*} [CommRing R] (x y z : R) : R :=
  G5 x y z * (x - y - z)

def psi2Den {R : Type*} [CommRing R] (x y z : R) : R :=
  F4 x y z * (x - z) * z

theorem hessQfMatrix_symm {R : Type*} [CommRing R] (x y z : R) :
    (hessQfMatrix x y z).transpose = hessQfMatrix x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit expanded sextic formula for `hessQf`. -/
theorem hessQf_eq {R : Type*} [CommRing R] (x y z : R) :
    hessQf x y z =
      18 * x ^ 6 - 54 * x ^ 5 * y - 72 * x ^ 5 * z + 72 * x ^ 4 * y ^ 2
        + 120 * x ^ 4 * y * z + 162 * x ^ 4 * z ^ 2 - 120 * x ^ 3 * y ^ 3
        - 120 * x ^ 3 * y ^ 2 * z + 36 * x ^ 3 * y * z ^ 2 - 192 * x ^ 3 * z ^ 3
        + 78 * x ^ 2 * y ^ 4 + 432 * x ^ 2 * y ^ 3 * z - 306 * x ^ 2 * y ^ 2 * z ^ 2
        - 528 * x ^ 2 * y * z ^ 3 + 234 * x ^ 2 * z ^ 4 - 12 * x * y ^ 5
        - 270 * x * y ^ 4 * z - 312 * x * y ^ 3 * z ^ 2 + 816 * x * y ^ 2 * z ^ 3
        + 330 * x * y * z ^ 4 - 246 * x * z ^ 5 - 18 * y ^ 6 + 162 * y ^ 5 * z
        - 12 * y ^ 4 * z ^ 2 - 96 * y ^ 2 * z ^ 4 - 288 * y * z ^ 5 + 168 * z ^ 6 := by
  simp [hessQf, hessQfMatrix, Matrix.det_fin_three, qfDxx, qfDxy, qfDxz, qfDyy, qfDyz, qfDzz]
  ring

theorem F4_homog {R : Type*} [CommRing R] (t x y z : R) :
    F4 (t * x) (t * y) (t * z) = t ^ 4 * F4 x y z := by
  simp only [F4]; ring

theorem G5_homog {R : Type*} [CommRing R] (t x y z : R) :
    G5 (t * x) (t * y) (t * z) = t ^ 5 * G5 x y z := by
  simp only [G5]; ring

theorem hessQf_homog {R : Type*} [CommRing R] (t x y z : R) :
    hessQf (t * x) (t * y) (t * z) = t ^ 6 * hessQf x y z := by
  simp only [hessQf_eq]; ring

theorem psi1Num_homog {R : Type*} [CommRing R] (t x y z : R) :
    psi1Num (t * x) (t * y) (t * z) = t ^ 28 * psi1Num x y z := by
  simp only [psi1Num, F4_homog, qfDx, lineL0]; ring

theorem psi1Den_homog {R : Type*} [CommRing R] (t x y z : R) :
    psi1Den (t * x) (t * y) (t * z) = t ^ 28 * psi1Den x y z := by
  simp only [psi1Den, hessQf_homog, lineL1]; ring

theorem psi2Num_homog {R : Type*} [CommRing R] (t x y z : R) :
    psi2Num (t * x) (t * y) (t * z) = t ^ 6 * psi2Num x y z := by
  simp only [psi2Num, G5_homog]; ring

theorem psi2Den_homog {R : Type*} [CommRing R] (t x y z : R) :
    psi2Den (t * x) (t * y) (t * z) = t ^ 6 * psi2Den x y z := by
  simp only [psi2Den, F4_homog]; ring

/-! ## Euler Identities Linking `qfPoly`, First Partials, and Second Partials -/

theorem euler_qfPoly {R : Type*} [CommRing R] (x y z : R) :
    x * qfDx x y z + y * qfDy x y z + z * qfDz x y z = 4 * qfPoly x y z := by
  simp only [qfPoly, qfDx, qfDy, qfDz]; ring

theorem euler_qfDx {R : Type*} [CommRing R] (x y z : R) :
    x * qfDxx x y z + y * qfDxy x y z + z * qfDxz x y z = 3 * qfDx x y z := by
  simp only [qfDx, qfDxx, qfDxy, qfDxz]; ring

theorem euler_qfDy {R : Type*} [CommRing R] (x y z : R) :
    x * qfDxy x y z + y * qfDyy x y z + z * qfDyz x y z = 3 * qfDy x y z := by
  simp only [qfDy, qfDxy, qfDyy, qfDyz]; ring

theorem euler_qfDz {R : Type*} [CommRing R] (x y z : R) :
    x * qfDxz x y z + y * qfDyz x y z + z * qfDzz x y z = 3 * qfDz x y z := by
  simp only [qfDz, qfDxz, qfDyz, qfDzz]; ring

/-! ## Exact Evaluations at the Seven Rational Points `P₀, …, P₆` -/

theorem F4_P0 : F4 (1 : ℤ) 0 0 = 9 := by norm_num [F4]
theorem F4_P1 : F4 (0 : ℤ) 1 0 = 0 := by norm_num [F4]
theorem F4_P2 : F4 (1 : ℤ) 1 0 = 0 := by norm_num [F4]
theorem F4_P3 : F4 (1 : ℤ) 0 1 = -18 := by norm_num [F4]
theorem F4_P4 : F4 (1 : ℤ) 1 1 = 0 := by norm_num [F4]
theorem F4_P5 : F4 (1 : ℤ) (-1) 1 = 0 := by norm_num [F4]
theorem F4_P6 : F4 (5 : ℤ) 3 2 = 576 := by norm_num [F4]

theorem G5_P0 : G5 (1 : ℤ) 0 0 = 0 := by norm_num [G5]
theorem G5_P1 : G5 (0 : ℤ) 1 0 = 0 := by norm_num [G5]
theorem G5_P2 : G5 (1 : ℤ) 1 0 = 0 := by norm_num [G5]
theorem G5_P3 : G5 (1 : ℤ) 0 1 = 12 := by norm_num [G5]
theorem G5_P4 : G5 (1 : ℤ) 1 1 = -24 := by norm_num [G5]
theorem G5_P5 : G5 (1 : ℤ) (-1) 1 = 0 := by norm_num [G5]
theorem G5_P6 : G5 (5 : ℤ) 3 2 = -3456 := by norm_num [G5]

theorem hessQf_P0 : hessQf (1 : ℤ) 0 0 = 18 := by norm_num [hessQf_eq]
theorem hessQf_P1 : hessQf (0 : ℤ) 1 0 = -18 := by norm_num [hessQf_eq]
theorem hessQf_P2 : hessQf (1 : ℤ) 1 0 = -36 := by norm_num [hessQf_eq]
theorem hessQf_P3 : hessQf (1 : ℤ) 0 1 = 72 := by norm_num [hessQf_eq]
theorem hessQf_P4 : hessQf (1 : ℤ) 1 1 = -18 := by norm_num [hessQf_eq]
theorem hessQf_P5 : hessQf (1 : ℤ) (-1) 1 = 450 := by norm_num [hessQf_eq]
theorem hessQf_P6 : hessQf (5 : ℤ) 3 2 = -22608 := by norm_num [hessQf_eq]

theorem qfDx_P0 : qfDx (1 : ℤ) 0 0 = 0 := by norm_num [qfDx]
theorem qfDx_P1 : qfDx (0 : ℤ) 1 0 = 1 := by norm_num [qfDx]
theorem qfDx_P2 : qfDx (1 : ℤ) 1 0 = -1 := by norm_num [qfDx]
theorem qfDx_P3 : qfDx (1 : ℤ) 0 1 = -2 := by norm_num [qfDx]
theorem qfDx_P4 : qfDx (1 : ℤ) 1 1 = -1 := by norm_num [qfDx]
theorem qfDx_P5 : qfDx (1 : ℤ) (-1) 1 = -7 := by norm_num [qfDx]
theorem qfDx_P6 : qfDx (5 : ℤ) 3 2 = -1 := by norm_num [qfDx]

/-! ## Exact Local Orders of Vanishing of `F4` and `G5` Along `Q_f` at `P₀, P₁, P₂, P₄, P₅` -/

/-- Local curve parametrization at `P₀ = (1, 0, 0)` mod `t^6`:
  `ord_{P₀}(F4) = 0` (lead `9`), `ord_{P₀}(G5) = 1` (lead `-4 t`). -/
theorem local_P0_on_Qf {R : Type*} [CommRing R] (t : R) :
    qfPoly 1 t (t ^ 2 - t ^ 3 + 3 * t ^ 4 - 8 * t ^ 5) =
      t ^ 6 * (4096 * t ^ 14 - 6144 * t ^ 13 + 5504 * t ^ 12 - 5216 * t ^ 11
        + 5169 * t ^ 10 - 4268 * t ^ 9 + 2954 * t ^ 8 - 2001 * t ^ 7
        + 1199 * t ^ 6 - 439 * t ^ 5 - 32 * t ^ 4 + 89 * t ^ 3 - 90 * t ^ 2 + 72 * t - 23) := by
  simp only [qfPoly]; ring

theorem local_P0_G5_ord1 {R : Type*} [CommRing R] (t : R) :
    G5 1 t (t ^ 2 - t ^ 3 + 3 * t ^ 4 - 8 * t ^ 5) =
      t * (-4 + t * (184320 * t ^ 19 - 292864 * t ^ 18 + 272256 * t ^ 17
        - 256736 * t ^ 16 + 212509 * t ^ 15 - 129792 * t ^ 14 + 57458 * t ^ 13
        - 22709 * t ^ 12 + 3487 * t ^ 11 + 5181 * t ^ 10 - 5344 * t ^ 9 + 2357 * t ^ 8
        - 1102 * t ^ 7 + 652 * t ^ 6 - 11 * t ^ 5 - 136 * t ^ 4 + 36 * t ^ 3
        - 16 * t ^ 2 - 8 * t + 16)) := by
  simp only [G5]; ring

/-- Local curve parametrization at `P₁ = (0, 1, 0)` mod `t^6`:
  `ord_{P₁}(F4) = 4` (lead `18 t^4`), `ord_{P₁}(G5) = 5` (lead `-12 t^5`). -/
theorem local_P1_on_Qf {R : Type*} [CommRing R] (t : R) :
    qfPoly (-t ^ 2 + 3 * t ^ 3 + 2 * t ^ 4 - 11 * t ^ 5) 1 t =
      t ^ 6 * (-1331 * t ^ 10 + 726 * t ^ 9 + 957 * t ^ 8 - 751 * t ^ 7
        - 492 * t ^ 6 + 372 * t ^ 5 + 23 * t ^ 4 - 79 * t ^ 3 + 45 * t ^ 2 - 37 * t - 1) := by
  simp only [qfPoly]; ring

theorem local_P1_F4_ord4 {R : Type*} [CommRing R] (t : R) :
    F4 (-t ^ 2 + 3 * t ^ 3 + 2 * t ^ 4 - 11 * t ^ 5) 1 t =
      t ^ 4 * (18 + t * (131769 * t ^ 15 - 95832 * t ^ 14 - 117612 * t ^ 13
        + 123156 * t ^ 12 + 31868 * t ^ 11 - 14316 * t ^ 10 - 23952 * t ^ 9
        - 17978 * t ^ 8 + 26304 * t ^ 7 + 5748 * t ^ 6 - 7304 * t ^ 5 - 1136 * t ^ 4
        + 972 * t ^ 3 + 487 * t ^ 2 - 98 * t - 54)) := by
  simp only [F4]; ring

theorem local_P1_G5_ord5 {R : Type*} [CommRing R] (t : R) :
    G5 (-t ^ 2 + 3 * t ^ 3 + 2 * t ^ 4 - 11 * t ^ 5) 1 t =
      t ^ 5 * (-12 + t * (-58564 * t ^ 14 + 42592 * t ^ 13 + 52272 * t ^ 12
        - 33440 * t ^ 11 - 42491 * t ^ 10 + 166 * t ^ 9 + 34677 * t ^ 8 + 4497 * t ^ 7
        - 20696 * t ^ 6 + 2344 * t ^ 5 + 2839 * t ^ 4 - 987 * t ^ 3 + 1345 * t ^ 2
        - 529 * t - 61)) := by
  simp only [G5]; ring

/-- Local curve parametrization at `P₂ = (1, 1, 0)` mod `t^6`:
  `ord_{P₂}(F4) = 3` (lead `36 t^3`), `ord_{P₂}(G5) = 5` (lead `-12 t^5`). -/
theorem local_P2_on_Qf {R : Type*} [CommRing R] (t : R) :
    qfPoly 1 (1 + t) (-t - 2 * t ^ 2 - 7 * t ^ 3 - 33 * t ^ 4 - 168 * t ^ 5) =
      t ^ 6 * (796594176 * t ^ 14 + 625895424 * t ^ 13 + 317181312 * t ^ 12
        + 140319648 * t ^ 11 + 80396577 * t ^ 10 + 42441084 * t ^ 9 + 16957590 * t ^ 8
        + 6041931 * t ^ 7 + 2250286 * t ^ 6 + 885521 * t ^ 5 + 255079 * t ^ 4
        + 67870 * t ^ 3 + 18740 * t ^ 2 + 5329 * t + 927) := by
  simp only [qfPoly]; ring

theorem local_P2_F4_ord3 {R : Type*} [CommRing R] (t : R) :
    F4 1 (1 + t) (-t - 2 * t ^ 2 - 7 * t ^ 3 - 33 * t ^ 4 - 168 * t ^ 5) =
      t ^ 3 * (36 + t * (20711448576 * t ^ 16 + 16273281024 * t ^ 15
        + 8246714112 * t ^ 14 + 3648310848 * t ^ 13 + 1748913498 * t ^ 12
        + 987636888 * t ^ 11 + 409000188 * t ^ 10 + 146092998 * t ^ 9
        + 51320630 * t ^ 8 + 19276972 * t ^ 7 + 6148493 * t ^ 6 + 1676267 * t ^ 5
        + 446146 * t ^ 4 + 123569 * t ^ 3 + 26604 * t ^ 2 + 1791 * t + 288)) := by
  simp only [F4]; ring

theorem local_P2_G5_ord5 {R : Type*} [CommRing R] (t : R) :
    G5 1 (1 + t) (-t - 2 * t ^ 2 - 7 * t ^ 3 - 33 * t ^ 4 - 168 * t ^ 5) =
      t ^ 5 * (-12 + t * (35846737920 * t ^ 15 + 60825655296 * t ^ 14
        + 39934871424 * t ^ 13 + 19318817952 * t ^ 12 + 8991620973 * t ^ 11
        + 4565310741 * t ^ 10 + 1957331898 * t ^ 9 + 708696741 * t ^ 8
        + 243393681 * t ^ 7 + 85092263 * t ^ 6 + 26078720 * t ^ 5 + 5937265 * t ^ 4
        + 1378606 * t ^ 3 + 330825 * t ^ 2 + 64100 * t + 4559)) := by
  simp only [G5]; ring

/-- Local curve parametrization at `P₄ = (1, 1, 1)` mod `t^6`:
  `ord_{P₄}(F4) = 1` (lead `-36 t`), `ord_{P₄}(G5) = 0` (lead `-24`). -/
theorem local_P4_on_Qf {R : Type*} [CommRing R] (t : R) :
    qfPoly 1 (1 + t) (1 + 2 * t + t ^ 2 + 2 * t ^ 4 + 5 * t ^ 5) =
      t ^ 6 * (625 * t ^ 14 + 1000 * t ^ 13 + 600 * t ^ 12 + 660 * t ^ 11
        + 1241 * t ^ 10 + 1240 * t ^ 9 + 782 * t ^ 8 + 655 * t ^ 7 + 665 * t ^ 6
        + 515 * t ^ 5 + 275 * t ^ 4 + 158 * t ^ 3 + 111 * t ^ 2 + 63 * t + 16) := by
  simp only [qfPoly]; ring

theorem local_P4_F4_ord1 {R : Type*} [CommRing R] (t : R) :
    F4 1 (1 + t) (1 + 2 * t + t ^ 2 + 2 * t ^ 4 + 5 * t ^ 5) =
      t * (-36 + t * (16250 * t ^ 18 + 26000 * t ^ 17 + 15600 * t ^ 16
        + 17160 * t ^ 15 + 41266 * t ^ 14 + 40790 * t ^ 13 + 21952 * t ^ 12
        + 21926 * t ^ 11 + 30241 * t ^ 10 + 21499 * t ^ 9 + 9139 * t ^ 8
        + 7816 * t ^ 7 + 8160 * t ^ 6 + 3933 * t ^ 5 + 713 * t ^ 4 + 576 * t ^ 3
        + 612 * t ^ 2 + 99 * t - 108)) := by
  simp only [F4]; ring

/-- Local curve parametrization at `P₅ = (1, -1, 1)` mod `t^2` (with scaled parameter `Y = -1 + 9t`):
  `ord_{P₅}(F4) = 1` (lead `-144 t`), `ord_{P₅}(G5) = 1` (lead `36 t`). -/
theorem local_P5_on_Qf {R : Type*} [CommRing R] (t : R) :
    qfPoly 1 (-1 + 9 * t) (1 - 2 * t) = t ^ 2 * (556 * t ^ 2 + 17 * t - 25) := by
  simp only [qfPoly]; ring

theorem local_P5_F4_ord1 {R : Type*} [CommRing R] (t : R) :
    F4 1 (-1 + 9 * t) (1 - 2 * t) = t * (-144 + t * (524 * t ^ 2 + 361 * t + 709)) := by
  simp only [F4]; ring

theorem local_P5_G5_ord1 {R : Type*} [CommRing R] (t : R) :
    G5 1 (-1 + 9 * t) (1 - 2 * t) =
      t * (36 + t * (80028 * t ^ 3 - 16615 * t ^ 2 - 4542 * t + 593)) := by
  simp only [G5]; ring

/-! ## Global 7-Adic Height Matrix `G` and Quadratic Forms `Q₁(a), Q₂(a)` mod `7^5` -/

/-- Exact verified `3 × 3` global Coleman–Gross height matrix `G` on `(D₁, D₂, D₄)` mod `7^5 = 16807`. -/
def GmatInt : Matrix (Fin 3) (Fin 3) ℤ :=
  !![6825, 14553, 9611;
     14553, 2016, 9604;
     9611, 9604, 4711]

def Gmat : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) :=
  GmatInt.map Int.cast

/-- Exact matrix of the Hecke operator `T₂` on the Mordell–Weil basis `(D₁, D₂, D₄)`. -/
def T2matInt : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 0;
     0, -1, -1;
     -1, -2, -1]

def T2mat : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) :=
  T2matInt.map Int.cast

/-- Trace-zero Hecke endomorphisms `α₁ = 3*T₂ + 2` and `α₂ = T₃ - T₂ = -T₂² - 3*T₂`. -/
def A1matInt : Matrix (Fin 3) (Fin 3) ℤ :=
  3 • T2matInt + 2 • (1 : Matrix (Fin 3) (Fin 3) ℤ)

def A2matInt : Matrix (Fin 3) (Fin 3) ℤ :=
  -(T2matInt * T2matInt) - 3 • T2matInt

def A1mat : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) :=
  A1matInt.map Int.cast

def A2mat : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) :=
  A2matInt.map Int.cast

/-- Exact global height shift vectors `c₁ = (2, -1, 3)` and `c₂ = (-1, 2, -2)`. -/
def c1Vec : Fin 3 → ZMod (7 ^ 5) := ![2, -1, 3]
def c2Vec : Fin 3 → ZMod (7 ^ 5) := ![-1, 2, -2]

/-- The `3 × 3` global height quadratic-part matrices `G * A₁` and `G * A₂` mod `7^5`. -/
def GA1mat : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) := Gmat * A1mat
def GA2mat : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) := Gmat * A2mat

/-- Global height quadratic forms `Q₁(a)` (for `α₁ = 3*T₂ + 2`) and `Q₂(a)` (for `α₂ = T₃ - T₂`) mod `7^5`. -/
def globalQ1 (a : Fin 3 → ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  dotProduct a (GA1mat.mulVec a) + dotProduct a (Gmat.mulVec c1Vec)

def globalQ2 (a : Fin 3 → ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  dotProduct a (GA2mat.mulVec a) + dotProduct a (Gmat.mulVec c2Vec)

theorem GmatInt_symm : GmatInt.transpose = GmatInt := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem Gmat_symm : Gmat.transpose = Gmat := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem seven_dvd_GmatInt (i j : Fin 3) : (7 : ℤ) ∣ GmatInt i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Characteristic / minimal polynomial `T₂³ + 2 T₂² - T₂ - I = 0` of `T₂` on `J(ℚ)`. -/
theorem T2matInt_charpoly :
    T2matInt ^ 3 + 2 • T2matInt ^ 2 - T2matInt - (1 : Matrix (Fin 3) (Fin 3) ℤ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T2matInt, pow_succ]

theorem A1matInt_trace_zero : Matrix.trace A1matInt = 0 := by
  simp [Matrix.trace, A1matInt, T2matInt, Fin.sum_univ_three]
  decide

theorem A2matInt_trace_zero : Matrix.trace A2matInt = 0 := by
  simp [Matrix.trace, A2matInt, T2matInt, Fin.sum_univ_three]

/-- Exact entries of `GA1mat = G * (3 T₂ + 2)` modulo `7^5 = 16807`. -/
theorem GA1mat_eq :
    GA1mat = !![(1624 : ZMod (7 ^ 5)), 15484, 13958;
                 294, 826, 1155;
                 5089, 7770, 91] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GA1mat, Gmat, GmatInt, A1mat, A1matInt, T2matInt, Matrix.mul_apply, Fin.sum_univ_three] <;>
    decide

/-- Exact entries of `GA2mat = G * (-T₂² - 3 T₂)` modulo `7^5 = 16807`. -/
theorem GA2mat_eq :
    GA2mat = !![(4669 : ZMod (7 ^ 5)), 15183, 4571;
                 385, 16513, 16569;
                 16625, 11718, 2408] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GA2mat, Gmat, GmatInt, A2mat, A2matInt, T2matInt, Matrix.mul_apply, Fin.sum_univ_three] <;>
    decide

theorem Gc1_eq : Gmat.mulVec c1Vec = ![(11123 : ZMod (7 ^ 5)), 5481, 6944] := by
  ext i
  fin_cases i <;>
    simp [Gmat, GmatInt, c1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    decide

theorem Gc2_eq : Gmat.mulVec c2Vec = ![(3059 : ZMod (7 ^ 5)), 3885, 175] := by
  ext i
  fin_cases i <;>
    simp [Gmat, GmatInt, c2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    decide

/-- Exact expanded formula for `globalQ1(a)` modulo `7^5 = 16807`. -/
theorem globalQ1_eq (a : Fin 3 → ZMod (7 ^ 5)) :
    globalQ1 a =
      1624 * (a 0) ^ 2 + 15778 * a 0 * a 1 + 2240 * a 0 * a 2
        + 826 * (a 1) ^ 2 + 8925 * a 1 * a 2 + 91 * (a 2) ^ 2
        + 11123 * a 0 + 5481 * a 1 + 6944 * a 2 := by
  rw [globalQ1, GA1mat_eq, Gc1_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring_nf
  have h1 : (15484 : ZMod (7 ^ 5)) + 294 = 15778 := by decide
  have h2 : (13958 : ZMod (7 ^ 5)) + 5089 = 2240 := by decide
  have h3 : (1155 : ZMod (7 ^ 5)) + 7770 = 8925 := by decide
  linear_combination (a 0 * a 1) * h1 + (a 0 * a 2) * h2 + (a 1 * a 2) * h3

/-- Exact expanded formula for `globalQ2(a)` modulo `7^5 = 16807`. -/
theorem globalQ2_eq (a : Fin 3 → ZMod (7 ^ 5)) :
    globalQ2 a =
      4669 * (a 0) ^ 2 + 15568 * a 0 * a 1 + 4389 * a 0 * a 2
        + 16513 * (a 1) ^ 2 + 11480 * a 1 * a 2 + 2408 * (a 2) ^ 2
        + 3059 * a 0 + 3885 * a 1 + 175 * a 2 := by
  rw [globalQ2, GA2mat_eq, Gc2_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring_nf
  have h1 : (15183 : ZMod (7 ^ 5)) + 385 = 15568 := by decide
  have h2 : (4571 : ZMod (7 ^ 5)) + 16625 = 4389 := by decide
  have h3 : (16569 : ZMod (7 ^ 5)) + 11718 = 11480 := by decide
  linear_combination (a 0 * a 1) * h1 + (a 0 * a 2) * h2 + (a 1 * a 2) * h3

/-- Both `globalQ1(a)` and `globalQ2(a)` vanish modulo `7` for every `a ∈ (ℤ/7^5 ℤ)^3`. -/
theorem globalQ1_mod7 (a : Fin 3 → ZMod (7 ^ 5)) :
    ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (globalQ1 a) = 0 := by
  rw [globalQ1_eq]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have : (1624 : ZMod 7) = 0 ∧ (15778 : ZMod 7) = 0 ∧ (2240 : ZMod 7) = 0 ∧
      (826 : ZMod 7) = 0 ∧ (8925 : ZMod 7) = 0 ∧ (91 : ZMod 7) = 0 ∧
      (11123 : ZMod 7) = 0 ∧ (5481 : ZMod 7) = 0 ∧ (6944 : ZMod 7) = 0 := by decide
  rcases this with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem globalQ2_mod7 (a : Fin 3 → ZMod (7 ^ 5)) :
    ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (globalQ2 a) = 0 := by
  rw [globalQ2_eq]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have : (4669 : ZMod 7) = 0 ∧ (15568 : ZMod 7) = 0 ∧ (4389 : ZMod 7) = 0 ∧
      (16513 : ZMod 7) = 0 ∧ (11480 : ZMod 7) = 0 ∧ (2408 : ZMod 7) = 0 ∧
      (3059 : ZMod 7) = 0 ∧ (3885 : ZMod 7) = 0 ∧ (175 : ZMod 7) = 0 := by decide
  rcases this with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

end BdmtvSplitCartan13.Stage4

end MergedPart1

section MergedPart2

/-!
# Stage 4 Foundation 3: 7-Adic Ultrametric Root-Counting & All-11-Disks Exclusion Engine

Proves the general `7`-adic ultrametric root-exclusion and unique-zero lemmas over
`ℤ_[7]` (`PadicInt 7`) together with the concrete decidable `ZMod 7` and `ZMod 49`
root-exclusion verifications for all 11 residue disks of `Q_f(ℤ_7)`:
- 4 vacant disks: `V0 = (1:0:2)`, `V1 = (1:0:3)`, `V2 = (1:3:4)`, `V3 = (1:6:3)`
- 7 occupied rational disks: `P0, P1, P2, P3, P4, P5, P6`.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology

instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-! ## Helper Reduction Lemmas Between `ℤ_[7]`, `ZMod (7^3)`, `ZMod (7^2)`, and `ZMod 7` -/

/-- Exact polynomial evaluator `c0 + c1*x + c2*x^2` over any commutative ring. -/
def evalQuad {R : Type*} [CommRing R] (c0 c1 c2 x : R) : R :=
  c0 + c1 * x + c2 * x ^ 2

/-- Exact polynomial evaluator `c0 + c1*x + c2*x^2 + c3*x^3` over any commutative ring. -/
def evalCubic {R : Type*} [CommRing R] (c0 c1 c2 c3 x : R) : R :=
  c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3

/-- Exact polynomial evaluator `c0 + c1*x + c2*x^2 + c3*x^3 + c4*x^4` over any commutative ring. -/
def evalQuartic {R : Type*} [CommRing R] (c0 c1 c2 c3 c4 x : R) : R :=
  c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4

/-- Reduction hom `ZMod (7^2) →+* ZMod 7`. -/
def mod49To7 : ZMod (7 ^ 2) →+* ZMod 7 :=
  ZMod.castHom (show 7 ∣ 7 ^ 2 by decide) (ZMod 7)

/-- Reduction hom `ZMod (7^3) →+* ZMod (7^2)`. -/
def mod343To49 : ZMod (7 ^ 3) →+* ZMod (7 ^ 2) :=
  ZMod.castHom (show 7 ^ 2 ∣ 7 ^ 3 by decide) (ZMod (7 ^ 2))

theorem seven_mul_eq_zero_iff_mod7 (x : ZMod (7 ^ 2)) :
    (7 : ZMod (7 ^ 2)) * x = 0 ↔ mod49To7 x = 0 := by
  revert x; decide

theorem seven_mul_eq_zero_iff_mod49 (x : ZMod (7 ^ 3)) :
    (7 : ZMod (7 ^ 3)) * x = 0 ↔ mod343To49 x = 0 := by
  rw [← ZMod.natCast_zmod_val x]
  change ((7 : ℕ) : ZMod (7 ^ 3)) * (x.val : ZMod (7 ^ 3)) = 0 ↔ mod343To49 (x.val : ZMod (7 ^ 3)) = 0
  rw [← Nat.cast_mul, map_natCast, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  change 7 * 7 ^ 2 ∣ 7 * x.val ↔ 7 ^ 2 ∣ x.val
  exact Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 7)

theorem mod49To7_toZModPow2 (m : ℤ_[7]) :
    mod49To7 (PadicInt.toZModPow 2 m) = PadicInt.toZMod m := by
  set k : ℕ := (PadicInt.toZModPow 2 m).val
  have hk_ker : m - (k : ℤ_[7]) ∈ RingHom.ker (PadicInt.toZModPow 2) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk_ker
  rcases hk_ker with ⟨q, hq⟩
  have h1 : m = (k : ℤ_[7]) + (7 : ℤ_[7]) * ((7 : ℤ_[7]) * q) := by
    linear_combination hq
  have h7z : (7 : ZMod 7) = 0 := by decide
  have h2 : PadicInt.toZMod m = (k : ZMod 7) := by
    rw [h1, map_add, map_natCast, map_mul, map_ofNat, h7z, zero_mul, add_zero]
  rw [h2]
  have h3 : (PadicInt.toZModPow 2 m) = (k : ZMod (7 ^ 2)) := (ZMod.natCast_zmod_val _).symm
  rw [h3, map_natCast]

theorem mod343To49_toZModPow3 (m : ℤ_[7]) :
    mod343To49 (PadicInt.toZModPow 3 m) = PadicInt.toZModPow 2 m := by
  simpa [mod343To49] using
    congrArg (fun f : ℤ_[7] →+* ZMod (7 ^ 2) => f m) (PadicInt.zmod_cast_comp_toZModPow (p := 7) 2 3 (by omega))

theorem toZMod_eq_zero_iff_dvd_seven (m : ℤ_[7]) :
    PadicInt.toZMod m = 0 ↔ (7 : ℤ_[7]) ∣ m := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  simp

theorem toZMod_eq_zero_iff_norm_le (m : ℤ_[7]) :
    PadicInt.toZMod m = 0 ↔ ‖m‖ ≤ (7 : ℝ)⁻¹ := by
  rw [toZMod_eq_zero_iff_dvd_seven, ← Ideal.mem_span_singleton]
  have h := PadicInt.norm_le_pow_iff_mem_span_pow (p := 7) m 1
  simpa using h.symm

/-! ## (a) General Vacant Disk Exclusion Modulo `7^2 = 49` -/

/-- Vacant disk exclusion mod `7^2` (`ZMod (7^2)` form): if two functions `f1, f2 : ℤ_[7] → ℤ_[7]`
  agree modulo `7^2` with `7 * Q_1(m)` and `7 * Q_2(m)` for quadratics `Q_1, Q_2` having no
  common root in `ZMod 7`, then `f1` and `f2` have no common zero in `ℤ_[7]`. -/
theorem vacant_disk_exclusion_mod49_zmod
    (f1 f2 : ℤ_[7] → ℤ_[7]) (a0 a1 a2 b0 b1 b2 : ZMod (7 ^ 2))
    (hf1 : ∀ m : ℤ_[7], PadicInt.toZModPow 2 (f1 m) = 7 * evalQuad a0 a1 a2 (PadicInt.toZModPow 2 m))
    (hf2 : ∀ m : ℤ_[7], PadicInt.toZModPow 2 (f2 m) = 7 * evalQuad b0 b1 b2 (PadicInt.toZModPow 2 m))
    (hno : ∀ r : ZMod 7,
      ¬ (evalQuad (mod49To7 a0) (mod49To7 a1) (mod49To7 a2) r = 0 ∧
         evalQuad (mod49To7 b0) (mod49To7 b1) (mod49To7 b2) r = 0))
    (m : ℤ_[7]) (h : f1 m = 0 ∧ f2 m = 0) : False := by
  have h1 : (7 : ZMod (7 ^ 2)) * evalQuad a0 a1 a2 (PadicInt.toZModPow 2 m) = 0 := by
    rw [← hf1 m, h.1, map_zero]
  have h2 : (7 : ZMod (7 ^ 2)) * evalQuad b0 b1 b2 (PadicInt.toZModPow 2 m) = 0 := by
    rw [← hf2 m, h.2, map_zero]
  rw [seven_mul_eq_zero_iff_mod7] at h1 h2
  simp only [evalQuad, map_add, map_mul, map_pow, mod49To7_toZModPow2] at h1 h2
  exact hno (PadicInt.toZMod m) ⟨h1, h2⟩

/-- Vacant disk exclusion mod `7^2` (direct `ℤ_[7]` congruence form): if `f1, f2` satisfy
  `f_i(m) ≡ 7 * (c_{i,0} + c_{i,1} m + c_{i,2} m^2) (mod 7^2)` over `ℤ_[7]` and have no
  common root modulo `7`, then `f1` and `f2` have no common zero in `ℤ_[7]`. -/
theorem vacant_disk_exclusion_mod49
    (f1 f2 : ℤ_[7] → ℤ_[7]) (a0 a1 a2 b0 b1 b2 : ℤ)
    (hf1 : ∀ m : ℤ_[7], ∃ r : ℤ_[7], f1 m = 7 * evalQuad (a0 : ℤ_[7]) a1 a2 m + 7 ^ 2 * r)
    (hf2 : ∀ m : ℤ_[7], ∃ r : ℤ_[7], f2 m = 7 * evalQuad (b0 : ℤ_[7]) b1 b2 m + 7 ^ 2 * r)
    (hno : ∀ r : ZMod 7,
      ¬ (evalQuad (a0 : ZMod 7) a1 a2 r = 0 ∧ evalQuad (b0 : ZMod 7) b1 b2 r = 0))
    (m : ℤ_[7]) (h : f1 m = 0 ∧ f2 m = 0) : False := by
  refine vacant_disk_exclusion_mod49_zmod f1 f2 a0 a1 a2 b0 b1 b2 ?_ ?_ ?_ m h
  · intro x
    rcases hf1 x with ⟨r, hr⟩
    rw [hr, map_add, map_mul, map_mul, map_pow, map_ofNat]
    have h49 : ((7 : ZMod (7 ^ 2)) ^ 2) = 0 := by decide
    simp [evalQuad, h49]
  · intro x
    rcases hf2 x with ⟨r, hr⟩
    rw [hr, map_add, map_mul, map_mul, map_pow, map_ofNat]
    have h49 : ((7 : ZMod (7 ^ 2)) ^ 2) = 0 := by decide
    simp [evalQuad, h49]
  · intro r
    simpa [mod49To7] using hno r

/-! ## (b) General Vacant Disk Exclusion Modulo `7^3 = 343` (for `V1`) -/

/-- Vacant disk exclusion mod `7^3` (`ZMod (7^3)` quartic form): covers degree `≤ 4`
  mod `49` approximations (including `V1` and any cubic `a4 = b4 = 0`). -/
theorem vacant_disk_exclusion_mod343_zmod
    (f1 f2 : ℤ_[7] → ℤ_[7]) (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ZMod (7 ^ 3))
    (hf1 : ∀ m : ℤ_[7],
      PadicInt.toZModPow 3 (f1 m) = 7 * evalQuartic a0 a1 a2 a3 a4 (PadicInt.toZModPow 3 m))
    (hf2 : ∀ m : ℤ_[7],
      PadicInt.toZModPow 3 (f2 m) = 7 * evalQuartic b0 b1 b2 b3 b4 (PadicInt.toZModPow 3 m))
    (hno : ∀ r : ZMod (7 ^ 2),
      ¬ (evalQuartic (mod343To49 a0) (mod343To49 a1) (mod343To49 a2) (mod343To49 a3) (mod343To49 a4) r = 0 ∧
         evalQuartic (mod343To49 b0) (mod343To49 b1) (mod343To49 b2) (mod343To49 b3) (mod343To49 b4) r = 0))
    (m : ℤ_[7]) (h : f1 m = 0 ∧ f2 m = 0) : False := by
  have h1 : (7 : ZMod (7 ^ 3)) * evalQuartic a0 a1 a2 a3 a4 (PadicInt.toZModPow 3 m) = 0 := by
    rw [← hf1 m, h.1, map_zero]
  have h2 : (7 : ZMod (7 ^ 3)) * evalQuartic b0 b1 b2 b3 b4 (PadicInt.toZModPow 3 m) = 0 := by
    rw [← hf2 m, h.2, map_zero]
  rw [seven_mul_eq_zero_iff_mod49] at h1 h2
  simp only [evalQuartic, map_add, map_mul, map_pow, mod343To49_toZModPow3] at h1 h2
  exact hno (PadicInt.toZModPow 2 m) ⟨h1, h2⟩

/-- Vacant disk exclusion mod `7^3` (direct `ℤ_[7]` quartic congruence form). -/
theorem vacant_disk_exclusion_mod343_quartic
    (f1 f2 : ℤ_[7] → ℤ_[7]) (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℤ)
    (hf1 : ∀ m : ℤ_[7], ∃ r : ℤ_[7],
      f1 m = 7 * evalQuartic (a0 : ℤ_[7]) a1 a2 a3 a4 m + 7 ^ 3 * r)
    (hf2 : ∀ m : ℤ_[7], ∃ r : ℤ_[7],
      f2 m = 7 * evalQuartic (b0 : ℤ_[7]) b1 b2 b3 b4 m + 7 ^ 3 * r)
    (hno : ∀ r : ZMod (7 ^ 2),
      ¬ (evalQuartic (a0 : ZMod (7 ^ 2)) a1 a2 a3 a4 r = 0 ∧
         evalQuartic (b0 : ZMod (7 ^ 2)) b1 b2 b3 b4 r = 0))
    (m : ℤ_[7]) (h : f1 m = 0 ∧ f2 m = 0) : False := by
  refine vacant_disk_exclusion_mod343_zmod f1 f2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 ?_ ?_ ?_ m h
  · intro x
    rcases hf1 x with ⟨r, hr⟩
    rw [hr, map_add, map_mul, map_mul, map_pow, map_ofNat]
    have h343 : ((7 : ZMod (7 ^ 3)) ^ 3) = 0 := by decide
    simp [evalQuartic, h343]
  · intro x
    rcases hf2 x with ⟨r, hr⟩
    rw [hr, map_add, map_mul, map_mul, map_pow, map_ofNat]
    have h343 : ((7 : ZMod (7 ^ 3)) ^ 3) = 0 := by decide
    simp [evalQuartic, h343]
  · intro r
    simpa [mod343To49] using hno r

/-- Vacant disk exclusion mod `7^3` (cubic specialization `a4 = b4 = 0`). -/
theorem vacant_disk_exclusion_mod343_cubic
    (f1 f2 : ℤ_[7] → ℤ_[7]) (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ)
    (hf1 : ∀ m : ℤ_[7], ∃ r : ℤ_[7],
      f1 m = 7 * evalCubic (a0 : ℤ_[7]) a1 a2 a3 m + 7 ^ 3 * r)
    (hf2 : ∀ m : ℤ_[7], ∃ r : ℤ_[7],
      f2 m = 7 * evalCubic (b0 : ℤ_[7]) b1 b2 b3 m + 7 ^ 3 * r)
    (hno : ∀ r : ZMod (7 ^ 2),
      ¬ (evalCubic (a0 : ZMod (7 ^ 2)) a1 a2 a3 r = 0 ∧
         evalCubic (b0 : ZMod (7 ^ 2)) b1 b2 b3 r = 0))
    (m : ℤ_[7]) (h : f1 m = 0 ∧ f2 m = 0) : False := by
  refine vacant_disk_exclusion_mod343_quartic f1 f2 a0 a1 a2 a3 0 b0 b1 b2 b3 0 ?_ ?_ ?_ m h
  · intro x; rcases hf1 x with ⟨r, hr⟩; exact ⟨r, by simpa [evalQuartic, evalCubic] using hr⟩
  · intro x; rcases hf2 x with ⟨r, hr⟩; exact ⟨r, by simpa [evalQuartic, evalCubic] using hr⟩
  · intro r; simpa [evalQuartic, evalCubic] using hno r

/-! ## (c) Ultrametric Strict Maximum Principle and Occupied Disk Unique-Zero Lemmas -/

/-- Ultrametric finite-sum bound in `ℤ_[7]`. -/
theorem norm_finset_sum_le_of_forall_norm_le {ι : Type*} {g : ι → ℤ_[7]} {B : ℝ}
    (hB : 0 ≤ B) (s : Finset ι) (hle : ∀ i ∈ s, ‖g i‖ ≤ B) :
    ‖∑ i ∈ s, g i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (PadicInt.nonarchimedean _ _) (max_le ?_ ?_)
    · exact hle a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hle i (Finset.mem_insert_of_mem hi))

/-- Ultrametric infinite-sum (`tsum`) bound in `ℤ_[7]`: if `‖g n‖ ≤ B` for every `n`, then
  `‖∑' n, g n‖ ≤ B`. -/
theorem norm_tsum_le_of_forall_norm_le {g : ℕ → ℤ_[7]} {B : ℝ}
    (hB : 0 ≤ B) (hsum : Summable g) (hle : ∀ n : ℕ, ‖g n‖ ≤ B) :
    ‖∑' n : ℕ, g n‖ ≤ B := by
  have htend : Tendsto (fun s : Finset ℕ => ‖∑ i ∈ s, g i‖) atTop (𝓝 ‖∑' n : ℕ, g n‖) :=
    (continuous_norm.tendsto _).comp hsum.hasSum
  exact le_of_tendsto htend (Eventually.of_forall fun s =>
    norm_finset_sum_le_of_forall_norm_le hB s (fun i _ => hle i))

/-- Ultrametric strict maximum principle for a `7`-adic power series `f(m) = ∑' n, c n * m ^ n`:
  if `c 0 = 0`, `c 1 ≠ 0`, `m ≠ 0`, and every higher term `n ≥ 2` strictly loses to the linear term
  (`‖c n‖ * ‖m‖ ^ n < ‖c 1‖ * ‖m‖`), then `‖f(m)‖ = ‖c 1 * m‖ > 0` and hence `f(m) ≠ 0`. -/
theorem ultrametric_series_norm_eq_linear
    (c : ℕ → ℤ_[7]) (m : ℤ_[7])
    (hsum : Summable (fun n : ℕ => c n * m ^ n))
    (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0) (hm0 : m ≠ 0)
    (hdom : ∀ n : ℕ, 2 ≤ n → ‖c n‖ * ‖m‖ ^ n < ‖c 1‖ * ‖m‖) :
    ‖∑' n : ℕ, c n * m ^ n‖ = ‖c 1 * m‖ := by
  have hcm_ne : c 1 * m ≠ 0 := mul_ne_zero hc1 hm0
  set v : ℤ := -((c 1 * m).valuation : ℤ)
  have hnorm_lin : ‖c 1 * m‖ = (7 : ℝ) ^ v := PadicInt.norm_eq_zpow_neg_valuation hcm_ne
  set B : ℝ := (7 : ℝ) ^ (v - 1)
  have hB_nonneg : 0 ≤ B := by positivity
  have hB_lt : B < ‖c 1 * m‖ := by
    rw [hnorm_lin]
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 7) (by omega)
  have hsum1 : Summable (fun n : ℕ => c (n + 1) * m ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable (fun n : ℕ => c (n + 2) * m ^ (n + 2)) :=
    (summable_nat_add_iff 2).mpr hsum
  have hsplit : (∑' n : ℕ, c n * m ^ n) = c 1 * m + ∑' n : ℕ, c (n + 2) * m ^ (n + 2) := by
    rw [hsum.tsum_eq_zero_add, hc0, zero_mul, zero_add]
    rw [hsum1.tsum_eq_zero_add]
    simp [pow_one, add_assoc]
  have htail_le : ‖∑' n : ℕ, c (n + 2) * m ^ (n + 2)‖ ≤ B := by
    refine norm_tsum_le_of_forall_norm_le hB_nonneg hsum2 (fun n => ?_)
    have hlt : ‖c (n + 2) * m ^ (n + 2)‖ < (7 : ℝ) ^ v := by
      rw [norm_mul, norm_pow, ← hnorm_lin, norm_mul]
      exact hdom (n + 2) (by omega)
    exact (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one (p := 7) _ v).mp hlt
  have htail_lt : ‖∑' n : ℕ, c (n + 2) * m ^ (n + 2)‖ < ‖c 1 * m‖ :=
    lt_of_le_of_lt htail_le hB_lt
  rw [hsplit, PadicInt.norm_add_eq_max_of_ne (ne_of_gt htail_lt), max_eq_left (le_of_lt htail_lt)]

theorem ultrametric_series_ne_zero
    (c : ℕ → ℤ_[7]) (m : ℤ_[7])
    (hsum : Summable (fun n : ℕ => c n * m ^ n))
    (hc0 : c 0 = 0) (hc1 : c 1 ≠ 0) (hm0 : m ≠ 0)
    (hdom : ∀ n : ℕ, 2 ≤ n → ‖c n‖ * ‖m‖ ^ n < ‖c 1‖ * ‖m‖) :
    (∑' n : ℕ, c n * m ^ n) ≠ 0 := by
  intro hzero
  have h1 := ultrametric_series_norm_eq_linear c m hsum hc0 hc1 hm0 hdom
  rw [hzero, norm_zero] at h1
  have hpos : 0 < ‖c 1 * m‖ := norm_pos_iff.mpr (mul_ne_zero hc1 hm0)
  linarith

/-- Whenever `7 ∣ c n` for all `n ≥ 2` (i.e. `‖c n‖ ≤ 7⁻¹`), `‖c 1‖ = 7⁻¹`, and `m ≠ 0` with
  `7 ∣ m` (`‖m‖ ≤ 7⁻¹`), the strict dominance `‖c n‖ * ‖m‖ ^ n < ‖c 1‖ * ‖m‖` holds automatically. -/
theorem ultrametric_dominance_of_dvd_seven
    (c : ℕ → ℤ_[7]) (m : ℤ_[7])
    (hc1_norm : ‖c 1‖ = (7 : ℝ)⁻¹)
    (hcn_dvd : ∀ n : ℕ, 2 ≤ n → (7 : ℤ_[7]) ∣ c n)
    (hm0 : m ≠ 0) (hm7 : (7 : ℤ_[7]) ∣ m) :
    ∀ n : ℕ, 2 ≤ n → ‖c n‖ * ‖m‖ ^ n < ‖c 1‖ * ‖m‖ := by
  intro n hn
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
  have hm_le : ‖m‖ ≤ (7 : ℝ)⁻¹ :=
    (toZMod_eq_zero_iff_norm_le m).mp ((toZMod_eq_zero_iff_dvd_seven m).mpr hm7)
  have hcn_le : ‖c n‖ ≤ (7 : ℝ)⁻¹ :=
    (toZMod_eq_zero_iff_norm_le (c n)).mp ((toZMod_eq_zero_iff_dvd_seven (c n)).mpr (hcn_dvd n hn))
  have hm_pow_lt : ‖m‖ ^ n < ‖m‖ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hpow_le : ‖m‖ ^ (k + 1) ≤ (7 : ℝ)⁻¹ := by
      calc ‖m‖ ^ (k + 1) ≤ ((7 : ℝ)⁻¹) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg m) hm_le (k + 1)
        _ ≤ (7 : ℝ)⁻¹ := by
          rw [pow_succ']
          have h1 : ((7 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          nlinarith
    have h7_lt : (7 : ℝ)⁻¹ < 1 := by norm_num
    calc ‖m‖ ^ (2 + k) = ‖m‖ * ‖m‖ ^ (k + 1) := by ring
      _ ≤ ‖m‖ * (7 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hm_pos)
      _ < ‖m‖ * 1 := mul_lt_mul_of_pos_left h7_lt hm_pos
      _ = ‖m‖ := mul_one _
  calc ‖c n‖ * ‖m‖ ^ n ≤ (7 : ℝ)⁻¹ * ‖m‖ ^ n :=
        mul_le_mul_of_nonneg_right hcn_le (pow_nonneg (norm_nonneg m) n)
    _ < (7 : ℝ)⁻¹ * ‖m‖ := mul_lt_mul_of_pos_left hm_pow_lt (by norm_num)
    _ = ‖c 1‖ * ‖m‖ := by rw [hc1_norm]

/-- If `f(m) = ∑' n, c n * m ^ n` has `c 0 = 0`, `‖c 1‖ = 7⁻¹`, and `7 ∣ c n` for all `n ≥ 2`,
  then `f` has NO nonzero zero `m` divisible by `7`. -/
theorem occupied_disk_no_nonzero_multiple_of_seven
    (c : ℕ → ℤ_[7]) (m : ℤ_[7])
    (hsum : Summable (fun n : ℕ => c n * m ^ n))
    (hc0 : c 0 = 0) (hc1_norm : ‖c 1‖ = (7 : ℝ)⁻¹)
    (hcn_dvd : ∀ n : ℕ, 2 ≤ n → (7 : ℤ_[7]) ∣ c n)
    (hm7 : (7 : ℤ_[7]) ∣ m) (hf0 : (∑' n : ℕ, c n * m ^ n) = 0) :
    m = 0 := by
  by_contra hm0
  have hc1_ne : c 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc1_norm
    norm_num at hc1_norm
  exact ultrametric_series_ne_zero c m hsum hc0 hc1_ne hm0
    (ultrametric_dominance_of_dvd_seven c m hc1_norm hcn_dvd hm0 hm7) hf0

/-- Occupied disk unique-zero theorem (general form): if any common zero `m : ℤ_[7]` of `f1, f2`
  must satisfy `7 ∣ m` (e.g. from mod `7` or mod `49` root exclusion) AND at least one `f_i`
  is given by a convergent power series with `c 0 = 0`, `‖c 1‖ = 7⁻¹`, and `7 ∣ c n` (`n ≥ 2`),
  then `m = 0` is the UNIQUE common zero of `f1, f2` in `ℤ_[7]`. -/
theorem occupied_disk_unique_zero
    (f1 f2 : ℤ_[7] → ℤ_[7])
    (hmod : ∀ m : ℤ_[7], f1 m = 0 ∧ f2 m = 0 → PadicInt.toZMod m = 0)
    (hser :
      (∃ c : ℕ → ℤ_[7], (∀ m, Summable (fun n => c n * m ^ n)) ∧
        (∀ m, f1 m = ∑' n, c n * m ^ n) ∧ c 0 = 0 ∧ ‖c 1‖ = (7 : ℝ)⁻¹ ∧
        (∀ n, 2 ≤ n → (7 : ℤ_[7]) ∣ c n)) ∨
      (∃ c : ℕ → ℤ_[7], (∀ m, Summable (fun n => c n * m ^ n)) ∧
        (∀ m, f2 m = ∑' n, c n * m ^ n) ∧ c 0 = 0 ∧ ‖c 1‖ = (7 : ℝ)⁻¹ ∧
        (∀ n, 2 ≤ n → (7 : ℤ_[7]) ∣ c n)))
    (m : ℤ_[7]) (h : f1 m = 0 ∧ f2 m = 0) : m = 0 := by
  have hm7 : (7 : ℤ_[7]) ∣ m := (toZMod_eq_zero_iff_dvd_seven m).mp (hmod m h)
  rcases hser with ⟨c, hsum, hfeq, hc0, hc1, hcn⟩ | ⟨c, hsum, hfeq, hc0, hc1, hcn⟩
  · exact occupied_disk_no_nonzero_multiple_of_seven c m (hsum m) hc0 hc1 hcn hm7 (hfeq m ▸ h.1)
  · exact occupied_disk_no_nonzero_multiple_of_seven c m (hsum m) hc0 hc1 hcn hm7 (hfeq m ▸ h.2)

/-- Helper turning a mod `7^2` quadratic check (`r = 0` is the unique common root in `ZMod 7`)
  into the `hmod` hypothesis of `occupied_disk_unique_zero`. -/
theorem toZMod_eq_zero_of_mod49_unique_zero
    (f1 f2 : ℤ_[7] → ℤ_[7]) (a0 a1 a2 b0 b1 b2 : ℤ)
    (hf1 : ∀ m : ℤ_[7], ∃ r : ℤ_[7], f1 m = 7 * evalQuad (a0 : ℤ_[7]) a1 a2 m + 7 ^ 2 * r)
    (hf2 : ∀ m : ℤ_[7], ∃ r : ℤ_[7], f2 m = 7 * evalQuad (b0 : ℤ_[7]) b1 b2 m + 7 ^ 2 * r)
    (huniq : ∀ r : ZMod 7,
      evalQuad (a0 : ZMod 7) a1 a2 r = 0 ∧ evalQuad (b0 : ZMod 7) b1 b2 r = 0 → r = 0)
    (m : ℤ_[7]) (h : f1 m = 0 ∧ f2 m = 0) : PadicInt.toZMod m = 0 := by
  have h1 : (7 : ZMod (7 ^ 2)) * evalQuad (a0 : ZMod (7 ^ 2)) a1 a2 (PadicInt.toZModPow 2 m) = 0 := by
    rcases hf1 m with ⟨r, hr⟩
    have h49 : ((7 : ZMod (7 ^ 2)) ^ 2) = 0 := by decide
    have := congrArg (PadicInt.toZModPow 2) hr
    rw [h.1, map_zero, map_add, map_mul, map_mul, map_pow, map_ofNat] at this
    simpa [evalQuad, h49] using this.symm
  have h2 : (7 : ZMod (7 ^ 2)) * evalQuad (b0 : ZMod (7 ^ 2)) b1 b2 (PadicInt.toZModPow 2 m) = 0 := by
    rcases hf2 m with ⟨r, hr⟩
    have h49 : ((7 : ZMod (7 ^ 2)) ^ 2) = 0 := by decide
    have := congrArg (PadicInt.toZModPow 2) hr
    rw [h.2, map_zero, map_add, map_mul, map_mul, map_pow, map_ofNat] at this
    simpa [evalQuad, h49] using this.symm
  rw [seven_mul_eq_zero_iff_mod7] at h1 h2
  simp only [evalQuad, map_add, map_mul, map_pow, map_intCast, mod49To7_toZModPow2] at h1 h2
  exact huniq (PadicInt.toZMod m) ⟨h1, h2⟩

/-- Helper turning a mod `7^3` cubic check (every common root in `ZMod 49` reduces to `0 : ZMod 7`,
  used for `P5` and `P6`) into the `hmod` hypothesis of `occupied_disk_unique_zero`. -/
theorem toZMod_eq_zero_of_mod343_cubic_unique_zero
    (f1 f2 : ℤ_[7] → ℤ_[7]) (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ)
    (hf1 : ∀ m : ℤ_[7], ∃ r : ℤ_[7], f1 m = 7 * evalCubic (a0 : ℤ_[7]) a1 a2 a3 m + 7 ^ 3 * r)
    (hf2 : ∀ m : ℤ_[7], ∃ r : ℤ_[7], f2 m = 7 * evalCubic (b0 : ℤ_[7]) b1 b2 b3 m + 7 ^ 3 * r)
    (huniq : ∀ r : ZMod (7 ^ 2),
      evalCubic (a0 : ZMod (7 ^ 2)) a1 a2 a3 r = 0 ∧
      evalCubic (b0 : ZMod (7 ^ 2)) b1 b2 b3 r = 0 → mod49To7 r = 0)
    (m : ℤ_[7]) (h : f1 m = 0 ∧ f2 m = 0) : PadicInt.toZMod m = 0 := by
  have h1 : (7 : ZMod (7 ^ 3)) * evalCubic (a0 : ZMod (7 ^ 3)) a1 a2 a3 (PadicInt.toZModPow 3 m) = 0 := by
    rcases hf1 m with ⟨r, hr⟩
    have h343 : ((7 : ZMod (7 ^ 3)) ^ 3) = 0 := by decide
    have := congrArg (PadicInt.toZModPow 3) hr
    rw [h.1, map_zero, map_add, map_mul, map_mul, map_pow, map_ofNat] at this
    simpa [evalCubic, h343] using this.symm
  have h2 : (7 : ZMod (7 ^ 3)) * evalCubic (b0 : ZMod (7 ^ 3)) b1 b2 b3 (PadicInt.toZModPow 3 m) = 0 := by
    rcases hf2 m with ⟨r, hr⟩
    have h343 : ((7 : ZMod (7 ^ 3)) ^ 3) = 0 := by decide
    have := congrArg (PadicInt.toZModPow 3) hr
    rw [h.2, map_zero, map_add, map_mul, map_mul, map_pow, map_ofNat] at this
    simpa [evalCubic, h343] using this.symm
  rw [seven_mul_eq_zero_iff_mod49] at h1 h2
  simp only [evalCubic, map_add, map_mul, map_pow, map_intCast, mod343To49_toZModPow3] at h1 h2
  rw [← mod49To7_toZModPow2]
  exact huniq (PadicInt.toZModPow 2 m) ⟨h1, h2⟩

/-! ## Concrete Decidable Root-Exclusion Checks for All 11 Residue Disks of `Q_f(ℤ_7)`

Verified coefficients of `H₁(7m) / 7` and `H₂(7m) / 7` modulo `7` and modulo `49`
from `scripts/proto_all11_clean.py`:
- Vacant disks: `V0, V2, V3` excluded mod `7`; `V1` excluded mod `49`.
- Occupied disks: `P0, P1, P2, P3, P4` have unique common root `0` mod `7`;
  `P5` and `P6` have unique common root `0` mod `49` (and at least one nonzero linear term mod `7`).
-/

/-- Vacant disk `V0 = (1 : 0 : 2)`: `H₁/7 ≡ 5 + 4m + 2m²`, `H₂/7 ≡ 6 + 3m + 5m² (mod 7)` have no common root. -/
theorem disk_V0_no_common_root_mod7 :
    ∀ r : ZMod 7, ¬ (evalQuad 5 4 2 r = 0 ∧ evalQuad 6 3 5 r = 0) := by
  decide

/-- Vacant disk `V1 = (1 : 0 : 3)`: mod `7`, both vanish only at `r = 2`, and mod `49`:
  `H₁/7 ≡ 6 + 47m + 3m² + 14m³ + 14m⁴`, `H₂/7 ≡ 24 + 11m + 20m² + 14m⁴ (mod 49)` have no common root. -/
theorem disk_V1_no_common_root_mod49 :
    ∀ r : ZMod (7 ^ 2),
      ¬ (evalQuartic 6 47 3 14 14 r = 0 ∧ evalQuartic 24 11 20 0 14 r = 0) := by
  decide

/-- In fact `H₂/7` alone has no root modulo `49` on `V1` (both exact quartic and cubic truncation). -/
theorem disk_V1_H2_no_root_mod49 :
    ∀ r : ZMod (7 ^ 2), evalQuartic 24 11 20 0 14 r ≠ 0 := by
  decide

theorem disk_V1_cubic_no_common_root_mod49 :
    ∀ r : ZMod (7 ^ 2),
      ¬ (evalCubic 6 47 3 14 r = 0 ∧ evalCubic 24 11 20 0 r = 0) := by
  decide

/-- Vacant disk `V2 = (1 : 3 : 4)`: `H₁/7 ≡ 4 + 6m + 6m²` (no roots mod 7), `H₂/7 ≡ 1 + 3m + 4m² (mod 7)`. -/
theorem disk_V2_no_common_root_mod7 :
    ∀ r : ZMod 7, ¬ (evalQuad 4 6 6 r = 0 ∧ evalQuad 1 3 4 r = 0) := by
  decide

/-- Vacant disk `V3 = (1 : 6 : 3)`: `H₁/7 ≡ 6 + m + 6m²`, `H₂/7 ≡ 3 + 6m + 5m² (mod 7)` have no common root. -/
theorem disk_V3_no_common_root_mod7 :
    ∀ r : ZMod 7, ¬ (evalQuad 6 1 6 r = 0 ∧ evalQuad 3 6 5 r = 0) := by
  decide

/-- Occupied disk `P0 = (1 : 0 : 0)`: `H₁/7 ≡ 5m + 4m²`, `H₂/7 ≡ 5m (mod 7)`, unique common root `0`. -/
theorem disk_P0_unique_root_mod7 :
    ∀ r : ZMod 7, evalQuad 0 5 4 r = 0 ∧ evalQuad 0 5 0 r = 0 → r = 0 := by
  decide

/-- Occupied disk `P1 = (0 : 1 : 0)`: `H₁/7 ≡ 2m + 6m²`, `H₂/7 ≡ 3m + 5m² (mod 7)`, unique common root `0`. -/
theorem disk_P1_unique_root_mod7 :
    ∀ r : ZMod 7, evalQuad 0 2 6 r = 0 ∧ evalQuad 0 3 5 r = 0 → r = 0 := by
  decide

/-- Occupied disk `P2 = (1 : 1 : 0)`: `H₁/7 ≡ 3m + 3m²`, `H₂/7 ≡ 6m + m² (mod 7)`, unique common root `0`. -/
theorem disk_P2_unique_root_mod7 :
    ∀ r : ZMod 7, evalQuad 0 3 3 r = 0 ∧ evalQuad 0 6 1 r = 0 → r = 0 := by
  decide

/-- Occupied disk `P3 = (1 : 0 : 1)`: `H₁/7 ≡ 5m + 5m²`, `H₂/7 ≡ 4m + m² (mod 7)`, unique common root `0`. -/
theorem disk_P3_unique_root_mod7 :
    ∀ r : ZMod 7, evalQuad 0 5 5 r = 0 ∧ evalQuad 0 4 1 r = 0 → r = 0 := by
  decide

/-- Occupied disk `P4 = (1 : 1 : 1)`: `H₁/7 ≡ 5m + 4m²`, `H₂/7 ≡ 2m² (mod 7)`, unique common root `0`. -/
theorem disk_P4_unique_root_mod7 :
    ∀ r : ZMod 7, evalQuad 0 5 4 r = 0 ∧ evalQuad 0 0 2 r = 0 → r = 0 := by
  decide

/-- Occupied disk `P5 = (1 : -1 : 1)`: mod `7`, both vanish at `0, 2`; mod `49`,
  `H₁/7 ≡ 18m + 5m² + 21m³` (roots `0, 9`) and `H₂/7 ≡ 48m + 39m² + 14m³` (roots `0, 30`),
  so `0` is the unique common root mod `49` (and hence `0 mod 7`). -/
theorem disk_P5_unique_root_mod49 :
    ∀ r : ZMod (7 ^ 2),
      evalCubic 0 18 5 21 r = 0 ∧ evalCubic 0 48 39 14 r = 0 → r = 0 := by
  decide

theorem disk_P5_unique_root_mod49_to7 :
    ∀ r : ZMod (7 ^ 2),
      evalCubic 0 18 5 21 r = 0 ∧ evalCubic 0 48 39 14 r = 0 → mod49To7 r = 0 := by
  intro r hr
  rw [disk_P5_unique_root_mod49 r hr, map_zero]

/-- Occupied disk `P6 = (5 : 3 : 2)`: `H₁/7 ≡ 7m + 35m² (mod 49)` (so `H₁/49 ≡ m + 5m² mod 7`)
  and `H₂/7 ≡ 26m + 48m² + 14m³ (mod 49)` (`H₂/7 ≡ 5m + 6m² mod 7`),
  so `0` is the unique common root mod `49` (and mod `7` after dividing `H₁` by `7`). -/
theorem disk_P6_unique_root_mod49 :
    ∀ r : ZMod (7 ^ 2),
      evalCubic 0 7 35 0 r = 0 ∧ evalCubic 0 26 48 14 r = 0 → r = 0 := by
  decide

theorem disk_P6_unique_root_mod49_to7 :
    ∀ r : ZMod (7 ^ 2),
      evalCubic 0 7 35 0 r = 0 ∧ evalCubic 0 26 48 14 r = 0 → mod49To7 r = 0 := by
  intro r hr
  rw [disk_P6_unique_root_mod49 r hr, map_zero]

theorem disk_P6_scaled_unique_root_mod7 :
    ∀ r : ZMod 7, evalQuad 0 1 5 r = 0 ∧ evalQuad 0 5 6 r = 0 → r = 0 := by
  decide

/-- Linear terms on all 7 occupied disks `P0..P6`: at least one of `(H₁/7)'(0)` or `(H₂/7)'(0)`
  is nonzero in `ZMod 7`, ensuring `‖c_{i, 1}‖ = 7⁻¹` for the ultrametric unique-zero lemma. -/
theorem occupied_disks_linear_term_units :
    ((5 : ZMod 7) ≠ 0) ∧  -- P0: H1'(0)/7 = 5, H2'(0)/7 = 5
    ((2 : ZMod 7) ≠ 0) ∧  -- P1: H1'(0)/7 = 2, H2'(0)/7 = 3
    ((3 : ZMod 7) ≠ 0) ∧  -- P2: H1'(0)/7 = 3, H2'(0)/7 = 6
    ((5 : ZMod 7) ≠ 0) ∧  -- P3: H1'(0)/7 = 5, H2'(0)/7 = 4
    ((5 : ZMod 7) ≠ 0) ∧  -- P4: H1'(0)/7 = 5
    ((4 : ZMod 7) ≠ 0) ∧  -- P5: H1'(0)/7 = 4, H2'(0)/7 = 6
    ((5 : ZMod 7) ≠ 0) := by -- P6: H2'(0)/7 = 5
  decide

end BdmtvSplitCartan13.Stage4

end MergedPart2

section MergedPart3

/-!
# Stage 4 Foundation 1: Exact Algebraic Symplectic Basis of `H^1_dR(Q_f / ℚ)`

Constructs the exact algebraic expansion algebra `A_inf = ℚ[u] / (Q_inf(u))` at the
four points at infinity `Q_f ∩ {X + Y + Z = 0}`, the truncated power series ring
`Ser5 = A_inf[s] / (s^5)` in `s = (X + Y + Z) / Y`, the holomorphic basis
`ω_0, ω_1, ω_2 = X, Y, Z · ω_unit`, and the exact 2nd-kind basis
`η_0, η_1, η_2 = P_{η_j}(X, Y, Z) / (X + Y + Z)^3 · ω_unit` with denominator
`1529349 = 3 * 509783` (coprime to `7`).

Proves over `ℚ`:
1. `eta_res_zero`: `Res_{L1=0}(η_j) = 0` at all 4 points of `L_1 = 0` for `j = 0, 1, 2`.
2. `cup_omega_eta`: `⟨ω_i, η_j⟩ = δ_{ij}` for all `i, j ∈ Fin 3`.
3. `cup_eta_eta`: `⟨η_i, η_j⟩ = 0` for all `i, j ∈ Fin 3` (isotropic complement).
4. `not_seven_dvd_etaDen` and `qfPoly_L1_no_f7_roots`: `7 ∤ 1529349` and `L_1 = 0`
   misses all 11 `𝔽_7`-disks of `Q_f`.
-/

namespace BdmtvSplitCartan13.Stage4

/-- Common denominator of the 2nd-kind basis `η_0, η_1, η_2`. -/
def etaDen : ℕ := 1529349

theorem etaDen_factor : etaDen = 3 * 509783 := by norm_num [etaDen]

theorem not_seven_dvd_etaDen : ¬ (7 ∣ etaDen) := by decide

/-- Defining quartic `Q_inf(u) = Q_f(u, 1, -1 - u)` of the 4 points `Q_f ∩ {X + Y + Z = 0}`. -/
def qInfPoly {R : Type*} [CommRing R] (u : R) : R :=
  -4 * u ^ 4 - u ^ 3 + 13 * u ^ 2 + 17 * u + 5

theorem qfPoly_on_L1_eq_qInf {R : Type*} [CommRing R] (u : R) :
    qfPoly u 1 (-1 - u) = qInfPoly u := by
  simp [qfPoly, qInfPoly]; ring

/-- `L_1 = X + Y + Z = 0` has no roots on `Q_f` over `𝔽_7` (in affine/homogeneous form). -/
theorem qfPoly_L1_no_f7_roots (x y : ZMod 7) (h : x ≠ 0 ∨ y ≠ 0) :
    qfPoly x y (-(x + y)) ≠ 0 := by
  revert x y h; decide

theorem qfPoly_L1_no_f7_proj (x y z : ZMod 7) (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hL1 : x + y + z = 0) : qfPoly x y z ≠ 0 := by
  revert x y z hxyz hL1; decide

theorem qInfPoly_no_f7_roots (u : ZMod 7) : qInfPoly u ≠ 0 := by
  revert u; decide

/-- Integer-cleared homogeneous quartic numerators `1529349 * P_{η_j}(X, Y, Z)` for `η_0, η_1, η_2`. -/
def pEtaNum0 {R : Type*} [CommRing R] (x y z : R) : R :=
  2195767 * x ^ 3 * y - 319774 * x ^ 3 * z + 6587301 * x ^ 2 * y ^ 2
  + 5627979 * x ^ 2 * y * z - 959322 * x ^ 2 * z ^ 2 + 6587301 * x * y ^ 3
  + 12215280 * x * y ^ 2 * z + 4668657 * x * y * z ^ 2 + 7446210 * x * z ^ 3
  + 2585467 * y ^ 4 - 39942469 * y ^ 3 * z + 121830111 * y ^ 2 * z ^ 2
  - 177737285 * y * z ^ 3 + 35404610 * z ^ 4

def pEtaNum1 {R : Type*} [CommRing R] (x y z : R) : R :=
  -2195767 * x ^ 4 - 6587301 * x ^ 3 * y - 3915678 * x ^ 3 * z
  - 6587301 * x ^ 2 * y ^ 2 - 5159733 * x ^ 2 * y * z + 1427568 * x ^ 2 * z ^ 2
  - 2195767 * x * y ^ 3 + 1427568 * x * y ^ 2 * z + 9442437 * x * y * z ^ 2
  - 89898403 * x * z ^ 3 + 9861698 * y ^ 4 - 34553249 * y ^ 3 * z
  + 69544005 * y ^ 2 * z ^ 2 - 64048879 * y * z ^ 3 + 48806410 * z ^ 4

def pEtaNum2 {R : Type*} [CommRing R] (x y z : R) : R :=
  319774 * x ^ 4 - 1712301 * x ^ 3 * y + 959322 * x ^ 3 * z
  - 7055547 * x ^ 2 * y ^ 2 - 6096225 * x ^ 2 * y * z + 959322 * x ^ 2 * z ^ 2
  - 7695095 * x * y ^ 3 - 15070416 * x * y ^ 2 * z - 7055547 * x * y * z ^ 2
  - 122831687 * x * z ^ 3 - 4651337 * y ^ 4 + 3621563 * y ^ 3 * z
  + 754815 * y ^ 2 * z ^ 2 - 85383605 * y * z ^ 3 + 188389619 * z ^ 4

def pEtaNum (j : Fin 3) {R : Type*} [CommRing R] (x y z : R) : R :=
  match j with
  | 0 => pEtaNum0 x y z
  | 1 => pEtaNum1 x y z
  | 2 => pEtaNum2 x y z

theorem pEtaNum_homog (j : Fin 3) {R : Type*} [CommRing R] (t x y z : R) :
    pEtaNum j (t * x) (t * y) (t * z) = t ^ 4 * pEtaNum j x y z := by
  fin_cases j <;> simp [pEtaNum, pEtaNum0, pEtaNum1, pEtaNum2] <;> ring

/-! ## Exact Algebraic Expansion Algebra `A_inf = ℚ[u] / (Q_inf(u))` -/

/-- Element `c0 + c1 * α + c2 * α^2 + c3 * α^3` of `A_inf = ℚ[α] / (-4α^4 - α^3 + 13α^2 + 17α + 5)`. -/
structure AInf where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  deriving DecidableEq

theorem AInf.ext {x y : AInf} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; rfl

namespace AInf

def ofRat (q : ℚ) : AInf := ⟨q, 0, 0, 0⟩
def alpha : AInf := ⟨0, 1, 0, 0⟩

def zero : AInf := ⟨0, 0, 0, 0⟩
def one : AInf := ⟨1, 0, 0, 0⟩
def neg (a : AInf) : AInf := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
def sum (a b : AInf) : AInf := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
def diff (a b : AInf) : AInf := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩
def scale (q : ℚ) (a : AInf) : AInf := ⟨q * a.c0, q * a.c1, q * a.c2, q * a.c3⟩

/-- Exact multiplication in `ℚ[α] / (Q_inf(α))` using:
  `α^4 = (5/4) + (17/4)α + (13/4)α^2 - (1/4)α^3`,
  `α^5 = (-5/16) + (3/16)α + (55/16)α^2 + (53/16)α^3`,
  `α^6 = (265/64) + (881/64)α + (701/64)α^2 + (167/64)α^3`. -/
def mul (a b : AInf) : AInf :=
  let p0 := a.c0 * b.c0
  let p1 := a.c0 * b.c1 + a.c1 * b.c0
  let p2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let p3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let p4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  let p5 := a.c2 * b.c3 + a.c3 * b.c2
  let p6 := a.c3 * b.c3
  ⟨p0 + (5 / 4) * p4 - (5 / 16) * p5 + (265 / 64) * p6,
   p1 + (17 / 4) * p4 + (3 / 16) * p5 + (881 / 64) * p6,
   p2 + (13 / 4) * p4 + (55 / 16) * p5 + (701 / 64) * p6,
   p3 - (1 / 4) * p4 + (53 / 16) * p5 + (167 / 64) * p6⟩

instance : Zero AInf := ⟨zero⟩
instance : One AInf := ⟨one⟩
instance : Add AInf := ⟨sum⟩
instance : Neg AInf := ⟨neg⟩
instance : Sub AInf := ⟨diff⟩
instance : Mul AInf := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : AInf).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : AInf).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : AInf).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : AInf).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : AInf).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : AInf).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : AInf).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : AInf).c3 = 0 := rfl
@[simp] lemma sum_c0 (a b : AInf) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma sum_c1 (a b : AInf) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma sum_c2 (a b : AInf) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma sum_c3 (a b : AInf) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma neg_c0 (a : AInf) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : AInf) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : AInf) : (-a).c2 = -a.c2 := rfl
@[simp] lemma neg_c3 (a : AInf) : (-a).c3 = -a.c3 := rfl
@[simp] lemma sub_c0 (a b : AInf) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : AInf) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : AInf) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma sub_c3 (a b : AInf) : (a - b).c3 = a.c3 - b.c3 := rfl

lemma mul_c0 (a b : AInf) : (a * b).c0 =
    a.c0 * b.c0 + (5 / 4) * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    - (5 / 16) * (a.c2 * b.c3 + a.c3 * b.c2) + (265 / 64) * (a.c3 * b.c3) := rfl
lemma mul_c1 (a b : AInf) : (a * b).c1 =
    (a.c0 * b.c1 + a.c1 * b.c0) + (17 / 4) * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + (3 / 16) * (a.c2 * b.c3 + a.c3 * b.c2) + (881 / 64) * (a.c3 * b.c3) := rfl
lemma mul_c2 (a b : AInf) : (a * b).c2 =
    (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) + (13 / 4) * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + (55 / 16) * (a.c2 * b.c3 + a.c3 * b.c2) + (701 / 64) * (a.c3 * b.c3) := rfl
lemma mul_c3 (a b : AInf) : (a * b).c3 =
    (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0)
    - (1 / 4) * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + (53 / 16) * (a.c2 * b.c3 + a.c3 * b.c2) + (167 / 64) * (a.c3 * b.c3) := rfl

instance : SMul ℕ AInf := ⟨fun n a => scale n a⟩
instance : SMul ℤ AInf := ⟨fun z a => scale z a⟩
instance : NatCast AInf := ⟨fun n => ofRat n⟩
instance : IntCast AInf := ⟨fun z => ofRat z⟩

@[simp] lemma nsmul_c0 (n : ℕ) (a : AInf) : (n • a).c0 = n * a.c0 := rfl
@[simp] lemma nsmul_c1 (n : ℕ) (a : AInf) : (n • a).c1 = n * a.c1 := rfl
@[simp] lemma nsmul_c2 (n : ℕ) (a : AInf) : (n • a).c2 = n * a.c2 := rfl
@[simp] lemma nsmul_c3 (n : ℕ) (a : AInf) : (n • a).c3 = n * a.c3 := rfl
@[simp] lemma zsmul_c0 (z : ℤ) (a : AInf) : (z • a).c0 = z * a.c0 := rfl
@[simp] lemma zsmul_c1 (z : ℤ) (a : AInf) : (z • a).c1 = z * a.c1 := rfl
@[simp] lemma zsmul_c2 (z : ℤ) (a : AInf) : (z • a).c2 = z * a.c2 := rfl
@[simp] lemma zsmul_c3 (z : ℤ) (a : AInf) : (z • a).c3 = z * a.c3 := rfl
@[simp] lemma ofRat_c0 (q : ℚ) : (ofRat q).c0 = q := rfl
@[simp] lemma ofRat_c1 (q : ℚ) : (ofRat q).c1 = 0 := rfl
@[simp] lemma ofRat_c2 (q : ℚ) : (ofRat q).c2 = 0 := rfl
@[simp] lemma ofRat_c3 (q : ℚ) : (ofRat q).c3 = 0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : AInf).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : AInf).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : AInf).c2 = 0 := rfl
@[simp] lemma natCast_c3 (n : ℕ) : (n : AInf).c3 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : AInf).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : AInf).c1 = 0 := rfl
@[simp] lemma intCast_c2 (z : ℤ) : (z : AInf).c2 = 0 := rfl
@[simp] lemma intCast_c3 (z : ℤ) : (z : AInf).c3 = 0 := rfl

instance : CommRing AInf := {
  zero_add := fun a => by apply AInf.ext <;> simp, add_assoc := fun a b c => by apply AInf.ext <;> simp <;> ring, add_zero := fun a => by apply AInf.ext <;> simp,
  nsmul := (· • ·),
  nsmul_zero := fun a => by apply AInf.ext <;> simp,
  nsmul_succ := fun n a => by apply AInf.ext <;> simp <;> ring,
  zsmul := (· • ·),
  zsmul_zero' := fun a => by apply AInf.ext <;> simp,
  zsmul_succ' := fun n a => by apply AInf.ext <;> simp <;> ring,
  zsmul_neg' := fun n a => by apply AInf.ext <;> simp <;> ring,
  natCast := Nat.cast,
  natCast_zero := by apply AInf.ext <;> simp,
  natCast_succ := fun n => by apply AInf.ext <;> simp,
  intCast := Int.cast,
  intCast_ofNat := fun n => by apply AInf.ext <;> simp,
  intCast_negSucc := fun n => by apply AInf.ext <;> simp,
  neg_add_cancel := fun a => by apply AInf.ext <;> simp, add_comm := fun a b => by apply AInf.ext <;> simp <;> ring,
  left_distrib := fun a b c => by apply AInf.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring,
  right_distrib := fun a b c => by apply AInf.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring,
  zero_mul := fun a => by apply AInf.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
  mul_zero := fun a => by apply AInf.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
  mul_assoc := fun a b c => by apply AInf.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring,
  one_mul := fun a => by apply AInf.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
  mul_one := fun a => by apply AInf.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
  mul_comm := fun a b => by apply AInf.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring,
  sub_eq_add_neg := fun a b => by apply AInf.ext <;> simp [sub_eq_add_neg] }

@[simp] lemma ofNat_c0 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : AInf).c0 = n := rfl
@[simp] lemma ofNat_c1 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : AInf).c1 = 0 := rfl
@[simp] lemma ofNat_c2 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : AInf).c2 = 0 := rfl
@[simp] lemma ofNat_c3 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : AInf).c3 = 0 := rfl

theorem qInfPoly_alpha : qInfPoly AInf.alpha = 0 := by
  apply AInf.ext <;> simp [qInfPoly, alpha, pow_succ, mul_c0, mul_c1, mul_c2, mul_c3] <;> norm_num

/-- The algebra trace `Tr_{A_inf / ℚ}(x)` of left multiplication by `x`. -/
def trace (x : AInf) : ℚ :=
  4 * x.c0 - (1 / 4) * x.c1 + (105 / 16) * x.c2 + (659 / 64) * x.c3

theorem trace_eq_mul_trace (x : AInf) :
    x.trace = (x * 1).c0 + (x * alpha).c1 + (x * alpha ^ 2).c2 + (x * alpha ^ 3).c3 := by
  simp [trace, alpha, pow_succ, mul_c0, mul_c1, mul_c2, mul_c3]; ring

theorem trace_zero : (0 : AInf).trace = 0 := by simp [trace]
theorem trace_add (a b : AInf) : (a + b).trace = a.trace + b.trace := by simp [trace]; ring
theorem trace_scale (q : ℚ) (a : AInf) : (scale q a).trace = q * a.trace := by simp [trace, scale]; ring

end AInf

/-! ## Truncated Power Series Ring `Ser5 = A_inf[s] / (s^5)` -/

/-- Truncated power series `s0 + s1 * s + s2 * s^2 + s3 * s^3 + s4 * s^4 + O(s^5)` over `A_inf`. -/
structure Ser5 where
  s0 : AInf
  s1 : AInf
  s2 : AInf
  s3 : AInf
  s4 : AInf
  deriving DecidableEq

theorem Ser5.ext {x y : Ser5} (h0 : x.s0 = y.s0) (h1 : x.s1 = y.s1) (h2 : x.s2 = y.s2) (h3 : x.s3 = y.s3) (h4 : x.s4 = y.s4) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; cases h4; rfl

namespace Ser5

def ofAInf (a : AInf) : Ser5 := ⟨a, 0, 0, 0, 0⟩
def ofRat (q : ℚ) : Ser5 := ofAInf (AInf.ofRat q)
def varS : Ser5 := ⟨0, 1, 0, 0, 0⟩

def coeff (f : Ser5) : Fin 5 → AInf
  | 0 => f.s0
  | 1 => f.s1
  | 2 => f.s2
  | 3 => f.s3
  | 4 => f.s4

def zero : Ser5 := ⟨0, 0, 0, 0, 0⟩
def one : Ser5 := ⟨1, 0, 0, 0, 0⟩
def neg (a : Ser5) : Ser5 := ⟨-a.s0, -a.s1, -a.s2, -a.s3, -a.s4⟩
def sum (a b : Ser5) : Ser5 := ⟨a.s0 + b.s0, a.s1 + b.s1, a.s2 + b.s2, a.s3 + b.s3, a.s4 + b.s4⟩
def diff (a b : Ser5) : Ser5 := ⟨a.s0 - b.s0, a.s1 - b.s1, a.s2 - b.s2, a.s3 - b.s3, a.s4 - b.s4⟩
def mul (a b : Ser5) : Ser5 :=
  ⟨a.s0 * b.s0,
   a.s0 * b.s1 + a.s1 * b.s0,
   a.s0 * b.s2 + a.s1 * b.s1 + a.s2 * b.s0,
   a.s0 * b.s3 + a.s1 * b.s2 + a.s2 * b.s1 + a.s3 * b.s0,
   a.s0 * b.s4 + a.s1 * b.s3 + a.s2 * b.s2 + a.s3 * b.s1 + a.s4 * b.s0⟩

instance : Zero Ser5 := ⟨zero⟩
instance : One Ser5 := ⟨one⟩
instance : Add Ser5 := ⟨sum⟩
instance : Neg Ser5 := ⟨neg⟩
instance : Sub Ser5 := ⟨diff⟩
instance : Mul Ser5 := ⟨mul⟩

@[simp] lemma zero_s0 : (0 : Ser5).s0 = 0 := rfl
@[simp] lemma zero_s1 : (0 : Ser5).s1 = 0 := rfl
@[simp] lemma zero_s2 : (0 : Ser5).s2 = 0 := rfl
@[simp] lemma zero_s3 : (0 : Ser5).s3 = 0 := rfl
@[simp] lemma zero_s4 : (0 : Ser5).s4 = 0 := rfl
@[simp] lemma one_s0 : (1 : Ser5).s0 = 1 := rfl
@[simp] lemma one_s1 : (1 : Ser5).s1 = 0 := rfl
@[simp] lemma one_s2 : (1 : Ser5).s2 = 0 := rfl
@[simp] lemma one_s3 : (1 : Ser5).s3 = 0 := rfl
@[simp] lemma one_s4 : (1 : Ser5).s4 = 0 := rfl
@[simp] lemma sum_s0 (a b : Ser5) : (a + b).s0 = a.s0 + b.s0 := rfl
@[simp] lemma sum_s1 (a b : Ser5) : (a + b).s1 = a.s1 + b.s1 := rfl
@[simp] lemma sum_s2 (a b : Ser5) : (a + b).s2 = a.s2 + b.s2 := rfl
@[simp] lemma sum_s3 (a b : Ser5) : (a + b).s3 = a.s3 + b.s3 := rfl
@[simp] lemma sum_s4 (a b : Ser5) : (a + b).s4 = a.s4 + b.s4 := rfl
@[simp] lemma neg_s0 (a : Ser5) : (-a).s0 = -a.s0 := rfl
@[simp] lemma neg_s1 (a : Ser5) : (-a).s1 = -a.s1 := rfl
@[simp] lemma neg_s2 (a : Ser5) : (-a).s2 = -a.s2 := rfl
@[simp] lemma neg_s3 (a : Ser5) : (-a).s3 = -a.s3 := rfl
@[simp] lemma neg_s4 (a : Ser5) : (-a).s4 = -a.s4 := rfl
@[simp] lemma sub_s0 (a b : Ser5) : (a - b).s0 = a.s0 - b.s0 := rfl
@[simp] lemma sub_s1 (a b : Ser5) : (a - b).s1 = a.s1 - b.s1 := rfl
@[simp] lemma sub_s2 (a b : Ser5) : (a - b).s2 = a.s2 - b.s2 := rfl
@[simp] lemma sub_s3 (a b : Ser5) : (a - b).s3 = a.s3 - b.s3 := rfl
@[simp] lemma sub_s4 (a b : Ser5) : (a - b).s4 = a.s4 - b.s4 := rfl
@[simp] lemma mul_s0 (a b : Ser5) : (a * b).s0 = a.s0 * b.s0 := rfl
@[simp] lemma mul_s1 (a b : Ser5) : (a * b).s1 = a.s0 * b.s1 + a.s1 * b.s0 := rfl
@[simp] lemma mul_s2 (a b : Ser5) : (a * b).s2 = a.s0 * b.s2 + a.s1 * b.s1 + a.s2 * b.s0 := rfl
@[simp] lemma mul_s3 (a b : Ser5) : (a * b).s3 = a.s0 * b.s3 + a.s1 * b.s2 + a.s2 * b.s1 + a.s3 * b.s0 := rfl
@[simp] lemma mul_s4 (a b : Ser5) : (a * b).s4 = a.s0 * b.s4 + a.s1 * b.s3 + a.s2 * b.s2 + a.s3 * b.s1 + a.s4 * b.s0 := rfl

def scale (q : ℚ) (a : Ser5) : Ser5 :=
  ⟨AInf.scale q a.s0, AInf.scale q a.s1, AInf.scale q a.s2, AInf.scale q a.s3, AInf.scale q a.s4⟩

instance : SMul ℕ Ser5 := ⟨fun n a => scale n a⟩
instance : SMul ℤ Ser5 := ⟨fun z a => scale z a⟩
instance : NatCast Ser5 := ⟨fun n => ofRat n⟩
instance : IntCast Ser5 := ⟨fun z => ofRat z⟩

@[simp] lemma nsmul_s0 (n : ℕ) (a : Ser5) : (n • a).s0 = n • a.s0 := rfl
@[simp] lemma nsmul_s1 (n : ℕ) (a : Ser5) : (n • a).s1 = n • a.s1 := rfl
@[simp] lemma nsmul_s2 (n : ℕ) (a : Ser5) : (n • a).s2 = n • a.s2 := rfl
@[simp] lemma nsmul_s3 (n : ℕ) (a : Ser5) : (n • a).s3 = n • a.s3 := rfl
@[simp] lemma nsmul_s4 (n : ℕ) (a : Ser5) : (n • a).s4 = n • a.s4 := rfl
@[simp] lemma zsmul_s0 (z : ℤ) (a : Ser5) : (z • a).s0 = z • a.s0 := rfl
@[simp] lemma zsmul_s1 (z : ℤ) (a : Ser5) : (z • a).s1 = z • a.s1 := rfl
@[simp] lemma zsmul_s2 (z : ℤ) (a : Ser5) : (z • a).s2 = z • a.s2 := rfl
@[simp] lemma zsmul_s3 (z : ℤ) (a : Ser5) : (z • a).s3 = z • a.s3 := rfl
@[simp] lemma zsmul_s4 (z : ℤ) (a : Ser5) : (z • a).s4 = z • a.s4 := rfl
@[simp] lemma ofRat_s0 (q : ℚ) : (ofRat q).s0 = AInf.ofRat q := rfl
@[simp] lemma ofRat_s1 (q : ℚ) : (ofRat q).s1 = 0 := rfl
@[simp] lemma ofRat_s2 (q : ℚ) : (ofRat q).s2 = 0 := rfl
@[simp] lemma ofRat_s3 (q : ℚ) : (ofRat q).s3 = 0 := rfl
@[simp] lemma ofRat_s4 (q : ℚ) : (ofRat q).s4 = 0 := rfl
@[simp] lemma natCast_s0 (n : ℕ) : (n : Ser5).s0 = AInf.ofRat n := rfl
@[simp] lemma natCast_s1 (n : ℕ) : (n : Ser5).s1 = 0 := rfl
@[simp] lemma natCast_s2 (n : ℕ) : (n : Ser5).s2 = 0 := rfl
@[simp] lemma natCast_s3 (n : ℕ) : (n : Ser5).s3 = 0 := rfl
@[simp] lemma natCast_s4 (n : ℕ) : (n : Ser5).s4 = 0 := rfl
@[simp] lemma intCast_s0 (z : ℤ) : (z : Ser5).s0 = AInf.ofRat z := rfl
@[simp] lemma intCast_s1 (z : ℤ) : (z : Ser5).s1 = 0 := rfl
@[simp] lemma intCast_s2 (z : ℤ) : (z : Ser5).s2 = 0 := rfl
@[simp] lemma intCast_s3 (z : ℤ) : (z : Ser5).s3 = 0 := rfl
@[simp] lemma intCast_s4 (z : ℤ) : (z : Ser5).s4 = 0 := rfl

instance : CommRing Ser5 := {
  zero_add := fun a => by apply Ser5.ext <;> simp, add_assoc := fun a b c => by apply Ser5.ext <;> simp [add_assoc], add_zero := fun a => by apply Ser5.ext <;> simp,
  nsmul := (· • ·),
  nsmul_zero := fun a => by apply Ser5.ext <;> simp,
  nsmul_succ := fun n a => by apply Ser5.ext <;> simp <;> ring,
  zsmul := (· • ·),
  zsmul_zero' := fun a => by apply Ser5.ext <;> simp,
  zsmul_succ' := fun n a => by apply Ser5.ext <;> simp <;> ring,
  zsmul_neg' := fun n a => by apply Ser5.ext <;> simp <;> ring,
  natCast := Nat.cast,
  natCast_zero := by apply Ser5.ext <;> simp; rfl,
  natCast_succ := fun n => by apply Ser5.ext <;> simp [AInf.ofRat]; apply AInf.ext <;> simp,
  intCast := Int.cast,
  intCast_ofNat := fun n => by apply Ser5.ext <;> simp,
  intCast_negSucc := fun n => by apply Ser5.ext <;> apply AInf.ext <;> simp,
  neg_add_cancel := fun a => by apply Ser5.ext <;> simp, add_comm := fun a b => by apply Ser5.ext <;> simp [add_comm],
  left_distrib := fun a b c => by apply Ser5.ext <;> simp <;> ring,
  right_distrib := fun a b c => by apply Ser5.ext <;> simp <;> ring,
  zero_mul := fun a => by apply Ser5.ext <;> simp,
  mul_zero := fun a => by apply Ser5.ext <;> simp,
  mul_assoc := fun a b c => by apply Ser5.ext <;> simp <;> ring,
  one_mul := fun a => by apply Ser5.ext <;> simp,
  mul_one := fun a => by apply Ser5.ext <;> simp,
  mul_comm := fun a b => by apply Ser5.ext <;> simp <;> ring,
  sub_eq_add_neg := fun a b => by apply Ser5.ext <;> simp [sub_eq_add_neg] }

@[simp] lemma ofNat_s0 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Ser5).s0 = AInf.ofRat n := rfl
@[simp] lemma ofNat_s1 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Ser5).s1 = 0 := rfl
@[simp] lemma ofNat_s2 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Ser5).s2 = 0 := rfl
@[simp] lemma ofNat_s3 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Ser5).s3 = 0 := rfl
@[simp] lemma ofNat_s4 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Ser5).s4 = 0 := rfl

end Ser5

/-! ## Parametrization of `Q_f` at `L_1 = X + Y + Z = 0` in `Ser5` -/

/-- Exact truncated series `u(s) = X/Y` solving `Q_f(u(s), 1, s - 1 - u(s)) = 0` mod `s^5`. -/
def uSer : Ser5 :=
  ⟨
    ⟨0, 1, 0, 0⟩,
    ⟨(98870 / 330747), (-448825 / 661494), (-96191 / 661494), (34978 / 330747)⟩,
    ⟨(-5577821672 / 109393578009), (-26200943821 / 437574312036), (9794140687 / 437574312036), (447244007 / 109393578009)⟩,
    ⟨(-18041142229145119 / 289452781965941784), (-25223355752319995 / 289452781965941784), (-77670860435749 / 72363195491485446), (824249955264812 / 36181597745742723)⟩,
    ⟨(-561944338308480553633 / 11966954909611168404081), (-6261630687300970517125 / 95735639276889347232648), (-233892822567452180153 / 95735639276889347232648), (435853907184098088479 / 23933909819222336808162)⟩⟩

def xSer : Ser5 := uSer
def ySer : Ser5 := 1
def zSer : Ser5 := Ser5.varS - 1 - uSer

theorem xSer_add_ySer_add_zSer : xSer + ySer + zSer = Ser5.varS := by
  simp [xSer, ySer, zSer]; ring

/-- Exact truncated inverse `(Q_X - Q_Z)(u(s), 1, s - 1 - u(s))^{-1}` mod `s^5`. -/
def invDQSer : Ser5 :=
  ⟨
    ⟨(216817 / 661494), (273833 / 661494), (-2104 / 330747), (-37448 / 330747)⟩,
    ⟨(166269530957 / 437574312036), (54336180901 / 109393578009), (6551136947 / 437574312036), (-15872140313 / 109393578009)⟩,
    ⟨(32669231516314715 / 96484260655313928), (43181397843224383 / 96484260655313928), (490289411976599 / 24121065163828482), (-1611552942869056 / 12060532581914241)⟩,
    ⟨(13825403279556454026623 / 47867819638444673616324), (36987179827779628125887 / 95735639276889347232648), (2214799521414004458493 / 95735639276889347232648), (-2813743323551711792179 / 23933909819222336808162)⟩,
    ⟨(15317168453610447586393154855 / 63328550967826641858313256112), (20746826286784786255835249533 / 63328550967826641858313256112), (765820581046093157091953539 / 31664275483913320929156628056), (-802832927089232976855182971 / 7916068870978330232289157014)⟩⟩

/-- Holomorphic differential basis `ω_0 = X ω_unit`, `ω_1 = Y ω_unit`, `ω_2 = Z ω_unit` in `Ser5`. -/
def omegaSer (i : Fin 3) : Ser5 :=
  (match i with
   | 0 => xSer
   | 1 => ySer
   | 2 => zSer) * invDQSer

/-- Rational numerator `P_{η_j}(x(s), y(s), z(s))` of `η_j = P_{η_j} / L_1^3 * ω_unit` in `Ser5`. -/
def pEtaSer (j : Fin 3) : Ser5 :=
  Ser5.ofRat (1 / (etaDen : ℚ)) * pEtaNum j xSer ySer zSer

/-- 2nd-kind differential basis `η_j = (etaSer j) * s^{-3} ds` (valuation `-3`) in `Ser5`. -/
def etaSer (j : Fin 3) : Ser5 :=
  pEtaSer j * invDQSer

/-- Residue at `L_1 = 0` (the `s^{-1}` coefficient in `A_inf`) of a Laurent form `f * s^v ds`. -/
def resAtInf (v : ℤ) (f : Ser5) : AInf :=
  ∑ k : Fin 5, if v + (k : ℤ) = -1 then f.coeff k else 0

/-- Exact algebraic cup-product pairing `∑_{Q ∈ L_1 = 0} Res_Q((∫ f1) * f2)`
  `= Tr_{A_inf / ℚ}(coeff_{s^{-1}}((∫ f1) * f2))` for 2nd-kind Laurent forms
  `f1 * s^{v1} ds` and `f2 * s^{v2} ds` with `v1, v2 ∈ {-3, 0}`. -/
def cupAtInf (v1 : ℤ) (f1 : Ser5) (v2 : ℤ) (f2 : Ser5) : ℚ :=
  (∑ k1 : Fin 5, ∑ k2 : Fin 5,
    let j : ℤ := v1 + (k1 : ℤ) + 1
    let k : ℤ := v2 + (k2 : ℤ)
    if j ≠ 0 ∧ j + k = -1 then
      AInf.scale ((j : ℚ)⁻¹) (f1.coeff k1 * f2.coeff k2)
    else 0).trace

/-! ## Verified Intermediate Monomials `xSer^a * zSer^c` and Expansions -/

private def zSerVal : Ser5 :=
  ⟨
    ⟨-1, -1, 0, 0⟩,
    ⟨(231877 / 330747), (448825 / 661494), (96191 / 661494), (-34978 / 330747)⟩,
    ⟨(5577821672 / 109393578009), (26200943821 / 437574312036), (-9794140687 / 437574312036), (-447244007 / 109393578009)⟩,
    ⟨(18041142229145119 / 289452781965941784), (25223355752319995 / 289452781965941784), (77670860435749 / 72363195491485446), (-824249955264812 / 36181597745742723)⟩,
    ⟨(561944338308480553633 / 11966954909611168404081), (6261630687300970517125 / 95735639276889347232648), (233892822567452180153 / 95735639276889347232648), (-435853907184098088479 / 23933909819222336808162)⟩⟩

private lemma zSer_eq : zSer = zSerVal := by
  apply Ser5.ext <;> apply AInf.ext <;> simp [zSer, uSer, zSerVal, Ser5.varS] <;> norm_num

private def mon_2_0 : Ser5 :=
  ⟨
    ⟨0, 0, 1, 0⟩,
    ⟨(87445 / 330747), (495053 / 330747), (-221468 / 330747), (-113680 / 330747)⟩,
    ⟨(1113704285 / 437574312036), (-184816612621 / 218787156018), (-44046946519 / 437574312036), (28570249837 / 109393578009)⟩,
    ⟨(-283921006403725 / 144726390982970892), (1428885125384599 / 144726390982970892), (888932759149829 / 36181597745742723), (-530296318560776 / 36181597745742723)⟩,
    ⟨(-5420426618052120371351 / 191471278553778694465296), (-521410283925554067985 / 11966954909611168404081), (-897642896067983274221 / 191471278553778694465296), (618800530305369479831 / 47867819638444673616324)⟩⟩

private def mon_1_1 : Ser5 :=
  ⟨
    ⟨0, -1, -1, 0⟩,
    ⟨(-62105 / 110249), (40071 / 220498), (179709 / 220498), (26234 / 110249)⟩,
    ⟨(16889045107 / 48619368004), (10993236057 / 48619368004), (-1632053529 / 24309684002), (-1938736142 / 12154842001)⟩,
    ⟨(427800218395633 / 32161420218437976), (559313152180247 / 32161420218437976), (-17889629547181 / 16080710109218988), (-16225447013423 / 4020177527304747)⟩,
    ⟨(275269854806854209077 / 21274586505975410496144), (58065658713689490965 / 2659323313246926312018), (128879256510060693167 / 21274586505975410496144), (-44448393873075839837 / 5318646626493852624036)⟩⟩

private def mon_0_2 : Ser5 :=
  ⟨
    ⟨1, 2, 1, 0⟩,
    ⟨(-376309 / 330747), (-615266 / 330747), (-317659 / 330747), (-43724 / 330747)⟩,
    ⟨(132457795825 / 437574312036), (42938744054 / 109393578009), (102800873563 / 437574312036), (6327000719 / 109393578009)⟩,
    ⟨(-891570239789243 / 36181597745742723), (-3231351747503411 / 72363195491485446), (-1616858852375029 / 72363195491485446), (822354364802390 / 36181597745742723)⟩,
    ⟨(465569231528744607965 / 191471278553778694465296), (-1180644497651350700 / 11966954909611168404081), (-1422183721113109202785 / 191471278553778694465296), (181270559409995637235 / 47867819638444673616324)⟩⟩

private def mon_3_0 : Ser5 :=
  ⟨
    ⟨0, 0, 0, 1⟩,
    ⟨(-71050 / 110249), (-395695 / 220498), (125593 / 220498), (-96524 / 110249)⟩,
    ⟨(131167628335 / 145858104012), (444847420589 / 145858104012), (-6944626501 / 72929052006), (-12473425114 / 36464526003)⟩,
    ⟨(-20525792509720505 / 96484260655313928), (-104390725306086397 / 96484260655313928), (-5514505707306377 / 24121065163828482), (3754853496405232 / 12060532581914241)⟩,
    ⟨(1329167682885829745525 / 63823759517926231488432), (409197591292354216643 / 7977969939740778936054), (2030654729242863544799 / 63823759517926231488432), (-432763513435263188141 / 15955939879481557872108)⟩⟩

private def mon_2_1 : Ser5 :=
  ⟨
    ⟨0, 0, -1, -1⟩,
    ⟨(125705 / 330747), (196979 / 661494), (727651 / 661494), (403252 / 330747)⟩,
    ⟨(-139463951815 / 218787156018), (-309959858161 / 437574312036), (-207284800859 / 437574312036), (-28749293455 / 109393578009)⟩,
    ⟨(62881928244270755 / 289452781965941784), (65804244969258445 / 289452781965941784), (14962907786919253 / 144726390982970892), (-1284739747816681 / 36181597745742723)⟩,
    ⟨(264324871243644951119 / 47867819638444673616324), (103055056513670937535 / 47867819638444673616324), (-30633237438259467748 / 11966954909611168404081), (-5521413974915958524 / 11966954909611168404081)⟩⟩

private def mon_1_2 : Ser5 :=
  ⟨
    ⟨0, 1, 2, 1⟩,
    ⟨(60610 / 330747), (-489343 / 330747), (-964136 / 330747), (-481954 / 330747)⟩,
    ⟨(-119566011553 / 437574312036), (145270455935 / 218787156018), (593291040119 / 437574312036), (72228369127 / 109393578009)⟩,
    ⟨(16907943913128635 / 144726390982970892), (-2695213054139123 / 144726390982970892), (-12259121837502779 / 72363195491485446), (-4340311693885178 / 36181597745742723)⟩,
    ⟨(-987842679229659984851 / 191471278553778694465296), (-631553502422722159229 / 95735639276889347232648), (-882791396516687825987 / 191471278553778694465296), (228926555516796181313 / 47867819638444673616324)⟩⟩

private def mon_0_3 : Ser5 :=
  ⟨
    ⟨-1, -3, -3, -1⟩,
    ⟨(215482 / 110249), (588701 / 110249), (537514 / 110249), (175226 / 110249)⟩,
    ⟨(-42562006297 / 36464526003), (-212714237149 / 72929052006), (-186058493129 / 72929052006), (-31005650558 / 36464526003)⟩,
    ⟨(2539029636813301 / 12060532581914241), (21988453222553099 / 48242130327656964), (20584347302699059 / 48242130327656964), (1870197945296627 / 12060532581914241)⟩,
    ⟨(-699312244315374782575 / 31911879758963115744216), (-1211346975774036582413 / 31911879758963115744216), (-164432883428506058711 / 15955939879481557872108), (56480653454532710231 / 3988984969870389468027)⟩⟩

private def mon_4_0 : Ser5 :=
  ⟨
    ⟨(5 / 4), (17 / 4), (13 / 4), (-1 / 4)⟩,
    ⟨(-482620 / 330747), (-1925108 / 330747), (-2046202 / 330747), (347710 / 330747)⟩,
    ⟨(-158697006835 / 218787156018), (-78875279542 / 109393578009), (879969513071 / 218787156018), (-12798816640 / 109393578009)⟩,
    ⟨(93194175963598205 / 72363195491485446), (260788286335143247 / 72363195491485446), (-21527236420801811 / 36181597745742723), (-32400996138853612 / 36181597745742723)⟩,
    ⟨(-3882601058051854473070 / 11966954909611168404081), (-110957725447168742795059 / 95735639276889347232648), (-21685886122629603554831 / 95735639276889347232648), (9430151539806094951601 / 23933909819222336808162)⟩⟩

private def mon_3_1 : Ser5 :=
  ⟨
    ⟨(-5 / 4), (-17 / 4), (-13 / 4), (-3 / 4)⟩,
    ⟨(16970 / 8067), (122861 / 16134), (90625 / 16134), (6649 / 8067)⟩,
    ⟨(-8734238135 / 10672544196), (-44007091429 / 10672544196), (-17915051455 / 5336272098), (-1111121422 / 2668136049)⟩,
    ⟨(-1241451924676435 / 7059823950388824), (3727090962999661 / 7059823950388824), (642771302677366 / 882477993798603), (213653459538962 / 882477993798603)⟩,
    ⟨(424415807534073539735 / 4670031184238504743056), (30080447356390482313 / 1167507796059626185764), (-158388809820889709551 / 4670031184238504743056), (-64856931385363539491 / 1167507796059626185764)⟩⟩

private def mon_2_2 : Ser5 :=
  ⟨
    ⟨(5 / 4), (17 / 4), (17 / 4), (7 / 4)⟩,
    ⟨(-273825 / 110249), (-872380 / 110249), (-850795 / 110249), (-335536 / 110249)⟩,
    ⟨(89259763745 / 48619368004), (62348639816 / 12154842001), (239739532307 / 48619368004), (23075517889 / 12154842001)⟩,
    ⟨(-5458098167121115 / 8040355054609494), (-5884049456480515 / 4020177527304747), (-10496457080873275 / 8040355054609494), (-1887088295071294 / 4020177527304747)⟩,
    ⟨(2570852294238227097151 / 21274586505975410496144), (2121316646066217942631 / 10637293252987705248072), (2975535605429928695947 / 21274586505975410496144), (109058285912785976711 / 5318646626493852624036)⟩⟩

private def mon_1_3 : Ser5 :=
  ⟨
    ⟨(-5 / 4), (-21 / 4), (-25 / 4), (-11 / 4)⟩,
    ⟨(760865 / 330747), (3437230 / 330747), (4178015 / 330747), (1819309 / 330747)⟩,
    ⟨(-150896389868 / 109393578009), (-1591243431065 / 218787156018), (-2013243594625 / 218787156018), (-439312869766 / 109393578009)⟩,
    ⟨(10447930867982836 / 36181597745742723), (310616528465704553 / 144726390982970892), (409683702776963401 / 144726390982970892), (45213422753174693 / 36181597745742723)⟩,
    ⟨(13698683301740166992 / 11966954909611168404081), (-5060790894051986088553 / 23933909819222336808162), (-7291796401932615450605 / 23933909819222336808162), (-1738157854000408460894 / 11966954909611168404081)⟩⟩

private def mon_0_4 : Ser5 :=
  ⟨
    ⟨(9 / 4), (33 / 4), (37 / 4), (15 / 4)⟩,
    ⟨(-1738058 / 330747), (-6195574 / 330747), (-6782798 / 330747), (-2675734 / 330747)⟩,
    ⟨(492392483921 / 109393578009), (1698826340197 / 109393578009), (1819052965880 / 109393578009), (706196242906 / 109393578009)⟩,
    ⟨(-60296787468564316 / 36181597745742723), (-199677365724821417 / 36181597745742723), (-210166618811671189 / 36181597745742723), (-81589094304385052 / 36181597745742723)⟩,
    ⟨(22142981713422335792117 / 95735639276889347232648), (67512894131528673111169 / 95735639276889347232648), (17750762403064083039281 / 23933909819222336808162), (3424402973075880801308 / 11966954909611168404081)⟩⟩

private lemma mon_eq_x_mul_x : xSer * xSer = mon_2_0 := by
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, mon_2_0, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_2_0 : xSer ^ 2 = mon_2_0 := by rw [sq, mon_eq_x_mul_x]

private lemma xz_1_1 : xSer * zSer = mon_1_1 := by
  rw [zSer_eq]
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, zSerVal, mon_1_1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_0_2 : zSer ^ 2 = mon_0_2 := by
  rw [sq, zSer_eq]
  apply Ser5.ext <;> apply AInf.ext <;> simp [zSerVal, zSerVal, mon_0_2, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_3_0 : xSer ^ 3 = mon_3_0 := by
  rw [pow_succ, xz_2_0]
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, mon_2_0, mon_3_0, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_2_1 : xSer ^ 2 * zSer = mon_2_1 := by
  calc xSer ^ 2 * zSer = xSer * (xSer * zSer) := by ring
    _ = xSer * mon_1_1 := by rw [xz_1_1]
    _ = mon_2_1 := by apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, mon_1_1, mon_2_1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_1_2 : xSer * zSer ^ 2 = mon_1_2 := by
  rw [xz_0_2]
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, mon_0_2, mon_1_2, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_0_3 : zSer ^ 3 = mon_0_3 := by
  rw [pow_succ, xz_0_2, zSer_eq]
  apply Ser5.ext <;> apply AInf.ext <;> simp [zSerVal, mon_0_2, mon_0_3, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_4_0 : xSer ^ 4 = mon_4_0 := by
  rw [pow_succ, xz_3_0]
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, mon_3_0, mon_4_0, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_3_1 : xSer ^ 3 * zSer = mon_3_1 := by
  calc xSer ^ 3 * zSer = xSer * (xSer ^ 2 * zSer) := by ring
    _ = xSer * mon_2_1 := by rw [xz_2_1]
    _ = mon_3_1 := by apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, mon_2_1, mon_3_1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_2_2 : xSer ^ 2 * zSer ^ 2 = mon_2_2 := by
  calc xSer ^ 2 * zSer ^ 2 = xSer * (xSer * zSer ^ 2) := by ring
    _ = xSer * mon_1_2 := by rw [xz_1_2]
    _ = mon_2_2 := by apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, mon_1_2, mon_2_2, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_1_3 : xSer * zSer ^ 3 = mon_1_3 := by
  rw [xz_0_3]
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, mon_0_3, mon_1_3, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private lemma xz_0_4 : zSer ^ 4 = mon_0_4 := by
  rw [pow_succ, xz_0_3, zSer_eq]
  apply Ser5.ext <;> apply AInf.ext <;> simp [zSerVal, mon_0_3, mon_0_4, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

/-- The curve parametrization `(xSer, ySer, zSer)` satisfies `Q_f = 0` in `Ser5 = A_inf[s]/(s^5)`. -/
theorem qfPoly_at_inf : qfPoly xSer ySer zSer = 0 := by
  have h1 : qfPoly xSer ySer zSer =
      mon_3_1 - mon_2_0 - 3 * mon_2_2 + xSer + 2 * mon_1_2 + mon_1_3 + mon_0_2 - 3 * mon_0_3 + mon_0_4 := by
    simp only [qfPoly, ySer, one_pow, mul_one, one_mul, ← xz_3_1, ← xz_2_0, ← xz_2_2, ← xz_1_2, ← xz_1_3, ← xz_0_2, ← xz_0_3, ← xz_0_4]
    ring
  rw [h1]
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, mon_3_1, mon_2_0, mon_2_2, mon_1_2, mon_1_3, mon_0_2, mon_0_3, mon_0_4, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private def dQSerVal : Ser5 :=
  ⟨
    ⟨17, 26, -3, -16⟩,
    ⟨(-5195966 / 330747), (-6422626 / 330747), (2353135 / 330747), (5883620 / 330747)⟩,
    ⟨(553502443217 / 437574312036), (-354161170760 / 109393578009), (-2566144470193 / 437574312036), (-452936323853 / 109393578009)⟩,
    ⟨(11625654619257259 / 72363195491485446), (98954326810373663 / 72363195491485446), (42057850897079477 / 36181597745742723), (9033819623040652 / 36181597745742723)⟩,
    ⟨(22217943600626854114561 / 191471278553778694465296), (1266343163736012347533 / 23933909819222336808162), (-16922118173367931627277 / 191471278553778694465296), (599995446135154101143 / 47867819638444673616324)⟩⟩

private lemma dQ_eq : qfDx xSer ySer zSer - qfDz xSer ySer zSer = dQSerVal := by
  have h1 : qfDx xSer ySer zSer - qfDz xSer ySer zSer =
      3 * mon_2_1 - 2 * xSer - 6 * mon_1_2 + 1 + 2 * mon_0_2 + mon_0_3
      - (mon_3_0 - 6 * mon_2_1 + 4 * mon_1_1 + 3 * mon_1_2 + 2 * zSer - 9 * mon_0_2 + 4 * mon_0_3) := by
    simp only [qfDx, qfDz, ySer, one_pow, mul_one, ← xz_2_1, ← xz_1_2, ← xz_0_2, ← xz_0_3, ← xz_3_0, ← xz_1_1]
    ring
  rw [h1, zSer_eq]
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, zSerVal, dQSerVal, mon_2_1, mon_1_2, mon_0_2, mon_0_3, mon_3_0, mon_1_1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

/-- `invDQSer` is the exact inverse of `(Q_X - Q_Z)(xSer, ySer, zSer)` in `Ser5`. -/
theorem dQ_mul_invDQ : (qfDx xSer ySer zSer - qfDz xSer ySer zSer) * invDQSer = 1 := by
  rw [dQ_eq]
  apply Ser5.ext <;> apply AInf.ext <;> simp [dQSerVal, invDQSer, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private def omegaVal0 : Ser5 :=
  ⟨
    ⟨(-46810 / 330747), (-101491 / 661494), (30421 / 661494), (7258 / 330747)⟩,
    ⟨(1532282315 / 109393578009), (2112158176 / 109393578009), (1400871449 / 109393578009), (-1436776556 / 109393578009)⟩,
    ⟨(5259953293700653 / 96484260655313928), (7197502152796943 / 96484260655313928), (726007070114201 / 48242130327656964), (-349247713891985 / 12060532581914241)⟩,
    ⟨(4194493957681328579563 / 95735639276889347232648), (5644809434153679346031 / 95735639276889347232648), (252916817816632117375 / 23933909819222336808162), (-267142214748084826256 / 11966954909611168404081)⟩,
    ⟨(3789304367339726846662710391 / 126657101935653283716626512224), (1279936452726939982667011175 / 31664275483913320929156628056), (983813965422285358747132201 / 126657101935653283716626512224), (-493682796108424038136859131 / 31664275483913320929156628056)⟩⟩

private lemma omegaSer_0_eq : omegaSer 0 = omegaVal0 := by
  apply Ser5.ext <;> apply AInf.ext <;> simp [omegaSer, xSer, uSer, invDQSer, omegaVal0, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private def omegaVal1 : Ser5 :=
  ⟨
    ⟨(216817 / 661494), (273833 / 661494), (-2104 / 330747), (-37448 / 330747)⟩,
    ⟨(166269530957 / 437574312036), (54336180901 / 109393578009), (6551136947 / 437574312036), (-15872140313 / 109393578009)⟩,
    ⟨(32669231516314715 / 96484260655313928), (43181397843224383 / 96484260655313928), (490289411976599 / 24121065163828482), (-1611552942869056 / 12060532581914241)⟩,
    ⟨(13825403279556454026623 / 47867819638444673616324), (36987179827779628125887 / 95735639276889347232648), (2214799521414004458493 / 95735639276889347232648), (-2813743323551711792179 / 23933909819222336808162)⟩,
    ⟨(15317168453610447586393154855 / 63328550967826641858313256112), (20746826286784786255835249533 / 63328550967826641858313256112), (765820581046093157091953539 / 31664275483913320929156628056), (-802832927089232976855182971 / 7916068870978330232289157014)⟩⟩

private lemma omegaSer_1_eq : omegaSer 1 = omegaVal1 := by
  apply Ser5.ext <;> apply AInf.ext <;> simp [omegaSer, ySer, invDQSer, omegaVal1]

private def omegaVal2 : Ser5 :=
  ⟨
    ⟨(-123197 / 661494), (-86171 / 330747), (-26213 / 661494), (30190 / 330747)⟩,
    ⟨(-28975515619 / 437574312036), (-22327234903 / 218787156018), (-14938189495 / 437574312036), (4923103213 / 109393578009)⟩,
    ⟨(-633542886529391 / 48242130327656964), (-1227411565393267 / 48242130327656964), (-246082399199399 / 12060532581914241), (210913059393104 / 12060532581914241)⟩,
    ⟨(285225216092696246753 / 47867819638444673616324), (214364115425497540385 / 95735639276889347232648), (-1280525766964242654557 / 95735639276889347232648), (149929945877211455699 / 23933909819222336808162)⟩,
    ⟨(2158043993467045980098798947 / 126657101935653283716626512224), (1160098340758591106336223295 / 63328550967826641858313256112), (-1116943100370187056582209273 / 126657101935653283716626512224), (-17534147673676134953719837 / 31664275483913320929156628056)⟩⟩

private lemma omegaSer_2_eq : omegaSer 2 = omegaVal2 := by
  simp only [omegaSer, zSer_eq]
  apply Ser5.ext <;> apply AInf.ext <;> simp [zSerVal, invDQSer, omegaVal2, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private def pEtaNumVal0 : Ser5 :=
  ⟨
    ⟨411648507, 1066132575, 931039299, 289824957⟩,
    ⟨(-75278457165984 / 110249), (-196797560356236 / 110249), (-178310214666906 / 110249), (-59281243366296 / 110249)⟩,
    ⟨(4751635029103333859 / 12154842001), (12866019848209616218 / 12154842001), (12174699520089580313 / 12154842001), (4326581809657180588 / 12154842001)⟩,
    ⟨(-788066710041931929319979 / 8040355054609494), (-1083779406379919063238062 / 4020177527304747), (-2112433221393637972018547 / 8040355054609494), (-378353139122179527952910 / 4020177527304747)⟩,
    ⟨(26813588675467423760251695179 / 2659323313246926312018), (143382270900450593806534171349 / 5318646626493852624036), (131669956978774631487845685235 / 5318646626493852624036), (10348887648319731808119135203 / 1329661656623463156009)⟩⟩

private lemma pEtaNum0_ser_eq : pEtaNum0 xSer ySer zSer = pEtaNumVal0 := by
  have h1 : pEtaNum0 xSer ySer zSer =
      2195767 * mon_3_0 - 319774 * mon_3_1 + 6587301 * mon_2_0 + 5627979 * mon_2_1
      - 959322 * mon_2_2 + 6587301 * xSer + 12215280 * mon_1_1 + 4668657 * mon_1_2
      + 7446210 * mon_1_3 + 2585467 * 1 - 39942469 * zSer + 121830111 * mon_0_2
      - 177737285 * mon_0_3 + 35404610 * mon_0_4
      := by
    simp only [pEtaNum0, ySer, one_pow, mul_one, ← xz_0_2, ← xz_0_3, ← xz_0_4, ← xz_1_1, ← xz_1_2, ← xz_1_3, ← xz_2_0, ← xz_2_1, ← xz_2_2, ← xz_3_0, ← xz_3_1]
    ring
  rw [h1, zSer_eq]
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, zSerVal, pEtaNumVal0, mon_0_2, mon_0_3, mon_0_4, mon_1_1, mon_1_2, mon_1_3, mon_2_0, mon_2_1, mon_2_2, mon_3_0, mon_3_1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private def etaVal0 : Ser5 :=
  ⟨
    ⟨(8083222 / 509783), (6578480 / 509783), (-1957634 / 509783), -8⟩,
    ⟨(-1718559477731 / 168609197901), (-2005739440363 / 168609197901), (11646338824 / 168609197901), (816798484784 / 168609197901)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨(-55673571410693318348819 / 73779053774471850236436), (-73423968453648207388129 / 73779053774471850236436), (1541771812155659022713 / 36889526887235925118218), (4469864364062353793630 / 18444763443617962559109)⟩,
    ⟨(-50188586399992645079175807145 / 48804401397490482100300995384), (-8618320815226134289342835086 / 6100550174686310262537624423), (-2378712009110867880591281491 / 48804401397490482100300995384), (4834670750332221722716791337 / 12201100349372620525075248846)⟩⟩

private lemma etaSer_0_eq : etaSer 0 = etaVal0 := by
  have hp : pEtaSer 0 = Ser5.ofRat (1 / (etaDen : ℚ)) * pEtaNumVal0 := by
    simp only [pEtaSer, pEtaNum, pEtaNum0_ser_eq]
  rw [etaSer, hp]
  apply Ser5.ext <;> apply AInf.ext <;> simp [Ser5.ofRat, Ser5.ofAInf, AInf.ofRat, etaDen, pEtaNumVal0, invDQSer, etaVal0, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private def pEtaNumVal1 : Ser5 :=
  ⟨
    ⟨404129606, 1259603282, 1302701566, 508292338⟩,
    ⟨(-231383915988847 / 330747), (-788317080055808 / 330747), (-850373565617917 / 330747), (-336854711753495 / 330747)⟩,
    ⟨(48191251141867900951 / 109393578009), (359843093580018438991 / 218787156018), (404115030448144607537 / 218787156018), (81739238708848129892 / 109393578009)⟩,
    ⟨(-4566213834006355668399764 / 36181597745742723), (-72904993563185068474733629 / 144726390982970892), (-82652776724934511423269017 / 144726390982970892), (-8414850573386893502999773 / 36181597745742723)⟩,
    ⟨(1125707498493863516898183788515 / 95735639276889347232648), (5396701345750222611060191155235 / 95735639276889347232648), (769239996648811290788282418680 / 11966954909611168404081), (316886296564352292397304818426 / 11966954909611168404081)⟩⟩

private lemma pEtaNum1_ser_eq : pEtaNum1 xSer ySer zSer = pEtaNumVal1 := by
  have h1 : pEtaNum1 xSer ySer zSer =
      -2195767 * mon_4_0 - 6587301 * mon_3_0 - 3915678 * mon_3_1 - 6587301 * mon_2_0
      - 5159733 * mon_2_1 + 1427568 * mon_2_2 - 2195767 * xSer + 1427568 * mon_1_1
      + 9442437 * mon_1_2 - 89898403 * mon_1_3 + 9861698 * 1 - 34553249 * zSer
      + 69544005 * mon_0_2 - 64048879 * mon_0_3 + 48806410 * mon_0_4
      := by
    simp only [pEtaNum1, ySer, one_pow, mul_one, ← xz_0_2, ← xz_0_3, ← xz_0_4, ← xz_1_1, ← xz_1_2, ← xz_1_3, ← xz_2_0, ← xz_2_1, ← xz_2_2, ← xz_3_0, ← xz_3_1, ← xz_4_0]
    ring
  rw [h1, zSer_eq]
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, zSerVal, pEtaNumVal1, mon_0_2, mon_0_3, mon_0_4, mon_1_1, mon_1_2, mon_1_3, mon_2_0, mon_2_1, mon_2_2, mon_3_0, mon_3_1, mon_4_0, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private def etaVal1 : Ser5 :=
  ⟨
    ⟨(15659008 / 1529349), (12599438 / 1529349), (-9231106 / 1529349), -8⟩,
    ⟨(257653950586 / 168609197901), (1374679826279 / 337218395802), (465754211425 / 112406131934), (164387951974 / 168609197901)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨(162889986399192630269323 / 147558107548943700472872), (220605659400678596769203 / 147558107548943700472872), (1588265105013159719696 / 18444763443617962559109), (-8252412124549824062750 / 18444763443617962559109)⟩,
    ⟨(27017008258439287157959984547 / 48804401397490482100300995384), (10123610544233863357360172641 / 12201100349372620525075248846), (6629846119582100234132929877 / 48804401397490482100300995384), (-3434362067357349148673192543 / 12201100349372620525075248846)⟩⟩

private lemma etaSer_1_eq : etaSer 1 = etaVal1 := by
  have hp : pEtaSer 1 = Ser5.ofRat (1 / (etaDen : ℚ)) * pEtaNumVal1 := by
    simp only [pEtaSer, pEtaNum, pEtaNum1_ser_eq]
  rw [etaSer, hp]
  apply Ser5.ext <;> apply AInf.ext <;> simp [Ser5.ofRat, Ser5.ofAInf, AInf.ofRat, etaDen, pEtaNumVal1, invDQSer, etaVal1, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private def pEtaNumVal2 : Ser5 :=
  ⟨
    ⟨655681489, 2454798409, 2769206237, 1127839571⟩,
    ⟨(-475204440783131 / 330747), (-1739343928785226 / 330747), (-1927940036216621 / 330747), (-772401404221303 / 330747)⟩,
    ⟨(122261216208149461838 / 109393578009), (889734056942672785013 / 218787156018), (979876861758750189253 / 218787156018), (194885960793131718580 / 109393578009)⟩,
    ⟨(-13354231852185653562713461 / 36181597745742723), (-194041217538520504859315999 / 144726390982970892), (-213960251072460630671328175 / 144726390982970892), (-21405080336425814942091827 / 36181597745742723)⟩,
    ⟨(4395041310258033102892647095975 / 95735639276889347232648), (15564291006197882161105459073041 / 95735639276889347232648), (8520928168071696574264802573893 / 47867819638444673616324), (843429992557820907999321655487 / 11966954909611168404081)⟩⟩

private lemma pEtaNum2_ser_eq : pEtaNum2 xSer ySer zSer = pEtaNumVal2 := by
  have h1 : pEtaNum2 xSer ySer zSer =
      319774 * mon_4_0 - 1712301 * mon_3_0 + 959322 * mon_3_1 - 7055547 * mon_2_0
      - 6096225 * mon_2_1 + 959322 * mon_2_2 - 7695095 * xSer - 15070416 * mon_1_1
      - 7055547 * mon_1_2 - 122831687 * mon_1_3 - 4651337 * 1 + 3621563 * zSer
      + 754815 * mon_0_2 - 85383605 * mon_0_3 + 188389619 * mon_0_4
      := by
    simp only [pEtaNum2, ySer, one_pow, mul_one, ← xz_0_2, ← xz_0_3, ← xz_0_4, ← xz_1_1, ← xz_1_2, ← xz_1_3, ← xz_2_0, ← xz_2_1, ← xz_2_2, ← xz_3_0, ← xz_3_1, ← xz_4_0]
    ring
  rw [h1, zSer_eq]
  apply Ser5.ext <;> apply AInf.ext <;> simp [xSer, uSer, zSerVal, pEtaNumVal2, mon_0_2, mon_0_3, mon_0_4, mon_1_1, mon_1_2, mon_1_3, mon_2_0, mon_2_1, mon_2_2, mon_3_0, mon_3_1, mon_4_0, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

private def etaVal2 : Ser5 :=
  ⟨
    ⟨(549152 / 1529349), (-13783850 / 1529349), (-24628166 / 1529349), -8⟩,
    ⟨(-668264179954 / 168609197901), (964121398957 / 337218395802), (1098035178035 / 112406131934), (976741932434 / 168609197901)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨(-138721135676668234246807 / 147558107548943700472872), (-171730797435803950583615 / 147558107548943700472872), (-2262316493726920646756 / 18444763443617962559109), (7656733951664768234246 / 18444763443617962559109)⟩,
    ⟨(-38194503321212494985213993225 / 48804401397490482100300995384), (-23676562366963242220018073831 / 24402200698745241050150497692), (-6584032058031174801342799097 / 48804401397490482100300995384), (4470954597443349158474271443 / 12201100349372620525075248846)⟩⟩

private lemma etaSer_2_eq : etaSer 2 = etaVal2 := by
  have hp : pEtaSer 2 = Ser5.ofRat (1 / (etaDen : ℚ)) * pEtaNumVal2 := by
    simp only [pEtaSer, pEtaNum, pEtaNum2_ser_eq]
  rw [etaSer, hp]
  apply Ser5.ext <;> apply AInf.ext <;> simp [Ser5.ofRat, Ser5.ofAInf, AInf.ofRat, etaDen, pEtaNumVal2, invDQSer, etaVal2, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3] <;> norm_num

theorem resAtInf_m3 (f : Ser5) : resAtInf (-3) f = f.s2 := by
  simp [resAtInf, Fin.sum_univ_five, Ser5.coeff]

/-- Closed formula for `⟨ω, η⟩` with `val(ω) = 0`, `val(η) = -3`. -/
theorem cupAtInf_0_m3 (w e : Ser5) :
    cupAtInf 0 w (-3) e = (w.s0 * e.s1 + AInf.scale (1 / 2) (w.s1 * e.s0)).trace := by
  simp only [cupAtInf, Fin.sum_univ_five, Ser5.coeff]
  norm_num
  simp [AInf.scale, AInf.trace]

/-- Closed formula for `⟨η, ω⟩` with `val(η) = -3`, `val(ω) = 0`. -/
theorem cupAtInf_m3_0 (e w : Ser5) :
    cupAtInf (-3) e 0 w = (AInf.scale (-1 / 2) (e.s0 * w.s1) + AInf.scale (-1) (e.s1 * w.s0)).trace := by
  simp only [cupAtInf, Fin.sum_univ_five, Ser5.coeff]
  norm_num

/-- Closed formula for `⟨η_i, η_j⟩` with `val(η_i) = val(η_j) = -3`. -/
theorem cupAtInf_m3_m3 (e1 e2 : Ser5) :
    cupAtInf (-3) e1 (-3) e2 =
      (AInf.scale (-1 / 2) (e1.s0 * e2.s4) + AInf.scale (-1) (e1.s1 * e2.s3)
       + e1.s3 * e2.s1 + AInf.scale (1 / 2) (e1.s4 * e2.s0)).trace := by
  simp only [cupAtInf, Fin.sum_univ_five, Ser5.coeff]
  norm_num
  simp [AInf.scale, AInf.trace]

/-- Closed formula for `⟨ω_i, ω_j⟩ = 0` with `val(ω_i) = val(ω_j) = 0`. -/
theorem cupAtInf_0_0 (w1 w2 : Ser5) : cupAtInf 0 w1 0 w2 = 0 := by
  simp only [cupAtInf, Fin.sum_univ_five, Ser5.coeff]
  norm_num
  simp [AInf.trace]

/-! ## Main De Rham Symplectic Basis Theorems -/

/-- (a) Each `η_j` has residue `0` at all 4 geometric points of `Q_f ∩ {L_1 = 0}`,
  so `η_0, η_1, η_2` are genuine differentials of the 2nd kind. -/
theorem eta_res_zero (j : Fin 3) : resAtInf (-3) (etaSer j) = 0 := by
  match j with
  | 0 => rw [resAtInf_m3, etaSer_0_eq]; rfl
  | 1 => rw [resAtInf_m3, etaSer_1_eq]; rfl
  | 2 => rw [resAtInf_m3, etaSer_2_eq]; rfl

theorem eta_res_trace_zero (j : Fin 3) : (resAtInf (-3) (etaSer j)).trace = 0 := by
  rw [eta_res_zero, AInf.trace_zero]

/-- (b) Exact symplectic pairing `⟨ω_i, η_j⟩ = δ_{ij}` over `ℚ`. -/
theorem cup_omega_eta (i j : Fin 3) :
    cupAtInf 0 (omegaSer i) (-3) (etaSer j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    rw [cupAtInf_0_m3] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, omegaSer_0_eq, omegaSer_1_eq, omegaSer_2_eq,
      etaSer_0_eq, etaSer_1_eq, etaSer_2_eq, omegaVal0, omegaVal1, omegaVal2, etaVal0, etaVal1, etaVal2,
      AInf.trace, AInf.scale, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3,
      AInf.sum_c0, AInf.sum_c1, AInf.sum_c2, AInf.sum_c3] <;>
    norm_num

theorem cup_eta_omega (i j : Fin 3) :
    cupAtInf (-3) (etaSer j) 0 (omegaSer i) = if i = j then -1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    rw [cupAtInf_m3_0] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, omegaSer_0_eq, omegaSer_1_eq, omegaSer_2_eq,
      etaSer_0_eq, etaSer_1_eq, etaSer_2_eq, omegaVal0, omegaVal1, omegaVal2, etaVal0, etaVal1, etaVal2,
      AInf.trace, AInf.scale, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3,
      AInf.sum_c0, AInf.sum_c1, AInf.sum_c2, AInf.sum_c3] <;>
    norm_num

/-- (c) Exact isotropy `⟨η_i, η_j⟩ = 0` over `ℚ`: `W = span(η_0, η_1, η_2)` is an
  algebraic isotropic complement to `H^0(Q_f, Ω^1)` in `H^1_dR(Q_f / ℚ)`. -/
theorem cup_eta_eta (i j : Fin 3) :
    cupAtInf (-3) (etaSer i) (-3) (etaSer j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    rw [cupAtInf_m3_m3] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, etaSer_0_eq, etaSer_1_eq, etaSer_2_eq,
      etaVal0, etaVal1, etaVal2, AInf.trace, AInf.scale, AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3,
      AInf.sum_c0, AInf.sum_c1, AInf.sum_c2, AInf.sum_c3] <;>
    norm_num

theorem cup_omega_omega (i j : Fin 3) :
    cupAtInf 0 (omegaSer i) 0 (omegaSer j) = 0 :=
  cupAtInf_0_0 (omegaSer i) (omegaSer j)

end BdmtvSplitCartan13.Stage4

end MergedPart3
