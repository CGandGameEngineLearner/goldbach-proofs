import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCerts

-- SPDX-License-Identifier: Apache-2.0

universe u v

/-!
# Stage 2: Hecke Correspondence `T₂` Incidence, Symmetry, `W'`-Chart, & Differential Trace

Sections 1 and 2 of the Stage 2 Hecke Data suite (re-exported by `Stage2.HeckeData`, with
NO dependency on `Divisors*.lean`):
1. Homogeneity, exact **incidence** on `Q_f`, exact **symmetry** of `Γ_{T₂}`, universal backup
   chart `W' = X' + Y' + Z'`, and zero mod-7 denominator collisions across all 11 `𝔽₇` points.
2. Hecke matrices `T2matInt`, `T2diffMatInt`, `T3matInt`, `T3diffMatInt`, Euler's cubic trace
   identity, 3x3 cubic multiplication-matrix determinant & Cramer identities, and exact
   algebraic trace `t2_trace_omega` of the holomorphic differentials `ω₀, ω₁, ω₂` under `T₂`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open Stage4

/-! ## Section 1: Homogeneity, Incidence, Symmetry, & Universal Backup Chart `W' = X' + Y' + Z'` -/

theorem t2Den_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2Den (t * x) (t * y) (t * z) = t ^ 3 * t2Den x y z := by simp only [t2Den]; ring
theorem t2E1z_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2E1z (t * x) (t * y) (t * z) = t ^ 3 * t2E1z x y z := by simp only [t2E1z]; ring
theorem t2E2z_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2E2z (t * x) (t * y) (t * z) = t ^ 3 * t2E2z x y z := by simp only [t2E2z]; ring
theorem t2E3z_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2E3z (t * x) (t * y) (t * z) = t ^ 3 * t2E3z x y z := by simp only [t2E3z]; ring
theorem t2Cubic_homog {R : Type*} [CommRing R] (t x y z z' : R) :
    t2Cubic (t * x) (t * y) (t * z) z' = t ^ 3 * t2Cubic x y z z' := by
  simp only [t2Cubic, t2Den_homog, t2E1z_homog, t2E2z_homog, t2E3z_homog]; ring

theorem t2P0_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2P0 (t * x) (t * y) (t * z) = t ^ 3 * t2P0 x y z := by simp only [t2P0]; ring
theorem t2P1_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2P1 (t * x) (t * y) (t * z) = t ^ 3 * t2P1 x y z := by simp only [t2P1]; ring
theorem t2P2_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2P2 (t * x) (t * y) (t * z) = t ^ 3 * t2P2 x y z := by simp only [t2P2]; ring
theorem t2P3_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2P3 (t * x) (t * y) (t * z) = t ^ 3 * t2P3 x y z := by simp only [t2P3]; ring
theorem t2YRel_homog {R : Type*} [CommRing R] (t x y z y' z' : R) :
    t2YRel (t * x) (t * y) (t * z) y' z' = t ^ 3 * t2YRel x y z y' z' := by
  simp only [t2YRel, t2P0_homog, t2P1_homog, t2P2_homog, t2P3_homog]; ring

theorem t2DenW_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2DenW (t * x) (t * y) (t * z) = t ^ 4 * t2DenW x y z := by simp only [t2DenW]; ring
theorem t2E1w_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2E1w (t * x) (t * y) (t * z) = t ^ 4 * t2E1w x y z := by simp only [t2E1w]; ring
theorem t2E2w_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2E2w (t * x) (t * y) (t * z) = t ^ 4 * t2E2w x y z := by simp only [t2E2w]; ring
theorem t2E3w_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2E3w (t * x) (t * y) (t * z) = t ^ 4 * t2E3w x y z := by simp only [t2E3w]; ring
theorem t2CubicW_homog {R : Type*} [CommRing R] (t x y z w' z' : R) :
    t2CubicW (t * x) (t * y) (t * z) w' z' = t ^ 4 * t2CubicW x y z w' z' := by
  simp only [t2CubicW, t2DenW_homog, t2E1w_homog, t2E2w_homog, t2E3w_homog]; ring
theorem t2E1yw_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2E1yw (t * x) (t * y) (t * z) = t ^ 4 * t2E1yw x y z := by simp only [t2E1yw]; ring
theorem t2E2yw_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2E2yw (t * x) (t * y) (t * z) = t ^ 4 * t2E2yw x y z := by simp only [t2E2yw]; ring
theorem t2E3yw_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2E3yw (t * x) (t * y) (t * z) = t ^ 4 * t2E3yw x y z := by simp only [t2E3yw]; ring
theorem t2CubicYW_homog {R : Type*} [CommRing R] (t x y z w' y' : R) :
    t2CubicYW (t * x) (t * y) (t * z) w' y' = t ^ 4 * t2CubicYW x y z w' y' := by
  simp only [t2CubicYW, t2DenW_homog, t2E1yw_homog, t2E2yw_homog, t2E3yw_homog]; ring

theorem quadVec_homog {R : Type*} [CommRing R] (t x y z : R) (i : Fin 6) :
    quadVec (t * x) (t * y) (t * z) i = t ^ 2 * quadVec x y z i := by
  fin_cases i <;> dsimp [quadVec] <;> ring

theorem evalBiquad_homog_left {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) ℤ)
    (t x y z xp yp zp : R) :
    evalBiquad M (t * x) (t * y) (t * z) xp yp zp = t ^ 2 * evalBiquad M x y z xp yp zp := by
  simp only [evalBiquad, quadVec_homog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem evalBiquad_homog_right {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) ℤ)
    (t x y z xp yp zp : R) :
    evalBiquad M x y z (t * xp) (t * yp) (t * zp) = t ^ 2 * evalBiquad M x y z xp yp zp := by
  simp only [evalBiquad, quadVec_homog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem t2SymMat1_symm : t2SymMat1.transpose = t2SymMat1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem t2SymMat2_symm : t2SymMat2.transpose = t2SymMat2 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem t2AntiMat_antisymm : t2AntiMat.transpose = -t2AntiMat := by ext i j; fin_cases i <;> fin_cases j <;> decide

theorem evalBiquad_swap {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) ℤ) (x y z xp yp zp : R) :
    evalBiquad M xp yp zp x y z = evalBiquad M.transpose x y z xp yp zp := by
  simp only [evalBiquad, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem t2Conic1_symm {R : Type*} [CommRing R] (x y z xp yp zp : R) :
    t2Conic1 xp yp zp x y z = t2Conic1 x y z xp yp zp := by
  unfold t2Conic1; rw [evalBiquad_swap, t2SymMat1_symm]

theorem t2Conic2_symm {R : Type*} [CommRing R] (x y z xp yp zp : R) :
    t2Conic2 xp yp zp x y z = t2Conic2 x y z xp yp zp := by
  unfold t2Conic2; rw [evalBiquad_swap, t2SymMat2_symm]

theorem t2Conic3_antisymm {R : Type*} [CommRing R] (x y z xp yp zp : R) :
    t2Conic3 xp yp zp x y z = -t2Conic3 x y z xp yp zp := by
  unfold t2Conic3; rw [evalBiquad_swap, t2AntiMat_antisymm]
  simp only [evalBiquad, Matrix.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

/-- Exact symmetry of the global bidegree `(2, 2)` correspondence `Γ_{T₂}`:
`(P, Q) ∈ Γ_{T₂} ↔ (Q, P) ∈ Γ_{T₂}`. -/
theorem InT2Conic_symm {R : Type*} [CommRing R] (x y z xp yp zp : R) :
    InT2Conic x y z xp yp zp ↔ InT2Conic xp yp zp x y z := by
  unfold InT2Conic; rw [t2Conic1_symm, t2Conic2_symm, t2Conic3_antisymm, neg_eq_zero]

theorem InT2Conic_homog {F : Type*} [Field F] {t s x y z xp yp zp : F} (ht : t ≠ 0) (hs : s ≠ 0) :
    InT2Conic (t * x) (t * y) (t * z) (s * xp) (s * yp) (s * zp) ↔ InT2Conic x y z xp yp zp := by
  unfold InT2Conic t2Conic1 t2Conic2 t2Conic3
  simp only [evalBiquad_homog_left, evalBiquad_homog_right,
    mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), ht, hs, false_or]

theorem t2Diag1_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2Diag1 (t * x) (t * y) (t * z) = t ^ 4 * t2Diag1 x y z := by
  simp only [t2Diag1, t2Conic1, evalBiquad_homog_left, evalBiquad_homog_right]; ring

theorem t2Diag2_homog {R : Type*} [CommRing R] (t x y z : R) :
    t2Diag2 (t * x) (t * y) (t * z) = t ^ 4 * t2Diag2 x y z := by
  simp only [t2Diag2, t2Conic2, evalBiquad_homog_left, evalBiquad_homog_right]; ring

theorem t3DiagF8_homog {R : Type*} [CommRing R] (t x y z : R) :
    t3DiagF8 (t * x) (t * y) (t * z) = t ^ 8 * t3DiagF8 x y z := by
  simp only [t3DiagF8, t3QuarticHom, t3Den, t3E1z, t3E2z, t3E3z, t3E4z]; ring

theorem t3DiagG3_homog {R : Type*} [CommRing R] (t x y z : R) :
    t3DiagG3 (t * x) (t * y) (t * z) = t ^ 6 * t3DiagG3 x y z := by
  simp only [t3DiagG3, t3YRelHom, t3A0, t3A1, t3A2, t3A3, t3A4]; ring

/-! ### Evaluation Bridges from `HeckeCerts` Polynomial Identities -/

lemma bindQ3_ring {R : Type u} [CommRing R] {α : Type u} (a : Q3 R) (k : Q3 R → α) :
    Q3.bindQ3 (ringOps R) a k = k a := Q3.bindQ3_eq (ringOps R) (fun _ _ => rfl) a k
lemma bindList_ring {R : Type u} [CommRing R] {α : Type u} (p : List (Q3 R)) (k : List (Q3 R) → α) :
    Q3.bindList (ringOps R) p k = k p := Q3.bindList_eq (ringOps R) (fun _ _ => rfl) p k
lemma bindTriple_ring {R : Type u} [CommRing R] {α : Type u} (a : Q3 R × Q3 R × Q3 R)
    (k : Q3 R × Q3 R × Q3 R → α) :
    Q3.bindTriple (ringOps R) a k = k a := Q3.bindTriple_eq (ringOps R) (fun _ _ => rfl) a k
lemma bindPair_ring {R : Type u} [CommRing R] {α : Type u} (a : Q3 R × Q3 R) (k : Q3 R × Q3 R → α) :
    Q3.bindPair (ringOps R) a k = k a := Q3.bindPair_eq (ringOps R) (fun _ _ => rfl) a k
lemma bindCtx_ring {R : Type u} [CommRing R] {α : Type u} (c : Q3Ctx R) (k : Q3Ctx R → α) :
    Q3.bindCtx (ringOps R) c k = k c := Q3.bindCtx_eq (ringOps R) (fun _ _ => rfl) c k
lemma bind_ring {R : Type u} [CommRing R] {α : Type u} (a : R) (k : R → α) :
    (ringOps R).bind a k = k a := rfl

lemma eval_yNumZ {R : Type*} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0) :
    ZPoly.evalLo x z' (yNumZ (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2) := by
  simp only [yNumZ, ZPoly.evalLo, Q3.eval_qNeg, eval_t2P0Q hQ, eval_t2P1Q hQ, eval_t2P2Q hQ]; ring

private lemma eval_zVarZ {R : Type*} [CommRing R] (x z' : R) :
    ZPoly.evalLo x z' (zVarZ (ringOps R)) = z' ∧
    ZPoly.evalLo x z' (zVarZ2 (ringOps R)) = z' ^ 2 ∧
    ZPoly.evalLo x z' (zVarZ3 (ringOps R)) = z' ^ 3 ∧
    ZPoly.evalLo x z' (zVarZ4 (ringOps R)) = z' ^ 4 := by
  simp only [zVarZ, zVarZ2, zVarZ3, zVarZ4, ZPoly.evalLo, Q3.eval_zero, Q3.eval_one]; refine ⟨by ring, by ring, by ring, by ring⟩

private lemma eval_t2IncPolyZ {R : Type*} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0) :
    ZPoly.evalLo x z' (t2IncPolyZ (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      let p3 := t2P3 x y 1; let yn := -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2)
      p3 ^ 3 * z' - p3 * yn ^ 2 - 3 * p3 ^ 3 * z' ^ 2 + yn ^ 3 + 2 * p3 ^ 2 * yn * z' ^ 2 +
        p3 ^ 3 * z' ^ 3 + p3 * yn ^ 2 * z' ^ 2 - 3 * p3 ^ 2 * yn * z' ^ 3 + p3 ^ 3 * z' ^ 4 := by
  have hz := eval_zVarZ x z'
  dsimp only [t2IncPolyZ]; simp only [bindQ3_ring, bindList_ring, ZPoly.evalLo_add, ZPoly.evalLo_scale hQ,
    ZPoly.evalLo_mul hQ, ZPoly.evalLo, Q3.eval_zero, Q3.eval_qNeg, Q3.eval_qScale, Q3.eval_qMul hQ,
    eval_t2P3Q hQ, eval_yNumZ hQ, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  ring

private lemma mapCtx_eval2 {R : Type*} [CommRing R] (y : R) :
    Q3.mapCtx (Polynomial.eval₂RingHom (Int.castRingHom R) y) pCtx = Q3.mkCtx (ringOps R) y := by
  have := Q3.mapCtx_mkCtx (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) Polynomial.X
  simpa using this

private lemma eval_putBiquadTerm {R : Type*} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0)
    (c : ℤ) (v : Q3 R) (w acc : List (Q3 R)) :
    ZPoly.evalLo x z' (putBiquadTerm (ringOps R) (Q3.mkCtx (ringOps R) y) c v w acc) =
      ZPoly.evalLo x z' acc + (c : R) * Q3.eval v x * ZPoly.evalLo x z' w := by
  unfold putBiquadTerm; split
  · rename_i h; have hc : c = 0 := beq_iff_eq.mp h; subst hc; simp
  · rw [ZPoly.evalLo_add, ZPoly.evalLo_scale hQ, Q3.eval_qScale]

private lemma eval_evalBiquadAtT2Z {R : Type*} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0)
    (M : Matrix (Fin 6) (Fin 6) ℤ) :
    ZPoly.evalLo x z' (evalBiquadAtT2Z (ringOps R) (Q3.mkCtx (ringOps R) y) M) =
      evalBiquad M x y 1 (t2P3 x y 1) (-(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2)) (t2P3 x y 1 * z') := by
  dsimp only [evalBiquadAtT2Z]; simp only [bindQ3_ring, bindList_ring, bind_ring]
  have hfl : ∀ {α : Type} (l : List α) (f : List (Q3 R) → α → List (Q3 R)) (g : α → R) (init : List (Q3 R)),
      (∀ acc a, ZPoly.evalLo x z' (f acc a) = ZPoly.evalLo x z' acc + g a) →
      ZPoly.evalLo x z' (l.foldl f init) = ZPoly.evalLo x z' init + (l.map g).sum := by
    intro α l f g; induction l with
    | nil => intro init _; simp
    | cons a as ih => intro init hf; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih _ hf, hf]; ring
  rw [hfl _ _ (fun i => ((List.finRange 6).map (fun j =>
      (M i j : R) * Q3.eval (biquadVP (ringOps R) (Q3.mkCtx (ringOps R) y).y ((ringOps R).mul (Q3.mkCtx (ringOps R) y).y (Q3.mkCtx (ringOps R) y).y) i) x *
      ZPoly.evalLo x z' (biquadVQ (ringOps R) (Q3.qMul (ringOps R) (Q3.mkCtx (ringOps R) y) (t2P3Q (ringOps R) (Q3.mkCtx (ringOps R) y)) (t2P3Q (ringOps R) (Q3.mkCtx (ringOps R) y)))
        (ZPoly.loScale (ringOps R) (Q3.mkCtx (ringOps R) y) (t2P3Q (ringOps R) (Q3.mkCtx (ringOps R) y)) (yNumZ (ringOps R) (Q3.mkCtx (ringOps R) y)))
        (ZPoly.loMul (ringOps R) (Q3.mkCtx (ringOps R) y) (yNumZ (ringOps R) (Q3.mkCtx (ringOps R) y)) (yNumZ (ringOps R) (Q3.mkCtx (ringOps R) y))) j))).sum) []
    (fun acc i => hfl _ _ _ acc (fun acc2 j => eval_putBiquadTerm hQ _ _ _ _))]
  simp only [ZPoly.evalLo, zero_add, evalBiquad]
  have hvP : ∀ i : Fin 6, Q3.eval (biquadVP (ringOps R) (Q3.mkCtx (ringOps R) y).y
      ((ringOps R).mul (Q3.mkCtx (ringOps R) y).y (Q3.mkCtx (ringOps R) y).y) i) x = quadVec x y 1 i := by
    intro i; fin_cases i <;> simp [biquadVP, quadVec, Q3.eval, Q3.varX, Q3.varX2, Q3.varY, Q3.one, Q3.mkCtx, ringOps] <;> ring
  have hvQ : ∀ j : Fin 6, ZPoly.evalLo x z' (biquadVQ (ringOps R)
      (Q3.qMul (ringOps R) (Q3.mkCtx (ringOps R) y) (t2P3Q (ringOps R) (Q3.mkCtx (ringOps R) y)) (t2P3Q (ringOps R) (Q3.mkCtx (ringOps R) y)))
      (ZPoly.loScale (ringOps R) (Q3.mkCtx (ringOps R) y) (t2P3Q (ringOps R) (Q3.mkCtx (ringOps R) y)) (yNumZ (ringOps R) (Q3.mkCtx (ringOps R) y)))
      (ZPoly.loMul (ringOps R) (Q3.mkCtx (ringOps R) y) (yNumZ (ringOps R) (Q3.mkCtx (ringOps R) y)) (yNumZ (ringOps R) (Q3.mkCtx (ringOps R) y))) j) =
      quadVec (t2P3 x y 1) (-(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2)) (t2P3 x y 1 * z') j := by
    intro j; fin_cases j <;> dsimp [biquadVQ, quadVec]
    · simp only [ZPoly.evalLo, Q3.eval_qMul hQ, eval_t2P3Q hQ]; ring
    · simp only [ZPoly.evalLo_scale hQ, eval_t2P3Q hQ, eval_yNumZ hQ]
    · simp only [ZPoly.evalLo, Q3.eval_zero, Q3.eval_qMul hQ, eval_t2P3Q hQ]; ring
    · simp only [ZPoly.evalLo_mul hQ, eval_yNumZ hQ]; ring
    · simp only [ZPoly.evalLo, Q3.eval_zero, ZPoly.evalLo_scale hQ, eval_t2P3Q hQ, eval_yNumZ hQ]; ring
    · simp only [ZPoly.evalLo, Q3.eval_zero, Q3.eval_qMul hQ, eval_t2P3Q hQ]; ring
  have hsum : ∀ (g : Fin 6 → R), ((List.finRange 6).map g).sum = ∑ i : Fin 6, g i := fun g => by
    simp [Fin.sum_univ_six, List.finRange]; ring
  rw [hsum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsum]; refine Finset.sum_congr rfl fun j _ => by rw [hvP i, hvQ j]

private lemma eval_evalHom3FromPowers {R : Type*} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0)
    (c300 c210 c201 c120 c111 c102 c030 c021 c012 c003 : ℤ) :
    let ctx := Q3.mkCtx (ringOps R) y
    let p3 := t2P3Q (ringOps R) ctx; let p3_2 := Q3.qMul (ringOps R) ctx p3 p3; let p3_3 := Q3.qMul (ringOps R) ctx p3_2 p3
    let yn := yNumZ (ringOps R) ctx; let yn2 := ZPoly.loMul (ringOps R) ctx yn yn; let yn3 := ZPoly.loMul (ringOps R) ctx yn2 yn
    let A := t2P3 x y 1; let B := -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2); let C := t2P3 x y 1 * z'
    ZPoly.evalLo x z' (evalHom3FromPowers (ringOps R) ctx p3 p3_2 p3_3 yn yn2 yn3 c300 c210 c201 c120 c111 c102 c030 c021 c012 c003) =
      (c300 : R) * A ^ 3 + (c210 : R) * A ^ 2 * B + (c201 : R) * A ^ 2 * C + (c120 : R) * A * B ^ 2 +
      (c111 : R) * A * B * C + (c102 : R) * A * C ^ 2 + (c030 : R) * B ^ 3 + (c021 : R) * B ^ 2 * C +
      (c012 : R) * B * C ^ 2 + (c003 : R) * C ^ 3 := by
  have hz := eval_zVarZ x z'
  dsimp only [evalHom3FromPowers]
  simp only [eval_putBiquadTerm hQ, ZPoly.evalLo, ZPoly.evalLo_mul hQ, Q3.eval_zero, Q3.eval_one,
    Q3.eval_qMul hQ, eval_t2P3Q hQ, eval_yNumZ hQ, hz.1, hz.2.1, hz.2.2.1]
  ring

private lemma eval_t2SymmCubicZ {R : Type*} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0) :
    let A := t2P3 x y 1; let B := -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2); let C := t2P3 x y 1 * z'
    ZPoly.evalLo x z' (t2SymmCubicZ (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      t2Den A B C - t2E1z A B C * x + t2E2z A B C * x ^ 2 - t2E3z A B C * x ^ 3 := by
  have hx3 : Q3.eval ⟨(Q3.mkCtx (ringOps R) y).c0_3, (Q3.mkCtx (ringOps R) y).c1_3, (Q3.mkCtx (ringOps R) y).c2_3⟩ x = x ^ 3 :=
    (Q3.x_cube_red hQ).symm
  dsimp only [t2SymmCubicZ]; simp only [bindQ3_ring, bindList_ring, ZPoly.evalLo_sub, ZPoly.evalLo_add,
    ZPoly.evalLo_scale hQ, eval_evalHom3FromPowers hQ, Q3.eval_varX, Q3.eval_varX2, hx3]
  set A := t2P3 x y 1; set B := -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2); set C := A * z'
  simp only [t2Den, t2E1z, t2E2z, t2E3z]; ring

private lemma eval_t2SymmYRelZ {R : Type*} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0) :
    let A := t2P3 x y 1; let B := -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2); let C := t2P3 x y 1 * z'
    ZPoly.evalLo x z' (t2SymmYRelZ (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      t2P0 A B C * x ^ 2 + t2P1 A B C * x + t2P2 A B C + t2P3 A B C * (x * y) := by
  dsimp only [t2SymmYRelZ]; simp only [bindQ3_ring, bindList_ring, ZPoly.evalLo_add, ZPoly.evalLo_scale hQ,
    eval_evalHom3FromPowers hQ, Q3.eval_varX, Q3.eval_varX2]
  have hxy : Q3.eval ⟨(ringOps R).zero, (Q3.mkCtx (ringOps R) y).y, (ringOps R).zero⟩ x = x * y := by
    simp [Q3.eval, Q3.mkCtx, ringOps]; ring
  rw [hxy]
  set A := t2P3 x y 1; set B := -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2); set C := A * z'
  simp only [t2P0, t2P1, t2P2, t2P3]; ring

private lemma eval_t2ChartWzZ {R : Type*} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0) :
    let A := t2P3 x y 1; let B := -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2); let C := t2P3 x y 1 * z'
    let W := A + B + C
    ZPoly.evalLo x z' (t2ChartWzZ (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      t2DenW x y 1 * C ^ 3 - t2E1w x y 1 * C ^ 2 * W + t2E2w x y 1 * C * W ^ 2 - t2E3w x y 1 * W ^ 3 := by
  dsimp only [t2ChartWzZ]; simp only [bindQ3_ring, bindList_ring, ZPoly.evalLo_sub, ZPoly.evalLo_add,
    ZPoly.evalLo_scale hQ, ZPoly.evalLo_mul hQ, ZPoly.evalLo, Q3.eval_zero, Q3.eval_qMul hQ,
    eval_t2P3Q hQ, eval_yNumZ hQ, eval_t2DenWQ hQ, eval_t2E1wQ hQ, eval_t2E2wQ hQ, eval_t2E3wQ hQ]
  ring

private lemma eval_t2ChartWyZ {R : Type*} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0) :
    let A := t2P3 x y 1; let B := -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2); let C := t2P3 x y 1 * z'
    let W := A + B + C
    ZPoly.evalLo x z' (t2ChartWyZ (ringOps R) (Q3.mkCtx (ringOps R) y)) =
      t2DenW x y 1 * B ^ 3 - t2E1yw x y 1 * B ^ 2 * W + t2E2yw x y 1 * B * W ^ 2 - t2E3yw x y 1 * W ^ 3 := by
  dsimp only [t2ChartWyZ]; simp only [bindQ3_ring, bindList_ring, ZPoly.evalLo_sub, ZPoly.evalLo_add,
    ZPoly.evalLo_scale hQ, ZPoly.evalLo_mul hQ, ZPoly.evalLo,
    eval_t2P3Q hQ, eval_yNumZ hQ, eval_t2DenWQ hQ, eval_t2E1ywQ hQ, eval_t2E2ywQ hQ, eval_t2E3ywQ hQ]
  ring

/-! ### Exact Incidence, Conic Triple, Symmetry, & Chart Equivalence -/

/-- Exact affine **incidence** of `T₂` over any commutative ring `R`:
on `Q_f(x, y, 1) = 0`, any solution `(y', z')` of `t2Cubic = 0, t2YRel = 0` satisfies
`(t2Den x y 1)^4 * (t2P3 x y 1)^3 * qfPoly 1 y' z' = 0`. -/
theorem t2_incidence_aff {R : Type*} [CommRing R] {x y y' z' : R}
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (hY : t2YRel x y 1 y' z' = 0) :
    (t2Den x y 1) ^ 4 * (t2P3 x y 1) ^ 3 * qfPoly 1 y' z' = 0 := by
  have hy : t2P3 x y 1 * y' = -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2) := by
    simp only [t2YRel] at hY; linear_combination hY
  have h0 := evalLo_zero_of_prem_poly_zero (t2IncPolyZ pOps pCtx) t2IncPolyZ_prem_zero hQ hC
    (t2IncPolyZ (ringOps R) (Q3.mkCtx (ringOps R) y)) (by
      have := mapList_t2IncPolyZ (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx
      rw [mapCtx_eval2] at this; exact this.symm)
  rw [eval_t2IncPolyZ hQ] at h0
  have hlen : (t2IncPolyZ pOps pCtx).length - 3 ≤ 4 := by have := t2IncPolyZ_len_le; omega
  have h1 : (t2Den x y 1) ^ (4 - ((t2IncPolyZ pOps pCtx).length - 3)) *
      ((t2Den x y 1) ^ ((t2IncPolyZ pOps pCtx).length - 3) *
        ((t2P3 x y 1) ^ 3 * qfPoly 1 y' z')) = 0 := by
    have hqf : (t2P3 x y 1) ^ 3 * qfPoly 1 y' z' =
        (t2P3 x y 1) ^ 3 * z' - t2P3 x y 1 * (-(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2)) ^ 2 -
        3 * (t2P3 x y 1) ^ 3 * z' ^ 2 + (-(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2)) ^ 3 +
        2 * (t2P3 x y 1) ^ 2 * (-(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2)) * z' ^ 2 +
        (t2P3 x y 1) ^ 3 * z' ^ 3 + t2P3 x y 1 * (-(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2)) ^ 2 * z' ^ 2 -
        3 * (t2P3 x y 1) ^ 2 * (-(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2)) * z' ^ 3 +
        (t2P3 x y 1) ^ 3 * z' ^ 4 := by
      rw [← hy]; simp only [qfPoly]; ring
    rw [hqf, h0, mul_zero]
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlen, ← mul_assoc] at h1

private lemma z0_cases {F : Type*} [Field F] {X Y : F}
    (hQ : qfPoly X Y 0 = 0) (hp3 : t2P3 X Y 0 ≠ 0) :
    (X = 0 ∧ Y ≠ 0) ∨ (Y = X ∧ X ≠ 0) := by
  have hQ' : X * Y ^ 2 * (Y - X) = 0 := by rw [← qfPoly_zero_z]; exact hQ
  rcases mul_eq_zero.mp hQ' with hxy | hyx
  · rcases mul_eq_zero.mp hxy with rfl | hy2
    · left; refine ⟨rfl, fun hY => hp3 (by subst hY; simp [t2P3])⟩
    · have hY : Y = 0 := eq_zero_of_pow_eq_zero hy2
      exact absurd (by subst hY; simp [t2P3]) hp3
  · have hYX : Y = X := sub_eq_zero.mp hyx
    right; exact ⟨hYX, fun hX => hp3 (by rw [hYX] at *; subst hX; simp [t2P3])⟩

/-- Projective **incidence** of `T₂` over ANY field `F` (including all points at `Z = 0`!):
for any `(X, Y, Z)` on `Q_f = 0` with `t2Den ≠ 0` and `t2P3 ≠ 0`, every root `(1, y', z')` of
`T₂(X, Y, Z)` lies on `Q_f(1, y', z') = 0`. -/
theorem t2_incidence_proj {F : Type*} [Field F] {X Y Z y' z' : F}
    (hQ : qfPoly X Y Z = 0) (hC : t2Cubic X Y Z z' = 0) (hY : t2YRel X Y Z y' z' = 0)
    (hden : t2Den X Y Z ≠ 0) (hp3 : t2P3 X Y Z ≠ 0) :
    qfPoly 1 y' z' = 0 := by
  by_cases hZ : Z ≠ 0
  · have hQ1 : qfPoly (Z⁻¹ * X) (Z⁻¹ * Y) 1 = 0 := by
      have : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ; rw [← this, qfPoly_homog, hQ, mul_zero]
    have hC1 : t2Cubic (Z⁻¹ * X) (Z⁻¹ * Y) 1 z' = 0 := by
      have : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ; rw [← this, t2Cubic_homog, hC, mul_zero]
    have hY1 : t2YRel (Z⁻¹ * X) (Z⁻¹ * Y) 1 y' z' = 0 := by
      have : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ; rw [← this, t2YRel_homog, hY, mul_zero]
    have hden1 : t2Den (Z⁻¹ * X) (Z⁻¹ * Y) 1 ≠ 0 := by
      have : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ; rw [← this, t2Den_homog]
      exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hZ)) hden
    have hp31 : t2P3 (Z⁻¹ * X) (Z⁻¹ * Y) 1 ≠ 0 := by
      have : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ; rw [← this, t2P3_homog]
      exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hZ)) hp3
    have h := t2_incidence_aff hQ1 hC1 hY1
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero 4 hden1) (pow_ne_zero 3 hp31))
  · push Not at hZ; subst hZ
    rcases z0_cases hQ hp3 with ⟨rfl, hYne⟩ | ⟨hYX, hXne⟩
    · have hC' : 8 * Y ^ 3 * (2 * z' ^ 3 - 6 * z' ^ 2 + 8 * z' - 3) = 0 := by
        simp only [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z] at hC; linear_combination hC
      have h8 : (8 : F) ≠ 0 := fun h => hden (by simp only [t2Den]; linear_combination 2 * Y ^ 3 * h)
      have hc0 : 2 * z' ^ 3 - 6 * z' ^ 2 + 8 * z' - 3 = 0 :=
        (mul_eq_zero.mp hC').resolve_left (mul_ne_zero h8 (pow_ne_zero 3 hYne))
      have h162 : (162 : F) ≠ 0 := fun h => hp3 (by simp only [t2P3]; linear_combination -(Y ^ 3) * h)
      have hy0 : y' - z' ^ 2 + z' - 1 = 0 := by
        have hY' : -162 * Y ^ 3 * (y' - z' ^ 2 + z' - 1) = 0 := by simp only [t2YRel, t2P0, t2P1, t2P2, t2P3] at hY; linear_combination hY
        exact (mul_eq_zero.mp hY').resolve_left (mul_ne_zero (neg_ne_zero.mpr h162) (pow_ne_zero 3 hYne))
      have hy_eq : y' = z' ^ 2 - z' + 1 := by linear_combination hy0
      rw [hy_eq]; simp only [qfPoly]; linear_combination (z' ^ 3 - z' ^ 2) * hc0
    · subst Y
      have h7 : (7 : F) ≠ 0 := fun h => hden (by simp only [t2Den]; linear_combination 15 * X ^ 3 * h)
      have h149 : (149 : F) ≠ 0 := fun h => hp3 (by simp only [t2P3]; linear_combination -(X ^ 3) * h)
      have hc0 : (5 * z' - 2) * (3 * z' ^ 2 - 6 * z' + 2) = 0 := by
        have hC' : 7 * X ^ 3 * ((5 * z' - 2) * (3 * z' ^ 2 - 6 * z' + 2)) = 0 := by
          simp only [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z] at hC; linear_combination hC
        exact (mul_eq_zero.mp hC').resolve_left (mul_ne_zero h7 (pow_ne_zero 3 hXne))
      have hy0 : y' - (20 * z' ^ 2 - 39 * z' + 13) = 0 := by
        have hY' : -149 * X ^ 3 * (y' - (20 * z' ^ 2 - 39 * z' + 13)) = 0 := by
          simp only [t2YRel, t2P0, t2P1, t2P2, t2P3] at hY; linear_combination hY
        exact (mul_eq_zero.mp hY').resolve_left (mul_ne_zero (neg_ne_zero.mpr h149) (pow_ne_zero 3 hXne))
      have hy_eq : y' = 20 * z' ^ 2 - 39 * z' + 13 := sub_eq_zero.mp hy0
      rw [hy_eq]; simp only [qfPoly]
      linear_combination (560 * z' ^ 3 - 1884 * z' ^ 2 + 1901 * z' - 507) * hc0

private lemma t2_biquad_aff {R : Type*} [CommRing R] {x y y' z' : R}
    (M : Matrix (Fin 6) (Fin 6) ℤ)
    (hprem : ZPoly.premHorner pOps pCtx (evalBiquadAtT2Z pOps pCtx M) = (Q3.zero pOps, Q3.zero pOps, Q3.zero pOps))
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (hY : t2YRel x y 1 y' z' = 0) :
    (t2Den x y 1) ^ 2 * (t2P3 x y 1) ^ 2 * evalBiquad M x y 1 1 y' z' = 0 := by
  have hy : t2P3 x y 1 * y' = -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2) := by
    simp only [t2YRel] at hY; linear_combination hY
  have h0 := evalLo_zero_of_prem_poly_zero (evalBiquadAtT2Z pOps pCtx M) hprem hQ hC
    (evalBiquadAtT2Z (ringOps R) (Q3.mkCtx (ringOps R) y) M) (by
      have := mapList_evalBiquadAtT2Z (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx M
      rw [mapCtx_eval2] at this; exact this.symm)
  rw [eval_evalBiquadAtT2Z hQ M, ← hy] at h0
  have hhom : evalBiquad M x y 1 (t2P3 x y 1) (t2P3 x y 1 * y') (t2P3 x y 1 * z') =
      (t2P3 x y 1) ^ 2 * evalBiquad M x y 1 1 y' z' := by
    simpa [mul_one] using evalBiquad_homog_right M (t2P3 x y 1) x y 1 1 y' z'
  rw [hhom] at h0
  have hlen : (evalBiquadAtT2Z pOps pCtx M).length - 3 ≤ 2 := by have := evalBiquadAtT2Z_len_le M; omega
  have h1 : (t2Den x y 1) ^ (2 - ((evalBiquadAtT2Z pOps pCtx M).length - 3)) *
      ((t2Den x y 1) ^ ((evalBiquadAtT2Z pOps pCtx M).length - 3) *
        ((t2P3 x y 1) ^ 2 * evalBiquad M x y 1 1 y' z')) = 0 := by rw [h0, mul_zero]
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlen, ← mul_assoc] at h1

theorem t2_conic1_aff {R : Type*} [CommRing R] {x y y' z' : R}
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (hY : t2YRel x y 1 y' z' = 0) :
    (t2Den x y 1) ^ 2 * (t2P3 x y 1) ^ 2 * t2Conic1 x y 1 1 y' z' = 0 :=
  t2_biquad_aff t2SymMat1 t2Conic1_prem_zero hQ hC hY

theorem t2_conic2_aff {R : Type*} [CommRing R] {x y y' z' : R}
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (hY : t2YRel x y 1 y' z' = 0) :
    (t2Den x y 1) ^ 2 * (t2P3 x y 1) ^ 2 * t2Conic2 x y 1 1 y' z' = 0 :=
  t2_biquad_aff t2SymMat2 t2Conic2_prem_zero hQ hC hY

theorem t2_conic3_aff {R : Type*} [CommRing R] {x y y' z' : R}
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (hY : t2YRel x y 1 y' z' = 0) :
    (t2Den x y 1) ^ 2 * (t2P3 x y 1) ^ 2 * t2Conic3 x y 1 1 y' z' = 0 :=
  t2_biquad_aff t2AntiMat t2Conic3_prem_zero hQ hC hY

private lemma t2Conics_at_P1 {R : Type*} [CommRing R] (Y y' z' : R) :
    t2Conic1 0 Y 0 1 y' z' = Y ^ 2 * (-4 * y' ^ 2 + 14 * y' * z' - 6 * y' - 14 * z' ^ 2 + 18 * z' - 5) ∧
    t2Conic2 0 Y 0 1 y' z' = Y ^ 2 * (20 * y' ^ 2 - 48 * y' * z' + 23 * y' + 33 * z' ^ 2 - 31 * z' - 1) ∧
    t2Conic3 0 Y 0 1 y' z' = Y ^ 2 * (-10 * y' * z' + 2 * y' + 18 * z' ^ 2 - 28 * z' + 13) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [t2Conic1, t2Conic2, t2Conic3, evalBiquad, Fin.sum_univ_six];
     dsimp [quadVec, t2SymMat1, t2SymMat2, t2AntiMat]; dsimp; ring)

private lemma t2Conics_at_P2 {R : Type*} [CommRing R] (X y' z' : R) :
    t2Conic1 X X 0 1 y' z' = X ^ 2 * (-15 * y' ^ 2 + 36 * y' * z' - 4 * y' - 29 * z' ^ 2 + 22 * z' - 5) ∧
    t2Conic2 X X 0 1 y' z' = X ^ 2 * (42 * y' ^ 2 - 39 * y' * z' - 13 * y' + 9 * z' ^ 2 + 4 * z' - 1) ∧
    t2Conic3 X X 0 1 y' z' = X ^ 2 * (-15 * y' ^ 2 + 18 * y' * z' + 2 * y' + 13 * z' ^ 2 - 38 * z' + 13) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [t2Conic1, t2Conic2, t2Conic3, evalBiquad, Fin.sum_univ_six];
     dsimp [quadVec, t2SymMat1, t2SymMat2, t2AntiMat]; dsimp; ring)

/-- Every root `(1, y', z')` of the primary `T₂` chart satisfies the global symmetric
bidegree-`(2, 2)` conic triple `InT2Conic`, over ANY field `F` (including `Z = 0`). -/
theorem t2_primary_implies_InT2Conic {F : Type*} [Field F] {X Y Z y' z' : F}
    (hQ : qfPoly X Y Z = 0) (hC : t2Cubic X Y Z z' = 0) (hY : t2YRel X Y Z y' z' = 0)
    (hden : t2Den X Y Z ≠ 0) (hp3 : t2P3 X Y Z ≠ 0) :
    InT2Conic X Y Z 1 y' z' := by
  by_cases hZ : Z ≠ 0
  · have h1 : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ
    have hQ1 : qfPoly (Z⁻¹ * X) (Z⁻¹ * Y) 1 = 0 := by rw [← h1, qfPoly_homog, hQ, mul_zero]
    have hC1 : t2Cubic (Z⁻¹ * X) (Z⁻¹ * Y) 1 z' = 0 := by rw [← h1, t2Cubic_homog, hC, mul_zero]
    have hY1 : t2YRel (Z⁻¹ * X) (Z⁻¹ * Y) 1 y' z' = 0 := by rw [← h1, t2YRel_homog, hY, mul_zero]
    have hden1 : t2Den (Z⁻¹ * X) (Z⁻¹ * Y) 1 ≠ 0 := by
      rw [← h1, t2Den_homog]; exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hZ)) hden
    have hp31 : t2P3 (Z⁻¹ * X) (Z⁻¹ * Y) 1 ≠ 0 := by
      rw [← h1, t2P3_homog]; exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hZ)) hp3
    have hne : (t2Den (Z⁻¹ * X) (Z⁻¹ * Y) 1) ^ 2 * (t2P3 (Z⁻¹ * X) (Z⁻¹ * Y) 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hden1) (pow_ne_zero 2 hp31)
    have hIn : InT2Conic (Z⁻¹ * X) (Z⁻¹ * Y) 1 1 y' z' :=
      ⟨(mul_eq_zero.mp (t2_conic1_aff hQ1 hC1 hY1)).resolve_left hne,
       (mul_eq_zero.mp (t2_conic2_aff hQ1 hC1 hY1)).resolve_left hne,
       (mul_eq_zero.mp (t2_conic3_aff hQ1 hC1 hY1)).resolve_left hne⟩
    exact (InT2Conic_homog (t := Z⁻¹) (s := (1 : F)) (inv_ne_zero hZ) one_ne_zero).mp
      (by rw [h1, one_mul, one_mul, one_mul]; exact hIn)
  · push Not at hZ; subst hZ
    rcases z0_cases hQ hp3 with ⟨rfl, hYne⟩ | ⟨hYX, hXne⟩
    · have h8 : (8 : F) ≠ 0 := fun h => hden (by simp only [t2Den]; linear_combination 2 * Y ^ 3 * h)
      have hc0 : 2 * z' ^ 3 - 6 * z' ^ 2 + 8 * z' - 3 = 0 := by
        have hC' : 8 * Y ^ 3 * (2 * z' ^ 3 - 6 * z' ^ 2 + 8 * z' - 3) = 0 := by
          simp only [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z] at hC; linear_combination hC
        exact (mul_eq_zero.mp hC').resolve_left (mul_ne_zero h8 (pow_ne_zero 3 hYne))
      have h162 : (162 : F) ≠ 0 := fun h => hp3 (by simp only [t2P3]; linear_combination -(Y ^ 3) * h)
      have hy_eq : y' = z' ^ 2 - z' + 1 := sub_eq_zero.mp (by
        have hY' : -162 * Y ^ 3 * (y' - (z' ^ 2 - z' + 1)) = 0 := by
          simp only [t2YRel, t2P0, t2P1, t2P2, t2P3] at hY; linear_combination hY
        exact (mul_eq_zero.mp hY').resolve_left (mul_ne_zero (neg_ne_zero.mpr h162) (pow_ne_zero 3 hYne)))
      have hc := t2Conics_at_P1 Y y' z'
      rw [InT2Conic, hc.1, hc.2.1, hc.2.2, hy_eq]
      exact ⟨by linear_combination (5 * Y ^ 2 - 2 * Y ^ 2 * z') * hc0,
             by linear_combination (10 * Y ^ 2 * z' - 14 * Y ^ 2) * hc0,
             by linear_combination (-5 * Y ^ 2) * hc0⟩
    · subst Y
      have h7 : (7 : F) ≠ 0 := fun h => hden (by simp only [t2Den]; linear_combination 15 * X ^ 3 * h)
      have h149 : (149 : F) ≠ 0 := fun h => hp3 (by simp only [t2P3]; linear_combination -(X ^ 3) * h)
      have hc0 : (5 * z' - 2) * (3 * z' ^ 2 - 6 * z' + 2) = 0 := by
        have hC' : 7 * X ^ 3 * ((5 * z' - 2) * (3 * z' ^ 2 - 6 * z' + 2)) = 0 := by
          simp only [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z] at hC; linear_combination hC
        exact (mul_eq_zero.mp hC').resolve_left (mul_ne_zero h7 (pow_ne_zero 3 hXne))
      have hy_eq : y' = 20 * z' ^ 2 - 39 * z' + 13 := sub_eq_zero.mp (by
        have hY' : -149 * X ^ 3 * (y' - (20 * z' ^ 2 - 39 * z' + 13)) = 0 := by
          simp only [t2YRel, t2P0, t2P1, t2P2, t2P3] at hY; linear_combination hY
        exact (mul_eq_zero.mp hY').resolve_left (mul_ne_zero (neg_ne_zero.mpr h149) (pow_ne_zero 3 hXne)))
      have hc := t2Conics_at_P2 X y' z'
      rw [InT2Conic, hc.1, hc.2.1, hc.2.2, hy_eq]
      exact ⟨by linear_combination (648 * X ^ 2 - 400 * X ^ 2 * z') * hc0,
             by linear_combination (1120 * X ^ 2 * z' - 1732 * X ^ 2) * hc0,
             by linear_combination (624 * X ^ 2 - 400 * X ^ 2 * z') * hc0⟩

/-- Exact affine symmetry of the `T₂` cubic polynomial: if `(1, y', z') ∈ T₂(x, y, 1)`,
then `x` satisfies the reversed cubic `t2Den(Q) - t2E1z(Q) x + t2E2z(Q) x^2 - t2E3z(Q) x^3 = 0`. -/
theorem t2_symm_cubic_aff {R : Type*} [CommRing R] {x y y' z' : R}
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (hY : t2YRel x y 1 y' z' = 0) :
    (t2Den x y 1) ^ 4 * (t2P3 x y 1) ^ 3 *
      (t2Den 1 y' z' - t2E1z 1 y' z' * x + t2E2z 1 y' z' * x ^ 2 - t2E3z 1 y' z' * x ^ 3) = 0 := by
  have hy : t2P3 x y 1 * y' = -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2) := by
    simp only [t2YRel] at hY; linear_combination hY
  have h0 := evalLo_zero_of_prem_poly_zero (t2SymmCubicZ pOps pCtx) t2SymmCubicZ_prem_zero hQ hC
    (t2SymmCubicZ (ringOps R) (Q3.mkCtx (ringOps R) y)) (by
      have := mapList_t2SymmCubicZ (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx
      rw [mapCtx_eval2] at this; exact this.symm)
  rw [eval_t2SymmCubicZ hQ, ← hy] at h0
  have hhom : t2Den (t2P3 x y 1) (t2P3 x y 1 * y') (t2P3 x y 1 * z') -
      t2E1z (t2P3 x y 1) (t2P3 x y 1 * y') (t2P3 x y 1 * z') * x +
      t2E2z (t2P3 x y 1) (t2P3 x y 1 * y') (t2P3 x y 1 * z') * x ^ 2 -
      t2E3z (t2P3 x y 1) (t2P3 x y 1 * y') (t2P3 x y 1 * z') * x ^ 3 =
      (t2P3 x y 1) ^ 3 * (t2Den 1 y' z' - t2E1z 1 y' z' * x + t2E2z 1 y' z' * x ^ 2 - t2E3z 1 y' z' * x ^ 3) := by
    have h1 := t2Den_homog (t2P3 x y 1) 1 y' z'; have h2 := t2E1z_homog (t2P3 x y 1) 1 y' z'
    have h3 := t2E2z_homog (t2P3 x y 1) 1 y' z'; have h4 := t2E3z_homog (t2P3 x y 1) 1 y' z'
    simp only [mul_one] at h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring
  rw [hhom] at h0
  have hlen : (t2SymmCubicZ pOps pCtx).length - 3 ≤ 4 := by have := t2SymmCubicZ_len_le; omega
  have h1 : (t2Den x y 1) ^ (4 - ((t2SymmCubicZ pOps pCtx).length - 3)) *
      ((t2Den x y 1) ^ ((t2SymmCubicZ pOps pCtx).length - 3) *
        ((t2P3 x y 1) ^ 3 * (t2Den 1 y' z' - t2E1z 1 y' z' * x + t2E2z 1 y' z' * x ^ 2 - t2E3z 1 y' z' * x ^ 3))) = 0 := by
    rw [h0, mul_zero]
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlen, ← mul_assoc] at h1

theorem t2_symm_yrel_aff {R : Type*} [CommRing R] {x y y' z' : R}
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (hY : t2YRel x y 1 y' z' = 0) :
    (t2Den x y 1) ^ 4 * (t2P3 x y 1) ^ 3 *
      (t2P0 1 y' z' * x ^ 2 + t2P1 1 y' z' * x + t2P2 1 y' z' + t2P3 1 y' z' * (x * y)) = 0 := by
  have hy : t2P3 x y 1 * y' = -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2) := by
    simp only [t2YRel] at hY; linear_combination hY
  have h0 := evalLo_zero_of_prem_poly_zero (t2SymmYRelZ pOps pCtx) t2SymmYRelZ_prem_zero hQ hC
    (t2SymmYRelZ (ringOps R) (Q3.mkCtx (ringOps R) y)) (by
      have := mapList_t2SymmYRelZ (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx
      rw [mapCtx_eval2] at this; exact this.symm)
  rw [eval_t2SymmYRelZ hQ, ← hy] at h0
  have hhom : t2P0 (t2P3 x y 1) (t2P3 x y 1 * y') (t2P3 x y 1 * z') * x ^ 2 +
      t2P1 (t2P3 x y 1) (t2P3 x y 1 * y') (t2P3 x y 1 * z') * x +
      t2P2 (t2P3 x y 1) (t2P3 x y 1 * y') (t2P3 x y 1 * z') +
      t2P3 (t2P3 x y 1) (t2P3 x y 1 * y') (t2P3 x y 1 * z') * (x * y) =
      (t2P3 x y 1) ^ 3 * (t2P0 1 y' z' * x ^ 2 + t2P1 1 y' z' * x + t2P2 1 y' z' + t2P3 1 y' z' * (x * y)) := by
    have h1 := t2P0_homog (t2P3 x y 1) 1 y' z'; have h2 := t2P1_homog (t2P3 x y 1) 1 y' z'
    have h3 := t2P2_homog (t2P3 x y 1) 1 y' z'; have h4 := t2P3_homog (t2P3 x y 1) 1 y' z'
    simp only [mul_one] at h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring
  rw [hhom] at h0
  have hlen : (t2SymmYRelZ pOps pCtx).length - 3 ≤ 4 := by have := t2SymmYRelZ_len_le; omega
  have h1 : (t2Den x y 1) ^ (4 - ((t2SymmYRelZ pOps pCtx).length - 3)) *
      ((t2Den x y 1) ^ ((t2SymmYRelZ pOps pCtx).length - 3) *
        ((t2P3 x y 1) ^ 3 * (t2P0 1 y' z' * x ^ 2 + t2P1 1 y' z' * x + t2P2 1 y' z' + t2P3 1 y' z' * (x * y)))) = 0 := by
    rw [h0, mul_zero]
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlen, ← mul_assoc] at h1

/-- Projective symmetry of the `T₂` primary chart over any field `F`: if `Q = (1, y', z') ∈ T₂(X, Y, Z)`
with `X ≠ 0`, then `P = (1, Y/X, Z/X)` satisfies `t2Cubic 1 y' z' (Z / X) = 0` and
`t2YRel 1 y' z' (Y / X) (Z / X) = 0`. -/
theorem t2_symm_proj {F : Type*} [Field F] {X Y Z y' z' : F}
    (hQ : qfPoly X Y Z = 0) (hC : t2Cubic X Y Z z' = 0) (hY : t2YRel X Y Z y' z' = 0)
    (hden : t2Den X Y Z ≠ 0) (hp3 : t2P3 X Y Z ≠ 0) (hX : X ≠ 0) :
    t2Cubic 1 y' z' (Z / X) = 0 ∧ t2YRel 1 y' z' (Y / X) (Z / X) = 0 := by
  by_cases hZ : Z ≠ 0
  · have h1 : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ
    have hQ1 : qfPoly (Z⁻¹ * X) (Z⁻¹ * Y) 1 = 0 := by rw [← h1, qfPoly_homog, hQ, mul_zero]
    have hC1 : t2Cubic (Z⁻¹ * X) (Z⁻¹ * Y) 1 z' = 0 := by rw [← h1, t2Cubic_homog, hC, mul_zero]
    have hY1 : t2YRel (Z⁻¹ * X) (Z⁻¹ * Y) 1 y' z' = 0 := by rw [← h1, t2YRel_homog, hY, mul_zero]
    have hden1 : t2Den (Z⁻¹ * X) (Z⁻¹ * Y) 1 ≠ 0 := by
      rw [← h1, t2Den_homog]; exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hZ)) hden
    have hp31 : t2P3 (Z⁻¹ * X) (Z⁻¹ * Y) 1 ≠ 0 := by
      rw [← h1, t2P3_homog]; exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hZ)) hp3
    have hne : (t2Den (Z⁻¹ * X) (Z⁻¹ * Y) 1) ^ 4 * (t2P3 (Z⁻¹ * X) (Z⁻¹ * Y) 1) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 hden1) (pow_ne_zero 3 hp31)
    have hsc := (mul_eq_zero.mp (t2_symm_cubic_aff hQ1 hC1 hY1)).resolve_left hne
    have hsy := (mul_eq_zero.mp (t2_symm_yrel_aff hQ1 hC1 hY1)).resolve_left hne
    constructor
    · simp only [t2Cubic]; field_simp [hX, hZ] at hsc ⊢; linear_combination hsc
    · simp only [t2YRel]; field_simp [hX, hZ] at hsy ⊢; linear_combination hsy
  · push Not at hZ; subst hZ
    rcases z0_cases hQ hp3 with ⟨rfl, _⟩ | ⟨hYX, _⟩
    · exact absurd rfl hX
    · subst Y
      have h7 : (7 : F) ≠ 0 := fun h => hden (by simp only [t2Den]; linear_combination 15 * X ^ 3 * h)
      have h149 : (149 : F) ≠ 0 := fun h => hp3 (by simp only [t2P3]; linear_combination -(X ^ 3) * h)
      have hc0 : (5 * z' - 2) * (3 * z' ^ 2 - 6 * z' + 2) = 0 := by
        have hC' : 7 * X ^ 3 * ((5 * z' - 2) * (3 * z' ^ 2 - 6 * z' + 2)) = 0 := by
          simp only [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z] at hC; linear_combination hC
        exact (mul_eq_zero.mp hC').resolve_left (mul_ne_zero h7 (pow_ne_zero 3 hX))
      have hy_eq : y' = 20 * z' ^ 2 - 39 * z' + 13 := sub_eq_zero.mp (by
        have hY' : -149 * X ^ 3 * (y' - (20 * z' ^ 2 - 39 * z' + 13)) = 0 := by
          simp only [t2YRel, t2P0, t2P1, t2P2, t2P3] at hY; linear_combination hY
        exact (mul_eq_zero.mp hY').resolve_left (mul_ne_zero (neg_ne_zero.mpr h149) (pow_ne_zero 3 hX)))
      rw [zero_div, div_self hX, hy_eq]
      constructor
      · simp only [t2Cubic, t2E3z]; ring_nf
        linear_combination (-12800 * z' ^ 3 + 45280 * z' ^ 2 - 48088 * z' + 13351) * hc0
      · simp only [t2YRel, t2P0, t2P3]; ring_nf
        linear_combination (-25920 * z' ^ 2 + 88336 * z' - 75543) * hc0

/-- Exact affine chart equivalence from primary `(z', y')` to universal `W' = 1 + y' + z'` chart. -/
theorem t2_chartWz_aff {R : Type*} [CommRing R] {x y y' z' : R}
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (hY : t2YRel x y 1 y' z' = 0) :
    (t2Den x y 1) ^ 4 * (t2P3 x y 1) ^ 3 * t2CubicW x y 1 (1 + y' + z') z' = 0 := by
  have hy : t2P3 x y 1 * y' = -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2) := by
    simp only [t2YRel] at hY; linear_combination hY
  have h0 := evalLo_zero_of_prem_poly_zero (t2ChartWzZ pOps pCtx) t2ChartWzZ_prem_zero hQ hC
    (t2ChartWzZ (ringOps R) (Q3.mkCtx (ringOps R) y)) (by
      have := mapList_t2ChartWzZ (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx
      rw [mapCtx_eval2] at this; exact this.symm)
  rw [eval_t2ChartWzZ hQ, ← hy] at h0
  have hhom : t2DenW x y 1 * (t2P3 x y 1 * z') ^ 3 -
      t2E1w x y 1 * (t2P3 x y 1 * z') ^ 2 * (t2P3 x y 1 + t2P3 x y 1 * y' + t2P3 x y 1 * z') +
      t2E2w x y 1 * (t2P3 x y 1 * z') * (t2P3 x y 1 + t2P3 x y 1 * y' + t2P3 x y 1 * z') ^ 2 -
      t2E3w x y 1 * (t2P3 x y 1 + t2P3 x y 1 * y' + t2P3 x y 1 * z') ^ 3 =
      (t2P3 x y 1) ^ 3 * t2CubicW x y 1 (1 + y' + z') z' := by simp only [t2CubicW]; ring
  rw [hhom] at h0
  have hlen : (t2ChartWzZ pOps pCtx).length - 3 ≤ 4 := by have := t2ChartWzZ_len_le; omega
  have h1 : (t2Den x y 1) ^ (4 - ((t2ChartWzZ pOps pCtx).length - 3)) *
      ((t2Den x y 1) ^ ((t2ChartWzZ pOps pCtx).length - 3) *
        ((t2P3 x y 1) ^ 3 * t2CubicW x y 1 (1 + y' + z') z')) = 0 := by rw [h0, mul_zero]
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlen, ← mul_assoc] at h1

theorem t2_chartWy_aff {R : Type*} [CommRing R] {x y y' z' : R}
    (hQ : qfPoly x y 1 = 0) (hC : t2Cubic x y 1 z' = 0) (hY : t2YRel x y 1 y' z' = 0) :
    (t2Den x y 1) ^ 4 * (t2P3 x y 1) ^ 3 * t2CubicYW x y 1 (1 + y' + z') y' = 0 := by
  have hy : t2P3 x y 1 * y' = -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2) := by
    simp only [t2YRel] at hY; linear_combination hY
  have h0 := evalLo_zero_of_prem_poly_zero (t2ChartWyZ pOps pCtx) t2ChartWyZ_prem_zero hQ hC
    (t2ChartWyZ (ringOps R) (Q3.mkCtx (ringOps R) y)) (by
      have := mapList_t2ChartWyZ (ringOpsHom_of_ringHom (Polynomial.eval₂RingHom (Int.castRingHom R) y)) pCtx
      rw [mapCtx_eval2] at this; exact this.symm)
  rw [eval_t2ChartWyZ hQ, ← hy] at h0
  have hhom : t2DenW x y 1 * (t2P3 x y 1 * y') ^ 3 -
      t2E1yw x y 1 * (t2P3 x y 1 * y') ^ 2 * (t2P3 x y 1 + t2P3 x y 1 * y' + t2P3 x y 1 * z') +
      t2E2yw x y 1 * (t2P3 x y 1 * y') * (t2P3 x y 1 + t2P3 x y 1 * y' + t2P3 x y 1 * z') ^ 2 -
      t2E3yw x y 1 * (t2P3 x y 1 + t2P3 x y 1 * y' + t2P3 x y 1 * z') ^ 3 =
      (t2P3 x y 1) ^ 3 * t2CubicYW x y 1 (1 + y' + z') y' := by simp only [t2CubicYW]; ring
  rw [hhom] at h0
  have hlen : (t2ChartWyZ pOps pCtx).length - 3 ≤ 4 := by have := t2ChartWyZ_len_le; omega
  have h1 : (t2Den x y 1) ^ (4 - ((t2ChartWyZ pOps pCtx).length - 3)) *
      ((t2Den x y 1) ^ ((t2ChartWyZ pOps pCtx).length - 3) *
        ((t2P3 x y 1) ^ 3 * t2CubicYW x y 1 (1 + y' + z') y')) = 0 := by rw [h0, mul_zero]
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlen, ← mul_assoc] at h1

/-- Projective chart equivalence over any field `F`: for any root `(1, y', z')` of the primary
`T₂` chart, `(1 + y' + z', z')` and `(1 + y' + z', y')` satisfy the universal `W'`-chart cubics
`t2CubicW` and `t2CubicYW` (and when `W' = 1 + y' + z' ≠ 0`, dividing by `W'^3` yields the affine
ratios `z' / W'` and `y' / W'`). -/
theorem t2_chartW_proj {F : Type*} [Field F] {X Y Z y' z' : F}
    (hQ : qfPoly X Y Z = 0) (hC : t2Cubic X Y Z z' = 0) (hY : t2YRel X Y Z y' z' = 0)
    (hden : t2Den X Y Z ≠ 0) (hp3 : t2P3 X Y Z ≠ 0) :
    t2CubicW X Y Z (1 + y' + z') z' = 0 ∧ t2CubicYW X Y Z (1 + y' + z') y' = 0 := by
  by_cases hZ : Z ≠ 0
  · have h1 : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ
    have hQ1 : qfPoly (Z⁻¹ * X) (Z⁻¹ * Y) 1 = 0 := by rw [← h1, qfPoly_homog, hQ, mul_zero]
    have hC1 : t2Cubic (Z⁻¹ * X) (Z⁻¹ * Y) 1 z' = 0 := by rw [← h1, t2Cubic_homog, hC, mul_zero]
    have hY1 : t2YRel (Z⁻¹ * X) (Z⁻¹ * Y) 1 y' z' = 0 := by rw [← h1, t2YRel_homog, hY, mul_zero]
    have hden1 : t2Den (Z⁻¹ * X) (Z⁻¹ * Y) 1 ≠ 0 := by
      rw [← h1, t2Den_homog]; exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hZ)) hden
    have hp31 : t2P3 (Z⁻¹ * X) (Z⁻¹ * Y) 1 ≠ 0 := by
      rw [← h1, t2P3_homog]; exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hZ)) hp3
    have hne : (t2Den (Z⁻¹ * X) (Z⁻¹ * Y) 1) ^ 4 * (t2P3 (Z⁻¹ * X) (Z⁻¹ * Y) 1) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 hden1) (pow_ne_zero 3 hp31)
    have hwz := (mul_eq_zero.mp (t2_chartWz_aff hQ1 hC1 hY1)).resolve_left hne
    have hwy := (mul_eq_zero.mp (t2_chartWy_aff hQ1 hC1 hY1)).resolve_left hne
    have hwz' : (Z⁻¹) ^ 4 * t2CubicW X Y Z (1 + y' + z') z' = 0 := by
      rw [← t2CubicW_homog, h1]; exact hwz
    have hwy' : (Z⁻¹) ^ 4 * t2CubicYW X Y Z (1 + y' + z') y' = 0 := by
      rw [← t2CubicYW_homog, h1]; exact hwy
    exact ⟨(mul_eq_zero.mp hwz').resolve_left (pow_ne_zero 4 (inv_ne_zero hZ)),
           (mul_eq_zero.mp hwy').resolve_left (pow_ne_zero 4 (inv_ne_zero hZ))⟩
  · push Not at hZ; subst hZ
    rcases z0_cases hQ hp3 with ⟨rfl, hYne⟩ | ⟨hYX, hXne⟩
    · have h8 : (8 : F) ≠ 0 := fun h => hden (by simp only [t2Den]; linear_combination 2 * Y ^ 3 * h)
      have hc0 : 2 * z' ^ 3 - 6 * z' ^ 2 + 8 * z' - 3 = 0 := by
        have hC' : 8 * Y ^ 3 * (2 * z' ^ 3 - 6 * z' ^ 2 + 8 * z' - 3) = 0 := by
          simp only [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z] at hC; linear_combination hC
        exact (mul_eq_zero.mp hC').resolve_left (mul_ne_zero h8 (pow_ne_zero 3 hYne))
      have h162 : (162 : F) ≠ 0 := fun h => hp3 (by simp only [t2P3]; linear_combination -(Y ^ 3) * h)
      have hy_eq : y' = z' ^ 2 - z' + 1 := sub_eq_zero.mp (by
        have hY' : -162 * Y ^ 3 * (y' - (z' ^ 2 - z' + 1)) = 0 := by
          simp only [t2YRel, t2P0, t2P1, t2P2, t2P3] at hY; linear_combination hY
        exact (mul_eq_zero.mp hY').resolve_left (mul_ne_zero (neg_ne_zero.mpr h162) (pow_ne_zero 3 hYne)))
      constructor
      · rw [hy_eq]; simp only [t2CubicW, t2DenW, t2E1w, t2E2w, t2E3w]
        linear_combination Y ^ 4 * (-51 * z' ^ 3 + 272 * z' ^ 2 - 408 * z' + 272) * hc0
      · rw [hy_eq]; simp only [t2CubicYW, t2DenW, t2E1yw, t2E2yw, t2E3yw]
        linear_combination Y ^ 4 * (323 * z' ^ 3 - 357 * z' ^ 2 + 153 * z' - 85) * hc0
    · subst Y
      have h7 : (7 : F) ≠ 0 := fun h => hden (by simp only [t2Den]; linear_combination 15 * X ^ 3 * h)
      have h149 : (149 : F) ≠ 0 := fun h => hp3 (by simp only [t2P3]; linear_combination -(X ^ 3) * h)
      have hc0 : (5 * z' - 2) * (3 * z' ^ 2 - 6 * z' + 2) = 0 := by
        have hC' : 7 * X ^ 3 * ((5 * z' - 2) * (3 * z' ^ 2 - 6 * z' + 2)) = 0 := by
          simp only [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z] at hC; linear_combination hC
        exact (mul_eq_zero.mp hC').resolve_left (mul_ne_zero h7 (pow_ne_zero 3 hXne))
      have hy_eq : y' = 20 * z' ^ 2 - 39 * z' + 13 := sub_eq_zero.mp (by
        have hY' : -149 * X ^ 3 * (y' - (20 * z' ^ 2 - 39 * z' + 13)) = 0 := by
          simp only [t2YRel, t2P0, t2P1, t2P2, t2P3] at hY; linear_combination hY
        exact (mul_eq_zero.mp hY').resolve_left (mul_ne_zero (neg_ne_zero.mpr h149) (pow_ne_zero 3 hXne)))
      constructor
      · rw [hy_eq]; simp only [t2CubicW, t2DenW, t2E1w, t2E2w, t2E3w]
        linear_combination X ^ 4 * (-102400 * z' ^ 3 + 394240 * z' ^ 2 - 451584 * z' + 131712) * hc0
      · rw [hy_eq]; simp only [t2CubicYW, t2DenW, t2E1yw, t2E2yw, t2E3yw]
        linear_combination X ^ 4 * (1971200 * z' ^ 3 - 6896640 * z' ^ 2 + 7166976 * z' - 1881088) * hc0

theorem t2_chartW_proj_div {F : Type*} [Field F] {X Y Z y' z' : F}
    (hQ : qfPoly X Y Z = 0) (hC : t2Cubic X Y Z z' = 0) (hY : t2YRel X Y Z y' z' = 0)
    (hden : t2Den X Y Z ≠ 0) (hp3 : t2P3 X Y Z ≠ 0) (hW : 1 + y' + z' ≠ 0) :
    t2CubicW X Y Z 1 (z' / (1 + y' + z')) = 0 ∧ t2CubicYW X Y Z 1 (y' / (1 + y' + z')) = 0 := by
  have ⟨hz, hy⟩ := t2_chartW_proj hQ hC hY hden hp3
  exact ⟨by simp only [t2CubicW] at hz ⊢; field_simp [hW]; linear_combination hz,
         by simp only [t2CubicYW] at hy ⊢; field_simp [hW]; linear_combination hy⟩

/-- **Zero mod-7 denominator collisions**: the universal backup chart denominator `t2DenW` is
nonzero at EVERY point of `Q_f(𝔽₇)` (all 11 projective points!). -/
theorem t2DenW_f7_ne_zero (x y z : ZMod 7) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0) :
    t2DenW x y z ≠ 0 := by
  revert x y z hne hQ; decide +kernel

theorem t2DenW_f7_all11 :
    t2DenW (1 : ZMod 7) 0 0 = 6 ∧ t2DenW (0 : ZMod 7) 1 0 = 3 ∧ t2DenW (1 : ZMod 7) 1 0 = 4 ∧
    t2DenW (1 : ZMod 7) 0 1 = 6 ∧ t2DenW (1 : ZMod 7) 1 1 = 1 ∧ t2DenW (1 : ZMod 7) 6 1 = 6 ∧
    t2DenW (5 : ZMod 7) 3 2 = 2 ∧ t2DenW (1 : ZMod 7) 0 2 = 3 ∧ t2DenW (1 : ZMod 7) 0 3 = 2 ∧
    t2DenW (1 : ZMod 7) 3 4 = 1 ∧ t2DenW (1 : ZMod 7) 6 3 = 3 := by decide

/-! ## Section 2: Hecke Matrices & Exact Algebraic Trace of Holomorphic Differentials `ω₀, ω₁, ω₂` -/

/-- Matrix of `T₂` acting on the holomorphic differential basis `(ω₀, ω₁, ω₂)` (matching
`Stage4/DeRhamBasis.lean`'s exact basis `ω_i = M_i · ω_unit`). -/
def T2diffMatInt : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, -1;
     1, -2, -1;
     0, -1, 0]

/-- Matrix of `T₃ = -T₂² - 2 T₂` on `(D₁, D₂, D₄)`. -/
def T3matInt : Matrix (Fin 3) (Fin 3) ℤ := -(T2matInt ^ 2) - 2 • T2matInt

/-- Matrix of `T₃ = -T₂² - 2 T₂` on `(ω₀, ω₁, ω₂)`. -/
def T3diffMatInt : Matrix (Fin 3) (Fin 3) ℤ := -(T2diffMatInt ^ 2) - 2 • T2diffMatInt

theorem T2matInt_charpoly_eq :
    T2matInt ^ 3 + 2 • T2matInt ^ 2 - T2matInt - 1 = 0 := Stage4.T2matInt_charpoly

theorem T2diffMatInt_charpoly :
    T2diffMatInt ^ 3 + 2 • T2diffMatInt ^ 2 - T2diffMatInt - 1 = 0 := by decide

theorem T2matInt_trace : Matrix.trace T2matInt = -2 := by decide

theorem T2diffMatInt_trace : Matrix.trace T2diffMatInt = -2 := by decide

theorem T2matInt_add_three_det : (T2matInt + 3 • (1 : Matrix (Fin 3) (Fin 3) ℤ)).det = 7 := by
  rw [Matrix.det_fin_three]; decide

theorem T2matInt_neg_three_sub_det : (-3 • (1 : Matrix (Fin 3) (Fin 3) ℤ) - T2matInt).det = -7 := by
  rw [Matrix.det_fin_three]; decide

theorem T2diffMatInt_add_three_det : (T2diffMatInt + 3 • (1 : Matrix (Fin 3) (Fin 3) ℤ)).det = 7 := by
  rw [Matrix.det_fin_three]; decide

theorem T2diffMatInt_neg_three_sub_det : (-3 • (1 : Matrix (Fin 3) (Fin 3) ℤ) - T2diffMatInt).det = -7 := by
  rw [Matrix.det_fin_three]; decide

theorem T2matInt_add_three_cube :
    (T2matInt + 3 • (1 : Matrix (Fin 3) (Fin 3) ℤ)) ^ 3 =
      7 • (T2matInt + 2 • (1 : Matrix (Fin 3) (Fin 3) ℤ)) ^ 2 := by decide

theorem T2matInt_add_two_inv :
    (T2matInt + 2 • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * (-(T2matInt ^ 2) + 1) = 1 := by decide

theorem T2diffMatInt_add_three_cube :
    (T2diffMatInt + 3 • (1 : Matrix (Fin 3) (Fin 3) ℤ)) ^ 3 =
      7 • (T2diffMatInt + 2 • (1 : Matrix (Fin 3) (Fin 3) ℤ)) ^ 2 := by decide

theorem T2diffMatInt_add_two_inv :
    (T2diffMatInt + 2 • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * (-(T2diffMatInt ^ 2) + 1) = 1 := by decide

theorem T3matInt_eq : T3matInt = !![0, -1, 1; -1, -1, 0; 1, 1, -1] := by decide

theorem T3diffMatInt_eq : T3diffMatInt = !![0, -1, 2; 0, -1, 1; 1, 0, -1] := by decide

theorem T3matInt_sub_T2matInt : T3matInt - T2matInt = Stage4.A2matInt := by decide

theorem T3matInt_charpoly : T3matInt ^ 3 + 2 • T3matInt ^ 2 - T3matInt - 1 = 0 := by decide

theorem T3diffMatInt_charpoly : T3diffMatInt ^ 3 + 2 • T3diffMatInt ^ 2 - T3diffMatInt - 1 = 0 := by decide

/-- Explicit coord derivatives of `t2Cubic x y z z'` with respect to `x`, `y`, and `z'`. -/
def t2CubicDx {R : Type*} [CommRing R] (x y z z' : R) : R :=
  (81 * x ^ 2 + 68 * x * y - 256 * x * z + 28 * y ^ 2 - 148 * y * z + 214 * z ^ 2) * z' ^ 3 -
  (108 * x * y - 272 * x * z + 150 * y ^ 2 - 398 * y * z + 419 * z ^ 2) * z' ^ 2 +
  (-126 * x * z + 90 * y ^ 2 - 174 * y * z + 226 * z ^ 2) * z' -
  (-8 * x * z + 4 * y ^ 2 - 28 * y * z + 26 * z ^ 2)

def t2CubicDy {R : Type*} [CommRing R] (x y z z' : R) : R :=
  (34 * x ^ 2 + 56 * x * y - 148 * x * z + 48 * y ^ 2 - 152 * y * z + 156 * z ^ 2) * z' ^ 3 -
  (54 * x ^ 2 + 300 * x * y - 398 * x * z + 144 * y ^ 2 - 568 * y * z + 480 * z ^ 2) * z' ^ 2 +
  (180 * x * y - 174 * x * z + 192 * y ^ 2 - 448 * y * z + 294 * z ^ 2) * z' -
  (8 * x * y - 28 * x * z + 72 * y ^ 2 - 84 * y * z + 62 * z ^ 2)

def t2CubicDz {R : Type*} [CommRing R] (x y z z' : R) : R :=
  3 * t2Den x y z * z' ^ 2 - 2 * t2E1z x y z * z' + t2E2z x y z

/-- Numerator `Q_X · F_Y - Q_Y · F_X` of `dz' / ω_unit(P)` along `Q_f(x, y, 1) = 0, t2Cubic(x, y, 1, z') = 0`. -/
def t2NumDZ {R : Type*} [CommRing R] (x y z z' : R) : R :=
  qfDx x y z * t2CubicDy x y z z' - qfDy x y z * t2CubicDx x y z z'

/-- Exact algebraic pullback coefficient of `ω_i` along a branch `P = (x, y, 1) ↦ Q = (1, y', z')`
relative to `ω_unit(P) = dX / Q_Y(x, y, 1) = -dY / Q_X(x, y, 1)` (matching `Stage4/DeRhamBasis.lean`
with exact `+1` sign: `ω_i^*(Q) = omegaPullbackCoeff x y y' z' i * ω_unit(P)`). -/
def omegaPullbackCoeff {F : Type*} [Field F] (x y y' z' : F) (i : Fin 3) : F :=
  -(![1, y', z'] i * t2NumDZ x y 1 z') / (qfDy 1 y' z' * t2CubicDz x y 1 z')

/-- **Euler's Cubic Trace Identity**: for any quadratic polynomial `a₀ + a₁ z + a₂ z²` and any
cubic `F(z) = d (z - z₀)(z - z₁)(z - z₂)` with distinct roots over a field `F`,
`∑_k (a₀ + a₁ z_k + a₂ z_k²) / F'(z_k) = a₂ / d`. -/
theorem euler_cubic_trace {F : Type*} [Field F] {d a0 a1 a2 z0 z1 z2 : F}
    (hd : d ≠ 0) (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2) :
    (a0 + a1 * z0 + a2 * z0 ^ 2) / (d * (z0 - z1) * (z0 - z2)) +
    (a0 + a1 * z1 + a2 * z1 ^ 2) / (d * (z1 - z0) * (z1 - z2)) +
    (a0 + a1 * z2 + a2 * z2 ^ 2) / (d * (z2 - z0) * (z2 - z1)) = a2 / d := by
  have d01 : z0 - z1 ≠ 0 := sub_ne_zero.mpr h01
  have d10 : z1 - z0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d02 : z0 - z2 ≠ 0 := sub_ne_zero.mpr h02
  have d20 : z2 - z0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have d12 : z1 - z2 ≠ 0 := sub_ne_zero.mpr h12
  have d21 : z2 - z1 ≠ 0 := sub_ne_zero.mpr h12.symm
  field_simp [hd, d01, d10, d02, d20, d12, d21]
  ring

/-- **Universal 3×3 Cubic Multiplication-Matrix Determinant Identity** over ANY commutative ring `R`
(no distinctness hypothesis needed!): if `e₁, e₂, e₃` are `d` times the elementary symmetric
polynomials of `z₀, z₁, z₂`, then the scaled multiplication matrix of `f₀ + f₁ z + f₂ z²` modulo
`d z³ - e₁ z² + e₂ z - e₃` has determinant `d⁶ · ∏_k (f₀ + f₁ z_k + f₂ z_k²)`. -/
theorem det_mulMat_cubic {R : Type*} [CommRing R] (d z0 z1 z2 f0 f1 f2 : R) :
    let e1 := d * (z0 + z1 + z2); let e2 := d * (z0 * z1 + z0 * z2 + z1 * z2); let e3 := d * (z0 * z1 * z2)
    let c00 := d ^ 2 * f0; let c01 := d ^ 2 * f1; let c02 := d ^ 2 * f2
    let q10 := f2 * e3; let q11 := d * f0 - f2 * e2; let q12 := d * f1 + f2 * e1
    let c10 := d * q10; let c11 := d * q11; let c12 := d * q12
    let c20 := q12 * e3; let c21 := d * q10 - q12 * e2; let c22 := d * q11 + q12 * e1
    let v0 := c11 * c22 - c21 * c12; let v1 := -(c01 * c22 - c21 * c02); let v2 := c01 * c12 - c11 * c02
    c00 * v0 + c10 * v1 + c20 * v2 =
      d ^ 6 * (f0 + f1 * z0 + f2 * z0 ^ 2) * (f0 + f1 * z1 + f2 * z1 ^ 2) * (f0 + f1 * z2 + f2 * z2 ^ 2) := by
  dsimp only; ring

/-- Cramer identity for the 3×3 scaled multiplication matrix modulo `d z³ - e₁ z² + e₂ z - e₃`:
at any root `z'` of the cubic, `d² · (f₀ + f₁ z' + f₂ z'²) · (v₀ + v₁ z' + v₂ z'²) = det`. -/
theorem cramer_mulMat_cubic {R : Type*} [CommRing R] {d e1 e2 e3 f0 f1 f2 z' : R}
    (hC : d * z' ^ 3 - e1 * z' ^ 2 + e2 * z' - e3 = 0) :
    let c00 := d ^ 2 * f0; let c01 := d ^ 2 * f1; let c02 := d ^ 2 * f2
    let q10 := f2 * e3; let q11 := d * f0 - f2 * e2; let q12 := d * f1 + f2 * e1
    let c10 := d * q10; let c11 := d * q11; let c12 := d * q12
    let c20 := q12 * e3; let c21 := d * q10 - q12 * e2; let c22 := d * q11 + q12 * e1
    let v0 := c11 * c22 - c21 * c12; let v1 := -(c01 * c22 - c21 * c02); let v2 := c01 * c12 - c11 * c02
    d ^ 2 * (f0 + f1 * z' + f2 * z' ^ 2) * (v0 + v1 * z' + v2 * z' ^ 2) = c00 * v0 + c10 * v1 + c20 * v2 := by
  dsimp only
  set c00 := d ^ 2 * f0; set c01 := d ^ 2 * f1; set c02 := d ^ 2 * f2
  set q10 := f2 * e3; set q11 := d * f0 - f2 * e2; set q12 := d * f1 + f2 * e1
  set c10 := d * q10; set c11 := d * q11; set c12 := d * q12
  set c20 := q12 * e3; set c21 := d * q10 - q12 * e2; set c22 := d * q11 + q12 * e1
  set v0 := c11 * c22 - c21 * c12; set v1 := -(c01 * c22 - c21 * c02); set v2 := c01 * c12 - c11 * c02
  have h1 : c10 + c11 * z' + c12 * z' ^ 2 = d ^ 2 * (f0 + f1 * z' + f2 * z' ^ 2) * z' := by
    simp only [c10, c11, c12, q10, q11, q12]; linear_combination -(d * f2) * hC
  have h2 : c20 + c21 * z' + c22 * z' ^ 2 = d ^ 2 * (f0 + f1 * z' + f2 * z' ^ 2) * z' ^ 2 := by
    have hq : c20 + c21 * z' + c22 * z' ^ 2 = (c10 + c11 * z' + c12 * z' ^ 2) * z' := by
      simp only [c20, c21, c22, c10, c11, c12]; linear_combination -q12 * hC
    rw [hq, h1]; ring
  have hrow1 : c01 * v0 + c11 * v1 + c21 * v2 = 0 := by simp only [v0, v1, v2]; ring
  have hrow2 : c02 * v0 + c12 * v1 + c22 * v2 = 0 := by simp only [v0, v1, v2]; ring
  have hcomb : (c00 + c01 * z' + c02 * z' ^ 2) * v0 + (c10 + c11 * z' + c12 * z' ^ 2) * v1 +
      (c20 + c21 * z' + c22 * z' ^ 2) * v2 = c00 * v0 + c10 * v1 + c20 * v2 := by
    linear_combination z' * hrow1 + z' ^ 2 * hrow2
  rw [h1, h2] at hcomb
  linear_combination hcomb

private lemma eval_numDZ {R : Type*} [CommRing R] {x y z' : R} (hQ : qfPoly x y 1 = 0) :
    ZPoly.evalLo x z' (numDZ (ringOps R) (Q3.mkCtx (ringOps R) y)) = t2NumDZ x y 1 z' := by
  dsimp only [numDZ, qfDxQ, qfDyQ, t2DenDxQ, t2E1zDxQ, t2E2zDxQ, t2E3zDxQ,
    t2DenDyQ, t2E1zDyQ, t2E2zDyQ, t2E3zDyQ]
  simp only [ZPoly.evalLo_sub, ZPoly.evalLo_scale hQ, ZPoly.evalLo, Q3.eval_qNeg, eval_mkQ3Deg3 hQ]
  simp only [t2NumDZ, qfDx, qfDy, t2CubicDx, t2CubicDy]; ring

private lemma eval_qyAtQZ {R : Type*} [CommRing R] {x y y' z' : R}
    (hQ : qfPoly x y 1 = 0) (hY : t2YRel x y 1 y' z' = 0) :
    ZPoly.evalLo x z' (qyAtQZ (ringOps R) (Q3.mkCtx (ringOps R) y)) = (t2P3 x y 1) ^ 2 * qfDy 1 y' z' := by
  have hy : t2P3 x y 1 * y' = -(t2P0 x y 1 + t2P1 x y 1 * z' + t2P2 x y 1 * z' ^ 2) := by
    simp only [t2YRel] at hY; linear_combination hY
  have hz := eval_zVarZ x z'
  dsimp only [qyAtQZ]; simp only [bindQ3_ring, bindList_ring, ZPoly.evalLo_add, ZPoly.evalLo_scale hQ,
    ZPoly.evalLo_scaleInt, ZPoly.evalLo_mul hQ, ZPoly.evalLo, Q3.eval_zero, Q3.eval_qScale,
    Q3.eval_qMul hQ, eval_t2P3Q hQ, eval_yNumZ hQ, hz.2.1, hz.2.2.1, ← hy]
  simp only [qfDy]; ring

private lemma len_qyAtQZ {R : Type*} [CommRing R] (y : R) :
    (qyAtQZ (ringOps R) (Q3.mkCtx (ringOps R) y)).length = 5 := by
  dsimp only [qyAtQZ, yNumZ, zVarZ2, zVarZ3, ZPoly.loMul, ZPoly.loAdd, ZPoly.loScale, ZPoly.loScaleInt]
  simp only [bindQ3_ring, bindList_ring]; rfl

private lemma len_numDZ {R : Type*} [CommRing R] (y : R) :
    (numDZ (ringOps R) (Q3.mkCtx (ringOps R) y)).length = 4 := by
  dsimp only [numDZ, ZPoly.loSub, ZPoly.loScale]; rfl

private lemma len_loMul_3_3 {R : Type*} [CommRing R] (ctx : Q3Ctx R) (a0 a1 a2 b0 b1 b2 : Q3 R) :
    (ZPoly.loMul (ringOps R) ctx [a0, a1, a2] [b0, b1, b2]).length = 5 := by
  simp only [ZPoly.loMul, ZPoly.loAdd, ZPoly.loScale, List.map, List.length]

private lemma len_loMul_2_3 {R : Type*} [CommRing R] (ctx : Q3Ctx R) (a0 a1 b0 b1 b2 : Q3 R) :
    (ZPoly.loMul (ringOps R) ctx [a0, a1] [b0, b1, b2]).length = 4 := by
  simp only [ZPoly.loMul, ZPoly.loAdd, ZPoly.loScale, List.map, List.length]

/-- **Exact Algebraic Trace of Holomorphic Differentials `ω₀, ω₁, ω₂` under `T₂`** over ANY field `F`:
for `(x, y, 1) ∈ Q_f(F)` with `t2Den ≠ 0`, `t2P3 ≠ 0`, distinct roots `z₀, z₁, z₂` of `t2Cubic`,
corresponding `y'₀, y'₁, y'₂` via `t2YRel`, and `qfDy 1 (y' k) (z k) ≠ 0`,
`∑_{k : Fin 3} ω_i^*(Q_k) = ∑_{j : Fin 3} (T2diffMatInt i j : F) · ω_j(P)`! -/
theorem t2_trace_omega {F : Type*} [Field F] {x y : F} {z y' : Fin 3 → F}
    (hQ : qfPoly x y 1 = 0) (hden : t2Den x y 1 ≠ 0) (hp3 : t2P3 x y 1 ≠ 0)
    (hV1 : t2Den x y 1 * (z 0 + z 1 + z 2) = t2E1z x y 1)
    (hV2 : t2Den x y 1 * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) = t2E2z x y 1)
    (hV3 : t2Den x y 1 * (z 0 * z 1 * z 2) = t2E3z x y 1)
    (h01 : z 0 ≠ z 1) (h02 : z 0 ≠ z 2) (h12 : z 1 ≠ z 2)
    (hY : ∀ k : Fin 3, t2YRel x y 1 (y' k) (z k) = 0)
    (hQy : ∀ k : Fin 3, qfDy 1 (y' k) (z k) ≠ 0) :
    ∀ i : Fin 3,
      ∑ k : Fin 3, omegaPullbackCoeff x y (y' k) (z k) i =
        ∑ j : Fin 3, (T2diffMatInt i j : F) * ![x, y, 1] j := by
  set d := t2Den x y 1; set p3 := t2P3 x y 1
  let ctx := Q3.mkCtx (ringOps F) y
  have hC : ∀ k : Fin 3, t2Cubic x y 1 (z k) = 0 := fun k => by
    simp only [t2Cubic, ← hV1, ← hV2, ← hV3]; fin_cases k <;> dsimp <;> ring
  have hFz : t2CubicDz x y 1 (z 0) = d * (z 0 - z 1) * (z 0 - z 2) ∧
             t2CubicDz x y 1 (z 1) = d * (z 1 - z 0) * (z 1 - z 2) ∧
             t2CubicDz x y 1 (z 2) = d * (z 2 - z 0) * (z 2 - z 1) := by
    simp only [t2CubicDz, ← hV1, ← hV2, d]; exact ⟨by ring, by ring, by ring⟩
  -- Unpack qyInvTuple evaluations
  rcases hinv_eq : qyInvTuple (ringOps F) ctx with ⟨⟨v0, v1, v2⟩, detQ⟩
  let V0 := Q3.eval v0 x; let V1 := Q3.eval v1 x; let V2 := Q3.eval v2 x; let D := Q3.eval detQ x
  let qyR := ZPoly.premHorner (ringOps F) ctx (qyAtQZ (ringOps F) ctx)
  let F0 := Q3.eval qyR.1 x; let F1 := Q3.eval qyR.2.1 x; let F2 := Q3.eval qyR.2.2 x
  have hqyR_ev : ∀ k : Fin 3, F0 + F1 * z k + F2 * (z k) ^ 2 = d ^ 2 * p3 ^ 2 * qfDy 1 (y' k) (z k) := fun k => by
    have h := ZPoly.eval_premHorner hQ (hC k) (qyAtQZ (ringOps F) ctx)
    rw [len_qyAtQZ y, eval_qyAtQZ hQ (hY k)] at h
    exact h.trans (by ring)
  have hqy_unpack : V0 = (d * (d * F0 - F2 * t2E2z x y 1)) * (d * (d * F0 - F2 * t2E2z x y 1) + (d * F1 + F2 * t2E1z x y 1) * t2E1z x y 1) -
      (d * (F2 * t2E3z x y 1) - (d * F1 + F2 * t2E1z x y 1) * t2E2z x y 1) * (d * (d * F1 + F2 * t2E1z x y 1)) ∧
      V1 = -((d ^ 2 * F1) * (d * (d * F0 - F2 * t2E2z x y 1) + (d * F1 + F2 * t2E1z x y 1) * t2E1z x y 1) -
        (d * (F2 * t2E3z x y 1) - (d * F1 + F2 * t2E1z x y 1) * t2E2z x y 1) * (d ^ 2 * F2)) ∧
      V2 = (d ^ 2 * F1) * (d * (d * F1 + F2 * t2E1z x y 1)) - (d * (d * F0 - F2 * t2E2z x y 1)) * (d ^ 2 * F2) ∧
      D = (d ^ 2 * F0) * V0 + (d * (F2 * t2E3z x y 1)) * V1 + ((d * F1 + F2 * t2E1z x y 1) * t2E3z x y 1) * V2 := by
    dsimp only [qyInvTuple] at hinv_eq
    simp only [bindQ3_ring, bindTriple_ring, Prod.mk.injEq] at hinv_eq
    rcases hinv_eq with ⟨⟨hv0, hv1, hv2⟩, hdet_eq⟩
    have hV0 : V0 = (d * (d * F0 - F2 * t2E2z x y 1)) * (d * (d * F0 - F2 * t2E2z x y 1) + (d * F1 + F2 * t2E1z x y 1) * t2E1z x y 1) -
        (d * (F2 * t2E3z x y 1) - (d * F1 + F2 * t2E1z x y 1) * t2E2z x y 1) * (d * (d * F1 + F2 * t2E1z x y 1)) := by
      dsimp only [V0, F0, F1, F2, qyR, d]; rw [← hv0]; dsimp only [ctx]
      simp only [qDet2, mulZScale, Q3.eval_qAdd, Q3.eval_qSub, Q3.eval_qMul hQ,
        eval_t2DenQ hQ, eval_t2E1zQ hQ, eval_t2E2zQ hQ, eval_t2E3zQ hQ]
    have hV1_ : V1 = -((d ^ 2 * F1) * (d * (d * F0 - F2 * t2E2z x y 1) + (d * F1 + F2 * t2E1z x y 1) * t2E1z x y 1) -
        (d * (F2 * t2E3z x y 1) - (d * F1 + F2 * t2E1z x y 1) * t2E2z x y 1) * (d ^ 2 * F2)) := by
      dsimp only [V1, F0, F1, F2, qyR, d]; rw [← hv1]; dsimp only [ctx]
      simp only [qDet2, mulZScale, Q3.eval_qAdd, Q3.eval_qSub, Q3.eval_qNeg, Q3.eval_qMul hQ,
        eval_t2DenQ hQ, eval_t2E1zQ hQ, eval_t2E2zQ hQ, eval_t2E3zQ hQ]; ring
    have hV2_ : V2 = (d ^ 2 * F1) * (d * (d * F1 + F2 * t2E1z x y 1)) - (d * (d * F0 - F2 * t2E2z x y 1)) * (d ^ 2 * F2) := by
      dsimp only [V2, F0, F1, F2, qyR, d]; rw [← hv2]; dsimp only [ctx]
      simp only [qDet2, mulZScale, Q3.eval_qAdd, Q3.eval_qSub, Q3.eval_qMul hQ,
        eval_t2DenQ hQ, eval_t2E1zQ hQ, eval_t2E2zQ hQ]; ring
    have hD_ : D = (d ^ 2 * F0) * V0 + (d * (F2 * t2E3z x y 1)) * V1 + ((d * F1 + F2 * t2E1z x y 1) * t2E3z x y 1) * V2 := by
      dsimp only [D, V0, V1, V2, F0, F1, F2, qyR, d]; rw [← hdet_eq, hv0, hv1, hv2]; dsimp only [ctx]
      simp only [mulZScale, Q3.eval_qAdd, Q3.eval_qMul hQ,
        eval_t2DenQ hQ, eval_t2E1zQ hQ, eval_t2E3zQ hQ]; ring
    exact ⟨hV0, hV1_, hV2_, hD_⟩
  have hD_val : D = d ^ 12 * p3 ^ 6 * (qfDy 1 (y' 0) (z 0) * qfDy 1 (y' 1) (z 1) * qfDy 1 (y' 2) (z 2)) := by
    have hdet := det_mulMat_cubic d (z 0) (z 1) (z 2) F0 F1 F2
    rw [hV1, hV2, hV3, hqyR_ev 0, hqyR_ev 1, hqyR_ev 2] at hdet
    rw [hqy_unpack.2.2.2, hqy_unpack.1, hqy_unpack.2.1, hqy_unpack.2.2.1]; linear_combination hdet
  have hD_ne : D ≠ 0 := by
    rw [hD_val]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 12 hden) (pow_ne_zero 6 hp3))
      (mul_ne_zero (mul_ne_zero (hQy 0) (hQy 1)) (hQy 2))
  have hcram : ∀ k : Fin 3, d ^ 4 * p3 ^ 2 * qfDy 1 (y' k) (z k) * (V0 + V1 * z k + V2 * (z k) ^ 2) = D := fun k => by
    have hc := cramer_mulMat_cubic (f0 := F0) (f1 := F1) (f2 := F2) (hC k)
    rw [hqyR_ev k] at hc
    rw [hqy_unpack.2.2.2, hqy_unpack.1, hqy_unpack.2.1, hqy_unpack.2.2.1]
    linear_combination hc
  -- Extract the 3 zero components from diffTraceAll_eq_zero!
  have htr := diffTraceAll_eq_zero y
  dsimp only [diffTraceAll] at htr
  simp only [bindCtx_ring, bindQ3_ring, bindList_ring, bindTriple_ring] at htr
  change (match qyInvTuple (ringOps F) ctx with | ((v0, v1, v2), det) => _) = _ at htr
  rw [hinv_eq] at htr; dsimp only at htr; simp only [Prod.mk.injEq] at htr
  let nd := ZPoly.premHorner (ringOps F) ctx (numDZ (ringOps F) ctx)
  let ndL := [nd.1, nd.2.1, nd.2.2]; let invL := [v0, v1, v2]
  have hnd_ev : ∀ k : Fin 3, ZPoly.evalLo x (z k) ndL = d * t2NumDZ x y 1 (z k) := fun k => by
    have h := ZPoly.eval_premHorner hQ (hC k) (numDZ (ringOps F) ctx)
    rw [len_numDZ y, eval_numDZ hQ] at h
    simp only [ndL, ZPoly.evalLo, nd, ctx]; linear_combination h
  have hinv_ev : ∀ k : Fin 3, ZPoly.evalLo x (z k) invL = V0 + V1 * z k + V2 * (z k) ^ 2 := fun k => by
    simp only [invL, ZPoly.evalLo, V0, V1, V2]; ring
  have hinv_div : ∀ k : Fin 3, V0 + V1 * z k + V2 * (z k) ^ 2 = D / (d ^ 4 * p3 ^ 2 * qfDy 1 (y' k) (z k)) := fun k =>
    eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hden) (pow_ne_zero 2 hp3)) (hQy k))
      (by rw [mul_comm]; exact hcram k)
  have hfz_ne : ∀ k : Fin 3, t2CubicDz x y 1 (z k) ≠ 0 := fun k => by
    fin_cases k <;> dsimp
    · rw [hFz.1]; exact mul_ne_zero (mul_ne_zero hden (sub_ne_zero.mpr h01)) (sub_ne_zero.mpr h02)
    · rw [hFz.2.1]; exact mul_ne_zero (mul_ne_zero hden (sub_ne_zero.mpr h01.symm)) (sub_ne_zero.mpr h12)
    · rw [hFz.2.2]; exact mul_ne_zero (mul_ne_zero hden (sub_ne_zero.mpr h02.symm)) (sub_ne_zero.mpr h12.symm)
  -- Helper: Euler sum for any quadratic remainder pr of length-5 list m
  have heul := fun (a0 a1 a2 : F) => euler_cubic_trace (a0 := a0) (a1 := a1) (a2 := a2) hden h01 h02 h12
  intro i; fin_cases i
  · -- i = 0 (ω₀): target = -1
    let pr0 := ZPoly.premHorner (ringOps F) ctx (ZPoly.loMul (ringOps F) ctx (ZPoly.loScale (ringOps F) ctx (t2P3Q (ringOps F) ctx) ndL) invL)
    have hr0 : p3 * Q3.eval pr0.2.2 x = D := by
      have h0 := congrArg (fun a => Q3.eval a x) htr.1
      simp only [Q3.eval_zero, Q3.eval_qAdd, Q3.eval_qNeg, Q3.eval_qMul hQ, eval_t2P3Q hQ] at h0
      exact sub_eq_zero.mp (by linear_combination h0)
    have hpr0_ev : ∀ k : Fin 3, Q3.eval pr0.1 x + Q3.eval pr0.2.1 x * z k + Q3.eval pr0.2.2 x * (z k) ^ 2 =
        d ^ 3 * p3 * t2NumDZ x y 1 (z k) * (V0 + V1 * z k + V2 * (z k) ^ 2) := fun k => by
      have h := ZPoly.eval_premHorner hQ (hC k) (ZPoly.loMul (ringOps F) ctx (ZPoly.loScale (ringOps F) ctx (t2P3Q (ringOps F) ctx) ndL) invL)
      have hl : (ZPoly.loMul (ringOps F) ctx (ZPoly.loScale (ringOps F) ctx (t2P3Q (ringOps F) ctx) ndL) invL).length = 5 := by
        simp only [ndL, invL, ZPoly.loScale, List.map]; exact len_loMul_3_3 ctx _ _ _ _ _ _
      rw [hl, ZPoly.evalLo_mul hQ, ZPoly.evalLo_scale hQ, eval_t2P3Q hQ, hnd_ev k, hinv_ev k] at h
      linear_combination h
    have hsum := heul (Q3.eval pr0.1 x) (Q3.eval pr0.2.1 x) (Q3.eval pr0.2.2 x)
    rw [hpr0_ev 0, hpr0_ev 1, hpr0_ev 2, ← hFz.1, ← hFz.2.1, ← hFz.2.2,
      hinv_div 0, hinv_div 1, hinv_div 2] at hsum
    have hsimp : ∀ k : Fin 3,
        d ^ 3 * p3 * t2NumDZ x y 1 (z k) * (D / (d ^ 4 * p3 ^ 2 * qfDy 1 (y' k) (z k))) / t2CubicDz x y 1 (z k) =
        -(D / (d * p3)) * omegaPullbackCoeff x y (y' k) (z k) 0 := fun k => by
      have hfz := hfz_ne k
      simp only [omegaPullbackCoeff, Matrix.cons_val_zero]; field_simp [hden, hp3, hQy k, hfz]
    rw [hsimp 0, hsimp 1, hsimp 2] at hsum
    simp only [Fin.sum_univ_three, T2diffMatInt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : Q3.eval pr0.2.2 x / d = D / (d * p3) := by
      calc Q3.eval pr0.2.2 x / d = (p3 * Q3.eval pr0.2.2 x) / (d * p3) := by field_simp [hden, hp3]
        _ = D / (d * p3) := by rw [hr0]
    have hsc : -(D / (d * p3)) * (omegaPullbackCoeff x y (y' 0) (z 0) 0 +
        omegaPullbackCoeff x y (y' 1) (z 1) 0 + omegaPullbackCoeff x y (y' 2) (z 2) 0) = -(D / (d * p3)) * (-1) := by
      linear_combination hsum + h1
    have hne : -(D / (d * p3)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hD_ne (mul_ne_zero hden hp3))
    exact (mul_left_cancel₀ hne hsc).trans (by norm_num)
  · -- i = 1 (ω₁): target = x - 2*y - 1
    let m1a := ZPoly.loMul (ringOps F) ctx (yNumZ (ringOps F) ctx) ndL
    let t1 := ZPoly.premHorner (ringOps F) ctx m1a
    let pr1 := ZPoly.premHorner (ringOps F) ctx (ZPoly.loMul (ringOps F) ctx [t1.1, t1.2.1, t1.2.2] invL)
    have hr1 : p3 * Q3.eval pr1.2.2 x = -(d ^ 2 * D * (x - 2 * y - 1)) := by
      have h1 := congrArg (fun a => Q3.eval a x) htr.2.1
      simp only [Q3.eval_zero, Q3.eval_qAdd, Q3.eval_qSub, Q3.eval_qScale, Q3.eval_qMul hQ,
        eval_t2P3Q hQ, eval_t2DenQ hQ, Q3.eval_varX, Q3.eval_varY, Q3.eval_one] at h1
      linear_combination h1
    have hy_eq : ∀ k : Fin 3, -(t2P0 x y 1 + t2P1 x y 1 * z k + t2P2 x y 1 * (z k) ^ 2) = p3 * y' k := fun k => by
      have hk := hY k; simp only [t2YRel] at hk; linear_combination -hk
    have ht1_ev : ∀ k : Fin 3, ZPoly.evalLo x (z k) [t1.1, t1.2.1, t1.2.2] = d ^ 3 * p3 * y' k * t2NumDZ x y 1 (z k) := fun k => by
      have h := ZPoly.eval_premHorner hQ (hC k) m1a
      have hl : m1a.length = 5 := by simp only [m1a, yNumZ, ndL]; exact len_loMul_3_3 ctx _ _ _ _ _ _
      rw [hl, ZPoly.evalLo_mul hQ, eval_yNumZ hQ, hy_eq k, hnd_ev k] at h
      simp only [ZPoly.evalLo, t1]; linear_combination h
    have hpr1_ev : ∀ k : Fin 3, Q3.eval pr1.1 x + Q3.eval pr1.2.1 x * z k + Q3.eval pr1.2.2 x * (z k) ^ 2 =
        d ^ 5 * p3 * y' k * t2NumDZ x y 1 (z k) * (V0 + V1 * z k + V2 * (z k) ^ 2) := fun k => by
      have h := ZPoly.eval_premHorner hQ (hC k) (ZPoly.loMul (ringOps F) ctx [t1.1, t1.2.1, t1.2.2] invL)
      have hl : (ZPoly.loMul (ringOps F) ctx [t1.1, t1.2.1, t1.2.2] invL).length = 5 := len_loMul_3_3 ctx _ _ _ _ _ _
      rw [hl, ZPoly.evalLo_mul hQ, ht1_ev k, hinv_ev k] at h; linear_combination h
    have hsum := heul (Q3.eval pr1.1 x) (Q3.eval pr1.2.1 x) (Q3.eval pr1.2.2 x)
    rw [hpr1_ev 0, hpr1_ev 1, hpr1_ev 2, ← hFz.1, ← hFz.2.1, ← hFz.2.2,
      hinv_div 0, hinv_div 1, hinv_div 2] at hsum
    have hsimp : ∀ k : Fin 3,
        d ^ 5 * p3 * y' k * t2NumDZ x y 1 (z k) * (D / (d ^ 4 * p3 ^ 2 * qfDy 1 (y' k) (z k))) / t2CubicDz x y 1 (z k) =
        -(d * D / p3) * omegaPullbackCoeff x y (y' k) (z k) 1 := fun k => by
      have hfz := hfz_ne k
      simp only [omegaPullbackCoeff, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hden, hp3, hQy k, hfz]
    rw [hsimp 0, hsimp 1, hsimp 2] at hsum
    simp only [Fin.sum_univ_three, T2diffMatInt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : Q3.eval pr1.2.2 x / d = -(d * D / p3) * (x - 2 * y - 1) := by
      calc Q3.eval pr1.2.2 x / d = (p3 * Q3.eval pr1.2.2 x) / (d * p3) := by field_simp [hden, hp3]
        _ = -(d ^ 2 * D * (x - 2 * y - 1)) / (d * p3) := by rw [hr1]
        _ = -(d * D / p3) * (x - 2 * y - 1) := by field_simp [hden, hp3]
    have hsc : -(d * D / p3) * (omegaPullbackCoeff x y (y' 0) (z 0) 1 +
        omegaPullbackCoeff x y (y' 1) (z 1) 1 + omegaPullbackCoeff x y (y' 2) (z 2) 1) =
        -(d * D / p3) * (x - 2 * y - 1) := by
      linear_combination hsum + h1
    have hne : -(d * D / p3) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hden hD_ne) hp3)
    exact (mul_left_cancel₀ hne hsc).trans (by norm_num; ring)
  · -- i = 2 (ω₂): target = -y
    let m2a := ZPoly.loMul (ringOps F) ctx [Q3.zero (ringOps F), t2P3Q (ringOps F) ctx] ndL
    let t2 := ZPoly.premHorner (ringOps F) ctx m2a
    let pr2 := ZPoly.premHorner (ringOps F) ctx (ZPoly.loMul (ringOps F) ctx [t2.1, t2.2.1, t2.2.2] invL)
    have hr2 : p3 * Q3.eval pr2.2.2 x = d * D * y := by
      have h2 := congrArg (fun a => Q3.eval a x) htr.2.2
      simp only [Q3.eval_zero, Q3.eval_qAdd, Q3.eval_qNeg, Q3.eval_qMul hQ,
        eval_t2P3Q hQ, eval_t2DenQ hQ, Q3.eval_varY] at h2
      linear_combination h2
    have ht2_ev : ∀ k : Fin 3, ZPoly.evalLo x (z k) [t2.1, t2.2.1, t2.2.2] = d ^ 2 * p3 * z k * t2NumDZ x y 1 (z k) := fun k => by
      have h := ZPoly.eval_premHorner hQ (hC k) m2a
      have hl : m2a.length = 4 := by simp only [m2a, ndL]; exact len_loMul_2_3 ctx _ _ _ _ _
      rw [hl, ZPoly.evalLo_mul hQ, hnd_ev k] at h
      simp only [ZPoly.evalLo, Q3.eval_zero, eval_t2P3Q hQ, t2, ctx] at h ⊢; linear_combination h
    have hpr2_ev : ∀ k : Fin 3, Q3.eval pr2.1 x + Q3.eval pr2.2.1 x * z k + Q3.eval pr2.2.2 x * (z k) ^ 2 =
        d ^ 4 * p3 * z k * t2NumDZ x y 1 (z k) * (V0 + V1 * z k + V2 * (z k) ^ 2) := fun k => by
      have h := ZPoly.eval_premHorner hQ (hC k) (ZPoly.loMul (ringOps F) ctx [t2.1, t2.2.1, t2.2.2] invL)
      have hl : (ZPoly.loMul (ringOps F) ctx [t2.1, t2.2.1, t2.2.2] invL).length = 5 := len_loMul_3_3 ctx _ _ _ _ _ _
      rw [hl, ZPoly.evalLo_mul hQ, ht2_ev k, hinv_ev k] at h; linear_combination h
    have hsum := heul (Q3.eval pr2.1 x) (Q3.eval pr2.2.1 x) (Q3.eval pr2.2.2 x)
    rw [hpr2_ev 0, hpr2_ev 1, hpr2_ev 2, ← hFz.1, ← hFz.2.1, ← hFz.2.2,
      hinv_div 0, hinv_div 1, hinv_div 2] at hsum
    have hsimp : ∀ k : Fin 3,
        d ^ 4 * p3 * z k * t2NumDZ x y 1 (z k) * (D / (d ^ 4 * p3 ^ 2 * qfDy 1 (y' k) (z k))) / t2CubicDz x y 1 (z k) =
        -(D / p3) * omegaPullbackCoeff x y (y' k) (z k) 2 := fun k => by
      have hfz := hfz_ne k
      simp only [omegaPullbackCoeff, Matrix.cons_val]; field_simp [hden, hp3, hQy k, hfz]
    rw [hsimp 0, hsimp 1, hsimp 2] at hsum
    simp only [Fin.sum_univ_three, T2diffMatInt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : Q3.eval pr2.2.2 x / d = -(D / p3) * (-y) := by
      calc Q3.eval pr2.2.2 x / d = (p3 * Q3.eval pr2.2.2 x) / (d * p3) := by field_simp [hden, hp3]
        _ = (d * D * y) / (d * p3) := by rw [hr2]
        _ = -(D / p3) * (-y) := by field_simp [hden, hp3]
    have hsc : -(D / p3) * (omegaPullbackCoeff x y (y' 0) (z 0) 2 +
        omegaPullbackCoeff x y (y' 1) (z 1) 2 + omegaPullbackCoeff x y (y' 2) (z 2) 2) = -(D / p3) * (-y) := by
      linear_combination hsum + h1
    have hne : -(D / p3) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hD_ne hp3)
    exact (mul_left_cancel₀ hne hsc).trans (by norm_num)


end Stage2
end BdmtvSplitCartan13
