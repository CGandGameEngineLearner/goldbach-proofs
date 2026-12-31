import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCorresp

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 2: Exact Divisor, `T₂` Norm Constant, and Kummer Evaluations of `F₁ / σ(F₁)`

Constructs `F1_V6_K13, F1Conj_V6_K13 : V 6 Stage3.K13` and their function-field ratio
`F1_ratio_K13 : (QfFuncField Stage3.K13)ˣ`, and proves:
1. `divFuncRaw_F1_ratio : divFuncRaw F1_ratio_K13 = (7 : ℤ) • (cuspDiv1 Stage3.K13.ofOK - cuspDiv2 Stage3.K13.ofOK)`.
2. `seven_smul_cuspDiffPic0 : (7 : ℤ) • cuspDiffPic0 Stage3.K13.ofOK = 0`.
3. `t2Norm_F1_ratio`: `t2Norm Stage3.K13 F1_ratio_K13 * F1_ratio_K13 ^ 3` is the constant
   `(Stage3.K13.ofOK Stage3.OK13.eps13) ^ (-12 : ℤ) ∈ K13ˣ`.
4. `evalDiv_F1_ratio_D1`, `evalDiv_F1_ratio_D2`, `evalDiv_F1_ratio_D4`: exact `evalDiv` values
   matching `Stage3.phi7Div_D1`, `Stage3.phi7Div_D2`, `Stage3.phi7Div_D4`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical
open Stage3

/-! ## Section 1: Homogeneous Sextics `F1_V6_K13`, `F1Conj_V6_K13`, and `F1_ratio_K13` -/

/-- `a`-part of `Stage3.F1_sextic` as a homogeneous degree-6 vector in `V 6 R`. -/
def F1a_V6 {R : Type*} [CommRing R] : V 6 R :=
  (-84256810 : R) • monToV 6 0 0 6 + (372457151 : R) • monToV 6 0 1 5 +
  (-405348208 : R) • monToV 6 0 2 4 + (36886429 : R) • monToV 6 0 3 3 +
  (3085006 : R) • monToV 6 0 4 2 + (4077851 : R) • monToV 6 0 5 1 +
  (126438 : R) • monToV 6 0 6 0 + (-150600652 : R) • monToV 6 1 0 5 +
  (134779292 : R) • monToV 6 1 1 4 + (250579290 : R) • monToV 6 1 2 3 +
  (-200319394 : R) • monToV 6 1 3 2 + (84425303 : R) • monToV 6 1 4 1 +
  (7834211 : R) • monToV 6 1 5 0 + (192266708 : R) • monToV 6 2 0 4 +
  (-433375849 : R) • monToV 6 2 1 3 + (313115144 : R) • monToV 6 2 2 2 +
  (-115418936 : R) • monToV 6 2 3 1 + (-83883162 : R) • monToV 6 2 4 0 +
  (158154926 : R) • monToV 6 3 3 0 + (-118325242 : R) • monToV 6 4 2 0 +
  (43118775 : R) • monToV 6 5 1 0 + (-6150934 : R) • monToV 6 6 0 0

/-- `w`-part of `Stage3.F1_sextic` as a homogeneous degree-6 vector in `V 6 R`. -/
def F1b_V6 {R : Type*} [CommRing R] : V 6 R :=
  (52711983 : R) • monToV 6 0 0 6 + (-232682751 : R) • monToV 6 0 1 5 +
  (283149665 : R) • monToV 6 0 2 4 + (-79379649 : R) • monToV 6 0 3 3 +
  (1794787 : R) • monToV 6 0 4 2 + (3144290 : R) • monToV 6 0 5 1 +
  (97260 : R) • monToV 6 0 6 0 + (65350956 : R) • monToV 6 1 0 5 +
  (-29108362 : R) • monToV 6 1 1 4 + (-172821799 : R) • monToV 6 1 2 3 +
  (141132060 : R) • monToV 6 1 3 2 + (-50217023 : R) • monToV 6 1 4 1 +
  (5088693 : R) • monToV 6 1 5 0 + (-99974252 : R) • monToV 6 2 0 4 +
  (215760328 : R) • monToV 6 2 1 3 + (-150786698 : R) • monToV 6 2 2 2 +
  (49867016 : R) • monToV 6 2 3 1 + (17766265 : R) • monToV 6 2 4 0 +
  (-54501566 : R) • monToV 6 3 3 0 + (49151794 : R) • monToV 6 4 2 0 +
  (-20021654 : R) • monToV 6 5 1 0 + (3075467 : R) • monToV 6 6 0 0

private lemma mapV_F1a_V6 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    mapV 6 φ F1a_V6 = F1a_V6 := by
  simp only [F1a_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]

private lemma mapV_F1b_V6 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    mapV 6 φ F1b_V6 = F1b_V6 := by
  simp only [F1b_V6, mapV_add, mapV_smul, mapV_monToV, map_neg, map_ofNat]

private lemma evalV_F1a_V6 {R : Type*} [CommRing R] (x y z : R) (hQ : qfPoly x y z = 0) :
    evalV 6 F1a_V6 x y z = F1aPoly x y z := by
  simp only [F1a_V6, evalV_add, evalV_smul,
    evalV_monToV (by decide : 0 + 0 + 6 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 1 + 5 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 2 + 4 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 3 + 3 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 4 + 2 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 5 + 1 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 6 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 0 + 5 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 1 + 4 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 2 + 3 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 3 + 2 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 4 + 1 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 5 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 2 + 0 + 4 = 6) x y z hQ,
    evalV_monToV (by decide : 2 + 1 + 3 = 6) x y z hQ,
    evalV_monToV (by decide : 2 + 2 + 2 = 6) x y z hQ,
    evalV_monToV (by decide : 2 + 3 + 1 = 6) x y z hQ,
    evalV_monToV (by decide : 2 + 4 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 3 + 3 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 4 + 2 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 5 + 1 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 6 + 0 + 0 = 6) x y z hQ]
  unfold F1aPoly; ring

private lemma evalV_F1b_V6 {R : Type*} [CommRing R] (x y z : R) (hQ : qfPoly x y z = 0) :
    evalV 6 F1b_V6 x y z = F1bPoly x y z := by
  simp only [F1b_V6, evalV_add, evalV_smul,
    evalV_monToV (by decide : 0 + 0 + 6 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 1 + 5 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 2 + 4 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 3 + 3 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 4 + 2 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 5 + 1 = 6) x y z hQ,
    evalV_monToV (by decide : 0 + 6 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 0 + 5 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 1 + 4 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 2 + 3 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 3 + 2 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 4 + 1 = 6) x y z hQ,
    evalV_monToV (by decide : 1 + 5 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 2 + 0 + 4 = 6) x y z hQ,
    evalV_monToV (by decide : 2 + 1 + 3 = 6) x y z hQ,
    evalV_monToV (by decide : 2 + 2 + 2 = 6) x y z hQ,
    evalV_monToV (by decide : 2 + 3 + 1 = 6) x y z hQ,
    evalV_monToV (by decide : 2 + 4 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 3 + 3 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 4 + 2 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 5 + 1 + 0 = 6) x y z hQ,
    evalV_monToV (by decide : 6 + 0 + 0 = 6) x y z hQ]
  unfold F1bPoly; ring

/-- The sextic `F₁` and its Galois conjugate `σ(F₁)` as elements of `V 6 K13`. -/
def F1_V6_K13 : V 6 K13 :=
  F1a_V6 + K13.ofOK OK13.w • F1b_V6

def F1Conj_V6_K13 : V 6 K13 :=
  F1a_V6 + (1 - K13.ofOK OK13.w) • F1b_V6

theorem mapV_sigma_F1_V6 :
    mapV 6 K13.sigma.toRingHom F1_V6_K13 = F1Conj_V6_K13 := by
  simp only [F1_V6_K13, F1Conj_V6_K13, mapV_add, mapV_smul, mapV_F1a_V6, mapV_F1b_V6,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, K13.sigma_ofOK, OK13.conj_w, map_sub, map_one]

theorem evalV_mapV_F1_V6 {L : Type*} [CommRing L] (φ : K13 →+* L)
    (x y z : L) (hQ : qfPoly x y z = 0) :
    evalV 6 (mapV 6 φ F1_V6_K13) x y z = F1Eval φ x y z := by
  simp only [F1_V6_K13, mapV_add, mapV_smul, mapV_F1a_V6, mapV_F1b_V6,
    evalV_add, evalV_smul, evalV_F1a_V6 x y z hQ, evalV_F1b_V6 x y z hQ, F1Eval]

theorem evalV_mapV_F1Conj_V6 {L : Type*} [CommRing L] (φ : K13 →+* L)
    (x y z : L) (hQ : qfPoly x y z = 0) :
    evalV 6 (mapV 6 φ F1Conj_V6_K13) x y z = F1ConjEval φ x y z := by
  simp only [F1Conj_V6_K13, mapV_add, mapV_smul, mapV_F1a_V6, mapV_F1b_V6,
    evalV_add, evalV_smul, evalV_F1a_V6 x y z hQ, evalV_F1b_V6 x y z hQ, F1ConjEval,
    map_sub, map_one]

theorem evalV_F1_V6_K13 (x y z : K13) (hQ : qfPoly x y z = 0) :
    evalV 6 F1_V6_K13 x y z = F1Eval (RingHom.id K13) x y z := by
  have h := evalV_mapV_F1_V6 (RingHom.id K13) x y z hQ
  rwa [show mapV 6 (RingHom.id K13) F1_V6_K13 = F1_V6_K13 by funext m; rfl] at h

theorem evalV_F1Conj_V6_K13 (x y z : K13) (hQ : qfPoly x y z = 0) :
    evalV 6 F1Conj_V6_K13 x y z = F1ConjEval (RingHom.id K13) x y z := by
  have h := evalV_mapV_F1Conj_V6 (RingHom.id K13) x y z hQ
  rwa [show mapV 6 (RingHom.id K13) F1Conj_V6_K13 = F1Conj_V6_K13 by funext m; rfl] at h

theorem F1_V6_K13_ne_zero : F1_V6_K13 ≠ 0 := fun h0 => by
  have h := evalV_F1_V6_K13 1 0 0 (by unfold qfPoly; ring)
  rw [h0, evalV_zero] at h
  have h1 : F1Eval (RingHom.id K13) (K13.ofOK 1) (K13.ofOK 0) (K13.ofOK 0) = K13.ofOK (F1_sextic 1 0 0) :=
    F1Eval_OK13 1 0 0
  simp only [map_one, map_zero, F1_sextic_P0_val] at h1
  rw [h1] at h
  exact (by decide : (⟨-6150934, 3075467⟩ : OK13) ≠ 0) ((K13.ofOK_eq_zero_iff _).mp h.symm)

theorem F1Conj_V6_K13_ne_zero : F1Conj_V6_K13 ≠ 0 := fun h0 =>
  F1_V6_K13_ne_zero (by
    funext m
    have hm : K13.sigma (F1_V6_K13 m) = 0 := congrFun (mapV_sigma_F1_V6.trans h0) m
    exact K13.sigma.injective (hm.trans (map_zero _).symm))

/-- The Kummer descent function `F₁ / σ(F₁) ∈ (QfFuncField K13)ˣ`. -/
noncomputable def F1_ratio_K13 : (QfFuncField K13)ˣ :=
  toFuncFieldUnit 6 F1_V6_K13 F1_V6_K13_ne_zero /
    toFuncFieldUnit 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero

/-! ## Section 2: Computable Truncated Power Series in `CuspAlg` & Order-7 Vanishing at `C₁` -/

private def CuspSeries7 := Fin 7 → CuspAlg

private instance : DecidableEq CuspSeries7 := inferInstanceAs (DecidableEq (Fin 7 → CuspAlg))

private def sZero : CuspSeries7 := fun _ => 0
private def sConst (c : CuspAlg) : CuspSeries7 := ![c, 0, 0, 0, 0, 0, 0]
private def sAdd (a b : CuspSeries7) : CuspSeries7 := fun i => a i + b i
private def sSub (a b : CuspSeries7) : CuspSeries7 := fun i => a i - b i
private def sNeg (a : CuspSeries7) : CuspSeries7 := fun i => -a i
private def sScaleCA (c : CuspAlg) (a : CuspSeries7) : CuspSeries7 := fun i => c * a i
private def sScaleInt (n : ℤ) (a : CuspSeries7) : CuspSeries7 := fun i => (n : CuspAlg) * a i

private def sMul (a b : CuspSeries7) : CuspSeries7 :=
  fun k => ∑ i : Fin 7, ∑ j : Fin 7, if i.1 + j.1 = k.1 then a i * b j else 0

private def sPow (a : CuspSeries7) : ℕ → CuspSeries7
  | 0 => sConst 1
  | n + 1 => sMul (sPow a n) a

private def qfPolyS7 (x y z : CuspSeries7) : CuspSeries7 :=
  let x2 := sMul x x; let x3 := sMul x2 x
  let y2 := sMul y y; let y3 := sMul y2 y
  let z2 := sMul z z; let z3 := sMul z2 z; let z4 := sMul z3 z
  sAdd (sAdd (sAdd (sAdd (sAdd (sSub (sSub (sMul x3 z) (sMul x2 y2))
    (sScaleInt 3 (sMul x2 z2))) (sMul x y3)) (sScaleInt 2 (sMul x (sMul y z2))))
    (sMul x z3)) (sMul y2 z2)) (sSub z4 (sScaleInt 3 (sMul y z3)))

private def F1aS7 (x y z : CuspSeries7) : CuspSeries7 :=
  let x2 := sMul x x; let x3 := sMul x2 x; let x4 := sMul x3 x; let x5 := sMul x4 x; let x6 := sMul x5 x
  let y2 := sMul y y; let y3 := sMul y2 y; let y4 := sMul y3 y; let y5 := sMul y4 y; let y6 := sMul y5 y
  let z2 := sMul z z; let z3 := sMul z2 z; let z4 := sMul z3 z; let z5 := sMul z4 z; let z6 := sMul z5 z
  let t1 := sAdd (sAdd (sAdd (sScaleInt (-84256810) z6) (sScaleInt 372457151 (sMul y z5)))
    (sAdd (sScaleInt (-405348208) (sMul y2 z4)) (sScaleInt 36886429 (sMul y3 z3))))
    (sAdd (sAdd (sScaleInt 3085006 (sMul y4 z2)) (sScaleInt 4077851 (sMul y5 z)))
      (sScaleInt 126438 y6))
  let t2 := sAdd (sAdd (sAdd (sScaleInt (-150600652) (sMul x z5)) (sScaleInt 134779292 (sMul x (sMul y z4))))
    (sAdd (sScaleInt 250579290 (sMul x (sMul y2 z3))) (sScaleInt (-200319394) (sMul x (sMul y3 z2)))))
    (sAdd (sScaleInt 84425303 (sMul x (sMul y4 z))) (sScaleInt 7834211 (sMul x y5)))
  let t3 := sAdd (sAdd (sAdd (sScaleInt 192266708 (sMul x2 z4)) (sScaleInt (-433375849) (sMul x2 (sMul y z3))))
    (sAdd (sScaleInt 313115144 (sMul x2 (sMul y2 z2))) (sScaleInt (-115418936) (sMul x2 (sMul y3 z)))))
    (sAdd (sAdd (sScaleInt (-83883162) (sMul x2 y4)) (sScaleInt 158154926 (sMul x3 y3)))
      (sAdd (sScaleInt (-118325242) (sMul x4 y2)) (sAdd (sScaleInt 43118775 (sMul x5 y)) (sScaleInt (-6150934) x6))))
  sAdd (sAdd t1 t2) t3

private def F1bS7 (x y z : CuspSeries7) : CuspSeries7 :=
  let x2 := sMul x x; let x3 := sMul x2 x; let x4 := sMul x3 x; let x5 := sMul x4 x; let x6 := sMul x5 x
  let y2 := sMul y y; let y3 := sMul y2 y; let y4 := sMul y3 y; let y5 := sMul y4 y; let y6 := sMul y5 y
  let z2 := sMul z z; let z3 := sMul z2 z; let z4 := sMul z3 z; let z5 := sMul z4 z; let z6 := sMul z5 z
  let t1 := sAdd (sAdd (sAdd (sScaleInt 52711983 z6) (sScaleInt (-232682751) (sMul y z5)))
    (sAdd (sScaleInt 283149665 (sMul y2 z4)) (sScaleInt (-79379649) (sMul y3 z3))))
    (sAdd (sAdd (sScaleInt 1794787 (sMul y4 z2)) (sScaleInt 3144290 (sMul y5 z)))
      (sScaleInt 97260 y6))
  let t2 := sAdd (sAdd (sAdd (sScaleInt 65350956 (sMul x z5)) (sScaleInt (-29108362) (sMul x (sMul y z4))))
    (sAdd (sScaleInt (-172821799) (sMul x (sMul y2 z3))) (sScaleInt 141132060 (sMul x (sMul y3 z2)))))
    (sAdd (sScaleInt (-50217023) (sMul x (sMul y4 z))) (sScaleInt 5088693 (sMul x y5)))
  let t3 := sAdd (sAdd (sAdd (sScaleInt (-99974252) (sMul x2 z4)) (sScaleInt 215760328 (sMul x2 (sMul y z3))))
    (sAdd (sScaleInt (-150786698) (sMul x2 (sMul y2 z2))) (sScaleInt 49867016 (sMul x2 (sMul y3 z)))))
    (sAdd (sAdd (sScaleInt 17766265 (sMul x2 y4)) (sScaleInt (-54501566) (sMul x3 y3)))
      (sAdd (sScaleInt 49151794 (sMul x4 y2)) (sAdd (sScaleInt (-20021654) (sMul x5 y)) (sScaleInt 3075467 x6))))
  sAdd (sAdd t1 t2) t3

private def F1S7 (x y z : CuspSeries7) : CuspSeries7 :=
  sAdd (F1aS7 x y z) (sScaleCA (CuspAlg.ofOK OK13.w) (F1bS7 x y z))

private def y0_13_CA : CuspAlg := ⟨⟨273, -117⟩, ⟨-58, 25⟩, ⟨-46, 20⟩⟩
private def z0_13_CA : CuspAlg := ⟨⟨-52, 26⟩, ⟨17, -8⟩, ⟨7, -3⟩⟩
private def cuspYNumCA' : CuspAlg := ⟨⟨156, -65⟩, ⟨-25, 11⟩, ⟨-23, 10⟩⟩

private def cuspSX : CuspSeries7 := sConst 169
private def cuspSZ : CuspSeries7 := ![13 * z0_13_CA, 169, 0, 0, 0, 0, 0]
private def cuspSY : CuspSeries7 :=
  ![⟨⟨3549, -1521⟩, ⟨-754, 325⟩, ⟨-598, 260⟩⟩,
    ⟨⟨676, -676⟩, ⟨-390, 104⟩, ⟨-195, 91⟩⟩,
    ⟨⟨-16224, -338⟩, ⟨182, -1040⟩, ⟨1391, -507⟩⟩,
    ⟨⟨-639327, -91091⟩, ⟨-6552, -45032⟩, ⟨47541, -15795⟩⟩,
    ⟨⟨-31246241, -7815236⟩, ⟨-963560, -2358044⟩, ⟨1994148, -584740⟩⟩,
    ⟨⟨-1778014979, -641103632⟩, ⟨-92401842, -143363142⟩, ⟨94244023, -22340051⟩⟩,
    ⟨⟨-111567986023, -51081167579⟩, ⟨-7874384037, -9503293280⟩, ⟨4851023615, -797606919⟩⟩]

private def pE0_z0_CA : CuspAlg :=
  121916471325386370 * z0_13_CA ^ 3 - 3950999706420908813 * (13 * z0_13_CA ^ 2) +
  7082593119012560110 * (169 * z0_13_CA) - CuspAlg.ofOK 2069074652886273017 * 2197

private def pE0InvCA : CuspAlg :=
  ⟨⟨-891079727983130923114504965383127040714511422808367623974971629308596773374020144828281819416,
     4335795604378545935122940276114487504155264677027757752530940945249358704938773648730334694598⟩,
   ⟨679886588415250034036415317812958016016725882742984064069454032313402956330601558797187455238,
    37480997641966300049563716130019741554452182957205532005154447762135556972591428576812314917⟩,
   ⟨512516688431442120198002079669740532925143334155212878241477127248093264289643984011072024286,
    -256625792227295022044570422291974879487533830033363309167514516257314506715705406501644679352⟩⟩

/-- All exact algebraic and order-7 series certificates in `CuspAlg`, checked by kernel reduction. -/
private theorem cusp_F1_certs_CA :
    y0_13_CA * cuspXrCA = 13 * cuspYrCA ∧
    z0_13_CA * cuspXrCA = 13 * cuspZrCA ∧
    cuspXrCA * (⟨⟨-1352, 663⟩, ⟨359, -146⟩, ⟨251, -110⟩⟩ : CuspAlg) = 169 ∧
    cuspZrCA * (⟨⟨1053, -273⟩, ⟨-7, 27⟩, ⟨-100, 41⟩⟩ : CuspAlg) = 169 ∧
    (⟨⟨-2262, 975⟩, ⟨325, -143⟩, ⟨332, -144⟩⟩ : CuspAlg) *
      (3 * CuspAlg.varT ^ 2 + 2 * CuspAlg.ofOK ⟨-5, -3⟩ * CuspAlg.varT + CuspAlg.ofOK ⟨-26, -13⟩) = 2197 ∧
    (⟨⟨1508, -1326⟩, ⟨-273, 39⟩, ⟨-263, 123⟩⟩ : CuspAlg) * qfDy 13 y0_13_CA z0_13_CA = 371293 ∧
    CuspAlg.ofOK ⟨33, 25⟩ * y0_13_CA + CuspAlg.ofOK ⟨-18, -16⟩ * z0_13_CA + CuspAlg.ofOK ⟨78, 13⟩ =
      39 * CuspAlg.varT ∧
    cuspYNumCA' * cuspZrCA = 13 * cuspYrCA ∧
    (cuspYNumCA' ^ 3 + 13 * CuspAlg.ofOK ⟨0, -1⟩ * cuspYNumCA' ^ 2 +
      169 * CuspAlg.ofOK ⟨-10, 5⟩ * cuspYNumCA' + 2197 * CuspAlg.ofOK ⟨2, -1⟩ = 0) ∧
    ((CuspAlg.ofOK ⟨-5, -4⟩ * cuspYNumCA' ^ 2 + 13 * CuspAlg.ofOK ⟨10, 7⟩ * cuspYNumCA' +
      169 * CuspAlg.ofOK ⟨-3, -2⟩) * cuspZrCA = 169 * cuspXrCA) ∧
    pE0InvCA * pE0_z0_CA =
      4243107276634824966378322992605996918505952167395820766458245437883236652926974207940311264167152795387337509478477 ∧
    cuspSY 0 = 13 * y0_13_CA := by
  decide +kernel

private theorem cusp_qfPolyS7_eq_zero : qfPolyS7 cuspSX cuspSY cuspSZ = sZero := by
  decide +kernel

private theorem cusp_F1S7_eq_zero : F1S7 cuspSX cuspSY cuspSZ = sZero := by
  decide +kernel

/-- Evaluation of a truncated `CuspSeries7` in any commutative ring `R` along `ev : CuspAlg →+* R`. -/
private def evalS7 {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R) (s : CuspSeries7) : R :=
  ∑ i : Fin 7, ev (s i) * v ^ (i : ℕ)

/-- Congruence modulo `v ^ 7` in a commutative ring `R`. -/
private def Cong7 {R : Type*} [CommRing R] (v a b : R) : Prop :=
  ∃ r : R, a - b = v ^ 7 * r

private lemma Cong7.refl {R : Type*} [CommRing R] (v a : R) : Cong7 v a a :=
  ⟨0, by ring⟩

private lemma Cong7.trans {R : Type*} [CommRing R] {v a b c : R}
    (h1 : Cong7 v a b) (h2 : Cong7 v b c) : Cong7 v a c := by
  rcases h1 with ⟨r1, h1⟩; rcases h2 with ⟨r2, h2⟩
  exact ⟨r1 + r2, by linear_combination h1 + h2⟩

private lemma Cong7.add {R : Type*} [CommRing R] {v a1 b1 a2 b2 : R}
    (h1 : Cong7 v a1 b1) (h2 : Cong7 v a2 b2) : Cong7 v (a1 + a2) (b1 + b2) := by
  rcases h1 with ⟨r1, h1⟩; rcases h2 with ⟨r2, h2⟩
  exact ⟨r1 + r2, by linear_combination h1 + h2⟩

private lemma Cong7.sub {R : Type*} [CommRing R] {v a1 b1 a2 b2 : R}
    (h1 : Cong7 v a1 b1) (h2 : Cong7 v a2 b2) : Cong7 v (a1 - a2) (b1 - b2) := by
  rcases h1 with ⟨r1, h1⟩; rcases h2 with ⟨r2, h2⟩
  exact ⟨r1 - r2, by linear_combination h1 - h2⟩

private lemma Cong7.mul {R : Type*} [CommRing R] {v a1 b1 a2 b2 : R}
    (h1 : Cong7 v a1 b1) (h2 : Cong7 v a2 b2) : Cong7 v (a1 * a2) (b1 * b2) := by
  rcases h1 with ⟨r1, h1⟩; rcases h2 with ⟨r2, h2⟩
  exact ⟨r1 * a2 + b1 * r2, by linear_combination a2 * h1 + b1 * h2⟩

private lemma Cong7.scale {R : Type*} [CommRing R] {v a b : R} (c : R)
    (h : Cong7 v a b) : Cong7 v (c * a) (c * b) := by
  rcases h with ⟨r, h⟩; exact ⟨c * r, by linear_combination c * h⟩

private lemma evalS7_sZero {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R) :
    evalS7 ev v sZero = 0 := by
  simp [evalS7, sZero]

private lemma evalS7_sConst {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R) (c : CuspAlg) :
    evalS7 ev v (sConst c) = ev c := by
  simp [evalS7, sConst, Fin.sum_univ_succ]

private lemma evalS7_sAdd {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R) (a b : CuspSeries7) :
    evalS7 ev v (sAdd a b) = evalS7 ev v a + evalS7 ev v b := by
  simp only [evalS7, sAdd, map_add, add_mul, Finset.sum_add_distrib]

private lemma evalS7_sSub {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R) (a b : CuspSeries7) :
    evalS7 ev v (sSub a b) = evalS7 ev v a - evalS7 ev v b := by
  simp only [evalS7, sSub, map_sub, sub_mul, Finset.sum_sub_distrib]

private lemma evalS7_sScaleCA {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R) (c : CuspAlg) (a : CuspSeries7) :
    evalS7 ev v (sScaleCA c a) = ev c * evalS7 ev v a := by
  simp only [evalS7, sScaleCA, map_mul, Finset.mul_sum, mul_assoc]

private lemma evalS7_sScaleInt {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R) (n : ℤ) (a : CuspSeries7) :
    evalS7 ev v (sScaleInt n a) = (n : R) * evalS7 ev v a := by
  simp only [evalS7, sScaleInt, map_mul, map_intCast, Finset.mul_sum, mul_assoc]

private lemma evalS7_cons2 {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R) (c0 c1 : CuspAlg) :
    evalS7 ev v ![c0, c1, 0, 0, 0, 0, 0] = ev c0 + ev c1 * v := by
  simp [evalS7, Fin.sum_univ_succ]

private lemma evalS7_sMul {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R) (a b : CuspSeries7) :
    Cong7 v (evalS7 ev v a * evalS7 ev v b) (evalS7 ev v (sMul a b)) := by
  have hprod : evalS7 ev v a * evalS7 ev v b =
      ∑ i : Fin 7, ∑ j : Fin 7, ev (a i) * ev (b j) * v ^ (i.1 + j.1) := by
    rw [evalS7, evalS7, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  have hlow : evalS7 ev v (sMul a b) =
      ∑ i : Fin 7, ∑ j : Fin 7, if i.1 + j.1 < 7 then ev (a i) * ev (b j) * v ^ (i.1 + j.1) else 0 := by
    simp only [evalS7, sMul, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : i.1 + j.1 < 7
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.1 + j.1, hlt⟩]
      · simp
      · intro k _ hk
        have hne : i.1 + j.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : i.1 + j.1 ≠ k.1 := by omega
      simp [hne]
  refine ⟨∑ i : Fin 7, ∑ j : Fin 7, if 7 ≤ i.1 + j.1 then ev (a i) * ev (b j) * v ^ (i.1 + j.1 - 7) else 0, ?_⟩
  rw [hprod, hlow, Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.1 + j.1 < 7
  · have hge : ¬ 7 ≤ i.1 + j.1 := by omega
    simp [hlt, hge]
  · have hge : 7 ≤ i.1 + j.1 := by omega
    simp only [hlt, hge, ↓reduceIte, sub_zero]
    have hexp : 7 + (i.1 + j.1 - 7) = i.1 + j.1 := by omega
    calc ev (a i) * ev (b j) * v ^ (i.1 + j.1)
        = ev (a i) * ev (b j) * v ^ (7 + (i.1 + j.1 - 7)) := by rw [hexp]
      _ = v ^ 7 * (ev (a i) * ev (b j) * v ^ (i.1 + j.1 - 7)) := by rw [pow_add]; ring

private lemma Cong7_qfPolyS7 {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R)
    (x y z : CuspSeries7) :
    Cong7 v (qfPoly (evalS7 ev v x) (evalS7 ev v y) (evalS7 ev v z))
      (evalS7 ev v (qfPolyS7 x y z)) := by
  have hm := fun p q => evalS7_sMul ev v p q
  have hx2 : Cong7 v (evalS7 ev v x ^ 2) (evalS7 ev v (sMul x x)) := by rw [sq]; exact hm x x
  have hx3 : Cong7 v (evalS7 ev v x ^ 3) (evalS7 ev v (sMul (sMul x x) x)) := by
    rw [pow_succ]; exact (hx2.mul (Cong7.refl _ _)).trans (hm _ x)
  have hy2 : Cong7 v (evalS7 ev v y ^ 2) (evalS7 ev v (sMul y y)) := by rw [sq]; exact hm y y
  have hy3 : Cong7 v (evalS7 ev v y ^ 3) (evalS7 ev v (sMul (sMul y y) y)) := by
    rw [pow_succ]; exact (hy2.mul (Cong7.refl _ _)).trans (hm _ y)
  have hz2 : Cong7 v (evalS7 ev v z ^ 2) (evalS7 ev v (sMul z z)) := by rw [sq]; exact hm z z
  have hz3 : Cong7 v (evalS7 ev v z ^ 3) (evalS7 ev v (sMul (sMul z z) z)) := by
    rw [pow_succ]; exact (hz2.mul (Cong7.refl _ _)).trans (hm _ z)
  have hz4 : Cong7 v (evalS7 ev v z ^ 4) (evalS7 ev v (sMul (sMul (sMul z z) z) z)) := by
    rw [pow_succ]; exact (hz3.mul (Cong7.refl _ _)).trans (hm _ z)
  have hmc : ∀ {a b : R} {p q : CuspSeries7},
      Cong7 v a (evalS7 ev v p) → Cong7 v b (evalS7 ev v q) →
      Cong7 v (a * b) (evalS7 ev v (sMul p q)) := fun {a b p q} hp hq => (hp.mul hq).trans (hm p q)
  have hsc : ∀ (n : ℤ) {a : R} {p : CuspSeries7},
      Cong7 v a (evalS7 ev v p) → Cong7 v ((n : R) * a) (evalS7 ev v (sScaleInt n p)) := fun n {a p} h => by
    rw [evalS7_sScaleInt]; exact h.scale _
  dsimp only [qfPolyS7]
  simp only [evalS7_sAdd, evalS7_sSub]
  have hQ : qfPoly (evalS7 ev v x) (evalS7 ev v y) (evalS7 ev v z) =
      ((((evalS7 ev v x ^ 3 * evalS7 ev v z - evalS7 ev v x ^ 2 * evalS7 ev v y ^ 2) -
        ((3 : ℤ) : R) * (evalS7 ev v x ^ 2 * evalS7 ev v z ^ 2)) +
        evalS7 ev v x * evalS7 ev v y ^ 3) +
        ((2 : ℤ) : R) * (evalS7 ev v x * (evalS7 ev v y * evalS7 ev v z ^ 2)) +
        evalS7 ev v x * evalS7 ev v z ^ 3 +
        evalS7 ev v y ^ 2 * evalS7 ev v z ^ 2) +
      (evalS7 ev v z ^ 4 - ((3 : ℤ) : R) * (evalS7 ev v y * evalS7 ev v z ^ 3)) := by
    unfold qfPoly; push_cast; ring
  rw [hQ]
  refine ((((((hmc hx3 (Cong7.refl _ _)).sub (hmc hx2 hy2)).sub (hsc 3 (hmc hx2 hz2))).add
    (hmc (Cong7.refl _ _) hy3)).add (hsc 2 (hmc (Cong7.refl _ _) (hmc (Cong7.refl _ _) hz2)))).add
    (hmc (Cong7.refl _ _) hz3)).add (hmc hy2 hz2) |>.add
    (hz4.sub (hsc 3 (hmc (Cong7.refl _ _) hz3)))

private lemma Cong7_F1aS7 {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R)
    (x y z : CuspSeries7) :
    Cong7 v (F1aPoly (evalS7 ev v x) (evalS7 ev v y) (evalS7 ev v z))
      (evalS7 ev v (F1aS7 x y z)) := by
  have hm := fun p q => evalS7_sMul ev v p q
  have hmc : ∀ {a b : R} {p q : CuspSeries7},
      Cong7 v a (evalS7 ev v p) → Cong7 v b (evalS7 ev v q) →
      Cong7 v (a * b) (evalS7 ev v (sMul p q)) := fun {a b p q} hp hq => (hp.mul hq).trans (hm p q)
  have hsc : ∀ (n : ℤ) {a : R} {p : CuspSeries7},
      Cong7 v a (evalS7 ev v p) → Cong7 v ((n : R) * a) (evalS7 ev v (sScaleInt n p)) := fun n {a p} h => by
    rw [evalS7_sScaleInt]; exact h.scale _
  have hx1 := Cong7.refl v (evalS7 ev v x)
  have hx2 : Cong7 v (evalS7 ev v x ^ 2) (evalS7 ev v (sMul x x)) := by rw [sq]; exact hm x x
  have hx3 : Cong7 v (evalS7 ev v x ^ 3) (evalS7 ev v (sMul (sMul x x) x)) := by rw [pow_succ]; exact hmc hx2 hx1
  have hx4 : Cong7 v (evalS7 ev v x ^ 4) (evalS7 ev v (sMul (sMul (sMul x x) x) x)) := by rw [pow_succ]; exact hmc hx3 hx1
  have hx5 : Cong7 v (evalS7 ev v x ^ 5) (evalS7 ev v (sMul (sMul (sMul (sMul x x) x) x) x)) := by rw [pow_succ]; exact hmc hx4 hx1
  have hx6 : Cong7 v (evalS7 ev v x ^ 6) (evalS7 ev v (sMul (sMul (sMul (sMul (sMul x x) x) x) x) x)) := by rw [pow_succ]; exact hmc hx5 hx1
  have hy1 := Cong7.refl v (evalS7 ev v y)
  have hy2 : Cong7 v (evalS7 ev v y ^ 2) (evalS7 ev v (sMul y y)) := by rw [sq]; exact hm y y
  have hy3 : Cong7 v (evalS7 ev v y ^ 3) (evalS7 ev v (sMul (sMul y y) y)) := by rw [pow_succ]; exact hmc hy2 hy1
  have hy4 : Cong7 v (evalS7 ev v y ^ 4) (evalS7 ev v (sMul (sMul (sMul y y) y) y)) := by rw [pow_succ]; exact hmc hy3 hy1
  have hy5 : Cong7 v (evalS7 ev v y ^ 5) (evalS7 ev v (sMul (sMul (sMul (sMul y y) y) y) y)) := by rw [pow_succ]; exact hmc hy4 hy1
  have hy6 : Cong7 v (evalS7 ev v y ^ 6) (evalS7 ev v (sMul (sMul (sMul (sMul (sMul y y) y) y) y) y)) := by rw [pow_succ]; exact hmc hy5 hy1
  have hz1 := Cong7.refl v (evalS7 ev v z)
  have hz2 : Cong7 v (evalS7 ev v z ^ 2) (evalS7 ev v (sMul z z)) := by rw [sq]; exact hm z z
  have hz3 : Cong7 v (evalS7 ev v z ^ 3) (evalS7 ev v (sMul (sMul z z) z)) := by rw [pow_succ]; exact hmc hz2 hz1
  have hz4 : Cong7 v (evalS7 ev v z ^ 4) (evalS7 ev v (sMul (sMul (sMul z z) z) z)) := by rw [pow_succ]; exact hmc hz3 hz1
  have hz5 : Cong7 v (evalS7 ev v z ^ 5) (evalS7 ev v (sMul (sMul (sMul (sMul z z) z) z) z)) := by rw [pow_succ]; exact hmc hz4 hz1
  have hz6 : Cong7 v (evalS7 ev v z ^ 6) (evalS7 ev v (sMul (sMul (sMul (sMul (sMul z z) z) z) z) z)) := by rw [pow_succ]; exact hmc hz5 hz1
  dsimp only [F1aS7]
  simp only [evalS7_sAdd]
  set X := evalS7 ev v x; set Y := evalS7 ev v y; set Z := evalS7 ev v z
  have hEq : F1aPoly X Y Z =
      ((((((-84256810 : ℤ) : R) * Z ^ 6 + ((372457151 : ℤ) : R) * (Y * Z ^ 5)) +
         (((-405348208 : ℤ) : R) * (Y ^ 2 * Z ^ 4) + ((36886429 : ℤ) : R) * (Y ^ 3 * Z ^ 3))) +
        ((((3085006 : ℤ) : R) * (Y ^ 4 * Z ^ 2) + ((4077851 : ℤ) : R) * (Y ^ 5 * Z)) +
         ((126438 : ℤ) : R) * Y ^ 6)) +
       (((((-150600652 : ℤ) : R) * (X * Z ^ 5) + ((134779292 : ℤ) : R) * (X * (Y * Z ^ 4))) +
         (((250579290 : ℤ) : R) * (X * (Y ^ 2 * Z ^ 3)) + ((-200319394 : ℤ) : R) * (X * (Y ^ 3 * Z ^ 2)))) +
        (((84425303 : ℤ) : R) * (X * (Y ^ 4 * Z)) + ((7834211 : ℤ) : R) * (X * Y ^ 5)))) +
      (((((192266708 : ℤ) : R) * (X ^ 2 * Z ^ 4) + ((-433375849 : ℤ) : R) * (X ^ 2 * (Y * Z ^ 3))) +
        (((313115144 : ℤ) : R) * (X ^ 2 * (Y ^ 2 * Z ^ 2)) + ((-115418936 : ℤ) : R) * (X ^ 2 * (Y ^ 3 * Z)))) +
       ((((-83883162 : ℤ) : R) * (X ^ 2 * Y ^ 4) + ((158154926 : ℤ) : R) * (X ^ 3 * Y ^ 3)) +
        (((-118325242 : ℤ) : R) * (X ^ 4 * Y ^ 2) + (((43118775 : ℤ) : R) * (X ^ 5 * Y) + ((-6150934 : ℤ) : R) * X ^ 6)))) := by
    unfold F1aPoly; push_cast; ring
  rw [hEq]
  exact ((((hsc _ hz6).add (hsc _ (hmc hy1 hz5))).add ((hsc _ (hmc hy2 hz4)).add (hsc _ (hmc hy3 hz3)))).add
    (((hsc _ (hmc hy4 hz2)).add (hsc _ (hmc hy5 hz1))).add (hsc _ hy6))).add
    ((((hsc _ (hmc hx1 hz5)).add (hsc _ (hmc hx1 (hmc hy1 hz4)))).add
      ((hsc _ (hmc hx1 (hmc hy2 hz3))).add (hsc _ (hmc hx1 (hmc hy3 hz2))))).add
      ((hsc _ (hmc hx1 (hmc hy4 hz1))).add (hsc _ (hmc hx1 hy5)))) |>.add
    ((((hsc _ (hmc hx2 hz4)).add (hsc _ (hmc hx2 (hmc hy1 hz3)))).add
      ((hsc _ (hmc hx2 (hmc hy2 hz2))).add (hsc _ (hmc hx2 (hmc hy3 hz1))))).add
      (((hsc _ (hmc hx2 hy4)).add (hsc _ (hmc hx3 hy3))).add
        ((hsc _ (hmc hx4 hy2)).add ((hsc _ (hmc hx5 hy1)).add (hsc _ hx6)))))

private lemma Cong7_F1bS7 {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R)
    (x y z : CuspSeries7) :
    Cong7 v (F1bPoly (evalS7 ev v x) (evalS7 ev v y) (evalS7 ev v z))
      (evalS7 ev v (F1bS7 x y z)) := by
  have hm := fun p q => evalS7_sMul ev v p q
  have hmc : ∀ {a b : R} {p q : CuspSeries7},
      Cong7 v a (evalS7 ev v p) → Cong7 v b (evalS7 ev v q) →
      Cong7 v (a * b) (evalS7 ev v (sMul p q)) := fun {a b p q} hp hq => (hp.mul hq).trans (hm p q)
  have hsc : ∀ (n : ℤ) {a : R} {p : CuspSeries7},
      Cong7 v a (evalS7 ev v p) → Cong7 v ((n : R) * a) (evalS7 ev v (sScaleInt n p)) := fun n {a p} h => by
    rw [evalS7_sScaleInt]; exact h.scale _
  have hx1 := Cong7.refl v (evalS7 ev v x)
  have hx2 : Cong7 v (evalS7 ev v x ^ 2) (evalS7 ev v (sMul x x)) := by rw [sq]; exact hm x x
  have hx3 : Cong7 v (evalS7 ev v x ^ 3) (evalS7 ev v (sMul (sMul x x) x)) := by rw [pow_succ]; exact hmc hx2 hx1
  have hx4 : Cong7 v (evalS7 ev v x ^ 4) (evalS7 ev v (sMul (sMul (sMul x x) x) x)) := by rw [pow_succ]; exact hmc hx3 hx1
  have hx5 : Cong7 v (evalS7 ev v x ^ 5) (evalS7 ev v (sMul (sMul (sMul (sMul x x) x) x) x)) := by rw [pow_succ]; exact hmc hx4 hx1
  have hx6 : Cong7 v (evalS7 ev v x ^ 6) (evalS7 ev v (sMul (sMul (sMul (sMul (sMul x x) x) x) x) x)) := by rw [pow_succ]; exact hmc hx5 hx1
  have hy1 := Cong7.refl v (evalS7 ev v y)
  have hy2 : Cong7 v (evalS7 ev v y ^ 2) (evalS7 ev v (sMul y y)) := by rw [sq]; exact hm y y
  have hy3 : Cong7 v (evalS7 ev v y ^ 3) (evalS7 ev v (sMul (sMul y y) y)) := by rw [pow_succ]; exact hmc hy2 hy1
  have hy4 : Cong7 v (evalS7 ev v y ^ 4) (evalS7 ev v (sMul (sMul (sMul y y) y) y)) := by rw [pow_succ]; exact hmc hy3 hy1
  have hy5 : Cong7 v (evalS7 ev v y ^ 5) (evalS7 ev v (sMul (sMul (sMul (sMul y y) y) y) y)) := by rw [pow_succ]; exact hmc hy4 hy1
  have hy6 : Cong7 v (evalS7 ev v y ^ 6) (evalS7 ev v (sMul (sMul (sMul (sMul (sMul y y) y) y) y) y)) := by rw [pow_succ]; exact hmc hy5 hy1
  have hz1 := Cong7.refl v (evalS7 ev v z)
  have hz2 : Cong7 v (evalS7 ev v z ^ 2) (evalS7 ev v (sMul z z)) := by rw [sq]; exact hm z z
  have hz3 : Cong7 v (evalS7 ev v z ^ 3) (evalS7 ev v (sMul (sMul z z) z)) := by rw [pow_succ]; exact hmc hz2 hz1
  have hz4 : Cong7 v (evalS7 ev v z ^ 4) (evalS7 ev v (sMul (sMul (sMul z z) z) z)) := by rw [pow_succ]; exact hmc hz3 hz1
  have hz5 : Cong7 v (evalS7 ev v z ^ 5) (evalS7 ev v (sMul (sMul (sMul (sMul z z) z) z) z)) := by rw [pow_succ]; exact hmc hz4 hz1
  have hz6 : Cong7 v (evalS7 ev v z ^ 6) (evalS7 ev v (sMul (sMul (sMul (sMul (sMul z z) z) z) z) z)) := by rw [pow_succ]; exact hmc hz5 hz1
  dsimp only [F1bS7]
  simp only [evalS7_sAdd]
  set X := evalS7 ev v x; set Y := evalS7 ev v y; set Z := evalS7 ev v z
  have hEq : F1bPoly X Y Z =
      (((((52711983 : ℤ) : R) * Z ^ 6 + ((-232682751 : ℤ) : R) * (Y * Z ^ 5)) +
         (((283149665 : ℤ) : R) * (Y ^ 2 * Z ^ 4) + ((-79379649 : ℤ) : R) * (Y ^ 3 * Z ^ 3))) +
        ((((1794787 : ℤ) : R) * (Y ^ 4 * Z ^ 2) + ((3144290 : ℤ) : R) * (Y ^ 5 * Z)) +
         ((97260 : ℤ) : R) * Y ^ 6)) +
       (((((65350956 : ℤ) : R) * (X * Z ^ 5) + ((-29108362 : ℤ) : R) * (X * (Y * Z ^ 4))) +
         (((-172821799 : ℤ) : R) * (X * (Y ^ 2 * Z ^ 3)) + ((141132060 : ℤ) : R) * (X * (Y ^ 3 * Z ^ 2)))) +
        (((-50217023 : ℤ) : R) * (X * (Y ^ 4 * Z)) + ((5088693 : ℤ) : R) * (X * Y ^ 5))) +
      (((((-99974252 : ℤ) : R) * (X ^ 2 * Z ^ 4) + ((215760328 : ℤ) : R) * (X ^ 2 * (Y * Z ^ 3))) +
        (((-150786698 : ℤ) : R) * (X ^ 2 * (Y ^ 2 * Z ^ 2)) + ((49867016 : ℤ) : R) * (X ^ 2 * (Y ^ 3 * Z)))) +
       ((((17766265 : ℤ) : R) * (X ^ 2 * Y ^ 4) + ((-54501566 : ℤ) : R) * (X ^ 3 * Y ^ 3)) +
        (((49151794 : ℤ) : R) * (X ^ 4 * Y ^ 2) + (((-20021654 : ℤ) : R) * (X ^ 5 * Y) + ((3075467 : ℤ) : R) * X ^ 6)))) := by
    unfold F1bPoly; push_cast; ring
  rw [hEq]
  exact ((((hsc _ hz6).add (hsc _ (hmc hy1 hz5))).add ((hsc _ (hmc hy2 hz4)).add (hsc _ (hmc hy3 hz3)))).add
    (((hsc _ (hmc hy4 hz2)).add (hsc _ (hmc hy5 hz1))).add (hsc _ hy6))).add
    ((((hsc _ (hmc hx1 hz5)).add (hsc _ (hmc hx1 (hmc hy1 hz4)))).add
      ((hsc _ (hmc hx1 (hmc hy2 hz3))).add (hsc _ (hmc hx1 (hmc hy3 hz2))))).add
      ((hsc _ (hmc hx1 (hmc hy4 hz1))).add (hsc _ (hmc hx1 hy5)))) |>.add
    ((((hsc _ (hmc hx2 hz4)).add (hsc _ (hmc hx2 (hmc hy1 hz3)))).add
      ((hsc _ (hmc hx2 (hmc hy2 hz2))).add (hsc _ (hmc hx2 (hmc hy3 hz1))))).add
      (((hsc _ (hmc hx2 hy4)).add (hsc _ (hmc hx3 hy3))).add
        ((hsc _ (hmc hx4 hy2)).add ((hsc _ (hmc hx5 hy1)).add (hsc _ hx6)))))

private lemma Cong7_F1S7 {R : Type*} [CommRing R] (ev : CuspAlg →+* R) (v : R)
    (x y z : CuspSeries7) :
    Cong7 v (F1aPoly (evalS7 ev v x) (evalS7 ev v y) (evalS7 ev v z) +
      ev (CuspAlg.ofOK OK13.w) * F1bPoly (evalS7 ev v x) (evalS7 ev v y) (evalS7 ev v z))
      (evalS7 ev v (F1S7 x y z)) := by
  dsimp only [F1S7]; rw [evalS7_sAdd, evalS7_sScaleCA]
  exact (Cong7_F1aS7 ev v x y z).add ((Cong7_F1bS7 ev v x y z).scale _)

private lemma F1aPoly_sub_y_dvd {R : Type*} [CommRing R] (y y0 z : R) :
    (y - y0) ∣ (F1aPoly 1 y z - F1aPoly 1 y0 z) := by
  have hd : ∀ n : ℕ, (y - y0) ∣ (y ^ n - y0 ^ n) := fun n => sub_dvd_pow_sub_pow y y0 n
  have hrew : F1aPoly 1 y z - F1aPoly 1 y0 z =
      372457151 * z ^ 5 * (y ^ 1 - y0 ^ 1) - 405348208 * z ^ 4 * (y ^ 2 - y0 ^ 2) +
      36886429 * z ^ 3 * (y ^ 3 - y0 ^ 3) + 3085006 * z ^ 2 * (y ^ 4 - y0 ^ 4) +
      4077851 * z * (y ^ 5 - y0 ^ 5) + 126438 * (y ^ 6 - y0 ^ 6) +
      134779292 * z ^ 4 * (y ^ 1 - y0 ^ 1) + 250579290 * z ^ 3 * (y ^ 2 - y0 ^ 2) -
      200319394 * z ^ 2 * (y ^ 3 - y0 ^ 3) + 84425303 * z * (y ^ 4 - y0 ^ 4) +
      7834211 * (y ^ 5 - y0 ^ 5) - 433375849 * z ^ 3 * (y ^ 1 - y0 ^ 1) +
      313115144 * z ^ 2 * (y ^ 2 - y0 ^ 2) - 115418936 * z * (y ^ 3 - y0 ^ 3) -
      83883162 * (y ^ 4 - y0 ^ 4) + 158154926 * (y ^ 3 - y0 ^ 3) -
      118325242 * (y ^ 2 - y0 ^ 2) + 43118775 * (y ^ 1 - y0 ^ 1) := by
    unfold F1aPoly; ring
  rw [hrew]
  repeat first | apply dvd_add | apply dvd_sub | exact dvd_mul_of_dvd_right (hd _) _

private lemma F1bPoly_sub_y_dvd {R : Type*} [CommRing R] (y y0 z : R) :
    (y - y0) ∣ (F1bPoly 1 y z - F1bPoly 1 y0 z) := by
  have hd : ∀ n : ℕ, (y - y0) ∣ (y ^ n - y0 ^ n) := fun n => sub_dvd_pow_sub_pow y y0 n
  have hrew : F1bPoly 1 y z - F1bPoly 1 y0 z =
      -232682751 * z ^ 5 * (y ^ 1 - y0 ^ 1) + 283149665 * z ^ 4 * (y ^ 2 - y0 ^ 2) -
      79379649 * z ^ 3 * (y ^ 3 - y0 ^ 3) + 1794787 * z ^ 2 * (y ^ 4 - y0 ^ 4) +
      3144290 * z * (y ^ 5 - y0 ^ 5) + 97260 * (y ^ 6 - y0 ^ 6) -
      29108362 * z ^ 4 * (y ^ 1 - y0 ^ 1) - 172821799 * z ^ 3 * (y ^ 2 - y0 ^ 2) +
      141132060 * z ^ 2 * (y ^ 3 - y0 ^ 3) - 50217023 * z * (y ^ 4 - y0 ^ 4) +
      5088693 * (y ^ 5 - y0 ^ 5) + 215760328 * z ^ 3 * (y ^ 1 - y0 ^ 1) -
      150786698 * z ^ 2 * (y ^ 2 - y0 ^ 2) + 49867016 * z * (y ^ 3 - y0 ^ 3) +
      17766265 * (y ^ 4 - y0 ^ 4) - 54501566 * (y ^ 3 - y0 ^ 3) +
      49151794 * (y ^ 2 - y0 ^ 2) - 20021654 * (y ^ 1 - y0 ^ 1) := by
    unfold F1bPoly; ring
  rw [hrew]
  repeat first | apply dvd_add | apply dvd_sub | exact dvd_mul_of_dvd_right (hd _) _

private lemma map_F1aPoly {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (x y z : A) :
    φ (F1aPoly x y z) = F1aPoly (φ x) (φ y) (φ z) := by
  simp only [F1aPoly, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma map_F1bPoly {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (x y z : A) :
    φ (F1bPoly x y z) = F1bPoly (φ x) (φ y) (φ z) := by
  simp only [F1bPoly, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma F1aPoly_homog {R : Type*} [CommRing R] (t x y z : R) :
    F1aPoly (t * x) (t * y) (t * z) = t ^ 6 * F1aPoly x y z := by
  unfold F1aPoly; ring

private lemma F1bPoly_homog {R : Type*} [CommRing R] (t x y z : R) :
    F1bPoly (t * x) (t * y) (t * z) = t ^ 6 * F1bPoly x y z := by
  unfold F1bPoly; ring

private lemma F1Eval_homog {L : Type*} [CommRing L] (φ : K13 →+* L) (t x y z : L) :
    F1Eval φ (t * x) (t * y) (t * z) = t ^ 6 * F1Eval φ x y z := by
  simp only [F1Eval, F1aPoly_homog, F1bPoly_homog]; ring

private lemma F1ConjEval_homog {L : Type*} [CommRing L] (φ : K13 →+* L) (t x y z : L) :
    F1ConjEval φ (t * x) (t * y) (t * z) = t ^ 6 * F1ConjEval φ x y z := by
  simp only [F1ConjEval, F1aPoly_homog, F1bPoly_homog]; ring

/-- Polymorphic helper: `constValRingHom v : F →+* placeValRing v`. -/
private noncomputable def constValRingHom {F : Type*} [Field F] [CharZero F] (v : Place F) :
    F →+* placeValRing v where
  toFun c := ⟨algebraMap F (QfFuncField F) c, mem_valRing_of_HasOrdGe (HasOrdGe.const v c)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

/-- Polymorphic order-7 vanishing of `mapV 6 φ F1_V6_K13` at ANY `C₁`-cusp point over ANY char-0 field `F`! -/
private lemma divHom_F1_ge_7_at_cusp {F : Type*} [Field F] [CharZero F]
    (φ : K13 →+* F) {t : F} (hf1 : f1Mon.eval₂ (φ.comp K13.ofOK) t = 0)
    (hfL : mapV 6 φ F1_V6_K13 ≠ 0) :
    let ψ := φ.comp K13.ofOK
    let Xc := XrPoly.eval₂ ψ t; let Yc := YrPoly.eval₂ ψ t; let Zc := ZrPoly.eval₂ ψ t
    have hZc : Zc ≠ 0 := by
      intro h0
      have h1 := congrArg (CuspAlg.evalHom ψ hf1) cusp_F1_certs_CA.2.2.2.1
      have hZr : CuspAlg.evalHom ψ hf1 cuspZrCA = Zc := by
        simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
          cuspZrCA, Zc, ZrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
      rw [map_mul, map_ofNat, hZr, h0, zero_mul] at h1
      exact (by norm_num : (169 : F) ≠ 0) h1.symm
    have hQ : qfPoly (Xc / Zc) (Yc / Zc) 1 = 0 := by
      have h1 := congrArg (Polynomial.eval₂ ψ t) qfPoly_cusp_eq
      rw [Polynomial.eval₂_mul, hf1, zero_mul] at h1
      have hQ0 : qfPoly Xc Yc Zc = 0 := by
        simpa only [qfPoly, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
          Polynomial.eval₂_pow, Polynomial.eval₂_ofNat] using h1
      have h2 := qfPoly_homog Zc⁻¹ Xc Yc Zc
      rw [hQ0, mul_zero, ← div_eq_inv_mul, ← div_eq_inv_mul, inv_mul_cancel₀ hZc] at h2
      exact h2
    (7 : ℤ) ≤ divHom 6 (mapV 6 φ F1_V6_K13) hfL (ptPlace (mkAffPt (Xc / Zc) (Yc / Zc) hQ)) := by
  intro ψ Xc Yc Zc hZc hQ
  let evF := CuspAlg.evalHom ψ hf1
  have hXr : evF cuspXrCA = Xc := by
    simp only [evF, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cuspXrCA, Xc, XrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  have hYr : evF cuspYrCA = Yc := by
    simp only [evF, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cuspYrCA, Yc, YrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  have hZr : evF cuspZrCA = Zc := by
    simp only [evF, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cuspZrCA, Zc, ZrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  have hXc : Xc ≠ 0 := by
    intro h0
    have h1 := congrArg evF cusp_F1_certs_CA.2.2.1
    rw [map_mul, map_ofNat, hXr, h0, zero_mul] at h1
    exact (by norm_num : (169 : F) ≠ 0) h1.symm
  have ha_ne : Xc / Zc ≠ 0 := div_ne_zero hXc hZc
  let yc : F := Yc / Xc
  let zc : F := Zc / Xc
  have hy0_eq : evF y0_13_CA = 13 * yc := by
    have h1 := congrArg evF cusp_F1_certs_CA.1
    rw [map_mul, map_mul, map_ofNat, hXr, hYr] at h1
    have : (evF y0_13_CA - 13 * yc) * Xc = 0 := by
      dsimp only [yc]; rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hXc]; linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hXc)
  have hz0_eq : evF z0_13_CA = 13 * zc := by
    have h1 := congrArg evF cusp_F1_certs_CA.2.1
    rw [map_mul, map_mul, map_ofNat, hXr, hZr] at h1
    have : (evF z0_13_CA - 13 * zc) * Xc = 0 := by
      dsimp only [zc]; rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hXc]; linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hXc)
  have hdy_ne : qfDy 1 yc zc ≠ 0 := by
    intro h0
    have h1 := congrArg evF cusp_F1_certs_CA.2.2.2.2.2.1
    have hmap : evF (qfDy 13 y0_13_CA z0_13_CA) = qfDy 13 (13 * yc) (13 * zc) := by
      simp only [qfDy, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hy0_eq, hz0_eq]
    have hhom : qfDy 13 (13 * yc) (13 * zc) = 13 ^ 3 * qfDy 1 yc zc := by unfold qfDy; ring
    rw [map_mul, map_ofNat, hmap, hhom, h0, mul_zero, mul_zero] at h1
    exact (by norm_num : (371293 : F) ≠ 0) h1.symm
  let v : Place F := ptPlace (mkAffPt (Xc / Zc) (Yc / Zc) hQ)
  let ι := (placeValRing v).subtype
  rcases affPt_local_ord hQ with ⟨hx1, hy1, hx0_fn⟩
  have hx0 : ordAt v (Units.mk0 (affXK F) (affXK_ne_zero F)) = 0 := hx0_fn ha_ne
  have hHv : H_Z F v = 0 := by dsimp only [v]; rw [ptPlace_mkAffPt]; exact H_Z_apply_fin _
  refine divHom_ge_of_chartX hfL (by rw [hHv, neg_zero]; exact hx0) ?_
  have hmap_comp : mapV 6 (algebraMap F (QfFuncField F)) (mapV 6 φ F1_V6_K13) =
      mapV 6 ((algebraMap F (QfFuncField F)).comp φ) F1_V6_K13 := by ext m; simp [mapV]
  rw [hmap_comp, evalV_mapV_F1_V6 _ _ _ _ (qfPoly_chartX F)]
  have hinv_ord : ordAt v (Units.mk0 (affXK F)⁻¹ (inv_ne_zero (affXK_ne_zero F))) = 0 := by
    have hu : Units.mk0 (affXK F)⁻¹ (inv_ne_zero (affXK_ne_zero F)) =
        (Units.mk0 (affXK F) (affXK_ne_zero F))⁻¹ := Units.ext rfl
    rw [hu, ordAt_inv, hx0, neg_zero]
  have hinv0 : HasOrdGe v (affXK F)⁻¹ 0 := fun h => by
    rw [show Units.mk0 (affXK F)⁻¹ h = Units.mk0 (affXK F)⁻¹ (inv_ne_zero (affXK_ne_zero F)) from rfl, hinv_ord]
  let yFF : QfFuncField F := affYK F / affXK F
  let zFF : QfFuncField F := 1 / affXK F
  have hz_sub : HasOrdGe v (zFF - algebraMap F (QfFuncField F) zc) 1 := by
    have heq : zFF - algebraMap F (QfFuncField F) zc =
        -(algebraMap F (QfFuncField F) zc * (affXK F - algebraMap F (QfFuncField F) (Xc / Zc))) * (affXK F)⁻¹ := by
      dsimp only [zFF, zc]
      rw [map_div₀, map_div₀]
      have hXcK : algebraMap F (QfFuncField F) Xc ≠ 0 :=
        fun h => hXc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
      have hZcK : algebraMap F (QfFuncField F) Zc ≠ 0 :=
        fun h => hZc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
      field_simp [affXK_ne_zero F, hXcK, hZcK]; ring
    rw [heq]; exact ((HasOrdGe.const v zc).mul_zero_left hx1).neg.mul_zero_right hinv0
  have hy_sub : HasOrdGe v (yFF - algebraMap F (QfFuncField F) yc) 1 := by
    have heq : yFF - algebraMap F (QfFuncField F) yc =
        ((affYK F - algebraMap F (QfFuncField F) (Yc / Zc)) -
          algebraMap F (QfFuncField F) yc * (affXK F - algebraMap F (QfFuncField F) (Xc / Zc))) * (affXK F)⁻¹ := by
      dsimp only [yFF, yc]
      rw [map_div₀, map_div₀, map_div₀]
      have hXcK : algebraMap F (QfFuncField F) Xc ≠ 0 :=
        fun h => hXc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
      have hZcK : algebraMap F (QfFuncField F) Zc ≠ 0 :=
        fun h => hZc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
      field_simp [affXK_ne_zero F, hXcK, hZcK]; ring
    rw [heq]; exact (hy1.sub ((HasOrdGe.const v yc).mul_zero_left hx1)).mul_zero_right hinv0
  let tLoc : QfFuncField F := zFF - algebraMap F (QfFuncField F) zc
  let tR : placeValRing v := ⟨tLoc, mem_valRing_of_HasOrdGe (hz_sub.mono (by omega))⟩
  let evR : CuspAlg →+* placeValRing v := (constValRingHom v).comp evF
  have hι_evR : ∀ c : CuspAlg, ι (evR c) = algebraMap F (QfFuncField F) (evF c) := fun _ => rfl
  let y169R : placeValRing v := evalS7 evR tR cuspSY
  let y0FF : QfFuncField F := algebraMap F (QfFuncField F) (169 : F)⁻¹ * y169R.val
  have h169_ne : (169 : QfFuncField F) ≠ 0 := by norm_num
  have h169_mul : (169 : QfFuncField F) * y0FF = y169R.val := by
    dsimp only [y0FF]; rw [map_inv₀, map_ofNat, ← mul_assoc, mul_inv_cancel₀ h169_ne, one_mul]
  have hSX_val : ι (evalS7 evR tR cuspSX) = (169 : QfFuncField F) := by
    dsimp only [cuspSX]; rw [evalS7_sConst, hι_evR]; simp [map_ofNat]
  have hSZ_val : ι (evalS7 evR tR cuspSZ) = 169 * zFF := by
    dsimp only [cuspSZ]; rw [evalS7_cons2]
    simp only [map_add, map_mul, hι_evR, map_ofNat, hz0_eq]
    change 13 * (13 * algebraMap F (QfFuncField F) zc) + 169 * tLoc = 169 * zFF
    dsimp only [tLoc]; ring
  have hy0_sub : HasOrdGe v (y0FF - algebraMap F (QfFuncField F) yc) 1 := by
    let tailR : placeValRing v := ∑ i : Fin 6, evR (cuspSY i.succ) * tR ^ (i : ℕ)
    have hsplit : y169R.val = 169 * algebraMap F (QfFuncField F) yc + tLoc * tailR.val := by
      change ι (evalS7 evR tR cuspSY) = _
      rw [evalS7, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
        cusp_F1_certs_CA.2.2.2.2.2.2.2.2.2.2.2, map_add, hι_evR, map_mul, map_ofNat, hy0_eq,
        map_mul, map_mul, map_ofNat]
      have htail : ι (∑ i : Fin 6, evR (cuspSY i.succ) * tR ^ (i.succ : ℕ)) = tLoc * ι tailR := by
        dsimp only [tailR]; rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ, map_mul, map_pow, pow_succ]
        change ι (evR (cuspSY i.succ)) * (tLoc ^ (i : ℕ) * tLoc) = tLoc * (ι (evR (cuspSY i.succ)) * tLoc ^ (i : ℕ))
        ring
      rw [htail]; change 13 * (13 * algebraMap F (QfFuncField F) yc) + tLoc * tailR.val = _; ring
    have heq : y0FF - algebraMap F (QfFuncField F) yc =
        algebraMap F (QfFuncField F) (169 : F)⁻¹ * (tLoc * tailR.val) := by
      dsimp only [y0FF]; rw [hsplit, map_inv₀, map_ofNat]; field_simp [h169_ne]; ring
    rw [heq]
    exact (HasOrdGe.const v (169 : F)⁻¹).mul_zero_left (hz_sub.mul_zero_right (HasOrdGe.of_valRing tailR))
  have hSY_val : ι (evalS7 evR tR cuspSY) = y169R.val := rfl
  have htR_val : ι tR = tLoc := rfl
  have hQy0 : HasOrdGe v (qfPoly 1 y0FF zFF) 7 := by
    rcases Cong7_qfPolyS7 evR tR cuspSX cuspSY cuspSZ with ⟨rR, hr⟩
    rw [cusp_qfPolyS7_eq_zero, evalS7_sZero, sub_zero] at hr
    have hval := congrArg ι hr
    have hrR_val : ι rR = rR.val := rfl
    rw [map_qfPoly, hSX_val, hSY_val, hSZ_val, map_mul, map_pow, htR_val, hrR_val] at hval
    have hhom : qfPoly (169 : QfFuncField F) (169 * y0FF) (169 * zFF) = 169 ^ 4 * qfPoly 1 y0FF zFF := by
      have := qfPoly_homog (169 : QfFuncField F) 1 y0FF zFF; simpa only [mul_one] using this
    rw [← h169_mul, hhom] at hval
    have heq : qfPoly 1 y0FF zFF = algebraMap F (QfFuncField F) ((169 : F) ^ 4)⁻¹ * (tLoc ^ 7 * rR.val) := by
      rw [map_inv₀, map_pow, map_ofNat, ← hval, inv_mul_cancel_left₀ (pow_ne_zero 4 h169_ne)]
    rw [heq]
    exact (HasOrdGe.const v ((169 : F) ^ 4)⁻¹).mul_zero_left ((hz_sub.pow 7).mul_zero_right (HasOrdGe.of_valRing rR))
  have hy_diff : HasOrdGe v (yFF - y0FF) 7 :=
    HasOrdGe_y_sub_of_dy (qfPoly_chartX F) yc zc hdy_ne hy_sub hy0_sub hz_sub hQy0
  have hF1_y0 : HasOrdGe v (F1Eval ((algebraMap F (QfFuncField F)).comp φ) 1 y0FF zFF) 7 := by
    rcases Cong7_F1S7 evR tR cuspSX cuspSY cuspSZ with ⟨rR, hr⟩
    rw [cusp_F1S7_eq_zero, evalS7_sZero, sub_zero] at hr
    have hval := congrArg ι hr
    have hrR_val : ι rR = rR.val := rfl
    rw [map_add, map_mul, map_F1aPoly, map_F1bPoly, hSX_val, hSY_val, hSZ_val, map_mul, map_pow,
      htR_val, hrR_val, hι_evR,
      show evF (CuspAlg.ofOK OK13.w) = φ (K13.ofOK OK13.w) from CuspAlg.eval_ofOK ψ t OK13.w] at hval
    have hval' : F1Eval ((algebraMap F (QfFuncField F)).comp φ) (169 : QfFuncField F) y169R.val (169 * zFF) =
        tLoc ^ 7 * rR.val := hval
    have hhom : F1Eval ((algebraMap F (QfFuncField F)).comp φ) (169 : QfFuncField F) (169 * y0FF) (169 * zFF) =
        169 ^ 6 * F1Eval ((algebraMap F (QfFuncField F)).comp φ) 1 y0FF zFF := by
      have := F1Eval_homog ((algebraMap F (QfFuncField F)).comp φ) (169 : QfFuncField F) 1 y0FF zFF
      simpa only [mul_one] using this
    rw [← h169_mul, hhom] at hval'
    have heq : F1Eval ((algebraMap F (QfFuncField F)).comp φ) 1 y0FF zFF =
        algebraMap F (QfFuncField F) ((169 : F) ^ 6)⁻¹ * (tLoc ^ 7 * rR.val) := by
      rw [map_inv₀, map_pow, map_ofNat, ← hval', inv_mul_cancel_left₀ (pow_ne_zero 6 h169_ne)]
    rw [heq]
    exact (HasOrdGe.const v ((169 : F) ^ 6)⁻¹).mul_zero_left ((hz_sub.pow 7).mul_zero_right (HasOrdGe.of_valRing rR))
  let yR : placeValRing v := ⟨yFF, mem_valRing_of_HasOrdGe (by
    have heq : yFF = algebraMap F (QfFuncField F) yc + (yFF - algebraMap F (QfFuncField F) yc) := by ring
    rw [heq]; exact (HasOrdGe.const v yc).add (hy_sub.mono (by omega)))⟩
  let y0R : placeValRing v := ⟨y0FF, mem_valRing_of_HasOrdGe (by
    have heq : y0FF = algebraMap F (QfFuncField F) yc + (y0FF - algebraMap F (QfFuncField F) yc) := by ring
    rw [heq]; exact (HasOrdGe.const v yc).add (hy0_sub.mono (by omega)))⟩
  let zR : placeValRing v := ⟨zFF, mem_valRing_of_HasOrdGe (by
    have heq : zFF = algebraMap F (QfFuncField F) zc + (zFF - algebraMap F (QfFuncField F) zc) := by ring
    rw [heq]; exact (HasOrdGe.const v zc).add (hz_sub.mono (by omega)))⟩
  rcases F1aPoly_sub_y_dvd yR y0R zR with ⟨Sa, hSa⟩
  rcases F1bPoly_sub_y_dvd yR y0R zR with ⟨Sb, hSb⟩
  have hSa_val := congrArg ι hSa
  have hSb_val := congrArg ι hSb
  have hyR_val : ι yR = yFF := rfl
  have hy0R_val : ι y0R = y0FF := rfl
  have hzR_val : ι zR = zFF := rfl
  have hSa_r : ι Sa = Sa.val := rfl
  have hSb_r : ι Sb = Sb.val := rfl
  rw [map_sub, map_F1aPoly, map_F1aPoly, map_one, map_mul, map_sub,
    hyR_val, hy0R_val, hzR_val, hSa_r] at hSa_val
  rw [map_sub, map_F1bPoly, map_F1bPoly, map_one, map_mul, map_sub,
    hyR_val, hy0R_val, hzR_val, hSb_r] at hSb_val
  let S_tot : placeValRing v := Sa + constValRingHom v (φ (K13.ofOK OK13.w)) * Sb
  have hdiff : F1Eval ((algebraMap F (QfFuncField F)).comp φ) 1 yFF zFF =
      F1Eval ((algebraMap F (QfFuncField F)).comp φ) 1 y0FF zFF + (yFF - y0FF) * S_tot.val := by
    have hS : S_tot.val = Sa.val + algebraMap F (QfFuncField F) (φ (K13.ofOK OK13.w)) * Sb.val := by
      change ι (Sa + constValRingHom v (φ (K13.ofOK OK13.w)) * Sb) = _
      simp only [map_add, map_mul]; rfl
    rw [hS]; dsimp only [F1Eval, RingHom.comp_apply]
    linear_combination hSa_val + algebraMap F (QfFuncField F) (φ (K13.ofOK OK13.w)) * hSb_val
  rw [hdiff]
  exact hF1_y0.add (hy_diff.mul_zero_right (HasOrdGe.of_valRing S_tot))

/-! ## Section 3: Residual Degree-3 Divisor `E₀` & Exact `divFuncRaw F1_ratio_K13` -/

/-- Exact integer polynomial `pE0(z)` of degree 3 defining the residual divisor `E₀`. -/
private def pE0Poly {R : Type*} [CommRing R] (z : R) : R :=
  121916471325386370 * z ^ 3 - 3950999706420908813 * z ^ 2 +
  7082593119012560110 * z - 2069074652886273017

private def pE0Deriv {R : Type*} [CommRing R] (z : R) : R :=
  365749413976159110 * z ^ 2 - 7901999412841817626 * z + 7082593119012560110

private def yE0Num {R : Type*} [CommRing R] (z : R) : R :=
  -12535109122495 * z ^ 2 + 26778748851880 * z - 2850001438763

private lemma pE0_bezout {R : Type*} [CommRing R] (z : R) :
    (-53864645469862572592901764009564134844937044592223994332379840922329071510 +
      2612568381427022891563978765641264577790989830015078655744517864618602350 * z) * pE0Poly z +
    (-24438249463217036111827774677195975067054981770297277937922068429784126750 +
      27362285283675623843900226821819137331022063468315288483991478198260276005 * z -
      870856127142340963854659588547088192596996610005026218581505954872867450 * z ^ 2) * pE0Deriv z =
    -61636204860495309944977918543661592226072361273795882589507593677704500057630435764257496830 := by
  unfold pE0Poly pE0Deriv; ring

private lemma yE0Num_pow2 {R : Type*} [CommRing R] (z : R) :
    yE0Num z ^ 2 =
      157128960712857368915025025 * z ^ 4 - 671349078044406991062081200 * z ^ 3 +
      788551548140388330996081770 * z ^ 2 - 152638945512262068754848880 * z +
      8122508200951170038970169 := by
  unfold yE0Num; ring

private lemma yE0Num_pow3 {R : Type*} [CommRing R] (z : R) :
    yE0Num z ^ 3 =
      -1969628668839896863324513831348715437375 * z ^ 6 +
      12623150928859580682562271968500654891000 * z ^ 5 -
      28310285821647475551900612515069449116225 * z ^ 4 +
      24943115541090167565582808318072365338800 * z ^ 3 -
      6436669560274843014770491269985571396565 * z ^ 2 +
      652531821481821087015045203898958703160 * z -
      23149160059075101336173240428837260947 := by
  rw [pow_succ, yE0Num_pow2]; unfold yE0Num; ring

private lemma yE0Num_pow4 {R : Type*} [CommRing R] (z : R) :
    yE0Num z ^ 4 =
      24689510294702674520074049520900086788539196376250625 * z ^ 8 -
      210976765817305283441155752164354373882074453164060000 * z ^ 7 +
      698518155046703137628090915173027769491951188386028500 * z ^ 6 -
      1106754707414375450658343480174563614706786353745892000 * z ^ 5 +
      829314137305252639528214669144904255171360544831403350 * z ^ 4 -
      251633430364654673963104042169662603072473524657280800 * z ^ 3 +
      36108680520381399891876957659723973325796801466692660 * z ^ 2 -
      2479622173415774891522975264186020001711360846121440 * z +
      65975139474519012883163758958806112814134071888561 := by
  rw [pow_succ, yE0Num_pow3]; unfold yE0Num; ring

private lemma yE0Num_pow5 {R : Type*} [CommRing R] (z : R) :
    yE0Num z ^ 5 =
      -309485705725061711250255014152351062066454908510815455801945309375 * z ^ 10 +
      3305770977288743428751991418101927315763931806514496403589412125000 * z ^ 9 -
      14476060262820081334560844642827981077570685192006046781365971884375 * z ^ 8 +
      33180017357873344375598706746263237812399589365531128666621456900000 * z ^ 7 -
      42023827305319815532654980103454344999494256202642443367451903063750 * z ^ 6 +
      28516500019188273073870208944325772621142619931673167475983308990000 * z ^ 5 -
      9554601169570878824056148769936031530442074525509397762509603346750 * z ^ 4 +
      1715183260134525084548075447707542577306816786950946030001724644000 * z ^ 3 -
      170137976437059296630598855833765085947189160337588747498322166475 * z ^ 2 +
      8833658452279494413801262194000771288685092667110961310276723400 * z -
      188029242424968782494415245851936752369041395684378522601690043 := by
  rw [pow_succ, yE0Num_pow4]; unfold yE0Num; ring

private lemma yE0Num_pow6 {R : Type*} [CommRing R] (z : R) :
    yE0Num z ^ 6 =
      3879437093116024105039907199796251127861020869598493435394406123513637546890625 * z ^ 12 -
      49725839921149607058509487237536904928288668009274738965713411028577995902250000 * z ^ 11 +
      270865440527505540762841992229590930190096602873492180113280607765961638048818750 * z ^ 10 -
      812987372451453437653069022578633380044710527646066215146828032648668211528250000 * z ^ 9 +
      1456549405321235308822700850820137035834143335543147170840801556865927524795084375 * z ^ 8 -
      1577366053944212514100876458343544362866901849456360945184855306409708905492100000 * z ^ 7 +
      1003172128713452604650302673204243534088801681078799038554266333923785597821482500 * z ^ 6 -
      358632340513852171918106618178585210237724545861776397622133191944516816675540000 * z ^ 5 +
      75293786938693877512442656787693173389405019978743498678036429663464086268145375 * z ^ 4 -
      9555087772950871277675725302902414577459292828466039976064038890174312284978000 * z ^ 3 +
      723804765842741006773410298870294335468240787493976427526982293974397242879710 * z ^ 2 -
      30211127158244993827602982244217115439861058868435464893828027217203266985040 * z +
      535883611440677949184443858690382111921845626439584368458312936525371336809 := by
  rw [pow_succ, yE0Num_pow5]; unfold yE0Num; ring

private lemma qfPoly_E0_dvd {R : Type*} [CommRing R] (z : R) :
    qfPoly (10715609726353 : R) (yE0Num z) (10715609726353 * z) =
      pE0Poly z * (570650563484402407555152211891836 -
        16269044397001560158352278885214313 * z +
        42371886456267145486036798246683053 * z ^ 2 -
        25128273903565043721878823951095495 * z ^ 3) := by
  unfold qfPoly; rw [yE0Num_pow2, yE0Num_pow3]; unfold yE0Num pE0Poly; ring

private lemma F1aPoly_E0_dvd {R : Type*} [CommRing R] (z : R) :
    F1aPoly (10715609726353 : R) (yE0Num z) (10715609726353 * z) =
      pE0Poly z *
        (21507898759421687957220801830358649315805831300473205008615067713724 -
         195473255560742039660628134132555923471231760984867746065216467112526 * z +
         738840355755060378010264591223048648984941647472081369702380840208356 * z ^ 2 -
         1510304096045610325305485995843643198848791623906049177809096132591411 * z ^ 3 +
         1869239078727654203015553334677769508932953195139405206951579007213720 * z ^ 4 -
         1368148793105043211529846660634338571890582251635672230232684334635730 * z ^ 5 +
         418258282454767494946714111522518413776977935581481690041637994436450 * z ^ 6 +
         50081709988313597839994299265247011041933376292377149984532401611000 * z ^ 7 -
         32108985695345591974785742478177588759598252343742216873608813249375 * z ^ 8 +
         4023314174425802246253315183980563806863913810640600925425289021875 * z ^ 9) := by
  unfold F1aPoly; rw [yE0Num_pow2, yE0Num_pow3, yE0Num_pow4, yE0Num_pow5, yE0Num_pow6]
  unfold yE0Num pE0Poly; ring

private lemma F1bPoly_E0_dvd {R : Type*} [CommRing R] (z : R) :
    F1bPoly (10715609726353 : R) (yE0Num z) (10715609726353 * z) =
      pE0Poly z *
        (-9500998795469009546166897894331656084755376965009879656984872744831 +
         76130359733061165965449164015783460339166622944170970269355636519643 * z -
         241803941459128611958746052212918936858007508940432459013517165234729 * z ^ 2 +
         391316569726730416311196747642455877106878842615707214552996276727979 * z ^ 3 -
         383981317295260234258385256022082835455028756987642597904374642131614 * z ^ 4 +
         267405534277060076043058693730602375294269987501461015640775422155545 * z ^ 5 -
         121915668332862217766720277290325943292932239105329698730610892706825 * z ^ 6 +
         46160599148696113776842568869858994971443255528059211367215460817750 * z ^ 7 -
         24902729886152615751757915684284259622572803686461651048148621900000 * z ^ 8 +
         3094857057250617112502550141523510620664549085108154558019453093750 * z ^ 9) := by
  unfold F1bPoly; rw [yE0Num_pow2, yE0Num_pow3, yE0Num_pow4, yE0Num_pow5, yE0Num_pow6]
  unfold yE0Num pE0Poly; ring

private lemma eq_of_le_and_degDiv_eq {F : Type*} [Field F] {D1 D2 : Div F}
    (hle : D1 ≤ D2) (hdeg : degDiv D1 = degDiv D2) : D1 = D2 := by
  have hsub_nn : 0 ≤ D2 - D1 := sub_nonneg.mpr hle
  have hsub_deg : degDiv (D2 - D1) = 0 := by rw [map_sub, hdeg, sub_self]
  ext v
  by_contra hne
  have hpos : 0 < (D2 - D1) v := by
    have h0 := hsub_nn v; simp only [Finsupp.zero_apply, Finsupp.sub_apply] at h0 ⊢; omega
  have hgt : 0 < degDiv (D2 - D1) := by
    dsimp only [degDiv, Finsupp.sum]
    refine Finset.sum_pos' (fun w _ => ?_) ⟨v, Finsupp.mem_support_iff.mpr (by omega), ?_⟩
    · have hw := hsub_nn w; simp only [Finsupp.zero_apply] at hw
      exact mul_nonneg (Int.natCast_nonneg _) hw
    · exact mul_pos (Int.natCast_pos.mpr (placeDeg_pos v)) hpos
  omega

private lemma symm_fin3 {R : Type*} [CommRing R] (f : Fin 3 → R) {k l m : Fin 3}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    f k + f l + f m = f 0 + f 1 + f 2 ∧
    f k * f l + f k * f m + f l * f m = f 0 * f 1 + f 0 * f 2 + f 1 * f 2 := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl <;>
    first | exact absurd rfl hkl | exact absurd rfl hkm | exact absurd rfl hlm |
      exact ⟨by ring, by ring⟩

/-- Over ANY algebraically closed char-0 field `L` with `φ : K13 →+* L` and fixed simple roots `u`
of `pE0`, `divHom 6 (mapV 6 φ F1_V6_K13) = 7 • mapDiv φ (cuspDiv1 K13.ofOK) + E₀(u)`. -/
private lemma divHom_F1_over_algClosed {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L)
    (u : Fin 3 → L) (hu_ne : ∀ j : Fin 3, u j ≠ 0) (hu_inj : Function.Injective u)
    (hu_root : ∀ j : Fin 3, pE0Poly (u j) = 0)
    (hQ_E0 : ∀ j : Fin 3, qfPoly (u j)⁻¹ (yE0Num (u j) / (10715609726353 * u j)) 1 = 0) :
    have hfL : mapV 6 φ F1_V6_K13 ≠ 0 := fun h0 => F1_V6_K13_ne_zero (by
      funext m
      have hm : φ (F1_V6_K13 m) = 0 := congrFun h0 m
      exact φ.injective (hm.trans (map_zero φ).symm))
    divHom 6 (mapV 6 φ F1_V6_K13) hfL =
      (7 : ℤ) • mapDiv φ (cuspDiv1 K13.ofOK) +
      ∑ j : Fin 3, Finsupp.single (ptPlace (mkAffPt (u j)⁻¹ (yE0Num (u j) / (10715609726353 * u j)) (hQ_E0 j))) 1 := by
  intro hfL
  let ψ : OK13 →+* L := φ.comp K13.ofOK
  have hmap_cusp : mapDiv φ (cuspDiv1 K13.ofOK) = cuspDiv1 ψ := by
    rw [← redDiv_OK13_cuspDiv1 K13.ofOK, redDiv_OK13, ← specDiv_comp_mapDiv K13.ofOK φ]
    exact redDiv_OK13_cuspDiv1 ψ
  obtain ⟨t, hV1, hV2, hV3, hfac⟩ := exists_roots_cubic (L := L)
    (d := (1 : L)) (e1 := -ψ ⟨-5, -3⟩) (e2 := ψ ⟨-26, -13⟩) (e3 := -ψ ⟨65, 39⟩) one_ne_zero
  have hf1_t : ∀ k : Fin 3, f1Mon.eval₂ ψ (t k) = 0 := fun k => by
    have h := hfac (t k)
    have h0 : (1 : L) * (t k - t 0) * (t k - t 1) * (t k - t 2) = 0 := by fin_cases k <;> dsimp <;> ring
    rw [h0] at h
    simp only [f1Mon, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    linear_combination h
  have ht_inj : Function.Injective t := by
    intro i j hij
    by_contra hne
    have hderiv : ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m →
        3 * t k ^ 2 + 2 * ψ ⟨-5, -3⟩ * t k + ψ ⟨-26, -13⟩ = (t k - t l) * (t k - t m) := by
      intro k l m hkl hkm hlm
      have hperm := symm_fin3 t hkl hkm hlm
      linear_combination 2 * t k * hV1 - hV2 + 2 * t k * hperm.1 - hperm.2
    have hex_m : ∃ m : Fin 3, m ≠ i ∧ m ≠ j := by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hne | exact ⟨0, by decide, by decide⟩ |
          exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    rcases hex_m with ⟨m, hmi, hmj⟩
    have hd0 : 3 * t i ^ 2 + 2 * ψ ⟨-5, -3⟩ * t i + ψ ⟨-26, -13⟩ = 0 := by
      have hd := hderiv i j m hne hmi.symm hmj.symm
      rw [← hij, sub_self, zero_mul] at hd; exact hd
    have hinv := congrArg (CuspAlg.evalHom ψ (hf1_t i)) cusp_F1_certs_CA.2.2.2.2.1
    have hof : ∀ a : OK13, CuspAlg.evalHom ψ (hf1_t i) (CuspAlg.ofOK a) = ψ a :=
      fun a => CuspAlg.eval_ofOK ψ (t i) a
    have hvt : CuspAlg.evalHom ψ (hf1_t i) CuspAlg.varT = t i := by
      simp [CuspAlg.evalHom, CuspAlg.eval, CuspAlg.varT]
    simp only [map_mul, map_add, map_pow, map_ofNat, hof, hvt] at hinv
    rw [hd0, mul_zero] at hinv
    exact (by norm_num : (2197 : L) ≠ 0) hinv.symm
  have hZc_ne : ∀ k : Fin 3, ZrPoly.eval₂ ψ (t k) ≠ 0 := fun k h0 => by
    have h1 := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.2.2.2.1
    have hZr : CuspAlg.evalHom ψ (hf1_t k) cuspZrCA = ZrPoly.eval₂ ψ (t k) := by
      simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
        cuspZrCA, ZrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
    rw [map_mul, map_ofNat, hZr, h0, zero_mul] at h1
    exact (by norm_num : (169 : L) ≠ 0) h1.symm
  have hXc_ne : ∀ k : Fin 3, XrPoly.eval₂ ψ (t k) ≠ 0 := fun k h0 => by
    have h1 := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.2.2.1
    have hXr : CuspAlg.evalHom ψ (hf1_t k) cuspXrCA = XrPoly.eval₂ ψ (t k) := by
      simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
        cuspXrCA, XrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
    rw [map_mul, map_ofNat, hXr, h0, zero_mul] at h1
    exact (by norm_num : (169 : L) ≠ 0) h1.symm
  have hQ_C1 : ∀ k : Fin 3, qfPoly (XrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k))
      (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) 1 = 0 := fun k => by
    have h1 := congrArg (Polynomial.eval₂ ψ (t k)) qfPoly_cusp_eq
    rw [Polynomial.eval₂_mul, hf1_t k, zero_mul] at h1
    have hQ0 : qfPoly (XrPoly.eval₂ ψ (t k)) (YrPoly.eval₂ ψ (t k)) (ZrPoly.eval₂ ψ (t k)) = 0 := by
      simpa only [qfPoly, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_ofNat] using h1
    have h2 := qfPoly_homog (ZrPoly.eval₂ ψ (t k))⁻¹ (XrPoly.eval₂ ψ (t k)) (YrPoly.eval₂ ψ (t k)) (ZrPoly.eval₂ ψ (t k))
    rw [hQ0, mul_zero, ← div_eq_inv_mul, ← div_eq_inv_mul, inv_mul_cancel₀ (hZc_ne k)] at h2
    exact h2
  set C1_pt : Fin 3 → QfPoint L := fun k =>
    mkAffPt (XrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) (hQ_C1 k)
  set E0_pt : Fin 3 → QfPoint L := fun j =>
    mkAffPt (u j)⁻¹ (yE0Num (u j) / (10715609726353 * u j)) (hQ_E0 j)
  have hC1_inj : Function.Injective (fun k => ptPlace (C1_pt k)) := fun i j hij => by
    rcases mkPt_eq_iff.mp (ptPlace_injective L hij) with ⟨s, _, h1, h2, h3⟩
    have hs1 : s = 1 := by linear_combination -h3
    rw [hs1, one_mul] at h1 h2
    have hxy : ∀ k : Fin 3,
        CuspAlg.evalHom ψ (hf1_t k) y0_13_CA = 13 * (YrPoly.eval₂ ψ (t k) / XrPoly.eval₂ ψ (t k)) ∧
        CuspAlg.evalHom ψ (hf1_t k) z0_13_CA = 13 * (ZrPoly.eval₂ ψ (t k) / XrPoly.eval₂ ψ (t k)) := fun k => by
      have hXr : CuspAlg.evalHom ψ (hf1_t k) cuspXrCA = XrPoly.eval₂ ψ (t k) := by
        simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
          cuspXrCA, XrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
      have hYr : CuspAlg.evalHom ψ (hf1_t k) cuspYrCA = YrPoly.eval₂ ψ (t k) := by
        simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
          cuspYrCA, YrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
      have hZr : CuspAlg.evalHom ψ (hf1_t k) cuspZrCA = ZrPoly.eval₂ ψ (t k) := by
        simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
          cuspZrCA, ZrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
      constructor
      · have hc := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.1
        rw [map_mul, map_mul, map_ofNat, hXr, hYr] at hc
        field_simp [hXc_ne k]; linear_combination hc
      · have hc := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.2.1
        rw [map_mul, map_mul, map_ofNat, hXr, hZr] at hc
        field_simp [hXc_ne k]; linear_combination hc
    have hy_eq : YrPoly.eval₂ ψ (t i) / XrPoly.eval₂ ψ (t i) = YrPoly.eval₂ ψ (t j) / XrPoly.eval₂ ψ (t j) := by
      have := congrArg₂ (· / ·) h2 h1
      field_simp [hXc_ne i, hXc_ne j, hZc_ne i, hZc_ne j] at this ⊢
      linear_combination this
    have hz_eq : ZrPoly.eval₂ ψ (t i) / XrPoly.eval₂ ψ (t i) = ZrPoly.eval₂ ψ (t j) / XrPoly.eval₂ ψ (t j) := by
      have := congrArg Inv.inv h1
      field_simp [hXc_ne i, hXc_ne j, hZc_ne i, hZc_ne j] at this ⊢
      linear_combination this
    have hrec : ∀ k : Fin 3,
        39 * t k = ψ ⟨33, 25⟩ * CuspAlg.evalHom ψ (hf1_t k) y0_13_CA +
          ψ ⟨-18, -16⟩ * CuspAlg.evalHom ψ (hf1_t k) z0_13_CA + ψ ⟨78, 13⟩ := fun k => by
      have hc := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.2.2.2.2.2.2.1
      have hof : ∀ a : OK13, CuspAlg.evalHom ψ (hf1_t k) (CuspAlg.ofOK a) = ψ a :=
        fun a => CuspAlg.eval_ofOK ψ (t k) a
      have hvt : CuspAlg.evalHom ψ (hf1_t k) CuspAlg.varT = t k := by
        simp [CuspAlg.evalHom, CuspAlg.eval, CuspAlg.varT]
      simp only [map_add, map_mul, map_ofNat, hof, hvt] at hc
      exact hc.symm
    have h39 : 39 * t i = 39 * t j := by
      rw [hrec i, hrec j, (hxy i).1, (hxy i).2, (hxy j).1, (hxy j).2, hy_eq, hz_eq]
    have hti : t i = t j := mul_left_cancel₀ (by norm_num : (39 : L) ≠ 0) h39
    exact ht_inj hti
  have hE0_inj : Function.Injective (fun j => ptPlace (E0_pt j)) := fun i j hij => by
    rcases mkPt_eq_iff.mp (ptPlace_injective L hij) with ⟨s, _, h1, _, h3⟩
    have hs1 : s = 1 := by linear_combination -h3
    rw [hs1, one_mul] at h1
    exact hu_inj (inv_injective h1)
  have hC1_ne_E0 : ∀ k j : Fin 3, ptPlace (C1_pt k) ≠ ptPlace (E0_pt j) := fun k j hij => by
    rcases mkPt_eq_iff.mp (ptPlace_injective L hij) with ⟨s, _, h1, _, h3⟩
    have hs1 : s = 1 := by linear_combination -h3
    rw [hs1, one_mul] at h1
    have hzu : ZrPoly.eval₂ ψ (t k) / XrPoly.eval₂ ψ (t k) = u j := by
      have := congrArg Inv.inv h1
      rw [inv_div, inv_inv] at this; exact this
    have hz0 : CuspAlg.evalHom ψ (hf1_t k) z0_13_CA = 13 * u j := by
      have hc := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.2.1
      have hXr : CuspAlg.evalHom ψ (hf1_t k) cuspXrCA = XrPoly.eval₂ ψ (t k) := by
        simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
          cuspXrCA, XrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
      have hZr : CuspAlg.evalHom ψ (hf1_t k) cuspZrCA = ZrPoly.eval₂ ψ (t k) := by
        simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
          cuspZrCA, ZrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
      rw [map_mul, map_mul, map_ofNat, hXr, hZr] at hc
      rw [← hzu]; field_simp [hXc_ne k]; linear_combination hc
    have hpE0_ev : CuspAlg.evalHom ψ (hf1_t k) pE0_z0_CA = 2197 * pE0Poly (u j) := by
      have hof : ∀ a : OK13, CuspAlg.evalHom ψ (hf1_t k) (CuspAlg.ofOK a) = ψ a :=
        fun a => CuspAlg.eval_ofOK ψ (t k) a
      simp only [pE0_z0_CA, map_sub, map_add, map_mul, map_pow, map_ofNat, hz0, hof, pE0Poly]
      ring
    have hinv := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.2.2.2.2.2.2.2.2.2.2.1
    rw [map_mul, map_ofNat, hpE0_ev, hu_root j, mul_zero, mul_zero] at hinv
    norm_num at hinv
  have hcusp_split : cuspDiv1 ψ = ∑ k : Fin 3, Finsupp.single (ptPlace (C1_pt k)) 1 := by
    have hle_single : ∀ k : Fin 3, (1 : ℤ) ≤ cuspDiv1 ψ (ptPlace (C1_pt k)) := fun k => by
      dsimp only [C1_pt]
      rw [ptPlace_mkAffPt, cuspDiv1, idealDiv_apply_fin]
      let w := affPtSpectrum (XrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k))
        (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) (hQ_C1 k)
      have hle_ideal : cuspIdeal1 ψ ≤ w.asIdeal := by
        have hY_root : (cuspPy.map ψ).eval (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) = 0 := by
          have hyN : CuspAlg.evalHom ψ (hf1_t k) cuspYNumCA' = 13 * (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) := by
            have hc := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.2.2.2.2.2.2.2.1
            have hYr : CuspAlg.evalHom ψ (hf1_t k) cuspYrCA = YrPoly.eval₂ ψ (t k) := by
              simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
                cuspYrCA, YrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
                Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
            have hZr : CuspAlg.evalHom ψ (hf1_t k) cuspZrCA = ZrPoly.eval₂ ψ (t k) := by
              simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
                cuspZrCA, ZrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
                Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
            rw [map_mul, map_mul, map_ofNat, hYr, hZr] at hc
            field_simp [hZc_ne k]; linear_combination hc
          have hc := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.2.2.2.2.2.2.2.2.1
          have hof : ∀ a : OK13, CuspAlg.evalHom ψ (hf1_t k) (CuspAlg.ofOK a) = ψ a :=
            fun a => CuspAlg.eval_ofOK ψ (t k) a
          simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, hof, hyN] at hc
          rw [Polynomial.eval_map]
          simp only [cuspPy, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
            Polynomial.eval₂_X, Polynomial.eval₂_C]
          linear_combination (1 / 2197 : L) * hc
        have hX_eq : (cuspXy.map ψ).eval (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) =
            XrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k) := by
          have hyN : CuspAlg.evalHom ψ (hf1_t k) cuspYNumCA' = 13 * (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) := by
            have hc := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.2.2.2.2.2.2.2.1
            have hYr : CuspAlg.evalHom ψ (hf1_t k) cuspYrCA = YrPoly.eval₂ ψ (t k) := by
              simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
                cuspYrCA, YrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
                Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
            have hZr : CuspAlg.evalHom ψ (hf1_t k) cuspZrCA = ZrPoly.eval₂ ψ (t k) := by
              simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
                cuspZrCA, ZrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
                Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
            rw [map_mul, map_mul, map_ofNat, hYr, hZr] at hc
            field_simp [hZc_ne k]; linear_combination hc
          have hc := congrArg (CuspAlg.evalHom ψ (hf1_t k)) cusp_F1_certs_CA.2.2.2.2.2.2.2.2.2.1
          have hof : ∀ a : OK13, CuspAlg.evalHom ψ (hf1_t k) (CuspAlg.ofOK a) = ψ a :=
            fun a => CuspAlg.eval_ofOK ψ (t k) a
          have hXr : CuspAlg.evalHom ψ (hf1_t k) cuspXrCA = XrPoly.eval₂ ψ (t k) := by
            simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
              cuspXrCA, XrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
              Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
          have hZr : CuspAlg.evalHom ψ (hf1_t k) cuspZrCA = ZrPoly.eval₂ ψ (t k) := by
            simp only [CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
              cuspZrCA, ZrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
              Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
          simp only [map_add, map_mul, map_pow, map_ofNat, hof, hyN, hXr, hZr] at hc
          rw [Polynomial.eval_map]
          simp only [cuspXy, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
            Polynomial.eval₂_X, Polynomial.eval₂_C]
          have h169 : (169 : L) * ((ψ ⟨-5, -4⟩ * (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) ^ 2 +
              ψ ⟨10, 7⟩ * (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) + ψ ⟨-3, -2⟩) *
              ZrPoly.eval₂ ψ (t k) - XrPoly.eval₂ ψ (t k)) = 0 := by
            linear_combination hc
          have hsub0 : (ψ ⟨-5, -4⟩ * (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) ^ 2 +
              ψ ⟨10, 7⟩ * (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) + ψ ⟨-3, -2⟩) *
              ZrPoly.eval₂ ψ (t k) = XrPoly.eval₂ ψ (t k) :=
            sub_eq_zero.mp ((mul_eq_zero.mp h169).resolve_left (by norm_num))
          exact (eq_div_iff (hZc_ne k)).mpr hsub0
        let liftEv : CuspRing ψ →ₐ[L] L :=
          Ideal.Quotient.liftₐ _ (Polynomial.aeval (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k))) (fun p hp => by
            rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩
            rw [map_mul, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, hY_root, zero_mul])
        have hcomp : liftEv.comp (cuspEv ψ) = evAffPt (XrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k))
            (YrPoly.eval₂ ψ (t k) / ZrPoly.eval₂ ψ (t k)) (hQ_C1 k) := by
          apply AlgHom.toRingHom_injective
          apply AdjoinRoot.ringHom_ext
          · apply Polynomial.ringHom_ext
            · intro c
              change (liftEv.comp (cuspEv ψ)) (algebraMap L (QfAffRing L) c) =
                evAffPt _ _ (hQ_C1 k) (algebraMap L (QfAffRing L) c)
              rw [AlgHom.commutes, AlgHom.commutes]
            · change liftEv (cuspEv ψ (affY L)) = evAffPt _ _ (hQ_C1 k) (affY L)
              rw [cuspEv_affY, evAffPt_affY]; simp [liftEv]
          · change liftEv (cuspEv ψ (affX L)) = evAffPt _ _ (hQ_C1 k) (affX L)
            rw [cuspEv_affX, evAffPt_affX]
            change Polynomial.aeval _ (cuspXy.map ψ) = _
            rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, hX_eq]
        intro r hr
        change evAffPt _ _ (hQ_C1 k) r = 0
        rw [← hcomp]; change liftEv (cuspEv ψ r) = 0
        have hr0 : cuspEv ψ r = 0 := hr
        rw [hr0, map_zero]
      have hfin : FiniteMultiplicity w.asIdeal (cuspIdeal1 ψ) :=
        FiniteMultiplicity.of_prime_left w.prime (cuspIdeal1_ne_bot ψ)
      have hge1 : 1 ≤ multiplicity w.asIdeal (cuspIdeal1 ψ) := by
        rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le]; exact hle_ideal
      change (1 : ℤ) ≤ (multiplicity w.asIdeal (cuspIdeal1 ψ) : ℤ)
      exact_mod_cast hge1
    refine (eq_of_le_and_degDiv_eq ?_ ?_).symm
    · intro v
      simp only [Fin.sum_univ_three, Finsupp.add_apply, Finsupp.single_apply]
      by_cases hv0 : ptPlace (C1_pt 0) = v
      · subst hv0
        simp [show ptPlace (C1_pt 1) ≠ ptPlace (C1_pt 0) from fun h => by have := hC1_inj h; omega,
          show ptPlace (C1_pt 2) ≠ ptPlace (C1_pt 0) from fun h => by have := hC1_inj h; omega]
        exact hle_single 0
      · by_cases hv1 : ptPlace (C1_pt 1) = v
        · subst hv1
          simp [hv0, show ptPlace (C1_pt 2) ≠ ptPlace (C1_pt 1) from fun h => by have := hC1_inj h; omega]
          exact hle_single 1
        · by_cases hv2 : ptPlace (C1_pt 2) = v
          · subst hv2; simp [hv0, hv1]; exact hle_single 2
          · simp [hv0, hv1, hv2]; exact cuspDiv1_nonneg ψ v
    · simp [map_sum, degDiv_single, placeDeg_ptPlace, degDiv_cuspDiv1]
  rw [hmap_cusp, hcusp_split]
  have hdiv_C1 : ∀ k : Fin 3, (7 : ℤ) ≤ divHom 6 (mapV 6 φ F1_V6_K13) hfL (ptPlace (C1_pt k)) := fun k =>
    divHom_F1_ge_7_at_cusp φ (hf1_t k) hfL
  have hdiv_E0 : ∀ j : Fin 3, 0 < divHom 6 (mapV 6 φ F1_V6_K13) hfL (ptPlace (E0_pt j)) := fun j => by
    dsimp only [E0_pt, mkAffPt]
    rw [divHom_ptPlace_pos_iff, evalV_mapV_F1_V6 φ _ _ _ (hQ_E0 j)]
    have hD_ne : (10715609726353 : L) ≠ 0 := by norm_num
    have hscale : F1Eval φ (u j)⁻¹ (yE0Num (u j) / (10715609726353 * u j)) 1 =
        (10715609726353 * u j)⁻¹ ^ 6 * F1Eval φ 10715609726353 (yE0Num (u j)) (10715609726353 * u j) := by
      have h := F1Eval_homog φ (10715609726353 * u j)⁻¹ 10715609726353 (yE0Num (u j)) (10715609726353 * u j)
      have h1 : (10715609726353 * u j)⁻¹ * 10715609726353 = (u j)⁻¹ := by field_simp [hD_ne, hu_ne j]
      have h2 : (10715609726353 * u j)⁻¹ * yE0Num (u j) = yE0Num (u j) / (10715609726353 * u j) := by
        rw [div_eq_inv_mul]
      have h3 : (10715609726353 * u j)⁻¹ * (10715609726353 * u j) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero hD_ne (hu_ne j))
      rw [h1, h2, h3] at h; exact h
    rw [hscale, F1Eval, F1aPoly_E0_dvd (u j), F1bPoly_E0_dvd (u j), hu_root j]; ring
  change divHom 6 (mapV 6 φ F1_V6_K13) hfL =
      (7 : ℤ) • ∑ k : Fin 3, Finsupp.single (ptPlace (C1_pt k)) 1 +
      ∑ j : Fin 3, Finsupp.single (ptPlace (E0_pt j)) 1
  refine divHom_eq_of_le_and_deg hfL (fun v => ?_) ?_
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Finsupp.single_apply]
    by_cases hc0 : ptPlace (C1_pt 0) = v
    · subst hc0
      simp [show ptPlace (C1_pt 1) ≠ ptPlace (C1_pt 0) from fun h => by have := hC1_inj h; omega,
        show ptPlace (C1_pt 2) ≠ ptPlace (C1_pt 0) from fun h => by have := hC1_inj h; omega,
        (hC1_ne_E0 0 0).symm, (hC1_ne_E0 0 1).symm, (hC1_ne_E0 0 2).symm]
      exact hdiv_C1 0
    · by_cases hc1 : ptPlace (C1_pt 1) = v
      · subst hc1
        simp [hc0, show ptPlace (C1_pt 2) ≠ ptPlace (C1_pt 1) from fun h => by have := hC1_inj h; omega,
          (hC1_ne_E0 1 0).symm, (hC1_ne_E0 1 1).symm, (hC1_ne_E0 1 2).symm]
        exact hdiv_C1 1
      · by_cases hc2 : ptPlace (C1_pt 2) = v
        · subst hc2
          simp [hc0, hc1, (hC1_ne_E0 2 0).symm, (hC1_ne_E0 2 1).symm, (hC1_ne_E0 2 2).symm]
          exact hdiv_C1 2
        · by_cases he0 : ptPlace (E0_pt 0) = v
          · subst he0
            simp [hc0, hc1, hc2,
              show ptPlace (E0_pt 1) ≠ ptPlace (E0_pt 0) from fun h => by have := hE0_inj h; omega,
              show ptPlace (E0_pt 2) ≠ ptPlace (E0_pt 0) from fun h => by have := hE0_inj h; omega]
            have := hdiv_E0 0; omega
          · by_cases he1 : ptPlace (E0_pt 1) = v
            · subst he1
              simp [hc0, hc1, hc2, he0,
                show ptPlace (E0_pt 2) ≠ ptPlace (E0_pt 1) from fun h => by have := hE0_inj h; omega]
              have := hdiv_E0 1; omega
            · by_cases he2 : ptPlace (E0_pt 2) = v
              · subst he2; simp [hc0, hc1, hc2, he0, he1]
                have := hdiv_E0 2; omega
              · simp [hc0, hc1, hc2, he0, he1, he2]; exact divHom_nonneg 6 _ _ v
  · simp [map_sum, map_zsmul, degDiv_single, placeDeg_ptPlace]

/-- Polymorphic helper for `divFuncRaw_F1_ratio` (avoids unifying `AlgebraicClosure K13` inside `ring`/`field_simp`). -/
private lemma divFuncRaw_F1_ratio_aux {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) :
    divFuncRaw F1_ratio_K13 = (7 : ℤ) • (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) := by
  let φ' : K13 →+* L := φ.comp K13.sigma.toRingHom
  obtain ⟨u, hV1, hV2, hV3, hfac⟩ := exists_roots_cubic (L := L)
    (d := (121916471325386370 : L)) (e1 := 3950999706420908813)
    (e2 := 7082593119012560110) (e3 := 2069074652886273017)
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hu_root : ∀ j : Fin 3, pE0Poly (u j) = 0 := fun j => by
    have h := hfac (u j)
    have h0 : (121916471325386370 : L) * (u j - u 0) * (u j - u 1) * (u j - u 2) = 0 := by
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl | rfl <;> ring
    rw [h0] at h; exact h
  have hu_ne : ∀ j : Fin 3, u j ≠ 0 := fun j h0 => by
    have h := hu_root j
    rw [h0] at h
    unfold pE0Poly at h
    simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero,
      sub_zero, add_zero, zero_sub] at h
    exact absurd (neg_eq_zero.mp h) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hderiv0 : pE0Deriv (u i) = 0 := by
      have hderiv : ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m →
          pE0Deriv (u k) = 121916471325386370 * ((u k - u l) * (u k - u m)) := by
        intro k l m hkl hkm hlm
        have hperm := symm_fin3 u hkl hkm hlm
        unfold pE0Deriv
        linear_combination 2 * u k * hV1 - hV2 + 243832942650772740 * u k * hperm.1 -
          121916471325386370 * hperm.2
      have hex_m : ∃ m : Fin 3, m ≠ i ∧ m ≠ j := by
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | exact ⟨0, by decide, by decide⟩ |
            exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
      rcases hex_m with ⟨m, hmi, hmj⟩
      have hd := hderiv i j m hne hmi.symm hmj.symm
      rw [← hij, sub_self, zero_mul, mul_zero] at hd; exact hd
    have hb := pE0_bezout (u i)
    rw [hu_root i, hderiv0, mul_zero, mul_zero, add_zero] at hb
    exact absurd (neg_eq_zero.mp hb.symm) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hQ_E0 : ∀ j : Fin 3, qfPoly (u j)⁻¹ (yE0Num (u j) / (10715609726353 * u j)) 1 = 0 := fun j => by
    have hD_ne : (10715609726353 : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h := qfPoly_homog (10715609726353 * u j)⁻¹ (10715609726353 : L) (yE0Num (u j)) (10715609726353 * u j)
    have h1 : (10715609726353 * u j)⁻¹ * 10715609726353 = (u j)⁻¹ := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hD_ne, mul_one]
    have h2 : (10715609726353 * u j)⁻¹ * yE0Num (u j) = yE0Num (u j) / (10715609726353 * u j) := by
      rw [div_eq_inv_mul]
    have h3 : (10715609726353 * u j)⁻¹ * (10715609726353 * u j) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero hD_ne (hu_ne j))
    rw [h1, h2, h3, qfPoly_E0_dvd (u j), hu_root j, zero_mul, mul_zero] at h
    exact h
  have h1 := divHom_F1_over_algClosed φ u hu_ne hu_inj hu_root hQ_E0
  have h2 := divHom_F1_over_algClosed φ' u hu_ne hu_inj hu_root hQ_E0
  have hmap_comp : ∀ (g : K13 →+* L) (f : K13 →+* K13) (v : V 6 K13),
      mapV 6 (g.comp f) v = mapV 6 g (mapV 6 f v) := fun _ _ _ => rfl
  have hmap_F1Conj : mapV 6 φ' F1_V6_K13 = mapV 6 φ F1Conj_V6_K13 := by
    rw [← mapV_sigma_F1_V6]
    exact hmap_comp φ K13.sigma.toRingHom F1_V6_K13
  have hmap_C2 : mapDiv φ' (cuspDiv1 K13.ofOK) = mapDiv φ (cuspDiv2 K13.ofOK) := by
    have hcomp : φ'.comp K13.ofOK = (φ.comp K13.ofOK).comp OK13.conj.toRingHom := by
      ext a
      change φ (K13.sigma (K13.ofOK a)) = φ (K13.ofOK (OK13.conj a))
      rw [K13.sigma_ofOK]
    rw [← redDiv_OK13_cuspDiv1 K13.ofOK, redDiv_OK13, ← specDiv_comp_mapDiv K13.ofOK φ', hcomp]
    change redDiv_OK13 ((φ.comp K13.ofOK).comp OK13.conj.toRingHom) (cuspDiv1 K13.ofOK) = _
    rw [redDiv_OK13_cuspDiv1]
    change cuspDiv2 (φ.comp K13.ofOK) = _
    rw [← redDiv_OK13_cuspDiv2 (φ.comp K13.ofOK), redDiv_OK13,
      specDiv_comp_mapDiv K13.ofOK φ]
    change mapDiv φ (redDiv_OK13 K13.ofOK (cuspDiv2 K13.ofOK)) = _
    rw [redDiv_OK13_cuspDiv2]
  have hdiv_ratio : divFuncRaw F1_ratio_K13 =
      divHom 6 F1_V6_K13 F1_V6_K13_ne_zero - divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero := by
    ext v
    rw [F1_ratio_K13, divHom, divHom]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, divFuncRaw_apply, ordAt_div, Finsupp.smul_apply]
    ring
  apply mapDiv_injective φ
  rw [hdiv_ratio, map_sub, mapDiv_divHom, mapDiv_divHom, h1]
  have hdiv_congr : ∀ {f g : V 6 L} (hf : f ≠ 0) (hg : g ≠ 0), f = g → divHom 6 f hf = divHom 6 g hg := by
    intro f g hf hg h; subst h; rfl
  have h2' : divHom 6 (mapV 6 φ F1Conj_V6_K13) (by
      intro h0; exact F1Conj_V6_K13_ne_zero (by
        funext m; have hm : φ (F1Conj_V6_K13 m) = 0 := congrFun h0 m
        exact φ.injective (hm.trans (map_zero φ).symm))) =
      (7 : ℤ) • mapDiv φ (cuspDiv2 K13.ofOK) +
      ∑ j : Fin 3, Finsupp.single (ptPlace (mkAffPt (u j)⁻¹ (yE0Num (u j) / (10715609726353 * u j)) (hQ_E0 j))) 1 := by
    rw [← hmap_C2, ← h2]
    exact hdiv_congr _ _ hmap_F1Conj.symm
  rw [h2', map_zsmul, map_sub, zsmul_sub]
  abel

/-- **Exact Principal Divisor of `F₁ / σ(F₁)`**:
`divFuncRaw F1_ratio_K13 = 7 • (C₁ - C₂)` in `Div K13`! -/
theorem divFuncRaw_F1_ratio :
    divFuncRaw F1_ratio_K13 = (7 : ℤ) • (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) :=
  divFuncRaw_F1_ratio_aux (algebraMap K13 (AlgebraicClosure K13))

/-- **Exact 7-Torsion of `[C₁ - C₂]` in `Pic0 K13`**: `7 • [C₁ - C₂] = 0`. -/
theorem seven_smul_cuspDiffPic0 : (7 : ℤ) • cuspDiffPic0 K13.ofOK = 0 := by
  unfold cuspDiffPic0
  rw [← mkPic0_zsmul]
  change QuotientAddGroup.mk (⟨(7 : ℤ) • (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK), _⟩ : Div0 K13) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨F1_ratio_K13, Subtype.ext divFuncRaw_F1_ratio⟩

/-! ## Section 4: Global `T₂` Norm Constant `t2Norm_F1_ratio` & Kummer Evaluations -/

private lemma F1Conj_ne_zero_on_T2_P4 {L : Type*} [Field L] [CharZero L] (φ : K13 →+* L)
    {z : L} (hz : z ^ 2 - 6 * z + 1 = 0) :
    F1ConjEval φ 1 ((3 * z ^ 2 - 12 * z + 5) / 4) z ≠ 0 := by
  have hy : (3 * z ^ 2 - 12 * z + 5) / 4 = (3 * z + 1) / 2 := by
    have h4 : (4 : L) ≠ 0 := by norm_num
    have h2 : (2 : L) ≠ 0 := by norm_num
    field_simp [h4, h2]; linear_combination 6 * hz
  rw [hy]
  set w : L := φ (K13.ofOK OK13.w)
  have hw : w ^ 2 - w - 3 = 0 := by
    have h1 : w ^ 2 = w + 3 := by
      dsimp only [w]; rw [← map_pow, ← map_pow, OK13.w_sq, map_add, map_add, map_ofNat, map_ofNat]
    linear_combination h1
  have hhom : F1ConjEval φ 2 (3 * z + 1) (2 * z) = 64 * F1ConjEval φ 1 ((3 * z + 1) / 2) z := by
    have h := F1ConjEval_homog φ (2 : L) 1 ((3 * z + 1) / 2) z
    have h2 : (2 : L) * ((3 * z + 1) / 2) = 3 * z + 1 := by ring
    rw [mul_one, h2] at h; linear_combination h
  have ha : F1aPoly (2 : L) (3 * z + 1) (2 * z) =
      (z ^ 2 - 6 * z + 1) * (-17813876186636 - 3056364477696 * z - 524595372396 * z ^ 2 -
        88725209088 * z ^ 3 - 16965671800 * z ^ 4) +
      32 * (556684832044 - 3244596621638 * z) := by unfold F1aPoly; ring
  have hb : F1bPoly (2 : L) (3 * z + 1) (2 * z) =
      (z ^ 2 - 6 * z + 1) * (8168052907018 + 1401421006834 * z + 240543247354 * z ^ 2 +
        40308230430 * z ^ 3 + 6844108860 * z ^ 4) +
      32 * (-255252031693 + 1487718136399 * z) := by unfold F1bPoly; ring
  set fc : L := (556684832044 - 3244596621638 * z) + (1 - w) * (-255252031693 + 1487718136399 * z)
  have hfc_eq : 2 * F1ConjEval φ 1 ((3 * z + 1) / 2) z = fc := by
    have h1 : 64 * F1ConjEval φ 1 ((3 * z + 1) / 2) z = 32 * fc := by
      rw [← hhom]; dsimp only [F1ConjEval, fc]; rw [ha, hb, hz]; ring
    linear_combination (1 / 32 : L) * h1
  have hnorm : fc * (w * (247336245694026096816955883748 * z - 1441581283329564635510931443132) +
      322247667567233182196619630188 * z - 1878197046548980457466540360396) =
      (-22811073800821647496505778021136 : L) := by
    dsimp only [fc]
    linear_combination
      (-367966618507841693123793553193772651343452 * w ^ 2 -
       913953428131670329101338393911026740008784 * w -
       566149994067321461327894798550945796794932) * hz +
      (67087368048216465287223493160160976 - 11519592269414931985735417900673680 * z) * hw
  intro h0
  rw [h0, mul_zero] at hfc_eq
  rw [← hfc_eq, zero_mul] at hnorm
  norm_num at hnorm

/-- Polymorphic helper for `t2Norm_F1_ratio` (evaluates constant `c` at `P4` over any algebraically closed char-0 `L`). -/
private lemma t2Norm_F1_ratio_eval_aux {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) {c : K13}
    (hc : (t2Norm K13 F1_ratio_K13 * F1_ratio_K13 ^ 3).val = algebraMap K13 (QfFuncField K13) c)
    (hdivH : divFuncRaw (t2Norm K13 F1_ratio_K13 * F1_ratio_K13 ^ 3) = 0) :
    c = (K13.ofOK OK13.eps13) ^ (-12 : ℤ) := by
  let H : (QfFuncField K13)ˣ := t2Norm K13 F1_ratio_K13 * F1_ratio_K13 ^ 3
  apply φ.injective
  have hcL : mapFunc φ H.val = algebraMap L (QfFuncField L) (φ c) := by
    rw [hc, mapFunc_algebraMap]
  have hHL_unit : mapFuncU φ H =
      t2Norm L (mapFuncU φ F1_ratio_K13) * (mapFuncU φ F1_ratio_K13) ^ 3 := by
    dsimp only [H]
    rw [map_mul, map_pow, mapFuncU_t2Norm]
  let f1L := mapV 6 φ F1_V6_K13
  let f1cL := mapV 6 φ F1Conj_V6_K13
  have hf1L : f1L ≠ 0 := fun h0 => F1_V6_K13_ne_zero (by
    funext m; have hm : φ (F1_V6_K13 m) = 0 := congrFun h0 m
    exact φ.injective (hm.trans (map_zero φ).symm))
  have hf1cL : f1cL ≠ 0 := fun h0 => F1Conj_V6_K13_ne_zero (by
    funext m; have hm : φ (F1Conj_V6_K13 m) = 0 := congrFun h0 m
    exact φ.injective (hm.trans (map_zero φ).symm))
  have huL_eq : mapFuncU φ F1_ratio_K13 = toFuncFieldUnit 6 f1L hf1L / toFuncFieldUnit 6 f1cL hf1cL := by
    ext; change mapFunc φ (toFuncField 6 F1_V6_K13 / toFuncField 6 F1Conj_V6_K13) =
      toFuncField 6 f1L / toFuncField 6 f1cL
    rw [map_div₀, mapFunc_toFuncField, mapFunc_toFuncField]
  obtain ⟨r1, r2, hr_sum, hr_prod, hr_fac⟩ := exists_roots_quadratic (L := L)
    (a := (1 : L)) (b := -6) (c := 1) one_ne_zero
  let z : Fin 3 → L := ![1, r1, r2]
  have hden : t2Den (1 : L) 1 1 = 5 := by simp [t2Den]; norm_num
  have he1 : t2E1z (1 : L) 1 1 = 35 := by simp [t2E1z]; norm_num
  have he2 : t2E2z (1 : L) 1 1 = 35 := by simp [t2E2z]; norm_num
  have he3 : t2E3z (1 : L) 1 1 = 5 := by simp [t2E3z]; norm_num
  have hp3 : t2P3 (1 : L) 1 1 = 32 := by simp [t2P3]; norm_num
  have hr_sum' : r1 + r2 = 6 := by rw [hr_sum]; norm_num
  have hr_prod' : r1 * r2 = 1 := by rw [hr_prod]; norm_num
  have hquad_r1 : r1 ^ 2 - 6 * r1 + 1 = 0 := by
    have := hr_fac r1; simp only [sub_self, mul_zero, zero_mul, one_mul] at this; linear_combination this
  have hquad_r2 : r2 ^ 2 - 6 * r2 + 1 = 0 := by
    have := hr_fac r2; simp only [sub_self, mul_zero, one_mul] at this; linear_combination this
  have hz_ne : ∀ k : Fin 3, z k ≠ 0 := fun k h0 => by
    fin_cases k
    · dsimp [z] at h0; norm_num at h0
    · dsimp [z] at h0; rw [h0] at hquad_r1; norm_num at hquad_r1
    · dsimp [z] at h0; rw [h0] at hquad_r2; norm_num at hquad_r2
  have hr1_ne_r2 : r1 ≠ r2 := fun h => by
    have hdisc : (r1 - r2) ^ 2 = (r1 + r2) ^ 2 - 4 * (r1 * r2) := by ring
    rw [hr_sum', hr_prod', h, sub_self] at hdisc; norm_num at hdisc
  have hr1_ne_1 : (1 : L) ≠ r1 := fun h => by rw [← h] at hquad_r1; norm_num at hquad_r1
  have hr2_ne_1 : (1 : L) ≠ r2 := fun h => by rw [← h] at hquad_r2; norm_num at hquad_r2
  have hz_inj : Function.Injective z := fun i j hij => by
    fin_cases i <;> fin_cases j <;> dsimp [z] at hij <;>
      first | rfl | exact absurd hij hr1_ne_1 | exact absurd hij.symm hr1_ne_1 |
        exact absurd hij hr2_ne_1 | exact absurd hij.symm hr2_ne_1 |
        exact absurd hij hr1_ne_r2 | exact absurd hij.symm hr1_ne_r2
  let y : Fin 3 → L := fun k => (3 * z k ^ 2 - 12 * z k + 5) / 4
  have hY : ∀ k : Fin 3, t2YRel (1 : L) 1 1 (y k) (z k) = 0 := fun k => by
    rw [(t2_at_P4 (y k) (z k)).2]; dsimp only [y]; ring
  have hV1 : t2Den (1 : L) 1 1 * (z 0 + z 1 + z 2) = t2E1z (1 : L) 1 1 := by
    rw [hden, he1]; dsimp [z]; linear_combination 5 * hr_sum'
  have hV2 : t2Den (1 : L) 1 1 * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) = t2E2z (1 : L) 1 1 := by
    rw [hden, he2]; dsimp [z]; linear_combination 5 * hr_sum' + 5 * hr_prod'
  have hV3 : t2Den (1 : L) 1 1 * (z 0 * z 1 * z 2) = t2E3z (1 : L) 1 1 := by
    rw [hden, he3]; dsimp [z]; linear_combination 5 * hr_prod'
  have hT2_nr := (T2Place_and_normRes_of_simple_roots (x0 := (1 : L)) (y0 := 1) (z0 := 1)
    (Or.inl one_ne_zero) (by unfold qfPoly; ring) (by rw [hden]; norm_num) (by rw [hp3]; norm_num)
    z y hz_ne hz_inj hV1 hV2 hV3 hY).2
  have hQ_all : ∀ k : Fin 3, qfPoly 1 (y k) (z k) = 0 := fun k =>
    t2_incidence_proj (by unfold qfPoly; ring)
      (by rw [(t2_at_P4 (y k) (z k)).1]; fin_cases k <;> dsimp [z]
          · ring
          · rw [hquad_r1, mul_zero]
          · rw [hquad_r2, mul_zero])
      (hY k) (by rw [hden]; norm_num) (by rw [hp3]; norm_num)
  have hQ_aff : ∀ k : Fin 3, qfPoly (z k)⁻¹ (y k / z k) 1 = 0 := fun k => by
    have h2 := qfPoly_homog (z k)⁻¹ 1 (y k) (z k)
    rw [hQ_all k, mul_zero, mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (hz_ne k)] at h2; exact h2
  have hFcP : F1ConjEval φ 1 1 1 ≠ 0 := by
    have h1 : F1ConjEval (RingHom.id K13) (1 : K13) 1 1 = K13.sigma (K13.ofOK (F1_sextic 1 1 1)) := by
      simpa using F1ConjEval_int 1 1 1
    have h2 : F1ConjEval φ 1 1 1 = φ (F1ConjEval (RingHom.id K13) 1 1 1) := by
      simp [F1ConjEval, map_F1aPoly, map_F1bPoly]
    rw [h2, h1, F1_sextic_P4, K13.sigma_ofOK]
    intro h0
    exact (by decide : OK13.conj ⟨3227337, -1403190⟩ ≠ 0)
      ((K13.ofOK_eq_zero_iff _).mp (φ.injective (h0.trans (map_zero φ).symm)))
  have hFcQ : ∀ k : Fin 3, F1ConjEval φ 1 (y k) (z k) ≠ 0 := fun k => by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · have hz0 : z 0 = 1 := rfl
      have hy0 : y 0 = -1 := by dsimp only [y]; rw [hz0]; norm_num
      rw [hz0, hy0]
      have h1 : F1ConjEval (RingHom.id K13) (1 : K13) (-1) 1 = K13.sigma (K13.ofOK (F1_sextic 1 (-1) 1)) := by
        simpa using F1ConjEval_int 1 (-1) 1
      have h2 : F1ConjEval φ 1 (-1) 1 = φ (F1ConjEval (RingHom.id K13) 1 (-1) 1) := by
        simp [F1ConjEval, map_F1aPoly, map_F1bPoly]
      rw [h2, h1, F1_sextic_P5, K13.sigma_ofOK]
      intro h0
      exact (by decide : OK13.conj ⟨-13161575, 0⟩ ≠ 0)
        ((K13.ofOK_eq_zero_iff _).mp (φ.injective (h0.trans (map_zero φ).symm)))
    · exact F1Conj_ne_zero_on_T2_P4 φ hquad_r1
    · exact F1Conj_ne_zero_on_T2_P4 φ hquad_r2
  have hFP : F1Eval φ 1 1 1 ≠ 0 := by
    have h1 := F1Eval_OK13 1 1 1
    have h2 : F1Eval φ 1 1 1 = φ (F1Eval (RingHom.id K13) 1 1 1) := by
      simp [F1Eval, map_F1aPoly, map_F1bPoly]
    simp only [map_one, F1_sextic_P4] at h1
    rw [h2, h1]
    intro h0
    exact (by decide : (⟨3227337, -1403190⟩ : OK13) ≠ 0)
      ((K13.ofOK_eq_zero_iff _).mp (φ.injective (h0.trans (map_zero φ).symm)))
  have hFQ : ∀ k : Fin 3, F1Eval φ 1 (y k) (z k) ≠ 0 := by
    have hnorm := t2_F1_norm_eq φ (by unfold qfPoly; ring) (by rw [hden]; norm_num)
      (by rw [hp3]; norm_num) hV1 hV2 hV3 hY hFcP hFcQ
    have heps_ne : φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ)) ≠ 0 := by
      rw [map_zpow₀]; exact zpow_ne_zero _ (fun h0 =>
        (by decide : OK13.eps13 ≠ 0) ((K13.ofOK_eq_zero_iff _).mp (φ.injective (h0.trans (map_zero φ).symm))))
    intro k hk0
    have hprod0 : (∏ i : Fin 3, F1Eval φ 1 (y i) (z i) / F1ConjEval φ 1 (y i) (z i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk0, zero_div])
    rw [hprod0, zero_mul] at hnorm; exact heps_ne hnorm.symm
  have hord_uL : ∀ (P : QfPoint L) {x0 y0 z0 : L} {hne : x0 ≠ 0 ∨ y0 ≠ 0 ∨ z0 ≠ 0} {hQ : qfPoly x0 y0 z0 = 0},
      P = mkPt x0 y0 z0 hne hQ → F1Eval φ x0 y0 z0 ≠ 0 → F1ConjEval φ x0 y0 z0 ≠ 0 →
      ordAt (ptPlace P) (mapFuncU φ F1_ratio_K13) = 0 := by
    intro P x0 y0 z0 hne hQ hP hA hB
    rw [huL_eq, hP]
    have hA0 : divHom 6 f1L hf1L (ptPlace (mkPt x0 y0 z0 hne hQ)) = 0 := by
      have hge : (0 : ℤ) ≤ divHom 6 f1L hf1L (ptPlace (mkPt x0 y0 z0 hne hQ)) :=
        divHom_nonneg 6 f1L hf1L (ptPlace (mkPt x0 y0 z0 hne hQ))
      have hnot : ¬ (0 < divHom 6 f1L hf1L (ptPlace (mkPt x0 y0 z0 hne hQ))) := by
        rw [divHom_ptPlace_pos_iff, evalV_mapV_F1_V6 φ _ _ _ hQ]; exact hA
      omega
    have hB0 : divHom 6 f1cL hf1cL (ptPlace (mkPt x0 y0 z0 hne hQ)) = 0 := by
      have hge : (0 : ℤ) ≤ divHom 6 f1cL hf1cL (ptPlace (mkPt x0 y0 z0 hne hQ)) :=
        divHom_nonneg 6 f1cL hf1cL (ptPlace (mkPt x0 y0 z0 hne hQ))
      have hnot : ¬ (0 < divHom 6 f1cL hf1cL (ptPlace (mkPt x0 y0 z0 hne hQ))) := by
        rw [divHom_ptPlace_pos_iff, evalV_mapV_F1Conj_V6 φ _ _ _ hQ]; exact hB
      omega
    have hdiff : divFuncRaw (toFuncFieldUnit 6 f1L hf1L / toFuncFieldUnit 6 f1cL hf1cL)
        (ptPlace (mkPt x0 y0 z0 hne hQ)) =
        divHom 6 f1L hf1L (ptPlace (mkPt x0 y0 z0 hne hQ)) -
        divHom 6 f1cL hf1cL (ptPlace (mkPt x0 y0 z0 hne hQ)) := by
      rw [divHom, divHom, Finsupp.add_apply, Finsupp.add_apply, divFuncRaw_apply,
        divFuncRaw_apply, divFuncRaw_apply, ordAt_div]; ring
    rw [divFuncRaw_apply] at hdiff; omega
  have hord_Q : ∀ k : Fin 3, ordAt (ptPlace (mkAffPt (z k)⁻¹ (y k / z k) (hQ_aff k)))
      (mapFuncU φ F1_ratio_K13) = 0 := fun k => by
    refine hord_uL _ rfl ?_ ?_
    · have h := F1Eval_homog φ (z k)⁻¹ 1 (y k) (z k)
      rw [mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (hz_ne k)] at h
      rw [h]; exact mul_ne_zero (pow_ne_zero 6 (inv_ne_zero (hz_ne k))) (hFQ k)
    · have h := F1ConjEval_homog φ (z k)⁻¹ 1 (y k) (z k)
      rw [mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (hz_ne k)] at h
      rw [h]; exact mul_ne_zero (pow_ne_zero 6 (inv_ne_zero (hz_ne k))) (hFcQ k)
  have hord_P4 : ordAt (ptPlace (P4_pt L)) (mapFuncU φ F1_ratio_K13) = 0 :=
    hord_uL (P4_pt L) rfl hFP hFcP
  have hord_t2 : 0 ≤ ordAt (ptPlace (P4_pt L)) (t2Norm L (mapFuncU φ F1_ratio_K13)) := by
    have hpowL : divFuncRaw ((mapFuncU φ F1_ratio_K13) ^ 3) = (3 : ℤ) • divFuncRaw (mapFuncU φ F1_ratio_K13) := by
      ext v; simp [divFuncRaw_apply, ordAt_pow]
    have h1 : divFuncRaw (t2Norm L (mapFuncU φ F1_ratio_K13)) =
        -(3 : ℤ) • divFuncRaw (mapFuncU φ F1_ratio_K13) := by
      have h0 := congrArg (mapDiv φ) hdivH
      rw [map_zero, mapDiv_divFuncRaw, hHL_unit, divFuncRaw_mul, hpowL] at h0
      simpa only [neg_smul] using eq_neg_of_add_eq_zero_left h0
    have hv := congrFun (congrArg DFunLike.coe h1) (ptPlace (P4_pt L))
    simp only [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul, hord_P4, mul_zero] at hv
    omega
  have hnr_LHS : normRes (ptPlace (P4_pt L)) (mapFuncU φ H).val = φ c := by
    change normRes (ptPlace (P4_pt L)) (mapFunc φ H.val) = φ c
    rw [hcL, normRes_const, placeDeg_ptPlace, pow_one]
  have hnr_uL_P4 : normRes (ptPlace (P4_pt L)) (mapFuncU φ F1_ratio_K13).val =
      F1Eval φ 1 1 1 / F1ConjEval φ 1 1 1 := by
    rw [huL_eq]
    change normRes (ptPlace (P4_pt L)) (toFuncField 6 f1L / toFuncField 6 f1cL) = _
    rw [P4_pt, normRes_ptPlace_divHomRatio f1L f1cL (Or.inl one_ne_zero) (by unfold qfPoly; ring)
      (by rw [evalV_mapV_F1Conj_V6 φ _ _ _ (by unfold qfPoly; ring)]; exact hFcP),
      evalV_mapV_F1_V6 φ _ _ _ (by unfold qfPoly; ring),
      evalV_mapV_F1Conj_V6 φ _ _ _ (by unfold qfPoly; ring)]
  have hnr_uL_Q : ∀ k : Fin 3,
      normRes (ptPlace (mkAffPt (z k)⁻¹ (y k / z k) (hQ_aff k))) (mapFuncU φ F1_ratio_K13).val =
      F1Eval φ 1 (y k) (z k) / F1ConjEval φ 1 (y k) (z k) := fun k => by
    rw [huL_eq]
    change normRes (ptPlace (mkAffPt (z k)⁻¹ (y k / z k) (hQ_aff k))) (toFuncField 6 f1L / toFuncField 6 f1cL) = _
    have hA : evalV 6 f1L (z k)⁻¹ (y k / z k) 1 = (z k)⁻¹ ^ 6 * F1Eval φ 1 (y k) (z k) := by
      rw [evalV_mapV_F1_V6 φ _ _ _ (hQ_aff k)]
      have h := F1Eval_homog φ (z k)⁻¹ 1 (y k) (z k)
      rwa [mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (hz_ne k)] at h
    have hB : evalV 6 f1cL (z k)⁻¹ (y k / z k) 1 = (z k)⁻¹ ^ 6 * F1ConjEval φ 1 (y k) (z k) := by
      rw [evalV_mapV_F1Conj_V6 φ _ _ _ (hQ_aff k)]
      have h := F1ConjEval_homog φ (z k)⁻¹ 1 (y k) (z k)
      rwa [mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (hz_ne k)] at h
    have hB_ne : evalV 6 f1cL (z k)⁻¹ (y k / z k) 1 ≠ 0 := by
      rw [hB]; exact mul_ne_zero (pow_ne_zero 6 (inv_ne_zero (hz_ne k))) (hFcQ k)
    rw [mkAffPt, normRes_ptPlace_divHomRatio f1L f1cL (Or.inr (Or.inr one_ne_zero)) (hQ_aff k) hB_ne,
      hA, hB, mul_div_mul_left _ _ (pow_ne_zero 6 (inv_ne_zero (hz_ne k)))]
  have hnr_pow3 : normRes (ptPlace (P4_pt L)) ((mapFuncU φ F1_ratio_K13) ^ 3).val =
      (normRes (ptPlace (P4_pt L)) (mapFuncU φ F1_ratio_K13).val) ^ 3 := by
    have h1 := normRes_zpow (ptPlace (P4_pt L)) hord_P4 3
    simpa only [zpow_ofNat] using h1
  have hord_pow3 : 0 ≤ ordAt (ptPlace (P4_pt L)) ((mapFuncU φ F1_ratio_K13) ^ 3) := by
    rw [ordAt_pow, hord_P4, mul_zero]
  rw [← hnr_LHS, hHL_unit, Units.val_mul, normRes_mul _ hord_t2 hord_pow3, hnr_pow3, hnr_uL_P4]
  rw [show ptPlace (P4_pt L) = ptPlace (mkPt (1 : L) 1 1 (Or.inl one_ne_zero) (by unfold qfPoly; ring)) from rfl,
    hT2_nr (mapFuncU φ F1_ratio_K13) (fun k => hord_Q k)]
  simp_rw [hnr_uL_Q]
  exact t2_F1_norm_eq φ (by unfold qfPoly; ring) (by rw [hden]; norm_num) (by rw [hp3]; norm_num)
    hV1 hV2 hV3 hY hFcP hFcQ

/-- **Exact Global `T₂` Norm Constant for `F₁ / σ(F₁)`**:
`t2Norm K13 F1_ratio_K13 * F1_ratio_K13 ^ 3 = ε₁₃⁻¹²` as an equality in `(QfFuncField K13)ˣ`! -/
theorem t2Norm_F1_ratio :
    (t2Norm K13 F1_ratio_K13 * F1_ratio_K13 ^ 3).val =
      algebraMap K13 (QfFuncField K13) ((K13.ofOK OK13.eps13) ^ (-12 : ℤ)) := by
  let H : (QfFuncField K13)ˣ := t2Norm K13 F1_ratio_K13 * F1_ratio_K13 ^ 3
  have hdivH : divFuncRaw H = 0 := by
    have hpow : divFuncRaw (F1_ratio_K13 ^ 3) = (3 : ℤ) • divFuncRaw F1_ratio_K13 := by
      ext v; simp [divFuncRaw_apply, ordAt_pow]
    dsimp only [H]
    rw [divFuncRaw_mul, hpow, ← T2Div_divFuncRaw, divFuncRaw_F1_ratio,
      map_zsmul, map_sub, T2Div_cuspDiv1_K13, T2Div_cuspDiv2_K13]
    ext v
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.zero_apply,
      smul_eq_mul]
    ring
  have hH_mem : H.val ∈ rrSpace (0 : Div K13) := by
    intro _ v
    have h0 := congrFun (congrArg DFunLike.coe hdivH) v
    simp only [divFuncRaw_apply, Finsupp.zero_apply] at h0 ⊢
    rw [show Units.mk0 H.val _ = H from Units.ext rfl, h0]; norm_num
  obtain ⟨c, hc⟩ := (mem_rrSpace_zero_iff H.val).mp hH_mem
  rw [← hc]
  congr 1
  exact t2Norm_F1_ratio_eval_aux (algebraMap K13 (AlgebraicClosure K13)) hc.symm hdivH

/-- Helper: `evalDiv F1_ratio_K13` on `ptPlace P - ptPlace P₀` equals `phi7Div` for integral `(x, y, z)`. -/
private lemma evalDiv_F1_ratio_int {x y z : ℤ}
    (hne : (x : K13) ≠ 0 ∨ (y : K13) ≠ 0 ∨ (z : K13) ≠ 0) (hQ : qfPoly (x : K13) y z = 0)
    (hF : F1_sextic (x : OK13) (y : OK13) (z : OK13) ≠ 0) :
    evalDiv F1_ratio_K13
        (Finsupp.single (ptPlace (mkPt (x : K13) y z hne hQ)) 1 -
         Finsupp.single (Place.inf .P0) 1) =
      phi7Div (x : OK13) (y : OK13) (z : OK13) := by
  have hQ0 : qfPoly (1 : K13) 0 0 = 0 := by unfold qfPoly; ring
  have hP0 : Place.inf .P0 = ptPlace (mkPt (1 : K13) 0 0 (Or.inl one_ne_zero) hQ0) := (ptPlace_P0 K13).symm
  have hA1 : evalV 6 F1_V6_K13 (x : K13) y z = K13.ofOK (F1_sextic (x : OK13) (y : OK13) (z : OK13)) := by
    rw [evalV_F1_V6_K13 _ _ _ hQ]
    simpa only [map_intCast] using F1Eval_OK13 (x : OK13) (y : OK13) (z : OK13)
  have hB1 : evalV 6 F1Conj_V6_K13 (x : K13) y z =
      K13.sigma (K13.ofOK (F1_sextic (x : OK13) (y : OK13) (z : OK13))) := by
    rw [evalV_F1Conj_V6_K13 _ _ _ hQ]; exact F1ConjEval_int x y z
  have hA0 : evalV 6 F1_V6_K13 (1 : K13) 0 0 = K13.ofOK (F1_sextic 1 0 0) := by
    rw [evalV_F1_V6_K13 _ _ _ hQ0]
    simpa only [map_one, map_zero] using F1Eval_OK13 1 0 0
  have hB0 : evalV 6 F1Conj_V6_K13 (1 : K13) 0 0 = K13.sigma (K13.ofOK (F1_sextic 1 0 0)) := by
    rw [evalV_F1Conj_V6_K13 _ _ _ hQ0]
    simpa only [Int.cast_one, Int.cast_zero] using F1ConjEval_int 1 0 0
  have hA1_ne : evalV 6 F1_V6_K13 (x : K13) y z ≠ 0 := by
    rw [hA1, ne_eq, K13.ofOK_eq_zero_iff]; exact hF
  have hB1_ne : evalV 6 F1Conj_V6_K13 (x : K13) y z ≠ 0 := by
    rw [hB1, K13.sigma_ofOK, ne_eq, K13.ofOK_eq_zero_iff]
    intro h0; exact hF (OK13.conj.injective (h0.trans (map_zero _).symm))
  have hA0_ne : evalV 6 F1_V6_K13 (1 : K13) 0 0 ≠ 0 := by
    rw [hA0, F1_sextic_P0_val, ne_eq, K13.ofOK_eq_zero_iff]; decide
  have hB0_ne : evalV 6 F1Conj_V6_K13 (1 : K13) 0 0 ≠ 0 := by
    rw [hB0, F1_sextic_P0_val, K13.sigma_ofOK, ne_eq, K13.ofOK_eq_zero_iff]; decide
  rw [hP0, F1_ratio_K13]
  have h := evalDiv_divHomRatio_ptPlace (A := F1_V6_K13) (B := F1Conj_V6_K13)
    (hne1 := hne) (hQ1 := hQ) (hne2 := Or.inl one_ne_zero) (hQ2 := hQ0) hA1_ne hB1_ne hA0_ne hB0_ne
  dsimp only at h
  rw [h, hA1, hB1, hA0, hB0]; rfl

theorem evalDiv_F1_ratio_D1 :
    evalDiv F1_ratio_K13 (Finsupp.single (ptPlace (P1_pt K13)) 1 - Finsupp.single (Place.inf .P0) 1) =
      (K13.ofOK OK13.eps13) ^ (8 : ℤ) := by
  have h := evalDiv_F1_ratio_int (x := 0) (y := 1) (z := 0)
    (Or.inr (Or.inl (by norm_num))) (by unfold qfPoly; norm_num)
    (by simp only [Int.cast_zero, Int.cast_one]; rw [F1_sextic_P1_val]; decide)
  simpa only [Int.cast_zero, Int.cast_one, P1_pt, phi7Div_D1] using h

theorem evalDiv_F1_ratio_D2 :
    evalDiv F1_ratio_K13 (Finsupp.single (ptPlace (P2_pt K13)) 1 - Finsupp.single (Place.inf .P0) 1) =
      -((K13.ofOK OK13.eps13) ^ (6 : ℤ)) := by
  have h := evalDiv_F1_ratio_int (x := 1) (y := 1) (z := 0)
    (Or.inl (by norm_num)) (by unfold qfPoly; norm_num)
    (by simp only [Int.cast_zero, Int.cast_one]; rw [F1_sextic_P2]; decide)
  simpa only [Int.cast_zero, Int.cast_one, P2_pt, phi7Div_D2] using h

theorem evalDiv_F1_ratio_D4 :
    evalDiv F1_ratio_K13 (Finsupp.single (ptPlace (P4_pt K13)) 1 - Finsupp.single (Place.inf .P0) 1) =
      (K13.ofOK OK13.eps13) ^ (-4 : ℤ) := by
  have h := evalDiv_F1_ratio_int (x := 1) (y := 1) (z := 1)
    (Or.inl (by norm_num)) (by unfold qfPoly; norm_num)
    (by simp only [Int.cast_one]; rw [F1_sextic_P4]; decide)
  simpa only [Int.cast_one, P4_pt, phi7Div_D4] using h

end Stage2
end BdmtvSplitCartan13

end MergedPart0

section MergedPart1

/-!
# Stage 2 Main Entry (`Stage2/Main.lean`)

Aggregates and re-exports the complete Stage 2 algebra, divisor theory, finite-field
reduction, Hecke correspondence `T₂`, Jacobian endomorphisms `T2Endo` and `pi7Endo`,
explicit generator action on `D₁, D₂, D₄`, cusp eigenvector `[C₁ - C₂]`, and the exact
7-descent sextic `F₁ / σ(F₁)` with `div(F₁ / σ(F₁)) = 7(C₁ - C₂)` and
`t2Norm (F₁ / σ(F₁)) * (F₁ / σ(F₁))³ = ε₁₃⁻¹²`.
-/

end MergedPart1
