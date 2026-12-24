import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D34

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/Kubert/TateNormalFormMultiples.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def tateNextX (b c x y : ℚ) : ℚ :=
  (y / x) ^ 2 + (1 - c) * (y / x) + b - x

def tateNextY (b c x y : ℚ) : ℚ :=
  -((y / x) * (tateNextX b c x y - x) + y) -
      (1 - c) * tateNextX b c x y + b

theorem markedStepCoordinates
    (b c x y : ℚ) (hx : x ≠ 0)
    (hxy : (tateNormalCurve b c).toAffine.Nonsingular x y)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ hnext : (tateNormalCurve b c).toAffine.Nonsingular
        (tateNextX b c x y) (tateNextY b c x y),
      WeierstrassCurve.Affine.Point.some x y hxy +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (tateNextX b c x y) (tateNextY b c x y) hnext := by
  let W := tateNormalCurve b c
  have hslope : W.toAffine.slope x 0 y 0 = y / x := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    ring
  have hxnext :
      W.toAffine.addX x 0 (W.toAffine.slope x 0 y 0) =
        tateNextX b c x y := by
    rw [hslope]
    simp [W, tateNormalCurve, tateNextX]
  have hynext :
      W.toAffine.addY x 0 y (W.toAffine.slope x 0 y 0) =
        tateNextY b c x y := by
    rw [hslope]
    simp [W, tateNormalCurve, tateNextX, tateNextY,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]
  have hnext :
      W.toAffine.Nonsingular (tateNextX b c x y) (tateNextY b c x y) := by
    have h :=
      WeierstrassCurve.Affine.nonsingular_add hxy h00
        (fun hpair => hx hpair.left)
    rwa [hxnext, hynext] at h
  refine ⟨hnext, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  exact WeierstrassCurve.Affine.Point.some_eq_some W hxnext hynext

def tateSuccessiveCoordinates (b c : ℚ) : ℕ → ℚ × ℚ
  | 0 => (b, b * c)
  | n + 1 =>
      let Q := tateSuccessiveCoordinates b c n
      (tateNextX b c Q.1 Q.2, tateNextY b c Q.1 Q.2)

def tateSuccessiveX (b c : ℚ) (n : ℕ) : ℚ :=
  (tateSuccessiveCoordinates b c n).1

def tateSuccessiveY (b c : ℚ) (n : ℕ) : ℚ :=
  (tateSuccessiveCoordinates b c n).2

@[simp] lemma tateSuccessiveX_zero (b c : ℚ) :
    tateSuccessiveX b c 0 = b := rfl

@[simp] lemma tateSuccessiveY_zero (b c : ℚ) :
    tateSuccessiveY b c 0 = b * c := rfl

@[simp] lemma tateSuccessiveX_succ (b c : ℚ) (n : ℕ) :
    tateSuccessiveX b c (n + 1) =
      tateNextX b c (tateSuccessiveX b c n) (tateSuccessiveY b c n) := by
  rfl

@[simp] lemma tateSuccessiveY_succ (b c : ℚ) (n : ℕ) :
    tateSuccessiveY b c (n + 1) =
      tateNextY b c (tateSuccessiveX b c n) (tateSuccessiveY b c n) := by
  rfl

theorem nsmul_origin_eq_successiveCoordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (n : ℕ) (hx : ∀ k < n, tateSuccessiveX b c k ≠ 0) :
    ∃ h : (tateNormalCurve b c).toAffine.Nonsingular
        (tateSuccessiveX b c n) (tateSuccessiveY b c n),
      (n + 2) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (tateSuccessiveX b c n) (tateSuccessiveY b c n) h := by
  induction n with
  | zero =>
      simpa using two_nsmul_origin_coordinates b c hb h00
  | succ n ih =>
      have hx' : ∀ k < n, tateSuccessiveX b c k ≠ 0 := by
        intro k hk
        exact hx k (Nat.lt_succ_of_lt hk)
      obtain ⟨hn, hncoord⟩ := ih hx'
      obtain ⟨hsucc, hsucccoord⟩ :=
        markedStepCoordinates b c
          (tateSuccessiveX b c n) (tateSuccessiveY b c n)
          (hx n (Nat.lt_succ_self n)) hn h00
      refine ⟨?_, ?_⟩
      · simpa using hsucc
      · rw [show n + 1 + 2 = (n + 2) + 1 by omega, add_nsmul,
          one_nsmul, hncoord, hsucccoord]
        rfl

structure TateClearedCoordinateDatum where
    xNum : ℚ
    xDen : ℚ
    yNum : ℚ
    yDen : ℚ

def tateClearedNext (b c : ℚ)
    (Q : TateClearedCoordinateDatum) : TateClearedCoordinateDatum :=
  let rNum := Q.yNum * Q.xDen
  let rDen := Q.yDen * Q.xNum
  let nextXNum :=
    rNum ^ 2 * Q.xDen +
      (1 - c) * rNum * rDen * Q.xDen +
      b * rDen ^ 2 * Q.xDen - Q.xNum * rDen ^ 2
  let nextXDen := rDen ^ 2 * Q.xDen
  let nextYNum :=
    -rNum * (nextXNum * Q.xDen - Q.xNum * nextXDen) * Q.yDen -
      Q.yNum * rDen * nextXDen * Q.xDen -
      (1 - c) * nextXNum * rDen * Q.xDen * Q.yDen +
      b * rDen * nextXDen * Q.xDen * Q.yDen
  let nextYDen := rDen * nextXDen * Q.xDen * Q.yDen
  ⟨nextXNum, nextXDen, nextYNum, nextYDen⟩

def tateClearedCoordinates (b c : ℚ) : ℕ → TateClearedCoordinateDatum
  | 0 => ⟨b, 1, b * c, 1⟩
  | n + 1 => tateClearedNext b c (tateClearedCoordinates b c n)

private lemma tateClearedNext_spec
    (b c : ℚ) (Q : TateClearedCoordinateDatum)
    (hxNum : Q.xNum ≠ 0) (hxDen : Q.xDen ≠ 0)
    (hyDen : Q.yDen ≠ 0) :
    let next := tateClearedNext b c Q
    next.xDen ≠ 0 ∧ next.yDen ≠ 0 ∧
      tateNextX b c (Q.xNum / Q.xDen) (Q.yNum / Q.yDen) =
        next.xNum / next.xDen ∧
      tateNextY b c (Q.xNum / Q.xDen) (Q.yNum / Q.yDen) =
        next.yNum / next.yDen := by
  dsimp only [tateClearedNext]
  have hrDen : Q.yDen * Q.xNum ≠ 0 := mul_ne_zero hyDen hxNum
  constructor
  · exact mul_ne_zero (pow_ne_zero 2 hrDen) hxDen
  constructor
  · exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero hrDen
          (mul_ne_zero (pow_ne_zero 2 hrDen) hxDen))
        hxDen)
      hyDen
  constructor
  · simp only [tateNextX]
    field_simp [hxNum, hxDen, hyDen]
  · simp only [tateNextY, tateNextX]
    field_simp [hxNum, hxDen, hyDen]
    ring

theorem tateClearedCoordinates_spec
    (b c : ℚ) (n : ℕ)
    (hx : ∀ k < n, tateSuccessiveX b c k ≠ 0) :
    let Q := tateClearedCoordinates b c n
    Q.xDen ≠ 0 ∧ Q.yDen ≠ 0 ∧
      tateSuccessiveX b c n = Q.xNum / Q.xDen ∧
      tateSuccessiveY b c n = Q.yNum / Q.yDen := by
  induction n with
  | zero =>
      simp [tateClearedCoordinates]
  | succ n ih =>
      have hx' : ∀ k < n, tateSuccessiveX b c k ≠ 0 := by
        intro k hk
        exact hx k (Nat.lt_succ_of_lt hk)
      obtain ⟨hxDen, hyDen, hxEq, hyEq⟩ := ih hx'
      let Q := tateClearedCoordinates b c n
      have hxNum : Q.xNum ≠ 0 := by
        intro hxNum
        apply hx n (Nat.lt_succ_self n)
        rw [hxEq, hxNum]
        simp
      obtain ⟨hnextXDen, hnextYDen, hnextX, hnextY⟩ :=
        tateClearedNext_spec b c Q hxNum hxDen hyDen
      refine ⟨hnextXDen, hnextYDen, ?_, ?_⟩
      · rw [tateSuccessiveX_succ, hxEq, hyEq]
        exact hnextX
      · rw [tateSuccessiveY_succ, hxEq, hyEq]
        exact hnextY

def tateFiveX (b c : ℚ) : ℚ :=
  b * c * (c ^ 2 + c - b) / (b - c) ^ 2

def tateFiveY (b c : ℚ) : ℚ :=
  b * c ^ 2 * (b ^ 2 - b * c - c ^ 3) / (b - c) ^ 3

theorem five_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₅ : (tateNormalCurve b c).toAffine.Nonsingular
        (tateFiveX b c) (tateFiveY b c),
      (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some (tateFiveX b c) (tateFiveY b c) h₅ := by
  let x₄ : ℚ := b * (b - c) / c ^ 2
  let y₄ : ℚ := b ^ 2 * (c ^ 2 + c - b) / c ^ 3
  obtain ⟨h₄, hfour⟩ := four_mul_origin_coordinates b c hb hc h00
  have hx₄ : x₄ ≠ 0 := by
    exact div_ne_zero (mul_ne_zero hb (sub_ne_zero.mpr hbc))
      (pow_ne_zero 2 hc)
  obtain ⟨h₅, hfive⟩ := markedStepCoordinates b c x₄ y₄ hx₄ h₄ h00
  have hx :
      tateNextX b c x₄ y₄ = tateFiveX b c := by
    simp only [x₄, y₄, tateNextX, tateFiveX]
    field_simp [hc, sub_ne_zero.mpr hbc]
    ring
  have hy :
      tateNextY b c x₄ y₄ = tateFiveY b c := by
    simp only [x₄, y₄, tateNextY, tateNextX, tateFiveY]
    field_simp [hc, sub_ne_zero.mpr hbc]
    ring
  refine ⟨hx ▸ hy ▸ h₅, ?_⟩
  rw [show (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      (WeierstrassCurve.Affine.Point.some 0 0 h00 +
              WeierstrassCurve.Affine.Point.some 0 0 h00 +
            WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00) +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
  rw [hfour, hfive]
  exact WeierstrassCurve.Affine.Point.some_eq_some _ hx hy

def tateSixX (b c : ℚ) : ℚ :=
  tateNextX b c (tateFiveX b c) (tateFiveY b c)

def tateSixY (b c : ℚ) : ℚ :=
  tateNextY b c (tateFiveX b c) (tateFiveY b c)

theorem six_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₆ : (tateNormalCurve b c).toAffine.Nonsingular
        (tateSixX b c) (tateSixY b c),
      (6 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some (tateSixX b c) (tateSixY b c) h₆ := by
  obtain ⟨h₅, hfive⟩ :=
    five_nsmul_origin_coordinates b c hb hc hbc h00
  have hx₅ : tateFiveX b c ≠ 0 := by
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero hb hc) hfiveNumerator)
      (pow_ne_zero 2 (sub_ne_zero.mpr hbc))
  obtain ⟨h₆, hsix⟩ :=
    markedStepCoordinates b c (tateFiveX b c) (tateFiveY b c) hx₅ h₅ h00
  refine ⟨h₆, ?_⟩
  rw [show (6 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
  rw [hfive, hsix]
  rfl

end MazurTorsion.Kubert
