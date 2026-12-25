import Mathlib
import Conjectures.Bsd.PatchShaAvToNumberField.M04PointExt

/-!
Bosma-Lenstra (1995) complete system of two bidegree-(2,2) projective addition laws
`lawB` (antisymmetric) and `lawS` (symmetric) for short Weierstrass curves
`Y^2 Z = X^3 + a X Z^2 + b Z^3` over fields of characteristic zero.
-/

noncomputable section

namespace Conjectures.Bsd.PatchShaAvToNumberFieldProof

open scoped Classical

section BosmaLenstra

def blXB {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  2 * (X1 * Y1 * Y2 * Z2 - Y1 * Z1 * X2 * Y2) + (X1 * Z1 * Y2 ^ 2 - Y1 ^ 2 * X2 * Z2) -
    a * (X1 ^ 2 * Z2 ^ 2 - Z1 ^ 2 * X2 ^ 2) - 3 * b * (X1 * Z1 * Z2 ^ 2 - Z1 ^ 2 * X2 * Z2)

def blYB {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  3 * (X1 * Y1 * X2 ^ 2 - X1 ^ 2 * X2 * Y2) + (Y1 * Z1 * Y2 ^ 2 - Y1 ^ 2 * Y2 * Z2) +
    a * (X1 * Y1 * Z2 ^ 2 - 2 * X1 * Z1 * Y2 * Z2 + 2 * Y1 * Z1 * X2 * Z2 - Z1 ^ 2 * X2 * Y2) +
    3 * b * (Y1 * Z1 * Z2 ^ 2 - Z1 ^ 2 * Y2 * Z2)

def blZB {R : Type*} [CommRing R] (a _b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  3 * (X1 ^ 2 * X2 * Z2 - X1 * Z1 * X2 ^ 2) + (Z1 ^ 2 * Y2 ^ 2 - Y1 ^ 2 * Z2 ^ 2) +
    a * (X1 * Z1 * Z2 ^ 2 - Z1 ^ 2 * X2 * Z2)

def blXS {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (X1 * Y1 * Y2 ^ 2 + Y1 ^ 2 * X2 * Y2) -
    a * (X1 ^ 2 * Y2 * Z2 + Y1 * Z1 * X2 ^ 2 + 2 * X1 * Y1 * X2 * Z2 + 2 * X1 * Z1 * X2 * Y2) -
    3 * b * (X1 * Y1 * Z2 ^ 2 + Z1 ^ 2 * X2 * Y2 + 2 * X1 * Z1 * Y2 * Z2 + 2 * Y1 * Z1 * X2 * Z2) +
    a ^ 2 * (Y1 * Z1 * Z2 ^ 2 + Z1 ^ 2 * Y2 * Z2)

def blYS {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  Y1 ^ 2 * Y2 ^ 2 + 3 * a * X1 ^ 2 * X2 ^ 2 + 9 * b * (X1 ^ 2 * X2 * Z2 + X1 * Z1 * X2 ^ 2) -
    a ^ 2 * (X1 ^ 2 * Z2 ^ 2 + Z1 ^ 2 * X2 ^ 2 + 4 * X1 * Z1 * X2 * Z2) -
    3 * a * b * (X1 * Z1 * Z2 ^ 2 + Z1 ^ 2 * X2 * Z2) - (a ^ 3 + 9 * b ^ 2) * Z1 ^ 2 * Z2 ^ 2

def blZS {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  3 * (X1 ^ 2 * X2 * Y2 + X1 * Y1 * X2 ^ 2) + (Y1 ^ 2 * Y2 * Z2 + Y1 * Z1 * Y2 ^ 2) +
    a * (X1 * Y1 * Z2 ^ 2 + Z1 ^ 2 * X2 * Y2 + 2 * X1 * Z1 * Y2 * Z2 + 2 * Y1 * Z1 * X2 * Z2) +
    3 * b * (Y1 * Z1 * Z2 ^ 2 + Z1 ^ 2 * Y2 * Z2)

def blX {R : Type*} [CommRing R] (law : Bool) (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  match law with
  | false => blXB a b X1 Y1 Z1 X2 Y2 Z2
  | true => blXS a b X1 Y1 Z1 X2 Y2 Z2

def blY {R : Type*} [CommRing R] (law : Bool) (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  match law with
  | false => blYB a b X1 Y1 Z1 X2 Y2 Z2
  | true => blYS a b X1 Y1 Z1 X2 Y2 Z2

def blZ {R : Type*} [CommRing R] (law : Bool) (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  match law with
  | false => blZB a b X1 Y1 Z1 X2 Y2 Z2
  | true => blZS a b X1 Y1 Z1 X2 Y2 Z2

def blDenom {R : Type*} [CommRing R] (law chart : Bool) (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  match chart with
  | false => blZ law a b X1 Y1 Z1 X2 Y2 Z2
  | true => blY law a b X1 Y1 Z1 X2 Y2 Z2

lemma map_blX {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (law : Bool)
    (a b X1 Y1 Z1 X2 Y2 Z2 : R) :
    f (blX law a b X1 Y1 Z1 X2 Y2 Z2) =
      blX law (f a) (f b) (f X1) (f Y1) (f Z1) (f X2) (f Y2) (f Z2) := by
  cases law <;> simp [blX, blXB, blXS, map_ofNat]

lemma map_blY {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (law : Bool)
    (a b X1 Y1 Z1 X2 Y2 Z2 : R) :
    f (blY law a b X1 Y1 Z1 X2 Y2 Z2) =
      blY law (f a) (f b) (f X1) (f Y1) (f Z1) (f X2) (f Y2) (f Z2) := by
  cases law <;> simp [blY, blYB, blYS, map_ofNat]

lemma map_blZ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (law : Bool)
    (a b X1 Y1 Z1 X2 Y2 Z2 : R) :
    f (blZ law a b X1 Y1 Z1 X2 Y2 Z2) =
      blZ law (f a) (f b) (f X1) (f Y1) (f Z1) (f X2) (f Y2) (f Z2) := by
  cases law <;> simp [blZ, blZB, blZS, map_ofNat]

lemma map_blDenom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (law chart : Bool)
    (a b X1 Y1 Z1 X2 Y2 Z2 : R) :
    f (blDenom law chart a b X1 Y1 Z1 X2 Y2 Z2) =
      blDenom law chart (f a) (f b) (f X1) (f Y1) (f Z1) (f X2) (f Y2) (f Z2) := by
  cases chart <;> simp [blDenom, map_blY, map_blZ]

lemma blX_scale {R : Type*} [CommRing R] (law : Bool)
    (a b X1 Y1 Z1 X2 Y2 Z2 u v : R) :
    blX law a b (u * X1) (u * Y1) (u * Z1) (v * X2) (v * Y2) (v * Z2) =
      u ^ 2 * v ^ 2 * blX law a b X1 Y1 Z1 X2 Y2 Z2 := by
  cases law <;> dsimp only [blX, blXB, blXS] <;> ring

lemma blY_scale {R : Type*} [CommRing R] (law : Bool)
    (a b X1 Y1 Z1 X2 Y2 Z2 u v : R) :
    blY law a b (u * X1) (u * Y1) (u * Z1) (v * X2) (v * Y2) (v * Z2) =
      u ^ 2 * v ^ 2 * blY law a b X1 Y1 Z1 X2 Y2 Z2 := by
  cases law <;> dsimp only [blY, blYB, blYS] <;> ring

lemma blZ_scale {R : Type*} [CommRing R] (law : Bool)
    (a b X1 Y1 Z1 X2 Y2 Z2 u v : R) :
    blZ law a b (u * X1) (u * Y1) (u * Z1) (v * X2) (v * Y2) (v * Z2) =
      u ^ 2 * v ^ 2 * blZ law a b X1 Y1 Z1 X2 Y2 Z2 := by
  cases law <;> dsimp only [blZ, blZB, blZS] <;> ring

lemma blDenom_scale {R : Type*} [CommRing R] (law chart : Bool)
    (a b X1 Y1 Z1 X2 Y2 Z2 u v : R) :
    blDenom law chart a b (u * X1) (u * Y1) (u * Z1) (v * X2) (v * Y2) (v * Z2) =
      u ^ 2 * v ^ 2 * blDenom law chart a b X1 Y1 Z1 X2 Y2 Z2 := by
  cases chart <;> dsimp only [blDenom]
  · exact blZ_scale law a b X1 Y1 Z1 X2 Y2 Z2 u v
  · exact blY_scale law a b X1 Y1 Z1 X2 Y2 Z2 u v

def homogRep {K L : Type} [Field K] [Field L] [Algebra K L] {a b : K}
    (P : ((shortCurve K a b).baseChange L).Point) : L × L × L :=
  match P with
  | .zero => (0, 1, 0)
  | .some x y _ => (x, y, 1)

section Identities

variable {L : Type} [Field L] (a b : L)

private lemma blZB_distinct (x1 y1 x2 y2 : L)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    blZB a b x1 y1 1 x2 y2 1 = (x2 - x1) ^ 3 := by
  unfold blZB
  linear_combination -h1 + h2

private lemma blXB_distinct (x1 y1 x2 y2 : L)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    blXB a b x1 y1 1 x2 y2 1 = (y2 - y1) ^ 2 * (x2 - x1) - (x1 + x2) * (x2 - x1) ^ 3 := by
  unfold blXB
  linear_combination (-2 * x2 + x1) * h1 + (-x2 + 2 * x1) * h2

private lemma blYB_distinct (x1 y1 x2 y2 : L) :
    (x2 - x1) * blYB a b x1 y1 1 x2 y2 1 =
      (y2 - y1) * (x1 * blZB a b x1 y1 1 x2 y2 1 - blXB a b x1 y1 1 x2 y2 1) -
        y1 * (x2 - x1) * blZB a b x1 y1 1 x2 y2 1 := by
  unfold blXB blYB blZB
  ring

private lemma blXS_distinct (x1 y1 x2 y2 : L)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    (x2 - x1) ^ 2 * blXS a b x1 y1 1 x2 y2 1 =
      ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) * blZS a b x1 y1 1 x2 y2 1 := by
  unfold blXS blZS
  linear_combination
    (y2 ^ 3 + 2 * x2 ^ 3 * y2 + y1 * y2 ^ 2 - y1 ^ 2 * y2 + 3 * x1 * x2 ^ 2 * y2 -
      3 * x1 * y1 * x2 ^ 2 - 3 * x1 ^ 2 * x2 * y2 + 2 * b * y2 - 3 * b * y1 +
      3 * a * x2 * y2 - 2 * a * y1 * x2 - a * x1 * y2 - a * x1 * y1) * h1 +
    (-y1 * y2 ^ 2 - 3 * x1 * y1 * x2 ^ 2 - 3 * x1 ^ 2 * x2 * y2 + 3 * x1 ^ 2 * y1 * x2 +
      x1 ^ 3 * y2 + 3 * x1 ^ 3 * y1 - 2 * b * y2 + 3 * b * y1 - a * x2 * y2 -
      a * y1 * x2 - a * x1 * y2 + 4 * a * x1 * y1) * h2

private lemma blYS_distinct (x1 y1 x2 y2 : L)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    (x2 - x1) * blYS a b x1 y1 1 x2 y2 1 =
      (y2 - y1) * (x1 * blZS a b x1 y1 1 x2 y2 1 - blXS a b x1 y1 1 x2 y2 1) -
        y1 * (x2 - x1) * blZS a b x1 y1 1 x2 y2 1 := by
  unfold blXS blYS blZS
  linear_combination
    (3 * x2 * y2 ^ 2 - 3 * x1 * y2 ^ 2 + 3 * x1 * x2 ^ 3 + 9 * b * x2 + 3 * b * x1 +
      3 * a * x2 ^ 2 + 3 * a * x1 * x2 - a ^ 2) * h1 +
    (-3 * x1 ^ 4 - 12 * b * x1 - 6 * a * x1 ^ 2 + a ^ 2) * h2

private lemma blZS_double (x y : L) (h1 : y ^ 2 = x ^ 3 + a * x + b) :
    blZS a b x y 1 x y 1 = 8 * y ^ 3 := by
  unfold blZS
  linear_combination -6 * y * h1

private lemma blXS_double (x y : L) (h1 : y ^ 2 = x ^ 3 + a * x + b) :
    blXS a b x y 1 x y 1 = 2 * y * ((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) := by
  unfold blXS
  linear_combination 18 * x * y * h1

private lemma blYS_double (x y : L) (h1 : y ^ 2 = x ^ 3 + a * x + b) :
    2 * y * blYS a b x y 1 x y 1 =
      (3 * x ^ 2 + a) * (x * blZS a b x y 1 x y 1 - blXS a b x y 1 x y 1) -
        2 * y ^ 2 * blZS a b x y 1 x y 1 := by
  unfold blXS blYS blZS
  linear_combination (6 * y ^ 3 + 18 * x ^ 3 * y + 18 * b * y + 18 * a * x * y) * h1

private lemma blYS_two_torsion (x : L) (h1 : (0 : L) ^ 2 = x ^ 3 + a * x + b) :
    blYS a b x 0 1 x 0 1 = -(3 * x ^ 2 + a) ^ 3 := by
  unfold blYS
  linear_combination -(27 * x ^ 3 + 3 * a * x - 9 * b) * h1

private lemma blYB_opposite (x y : L) (h1 : y ^ 2 = x ^ 3 + a * x + b) :
    blYB a b x y 1 x (-y) 1 = 8 * y ^ 3 := by
  unfold blYB
  linear_combination -6 * y * h1

end Identities

lemma bosma_complete {K L : Type} [Field K] [CharZero K] (a b : K)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) [Field L] [Algebra K L]
    (P Q : ((shortCurve K a b).baseChange L).Point) :
    let a' := algebraMap K L a
    let b' := algebraMap K L b
    let (X1, Y1, Z1) := homogRep P
    let (X2, Y2, Z2) := homogRep Q
    ∃ law chart : Bool, blDenom law chart a' b' X1 Y1 Z1 X2 Y2 Z2 ≠ 0 := by
  have : CharZero L := ⟨fun m n h =>
    Nat.cast_injective (R := K) ((algebraMap K L).injective (by simpa only [map_natCast] using h))⟩
  let a' := algebraMap K L a
  let b' := algebraMap K L b
  have hΔ' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0 := by
    have hmap : algebraMap K L (4 * a ^ 3 + 27 * b ^ 2) = 4 * a' ^ 3 + 27 * b' ^ 2 := by
      simp [a', b', map_ofNat]
    rw [← hmap]
    exact map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective |>.mpr hΔ
  cases P with
  | zero =>
    cases Q with
    | zero =>
      refine ⟨true, true, ?_⟩
      change blYS a' b' 0 1 0 0 1 0 ≠ 0
      unfold blYS
      norm_num
    | some x2 y2 h2 =>
      refine ⟨false, false, ?_⟩
      change blZB a' b' 0 1 0 x2 y2 1 ≠ 0
      unfold blZB
      norm_num
  | some x1 y1 h1 =>
    cases Q with
    | zero =>
      refine ⟨false, false, ?_⟩
      change blZB a' b' x1 y1 1 0 1 0 ≠ 0
      unfold blZB
      norm_num
    | some x2 y2 h2 =>
      have heq1 : y1 ^ 2 = x1 ^ 3 + a' * x1 + b' := (shortCurve_baseChange_equation_iff K a b x1 y1).mp h1.1
      have heq2 : y2 ^ 2 = x2 ^ 3 + a' * x2 + b' := (shortCurve_baseChange_equation_iff K a b x2 y2).mp h2.1
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = -y2
        · subst hy
          by_cases hy2 : y2 = 0
          · subst hy2
            refine ⟨true, true, ?_⟩
            change blYS a' b' x1 (-0) 1 x1 0 1 ≠ 0
            rw [neg_zero, blYS_two_torsion a' b' x1 heq2]
            have h3 : 3 * x1 ^ 2 + a' ≠ 0 := by
              intro h0
              apply hΔ'
              linear_combination (27 * b' - 18 * a' * x1) * (-heq2) +
                (6 * a' * x1 ^ 2 - 9 * b' * x1 + 4 * a' ^ 2) * h0
            exact neg_ne_zero.mpr (pow_ne_zero 3 h3)
          · refine ⟨false, true, ?_⟩
            change blYB a' b' x1 (-y2) 1 x1 y2 1 ≠ 0
            have hneg : blYB a' b' x1 (-y2) 1 x1 y2 1 = -(blYB a' b' x1 y2 1 x1 (-y2) 1) := by
              unfold blYB; ring
            rw [hneg, blYB_opposite a' b' x1 y2 heq2]
            exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 3 hy2))
        · have hy_eq : y1 = y2 := by
            have hsq : y1 ^ 2 = y2 ^ 2 := heq1.trans heq2.symm
            exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right hy
          subst hy_eq
          have hy1 : y1 ≠ 0 := fun h0 => hy (by simp [h0])
          refine ⟨true, false, ?_⟩
          change blZS a' b' x1 y1 1 x1 y1 1 ≠ 0
          rw [blZS_double a' b' x1 y1 heq1]
          exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hy1)
      · refine ⟨false, false, ?_⟩
        change blZB a' b' x1 y1 1 x2 y2 1 ≠ 0
        rw [blZB_distinct a' b' x1 y1 x2 y2 heq1 heq2]
        exact pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hx))

lemma bosma_eq_add {K L : Type} [Field K] [CharZero K] (a b : K)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) [Field L] [Algebra K L]
    (law : Bool) (P Q : ((shortCurve K a b).baseChange L).Point) :
    let a' := algebraMap K L a
    let b' := algebraMap K L b
    let (X1, Y1, Z1) := homogRep P
    let (X2, Y2, Z2) := homogRep Q
    let X3 := blX law a' b' X1 Y1 Z1 X2 Y2 Z2
    let Y3 := blY law a' b' X1 Y1 Z1 X2 Y2 Z2
    let Z3 := blZ law a' b' X1 Y1 Z1 X2 Y2 Z2
    (Z3 = 0 → X3 = 0 ∧ (Y3 ≠ 0 → P + Q = .zero)) ∧
    (Z3 ≠ 0 → ∃ h : ((shortCurve K a b).baseChange L).Nonsingular (X3 / Z3) (Y3 / Z3),
      P + Q = .some (X3 / Z3) (Y3 / Z3) h) := by
  have : CharZero L := ⟨fun m n h =>
    Nat.cast_injective (R := K) ((algebraMap K L).injective (by simpa only [map_natCast] using h))⟩
  have : ((shortCurve K a b).baseChange L).IsElliptic :=
    shortCurve_baseChange_isElliptic K a b hΔ L
  let a' := algebraMap K L a
  let b' := algebraMap K L b
  have hnegY : ∀ x y : L, ((shortCurve K a b).baseChange L).negY x y = -y := fun x y => by
    simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map, shortCurve]
  cases P with
  | zero =>
    cases Q with
    | zero =>
      cases law
      · constructor
        · intro _; exact ⟨by simp [blX, blXB], fun h => absurd (by simp [blY, blYB] : blY false a' b' 0 1 0 0 1 0 = 0) h⟩
        · intro h; exact absurd (by simp [blZ, blZB] : blZ false a' b' 0 1 0 0 1 0 = 0) h
      · constructor
        · intro _; exact ⟨by simp [blX, blXS], fun _ => rfl⟩
        · intro h; exact absurd (by simp [blZ, blZS] : blZ true a' b' 0 1 0 0 1 0 = 0) h
    | some x2 y2 h2 =>
      cases law
      · constructor
        · intro h; exact absurd (by simp [blZ, blZB] : blZ false a' b' 0 1 0 x2 y2 1 = -1) (by rw [h]; norm_num)
        · intro _
          have hX : blX false a' b' 0 1 0 x2 y2 1 = -x2 := by simp [blX, blXB]
          have hY : blY false a' b' 0 1 0 x2 y2 1 = -y2 := by simp [blY, blYB]
          have hZ : blZ false a' b' 0 1 0 x2 y2 1 = -1 := by simp [blZ, blZB]
          have hdX : blX false a' b' 0 1 0 x2 y2 1 / blZ false a' b' 0 1 0 x2 y2 1 = x2 := by
            rw [hX, hZ]; ring
          have hdY : blY false a' b' 0 1 0 x2 y2 1 / blZ false a' b' 0 1 0 x2 y2 1 = y2 := by
            rw [hY, hZ]; ring
          refine ⟨by rw [hdX, hdY]; exact h2, ?_⟩
          change WeierstrassCurve.Affine.Point.some x2 y2 h2 = _
          simp only [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hdX.symm, hdY.symm⟩
      · have hX : blX true a' b' 0 1 0 x2 y2 1 = x2 * y2 := by simp [blX, blXS]
        have hY : blY true a' b' 0 1 0 x2 y2 1 = y2 ^ 2 := by simp [blY, blYS]
        have hZ : blZ true a' b' 0 1 0 x2 y2 1 = y2 := by simp [blZ, blZS]
        constructor
        · intro hz
          rw [hZ] at hz
          exact ⟨by rw [hX, hz, mul_zero], fun hy => absurd (by rw [hY, hz]; ring) hy⟩
        · intro hz
          rw [hZ] at hz
          have hdX : blX true a' b' 0 1 0 x2 y2 1 / blZ true a' b' 0 1 0 x2 y2 1 = x2 := by
            rw [hX, hZ, mul_div_cancel_right₀ _ hz]
          have hdY : blY true a' b' 0 1 0 x2 y2 1 / blZ true a' b' 0 1 0 x2 y2 1 = y2 := by
            rw [hY, hZ, sq, mul_div_cancel_right₀ _ hz]
          refine ⟨by rw [hdX, hdY]; exact h2, ?_⟩
          change WeierstrassCurve.Affine.Point.some x2 y2 h2 = _
          simp only [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hdX.symm, hdY.symm⟩
  | some x1 y1 h1 =>
    cases Q with
    | zero =>
      cases law
      · constructor
        · intro h; exact absurd (by simp [blZ, blZB] : blZ false a' b' x1 y1 1 0 1 0 = 1) (by rw [h]; norm_num)
        · intro _
          have hX : blX false a' b' x1 y1 1 0 1 0 = x1 := by simp [blX, blXB]
          have hY : blY false a' b' x1 y1 1 0 1 0 = y1 := by simp [blY, blYB]
          have hZ : blZ false a' b' x1 y1 1 0 1 0 = 1 := by simp [blZ, blZB]
          have hdX : blX false a' b' x1 y1 1 0 1 0 / blZ false a' b' x1 y1 1 0 1 0 = x1 := by
            rw [hX, hZ, div_one]
          have hdY : blY false a' b' x1 y1 1 0 1 0 / blZ false a' b' x1 y1 1 0 1 0 = y1 := by
            rw [hY, hZ, div_one]
          refine ⟨by rw [hdX, hdY]; exact h1, ?_⟩
          change WeierstrassCurve.Affine.Point.some x1 y1 h1 = _
          simp only [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hdX.symm, hdY.symm⟩
      · have hX : blX true a' b' x1 y1 1 0 1 0 = x1 * y1 := by simp [blX, blXS]
        have hY : blY true a' b' x1 y1 1 0 1 0 = y1 ^ 2 := by simp [blY, blYS]
        have hZ : blZ true a' b' x1 y1 1 0 1 0 = y1 := by simp [blZ, blZS]
        constructor
        · intro hz
          rw [hZ] at hz
          exact ⟨by rw [hX, hz, mul_zero], fun hy => absurd (by rw [hY, hz]; ring) hy⟩
        · intro hz
          rw [hZ] at hz
          have hdX : blX true a' b' x1 y1 1 0 1 0 / blZ true a' b' x1 y1 1 0 1 0 = x1 := by
            rw [hX, hZ, mul_div_cancel_right₀ _ hz]
          have hdY : blY true a' b' x1 y1 1 0 1 0 / blZ true a' b' x1 y1 1 0 1 0 = y1 := by
            rw [hY, hZ, sq, mul_div_cancel_right₀ _ hz]
          refine ⟨by rw [hdX, hdY]; exact h1, ?_⟩
          change WeierstrassCurve.Affine.Point.some x1 y1 h1 = _
          simp only [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hdX.symm, hdY.symm⟩
    | some x2 y2 h2 =>
      have heq1 : y1 ^ 2 = x1 ^ 3 + a' * x1 + b' := (shortCurve_baseChange_equation_iff K a b x1 y1).mp h1.1
      have heq2 : y2 ^ 2 = x2 ^ 3 + a' * x2 + b' := (shortCurve_baseChange_equation_iff K a b x2 y2).mp h2.1
      by_cases hx : x1 = x2
      · subst hx
        by_cases hy : y1 = -y2
        · have hadd0 : WeierstrassCurve.Affine.Point.some x1 y1 h1 +
              WeierstrassCurve.Affine.Point.some x1 y2 h2 = .zero :=
            WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [hnegY]; exact hy)
          subst hy
          cases law
          · constructor
            · intro _; exact ⟨by unfold blX blXB; ring, fun _ => hadd0⟩
            · intro hz; exact absurd (by unfold blZ blZB; ring : blZ false a' b' x1 (-y2) 1 x1 y2 1 = 0) hz
          · constructor
            · intro _; exact ⟨by unfold blX blXS; ring, fun _ => hadd0⟩
            · intro hz; exact absurd (by unfold blZ blZS; ring : blZ true a' b' x1 (-y2) 1 x1 y2 1 = 0) hz
        · have hy_eq : y1 = y2 :=
            (sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm)).resolve_right hy
          subst hy_eq
          have hy1 : y1 ≠ 0 := fun h0 => hy (by simp [h0])
          have hxy : ¬(x1 = x1 ∧ y1 = ((shortCurve K a b).baseChange L).negY x1 y1) := by
            rw [hnegY]; exact fun h => hy h.2
          have hadd := WeierstrassCurve.Affine.Point.add_some (h₁ := h1) (h₂ := h2) hxy
          have hsl : ((shortCurve K a b).baseChange L).slope x1 x1 y1 y1 = (3 * x1 ^ 2 + a') / (2 * y1) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rw [hnegY]; exact hy), hnegY]
            simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, shortCurve, map_zero,
              zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
            congr 1
            ring
          have haddX : ((shortCurve K a b).baseChange L).addX x1 x1 ((3 * x1 ^ 2 + a') / (2 * y1)) =
              ((3 * x1 ^ 2 + a') / (2 * y1)) ^ 2 - 2 * x1 := by
            simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.baseChange,
              WeierstrassCurve.map, shortCurve, map_zero, zero_mul, add_zero, sub_zero]
            ring
          have haddY : ((shortCurve K a b).baseChange L).addY x1 x1 y1 ((3 * x1 ^ 2 + a') / (2 * y1)) =
              ((3 * x1 ^ 2 + a') / (2 * y1)) * (x1 - (((3 * x1 ^ 2 + a') / (2 * y1)) ^ 2 - 2 * x1)) - y1 := by
            rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hnegY, haddX]
            ring
          cases law
          · constructor
            · intro _; exact ⟨by unfold blX blXB; ring, fun h => absurd (by unfold blY blYB; ring : blY false a' b' x1 y1 1 x1 y1 1 = 0) h⟩
            · intro hz; exact absurd (by unfold blZ blZB; ring : blZ false a' b' x1 y1 1 x1 y1 1 = 0) hz
          · have hZS : blZ true a' b' x1 y1 1 x1 y1 1 = 8 * y1 ^ 3 := blZS_double a' b' x1 y1 heq1
            have hXS : blX true a' b' x1 y1 1 x1 y1 1 = 2 * y1 * ((3 * x1 ^ 2 + a') ^ 2 - 8 * x1 * y1 ^ 2) :=
              blXS_double a' b' x1 y1 heq1
            have hYS := blYS_double a' b' x1 y1 heq1
            have h2y : 2 * y1 ≠ 0 := mul_ne_zero (by norm_num) hy1
            have hZS_ne : blZ true a' b' x1 y1 1 x1 y1 1 ≠ 0 := by
              rw [hZS]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hy1)
            constructor
            · intro hz; exact absurd hz hZS_ne
            · intro _
              have hdX : blX true a' b' x1 y1 1 x1 y1 1 / blZ true a' b' x1 y1 1 x1 y1 1 =
                  ((shortCurve K a b).baseChange L).addX x1 x1 (((shortCurve K a b).baseChange L).slope x1 x1 y1 y1) := by
                rw [hsl, haddX, hXS, hZS]
                field_simp [hy1]
                ring
              have hdY : blY true a' b' x1 y1 1 x1 y1 1 / blZ true a' b' x1 y1 1 x1 y1 1 =
                  ((shortCurve K a b).baseChange L).addY x1 x1 y1 (((shortCurve K a b).baseChange L).slope x1 x1 y1 y1) := by
                rw [hsl, haddY]
                have hX_eq : blX true a' b' x1 y1 1 x1 y1 1 =
                    (((3 * x1 ^ 2 + a') / (2 * y1)) ^ 2 - 2 * x1) * blZ true a' b' x1 y1 1 x1 y1 1 := by
                  rw [← haddX, ← hsl, ← hdX, div_mul_cancel₀ _ hZS_ne]
                rw [div_eq_iff hZS_ne]
                apply mul_left_cancel₀ h2y
                change 2 * y1 * blYS a' b' x1 y1 1 x1 y1 1 = _
                rw [hYS]
                change (3 * x1 ^ 2 + a') * (x1 * blZ true a' b' x1 y1 1 x1 y1 1 -
                    blX true a' b' x1 y1 1 x1 y1 1) - 2 * y1 ^ 2 * blZ true a' b' x1 y1 1 x1 y1 1 = _
                rw [hX_eq]
                field_simp [hy1]
              have hns : ((shortCurve K a b).baseChange L).Nonsingular
                  (blX true a' b' x1 y1 1 x1 y1 1 / blZ true a' b' x1 y1 1 x1 y1 1)
                  (blY true a' b' x1 y1 1 x1 y1 1 / blZ true a' b' x1 y1 1 x1 y1 1) := by
                rw [hdX, hdY]
                exact WeierstrassCurve.Affine.nonsingular_add h1 h2 hxy
              refine ⟨hns, ?_⟩
              rw [hadd]
              simp only [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hdX.symm, hdY.symm⟩
      · have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        have hxy : ¬(x1 = x2 ∧ y1 = ((shortCurve K a b).baseChange L).negY x2 y2) := fun h => hx h.1
        have hadd := WeierstrassCurve.Affine.Point.add_some (h₁ := h1) (h₂ := h2) hxy
        have hsl : ((shortCurve K a b).baseChange L).slope x1 x2 y1 y2 = (y2 - y1) / (x2 - x1) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
          rw [div_eq_div_iff (sub_ne_zero.mpr hx) hdx]
          ring
        have haddX : ((shortCurve K a b).baseChange L).addX x1 x2 ((y2 - y1) / (x2 - x1)) =
            ((y2 - y1) / (x2 - x1)) ^ 2 - (x1 + x2) := by
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.baseChange,
            WeierstrassCurve.map, shortCurve, map_zero, zero_mul, add_zero, sub_zero]
          ring
        have haddY : ((shortCurve K a b).baseChange L).addY x1 x2 y1 ((y2 - y1) / (x2 - x1)) =
            ((y2 - y1) / (x2 - x1)) * (x1 - (((y2 - y1) / (x2 - x1)) ^ 2 - (x1 + x2))) - y1 := by
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hnegY, haddX]
          ring
        cases law
        · have hZB := blZB_distinct a' b' x1 y1 x2 y2 heq1 heq2
          have hXB := blXB_distinct a' b' x1 y1 x2 y2 heq1 heq2
          have hYB := blYB_distinct a' b' x1 y1 x2 y2
          have hZB_ne : blZ false a' b' x1 y1 1 x2 y2 1 ≠ 0 := by
            change blZB a' b' x1 y1 1 x2 y2 1 ≠ 0
            rw [hZB]; exact pow_ne_zero 3 hdx
          constructor
          · intro hz; exact absurd hz hZB_ne
          · intro _
            have hdX : blX false a' b' x1 y1 1 x2 y2 1 / blZ false a' b' x1 y1 1 x2 y2 1 =
                ((shortCurve K a b).baseChange L).addX x1 x2 (((shortCurve K a b).baseChange L).slope x1 x2 y1 y2) := by
              rw [hsl, haddX]
              change blXB a' b' x1 y1 1 x2 y2 1 / blZB a' b' x1 y1 1 x2 y2 1 = _
              rw [hXB, hZB]
              field_simp [hdx]
            have hdY : blY false a' b' x1 y1 1 x2 y2 1 / blZ false a' b' x1 y1 1 x2 y2 1 =
                ((shortCurve K a b).baseChange L).addY x1 x2 y1 (((shortCurve K a b).baseChange L).slope x1 x2 y1 y2) := by
              rw [hsl, haddY]
              have hX_eq : blX false a' b' x1 y1 1 x2 y2 1 =
                  (((y2 - y1) / (x2 - x1)) ^ 2 - (x1 + x2)) * blZ false a' b' x1 y1 1 x2 y2 1 := by
                rw [← haddX, ← hsl, ← hdX, div_mul_cancel₀ _ hZB_ne]
              rw [div_eq_iff hZB_ne]
              apply mul_left_cancel₀ hdx
              change (x2 - x1) * blYB a' b' x1 y1 1 x2 y2 1 = _
              rw [hYB]
              change (y2 - y1) * (x1 * blZ false a' b' x1 y1 1 x2 y2 1 - blX false a' b' x1 y1 1 x2 y2 1) -
                  y1 * (x2 - x1) * blZ false a' b' x1 y1 1 x2 y2 1 = _
              rw [hX_eq]
              field_simp [hdx]
            have hns : ((shortCurve K a b).baseChange L).Nonsingular
                (blX false a' b' x1 y1 1 x2 y2 1 / blZ false a' b' x1 y1 1 x2 y2 1)
                (blY false a' b' x1 y1 1 x2 y2 1 / blZ false a' b' x1 y1 1 x2 y2 1) := by
              rw [hdX, hdY]
              exact WeierstrassCurve.Affine.nonsingular_add h1 h2 hxy
            refine ⟨hns, ?_⟩
            rw [hadd]
            simp only [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hdX.symm, hdY.symm⟩
        · have hXS := blXS_distinct a' b' x1 y1 x2 y2 heq1 heq2
          have hYS := blYS_distinct a' b' x1 y1 x2 y2 heq1 heq2
          constructor
          · intro hz
            change blZS a' b' x1 y1 1 x2 y2 1 = 0 at hz
            have hX0 : blXS a' b' x1 y1 1 x2 y2 1 = 0 := by
              rw [hz, mul_zero] at hXS
              exact (mul_eq_zero.mp hXS).resolve_left (pow_ne_zero 2 hdx)
            have hY0 : blYS a' b' x1 y1 1 x2 y2 1 = 0 := by
              rw [hz, hX0, mul_zero, sub_zero, mul_zero, mul_zero, sub_zero] at hYS
              exact (mul_eq_zero.mp hYS).resolve_left hdx
            exact ⟨hX0, fun hy => absurd hY0 hy⟩
          · intro hz
            have hz' : blZ true a' b' x1 y1 1 x2 y2 1 ≠ 0 := hz
            have hdX : blX true a' b' x1 y1 1 x2 y2 1 / blZ true a' b' x1 y1 1 x2 y2 1 =
                ((shortCurve K a b).baseChange L).addX x1 x2 (((shortCurve K a b).baseChange L).slope x1 x2 y1 y2) := by
              rw [hsl, haddX, div_eq_iff hz']
              apply mul_left_cancel₀ (pow_ne_zero 2 hdx)
              change (x2 - x1) ^ 2 * blXS a' b' x1 y1 1 x2 y2 1 = _
              rw [hXS]
              field_simp [hdx]
              rfl
            have hdY : blY true a' b' x1 y1 1 x2 y2 1 / blZ true a' b' x1 y1 1 x2 y2 1 =
                ((shortCurve K a b).baseChange L).addY x1 x2 y1 (((shortCurve K a b).baseChange L).slope x1 x2 y1 y2) := by
              rw [hsl, haddY]
              have hX_eq : blX true a' b' x1 y1 1 x2 y2 1 =
                  (((y2 - y1) / (x2 - x1)) ^ 2 - (x1 + x2)) * blZ true a' b' x1 y1 1 x2 y2 1 := by
                rw [← haddX, ← hsl, ← hdX, div_mul_cancel₀ _ hz']
              rw [div_eq_iff hz']
              apply mul_left_cancel₀ hdx
              change (x2 - x1) * blYS a' b' x1 y1 1 x2 y2 1 = _
              rw [hYS]
              change (y2 - y1) * (x1 * blZ true a' b' x1 y1 1 x2 y2 1 - blX true a' b' x1 y1 1 x2 y2 1) -
                  y1 * (x2 - x1) * blZ true a' b' x1 y1 1 x2 y2 1 = _
              rw [hX_eq]
              field_simp [hdx]
            have hns : ((shortCurve K a b).baseChange L).Nonsingular
                (blX true a' b' x1 y1 1 x2 y2 1 / blZ true a' b' x1 y1 1 x2 y2 1)
                (blY true a' b' x1 y1 1 x2 y2 1 / blZ true a' b' x1 y1 1 x2 y2 1) := by
              rw [hdX, hdY]
              exact WeierstrassCurve.Affine.nonsingular_add h1 h2 hxy
            refine ⟨hns, ?_⟩
            rw [hadd]
            simp only [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hdX.symm, hdY.symm⟩

lemma bosma_curve_eq {K L : Type} [Field K] [CharZero K] (a b : K)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) [Field L] [Algebra K L]
    (law : Bool) (P Q : ((shortCurve K a b).baseChange L).Point) :
    let a' := algebraMap K L a
    let b' := algebraMap K L b
    let (X1, Y1, Z1) := homogRep P
    let (X2, Y2, Z2) := homogRep Q
    let X3 := blX law a' b' X1 Y1 Z1 X2 Y2 Z2
    let Y3 := blY law a' b' X1 Y1 Z1 X2 Y2 Z2
    let Z3 := blZ law a' b' X1 Y1 Z1 X2 Y2 Z2
    Y3 ^ 2 * Z3 - X3 ^ 3 - a' * X3 * Z3 ^ 2 - b' * Z3 ^ 3 = 0 := by
  dsimp only
  have h := bosma_eq_add a b hΔ law P Q
  dsimp only at h
  set X3 := blX law (algebraMap K L a) (algebraMap K L b)
    (homogRep P).1 (homogRep P).2.1 (homogRep P).2.2
    (homogRep Q).1 (homogRep Q).2.1 (homogRep Q).2.2
  set Y3 := blY law (algebraMap K L a) (algebraMap K L b)
    (homogRep P).1 (homogRep P).2.1 (homogRep P).2.2
    (homogRep Q).1 (homogRep Q).2.1 (homogRep Q).2.2
  set Z3 := blZ law (algebraMap K L a) (algebraMap K L b)
    (homogRep P).1 (homogRep P).2.1 (homogRep P).2.2
    (homogRep Q).1 (homogRep Q).2.1 (homogRep Q).2.2
  by_cases hz : Z3 = 0
  · have hX : X3 = 0 := (h.1 hz).1
    rw [hz, hX]
    ring
  · obtain ⟨hns, _⟩ := h.2 hz
    have heq : (Y3 / Z3) ^ 2 = (X3 / Z3) ^ 3 + algebraMap K L a * (X3 / Z3) + algebraMap K L b :=
      (shortCurve_baseChange_equation_iff K a b _ _).mp hns.1
    have hmul := congrArg (· * Z3 ^ 3) heq
    field_simp [hz] at hmul
    linear_combination hmul

end BosmaLenstra

end Conjectures.Bsd.PatchShaAvToNumberFieldProof
