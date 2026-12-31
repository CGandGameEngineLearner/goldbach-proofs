import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Basic Geometry and Arithmetic of `Q_f`

This module establishes the foundational geometric and arithmetic properties of the
plane quartic model `Q_f(X, Y, Z) = 0` of `X_s^+(13)`:
- Homogeneity of `qfPoly` and its coord derivatives, Euler's identity, and exact
  classification of the three points at infinity `Z = 0` (`P_0, P_1, P_2`) over any field.
- Explicit Nullstellensatz identities over `ℤ` showing `13 * X^7`, `13 * Y^7`, `13 * Z^7`
  lie in `(qfPoly, qfDx, qfDy, qfDz)`, implying smoothness of `Q_f` over every field `F`
  with `(13 : F) ≠ 0`.
- Exact classification over `ZMod 13` showing `(6 : 11 : 1)` is the unique projective
  singular point of `Q_f` over `𝔽_13`, together with the exact mod-169 obstruction
  showing no point of `Q_f(ZMod 169)` lifts `(6 : 11 : 1)` (regularity at `p = 13`).
- Deduction that every primitive integer solution `(x, y, z) : ℤ³` of `Q_f(x, y, z) = 0`
  reduces to a smooth point modulo EVERY prime `p` (including `p = 13`).
- Complete point enumeration of `Q_f(𝔽_7)` (the exact 11 projective points) as well as
  the exact point counts over `𝔽_2`, `𝔽_3`, `𝔽_7`, and `𝔽_13`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

/-! ## Section 1: Homogeneity, Euler's Identity, and Points at Infinity (`Z = 0`) -/

theorem qfPoly_homog {R : Type*} [CommRing R] (t x y z : R) :
    qfPoly (t * x) (t * y) (t * z) = t ^ 4 * qfPoly x y z := by
  unfold qfPoly; ring

theorem qfPoly_eq_zero_of_projEq {F : Type*} [Field F] {x y z a b c : F}
    (h : ProjEq x y z a b c) (ha : qfPoly a b c = 0) : qfPoly x y z = 0 := by
  rcases h with ⟨t, _, rfl, rfl, rfl⟩
  rw [qfPoly_homog, ha, mul_zero]

theorem qfDx_homog {R : Type*} [CommRing R] (t x y z : R) :
    qfDx (t * x) (t * y) (t * z) = t ^ 3 * qfDx x y z := by
  unfold qfDx; ring

theorem qfDy_homog {R : Type*} [CommRing R] (t x y z : R) :
    qfDy (t * x) (t * y) (t * z) = t ^ 3 * qfDy x y z := by
  unfold qfDy; ring

theorem qfDz_homog {R : Type*} [CommRing R] (t x y z : R) :
    qfDz (t * x) (t * y) (t * z) = t ^ 3 * qfDz x y z := by
  unfold qfDz; ring

theorem qf_euler {R : Type*} [CommRing R] (x y z : R) :
    4 * qfPoly x y z = x * qfDx x y z + y * qfDy x y z + z * qfDz x y z := by
  unfold qfPoly qfDx qfDy qfDz; ring

theorem map_qfPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (qfPoly x y z) = qfPoly (φ x) (φ y) (φ z) := by
  simp only [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem map_qfDx {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (qfDx x y z) = qfDx (φ x) (φ y) (φ z) := by
  simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem map_qfDy {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (qfDy x y z) = qfDy (φ x) (φ y) (φ z) := by
  simp only [qfDy, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

theorem map_qfDz {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (qfDz x y z) = qfDz (φ x) (φ y) (φ z) := by
  simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem projEq_refl {F : Type*} [Field F] (x y z : F) : ProjEq x y z x y z :=
  ⟨1, one_ne_zero, by ring, by ring, by ring⟩

theorem projEq_symm {F : Type*} [Field F] {x y z a b c : F}
    (h : ProjEq x y z a b c) : ProjEq a b c x y z := by
  rcases h with ⟨t, ht, hx, hy, hz⟩
  refine ⟨t⁻¹, inv_ne_zero ht, ?_, ?_, ?_⟩
  · rw [hx, inv_mul_cancel_left₀ ht]
  · rw [hy, inv_mul_cancel_left₀ ht]
  · rw [hz, inv_mul_cancel_left₀ ht]

theorem projEq_trans {F : Type*} [Field F] {x y z a b c u v w : F}
    (h1 : ProjEq x y z a b c) (h2 : ProjEq a b c u v w) : ProjEq x y z u v w := by
  rcases h1 with ⟨t1, ht1, hx1, hy1, hz1⟩
  rcases h2 with ⟨t2, ht2, hx2, hy2, hz2⟩
  refine ⟨t1 * t2, mul_ne_zero ht1 ht2, ?_, ?_, ?_⟩ <;> simp [hx1, hy1, hz1, hx2, hy2, hz2, mul_assoc]

theorem qfPoly_zero_z {R : Type*} [CommRing R] (x y : R) :
    qfPoly x y 0 = x * y ^ 2 * (y - x) := by
  unfold qfPoly; ring

/-- Over any field `F`, the points of `Q_f` on the line `Z = 0` are precisely
`P_0 = (1 : 0 : 0)`, `P_1 = (0 : 1 : 0)`, and `P_2 = (1 : 1 : 0)`. -/
theorem qfPoly_z_eq_zero_iff {F : Type*} [Field F] {x y : F} (hne : x ≠ 0 ∨ y ≠ 0) :
    qfPoly x y 0 = 0 ↔
      ProjEq x y 0 1 0 0 ∨ ProjEq x y 0 0 1 0 ∨ ProjEq x y 0 1 1 0 := by
  rw [qfPoly_zero_z]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hxy | hyx
    · rcases mul_eq_zero.mp hxy with hx | hy2
      · have hy : y ≠ 0 := hne.resolve_left (not_not.mpr hx)
        right; left
        exact ⟨y, hy, by simp [hx], by ring, by ring⟩
      · have hy : y = 0 := eq_zero_of_pow_eq_zero hy2
        have hx : x ≠ 0 := hne.resolve_right (not_not.mpr hy)
        left
        exact ⟨x, hx, by ring, by simp [hy], by ring⟩
    · have hxy : y = x := sub_eq_zero.mp hyx
      have hx : x ≠ 0 := by
        rcases hne with hx | hy
        · exact hx
        · rwa [hxy] at hy
      right; right
      exact ⟨x, hx, by ring, by simp [hxy], by ring⟩
  · rintro (⟨t, _, hx, hy, _⟩ | ⟨t, _, hx, hy, _⟩ | ⟨t, _, hx, hy, _⟩) <;>
      simp [hx, hy]

/-! ## Section 2: Explicit Nullstellensatz Identities and Smoothness Away from `13` -/

/-- Explicit degree-7 Nullstellensatz certificate showing `13 * X^7 ∈ (qfPoly, qfDx, qfDy, qfDz)`
identically over any commutative ring `R`. -/
theorem nullstellensatz_X {R : Type*} [CommRing R] (x y z : R) :
    13 * x ^ 7 =
      (65 * x ^ 3 - 43 * x ^ 2 * y - 7 * x ^ 2 * z + 17 * x * y ^ 2 + 27 * x * y * z
        - 33 * x * z ^ 2 - 41 * y ^ 3 + 155 * y ^ 2 * z - 37 * y * z ^ 2 - 115 * z ^ 3)
        * qfPoly x y z
      + (-30 * x ^ 4 + 545 * x ^ 3 * y + 204 * x ^ 3 * z - 78 * x ^ 2 * y ^ 2
        - 233 * x ^ 2 * y * z + 20 * x ^ 2 * z ^ 2 - 175 * x * y ^ 3 + 824 * x * y ^ 2 * z
        - 352 * x * y * z ^ 2 - 459 * x * z ^ 3 - 72 * y ^ 3 * z + 341 * y ^ 2 * z ^ 2
        - 186 * y * z ^ 3 + 131 * z ^ 4) * qfDx x y z
      + (100 * x ^ 4 + 183 * x ^ 3 * y - 4 * x ^ 3 * z - 267 * x ^ 2 * y ^ 2
        - 14 * x ^ 2 * y * z + 120 * x ^ 2 * z ^ 2 - 62 * x * y ^ 3 + 539 * x * y ^ 2 * z
        + 32 * x * y * z ^ 2 - 411 * x * z ^ 3 + 72 * y ^ 4 - 375 * y ^ 3 * z
        + 185 * y ^ 2 * z ^ 2 - 156 * y * z ^ 3 + 208 * z ^ 4) * qfDy x y z
      + (13 * x ^ 4 + 200 * x ^ 3 * y + 103 * x ^ 3 * z + 71 * x ^ 2 * y ^ 2
        - 452 * x ^ 2 * y * z - 211 * x ^ 2 * z ^ 2 - 71 * x * y ^ 3 + 202 * x * y ^ 2 * z
        - 190 * x * y * z ^ 2 - 178 * x * z ^ 3 + 36 * y ^ 4 - 60 * y ^ 3 * z
        + 167 * y ^ 2 * z ^ 2 + 25 * y * z ^ 3 + 152 * z ^ 4) * qfDz x y z := by
  unfold qfPoly qfDx qfDy qfDz; ring

/-- Explicit degree-7 Nullstellensatz certificate showing `13 * Y^7 ∈ (qfPoly, qfDx, qfDy, qfDz)`
identically over any commutative ring `R`. -/
theorem nullstellensatz_Y {R : Type*} [CommRing R] (x y z : R) :
    13 * y ^ 7 =
      (2 * x ^ 3 - 5 * x ^ 2 * y - 4 * x ^ 2 * z + 5 * x * y ^ 2 - 2 * x * y * z
        - 3 * x * z ^ 2 - y ^ 3 + 10 * y ^ 2 * z - 3 * z ^ 3) * qfPoly x y z
      + (-2 * x ^ 4 + 21 * x ^ 3 * y + 9 * x ^ 3 * z - 10 * x ^ 2 * y ^ 2
        - 33 * x ^ 2 * y * z - 5 * x ^ 2 * z ^ 2 - 12 * x * y ^ 3 + 45 * x * y ^ 2 * z
        - 31 * x * y * z ^ 2 - 29 * x * z ^ 3 + 13 * y ^ 4 - 18 * y ^ 3 * z
        + 38 * y ^ 2 * z ^ 2 + 3 * y * z ^ 3 + 28 * z ^ 4) * qfDx x y z
      + (3 * x ^ 4 + 7 * x ^ 3 * y - 4 * x ^ 3 * z - 12 * x ^ 2 * y ^ 2
        - 12 * x ^ 2 * y * z + 10 * x ^ 2 * z ^ 2 + 2 * x * y ^ 3 + 34 * x * y ^ 2 * z
        - x * y * z ^ 2 - 20 * x * z ^ 3 + 13 * y ^ 4 - 37 * y ^ 3 * z
        + 17 * y ^ 2 * z ^ 2 + y * z ^ 3 + 39 * z ^ 4) * qfDy x y z
      + (6 * x ^ 3 * y + 4 * x ^ 3 * z + 3 * x ^ 2 * y ^ 2 - 30 * x ^ 2 * y * z
        - 11 * x ^ 2 * z ^ 2 - 8 * x * y ^ 3 + 21 * x * y ^ 2 * z - 2 * x * y * z ^ 2
        - x * z ^ 3 + 9 * y ^ 4 - 4 * y ^ 3 * z + 24 * y ^ 2 * z ^ 2
        + 16 * y * z ^ 3 + 23 * z ^ 4) * qfDz x y z := by
  unfold qfPoly qfDx qfDy qfDz; ring

/-- Explicit degree-7 Nullstellensatz certificate showing `13 * Z^7 ∈ (qfPoly, qfDx, qfDy, qfDz)`
identically over any commutative ring `R`. -/
theorem nullstellensatz_Z {R : Type*} [CommRing R] (x y z : R) :
    13 * z ^ 7 =
      (3 * x ^ 3 - 33 * x ^ 2 * y - 17 * x ^ 2 * z + 26 * x * y ^ 2 - 3 * x * y * z
        - 9 * x * z ^ 2 + 2 * y ^ 3 + 55 * y ^ 2 * z + 2 * z ^ 3) * qfPoly x y z
      + (-4 * x ^ 4 + 57 * x ^ 3 * y + 38 * x ^ 3 * z - 40 * x ^ 2 * y ^ 2
        - 211 * x ^ 2 * y * z - 64 * x ^ 2 * z ^ 2 + 7 * x * y ^ 3 + 246 * x * y ^ 2 * z
        - 193 * x * y * z ^ 2 - 155 * x * z ^ 3 - 50 * y ^ 3 * z + 215 * y ^ 2 * z ^ 2
        + 51 * y * z ^ 3 + 182 * z ^ 4) * qfDx x y z
      + (-2 * x ^ 4 + 6 * x ^ 3 * y + 4 * x ^ 3 * z - 29 * x ^ 2 * y ^ 2
        - 46 * x ^ 2 * y * z + 50 * x ^ 2 * z ^ 2 + 8 * x * y ^ 3 + 173 * x * y ^ 2 * z
        + 7 * x * y * z ^ 2 - 78 * x * z ^ 3 - 3 * y ^ 4 - 171 * y ^ 3 * z
        + 78 * y ^ 2 * z ^ 2 + 15 * y * z ^ 3 + 257 * z ^ 4) * qfDy x y z
      + (-4 * x ^ 3 * y + 9 * x ^ 3 * z + 13 * x ^ 2 * y ^ 2 - 154 * x ^ 2 * y * z
        - 54 * x ^ 2 * z ^ 2 + 6 * x * y ^ 3 + 143 * x * y ^ 2 * z + 25 * x * y * z ^ 2
        + 14 * x * z ^ 3 + 25 * y ^ 4 + 7 * y ^ 3 * z + 148 * y ^ 2 * z ^ 2
        + 118 * y * z ^ 3 + 150 * z ^ 4) * qfDz x y z := by
  unfold qfPoly qfDx qfDy qfDz; ring

/-- Smoothness of `Q_f` over any field `F` with `(13 : F) ≠ 0`: there is no nonzero singular
triple `(x, y, z) ∈ F³`. -/
theorem qf_smooth_away_13 {F : Type*} [Field F] (h13 : (13 : F) ≠ 0) {x y z : F}
    (hQ : qfPoly x y z = 0) (hx : qfDx x y z = 0)
    (hy : qfDy x y z = 0) (hz : qfDz x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx7 : (13 : F) * x ^ 7 = 0 := by rw [nullstellensatz_X, hQ, hx, hy, hz]; ring
  have hy7 : (13 : F) * y ^ 7 = 0 := by rw [nullstellensatz_Y, hQ, hx, hy, hz]; ring
  have hz7 : (13 : F) * z ^ 7 = 0 := by rw [nullstellensatz_Z, hQ, hx, hy, hz]; ring
  exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx7).resolve_left h13),
         eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy7).resolve_left h13),
         eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz7).resolve_left h13)⟩

theorem qf_smooth_away_13_grad_ne_zero {F : Type*} [Field F] (h13 : (13 : F) ≠ 0) {x y z : F}
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0) :
    qfDx x y z ≠ 0 ∨ qfDy x y z ≠ 0 ∨ qfDz x y z ≠ 0 := by
  by_contra h
  push Not at h
  rcases qf_smooth_away_13 h13 hQ h.1 h.2.1 h.2.2 with ⟨rfl, rfl, rfl⟩
  simp at hne

/-! ## Section 3: Reduction at `p = 13`, Regularity Mod `169`, and All-Primes Smoothness -/

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem qf_sing_mod13_z1 :
    ∀ x y : ZMod 13, qfPoly x y 1 = 0 → qfDx x y 1 = 0 → qfDy x y 1 = 0 →
      qfDz x y 1 = 0 → x = 6 ∧ y = 11 := by
  decide

theorem qf_sing_mod13_pt :
    qfPoly (6 : ZMod 13) 11 1 = 0 ∧ qfDx (6 : ZMod 13) 11 1 = 0 ∧
      qfDy (6 : ZMod 13) 11 1 = 0 ∧ qfDz (6 : ZMod 13) 11 1 = 0 := by
  decide

/-- Over `ZMod 13`, the unique projective singular point of `Q_f` is `(6 : 11 : 1)`. -/
theorem qf_sing_mod13_iff {x y z : ZMod 13} (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (qfPoly x y z = 0 ∧ qfDx x y z = 0 ∧ qfDy x y z = 0 ∧ qfDz x y z = 0) ↔
      ProjEq x y z 6 11 1 := by
  constructor
  · rintro ⟨hQ, hx, hy, hz⟩
    by_cases hz0 : z = 0
    · subst hz0
      have hx3 : x ^ 3 = 0 := by simpa [qfDz] using hz
      have hx0 : x = 0 := eq_zero_of_pow_eq_zero hx3
      subst hx0
      have hy3 : y ^ 3 = 0 := by simpa [qfDx] using hx
      have hy0 : y = 0 := eq_zero_of_pow_eq_zero hy3
      subst hy0
      simp at hne
    · have hQ1 : qfPoly (z⁻¹ * x) (z⁻¹ * y) 1 = 0 := by
        have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
        rw [← h1, qfPoly_homog, hQ, mul_zero]
      have hx1 : qfDx (z⁻¹ * x) (z⁻¹ * y) 1 = 0 := by
        have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
        rw [← h1, qfDx_homog, hx, mul_zero]
      have hy1 : qfDy (z⁻¹ * x) (z⁻¹ * y) 1 = 0 := by
        have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
        rw [← h1, qfDy_homog, hy, mul_zero]
      have hz1 : qfDz (z⁻¹ * x) (z⁻¹ * y) 1 = 0 := by
        have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
        rw [← h1, qfDz_homog, hz, mul_zero]
      rcases qf_sing_mod13_z1 _ _ hQ1 hx1 hy1 hz1 with ⟨hux, huy⟩
      refine ⟨z, hz0, ?_, ?_, by ring⟩
      · calc x = z * (z⁻¹ * x) := (mul_inv_cancel_left₀ hz0 x).symm
          _ = z * 6 := by rw [hux]
      · calc y = z * (z⁻¹ * y) := (mul_inv_cancel_left₀ hz0 y).symm
          _ = z * 11 := by rw [huy]
  · rintro ⟨t, _, rfl, rfl, rfl⟩
    rcases qf_sing_mod13_pt with ⟨hQ, hx, hy, hz⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qfPoly_homog, hQ, mul_zero]
    · rw [qfDx_homog, hx, mul_zero]
    · rw [qfDy_homog, hy, mul_zero]
    · rw [qfDz_homog, hz, mul_zero]

/-- Exact Taylor identity around `(6, 11, 1)` showing `Q_f(6 + 13a, 11 + 13b, 1 + 13c) ≡ 78 (mod 169)`
over any commutative ring `R`. -/
theorem qfPoly_sing13_shift {R : Type*} [CommRing R] (a b c : R) :
    qfPoly (6 + 13 * a) (11 + 13 * b) (1 + 13 * c) =
      78 + 169 * (169 * a ^ 3 * c + 13 * a ^ 3 - 169 * a ^ 2 * b ^ 2 - 286 * a ^ 2 * b
        - 507 * a ^ 2 * c ^ 2 + 156 * a ^ 2 * c - 106 * a ^ 2 + 169 * a * b ^ 3
        + 273 * a * b ^ 2 + 338 * a * b * c ^ 2 + 52 * a * b * c + 101 * a * b
        + 169 * a * c ^ 3 - 143 * a * c ^ 2 + 83 * a * c - 2 * a + 78 * b ^ 3
        + 169 * b ^ 2 * c ^ 2 + 26 * b ^ 2 * c + 163 * b ^ 2 - 507 * b * c ^ 3
        + 325 * b * c ^ 2 + 59 * b * c + 109 * b + 169 * c ^ 4 - 299 * c ^ 3
        + 70 * c ^ 2 + 33 * c + 23) := by
  unfold qfPoly; ring

private def cast169To13 : ZMod 169 →+* ZMod 13 :=
  ZMod.castHom (by norm_num : 13 ∣ 169) (ZMod 13)

private theorem zmod169_eq_add_thirteen_mul {u v : ZMod 169}
    (h : cast169To13 u = cast169To13 v) : ∃ a : ZMod 169, u = v + 13 * a := by
  have hsub : cast169To13 (u - v) = 0 := by rw [map_sub, h, sub_self]
  have hdvd : (13 : ℕ) ∣ (u - v).val := by
    have h1 : ((u - v).val : ZMod 13) = 0 := by
      have hcast : cast169To13 (u - v) = ((u - v).val : ZMod 13) := by
        simp [cast169To13]
      rw [← hcast, hsub]
    exact (ZMod.natCast_eq_zero_iff (u - v).val 13).mp h1
  rcases hdvd with ⟨k, hk⟩
  refine ⟨(k : ZMod 169), ?_⟩
  have huv : u - v = 13 * (k : ZMod 169) := by
    calc u - v = ((u - v).val : ZMod 169) := (ZMod.natCast_zmod_val (u - v)).symm
      _ = ((13 * k : ℕ) : ZMod 169) := by rw [hk]
      _ = 13 * (k : ZMod 169) := by push_cast; rfl
  linear_combination huv

/-- Mod-169 obstruction: there is NO triple `(x, y, z) : ZMod 169` congruent to
`(6, 11, 1)` modulo `13` satisfying `qfPoly x y z = 0`. -/
theorem qf_no_mod169_lift (x y z : ZMod 169)
    (hx : cast169To13 x = 6) (hy : cast169To13 y = 11) (hz : cast169To13 z = 1) :
    qfPoly x y z ≠ 0 := by
  have hx' : cast169To13 x = cast169To13 6 := by rw [hx, map_ofNat]
  have hy' : cast169To13 y = cast169To13 11 := by rw [hy, map_ofNat]
  have hz' : cast169To13 z = cast169To13 1 := by rw [hz, map_one]
  rcases zmod169_eq_add_thirteen_mul hx' with ⟨a, rfl⟩
  rcases zmod169_eq_add_thirteen_mul hy' with ⟨b, rfl⟩
  rcases zmod169_eq_add_thirteen_mul hz' with ⟨c, rfl⟩
  rw [qfPoly_sing13_shift]
  have h169 : (169 : ZMod 169) = 0 := by decide
  rw [h169, zero_mul, add_zero]
  decide

/-- Stronger projective mod-169 obstruction: no triple `(x, y, z) : ZMod 169` reducing
projectively to `(6 : 11 : 1)` modulo `13` satisfies `qfPoly x y z = 0`. -/
theorem qf_no_mod169_proj_lift (x y z : ZMod 169)
    (hproj : ProjEq (cast169To13 x) (cast169To13 y) (cast169To13 z) 6 11 1) :
    qfPoly x y z ≠ 0 := by
  rcases hproj with ⟨t, ht, hx, hy, hz⟩
  set u : ZMod 169 := ((t⁻¹).val : ZMod 169)
  have hu : cast169To13 u = t⁻¹ := by
    simp [u, cast169To13]
  have hux : cast169To13 (u * x) = 6 := by
    rw [map_mul, hu, hx, inv_mul_cancel_left₀ ht]
  have huy : cast169To13 (u * y) = 11 := by
    rw [map_mul, hu, hy, inv_mul_cancel_left₀ ht]
  have huz : cast169To13 (u * z) = 1 := by
    rw [map_mul, hu, hz, mul_one, inv_mul_cancel₀ ht]
  intro hQ
  have hQ' : qfPoly (u * x) (u * y) (u * z) = 0 := by
    rw [qfPoly_homog, hQ, mul_zero]
  exact qf_no_mod169_lift (u * x) (u * y) (u * z) hux huy huz hQ'

/-- Every integer solution `(x, y, z)` of `Q_f(x, y, z) = 0` that is primitive at a prime `p`
reduces to a SMOOTH point of `Q_f` modulo `p` (for EVERY prime `p`, including `p = 13`!). -/
theorem qf_primitive_smooth_at_prime {x y z : ℤ} (hQ : qfPoly x y z = 0)
    (p : ℕ) [hp : Fact p.Prime] (hprim : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z)) :
    qfDx (x : ZMod p) (y : ZMod p) (z : ZMod p) ≠ 0 ∨
    qfDy (x : ZMod p) (y : ZMod p) (z : ZMod p) ≠ 0 ∨
    qfDz (x : ZMod p) (y : ZMod p) (z : ZMod p) ≠ 0 := by
  have hne : (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0 ∨ (z : ZMod p) ≠ 0 := by
    by_contra h
    push Not at h
    exact hprim ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h.1,
                 (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h.2.1,
                 (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h.2.2⟩
  have hQp : qfPoly (x : ZMod p) (y : ZMod p) (z : ZMod p) = 0 := by
    have h1 := congrArg (Int.castRingHom (ZMod p)) hQ
    rw [map_qfPoly, map_zero] at h1
    exact h1
  by_cases hp13 : p = 13
  · subst hp13
    by_contra h
    push Not at h
    have hproj : ProjEq (x : ZMod 13) (y : ZMod 13) (z : ZMod 13) 6 11 1 :=
      (qf_sing_mod13_iff hne).mp ⟨hQp, h.1, h.2.1, h.2.2⟩
    have hQ169 : qfPoly (x : ZMod 169) (y : ZMod 169) (z : ZMod 169) = 0 := by
      have h1 := congrArg (Int.castRingHom (ZMod 169)) hQ
      rw [map_qfPoly, map_zero] at h1
      exact h1
    have hproj169 : ProjEq (cast169To13 (x : ZMod 169)) (cast169To13 (y : ZMod 169))
        (cast169To13 (z : ZMod 169)) 6 11 1 := by
      simpa [cast169To13] using hproj
    exact qf_no_mod169_proj_lift (x : ZMod 169) (y : ZMod 169) (z : ZMod 169) hproj169 hQ169
  · have h13 : (13 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 13 := (ZMod.natCast_eq_zero_iff 13 p).mp h0
      have hp13' : p = 13 := ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num : Nat.Prime 13)).mp hdvd)
      exact hp13 hp13'
    exact qf_smooth_away_13_grad_ne_zero h13 hne hQp

/-- Every globally primitive integer triple `(x, y, z)` (`gcd(gcd(x, y), z) = 1`) on `Q_f`
is smooth modulo EVERY prime `p` (including `p = 13`). -/
theorem qf_primitive_smooth_all_primes {x y z : ℤ} (hQ : qfPoly x y z = 0)
    (hprim : Int.gcd (Int.gcd x y) z = 1) (p : ℕ) [hp : Fact p.Prime] :
    qfDx (x : ZMod p) (y : ZMod p) (z : ZMod p) ≠ 0 ∨
    qfDy (x : ZMod p) (y : ZMod p) (z : ZMod p) ≠ 0 ∨
    qfDz (x : ZMod p) (y : ZMod p) (z : ZMod p) ≠ 0 := by
  apply qf_primitive_smooth_at_prime hQ p
  rintro ⟨hx, hy, hz⟩
  have hx' : p ∣ x.natAbs := Int.natCast_dvd.mp hx
  have hy' : p ∣ y.natAbs := Int.natCast_dvd.mp hy
  have hz' : p ∣ z.natAbs := Int.natCast_dvd.mp hz
  have hxy : p ∣ Int.gcd x y := Nat.dvd_gcd hx' hy'
  have hxyz : p ∣ Int.gcd (Int.gcd x y) z := Nat.dvd_gcd (by simpa using hxy) hz'
  rw [hprim] at hxyz
  exact hp.out.not_dvd_one hxyz

/-! ## Section 4: Explicit Point Enumeration over `𝔽_7` and Point Counts over `𝔽_2, 𝔽_3, 𝔽_7, 𝔽_13` -/

/-- The exact 11 projective points of `Q_f(𝔽_7)`:
the reductions of the 7 rational points `P0..P6` together with the 4 extra `𝔽_7`-points `V0..V3`. -/
def IsF7Pt (x y z : ZMod 7) : Prop :=
  ProjEq x y z 1 0 0 ∨
  ProjEq x y z 0 1 0 ∨
  ProjEq x y z 1 1 0 ∨
  ProjEq x y z 1 0 1 ∨
  ProjEq x y z 1 1 1 ∨
  ProjEq x y z 1 6 1 ∨
  ProjEq x y z 5 3 2 ∨
  ProjEq x y z 1 0 2 ∨
  ProjEq x y z 1 0 3 ∨
  ProjEq x y z 1 3 4 ∨
  ProjEq x y z 1 6 3

private theorem qf_F7_z1_iff :
    ∀ x y : ZMod 7, qfPoly x y 1 = 0 ↔
      (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 6) ∨ (x = 6 ∧ y = 5) ∨
      (x = 4 ∧ y = 0) ∨ (x = 5 ∧ y = 0) ∨ (x = 2 ∧ y = 6) ∨ (x = 5 ∧ y = 2) := by
  decide

private theorem qf_F7_pts_eval :
    qfPoly (1 : ZMod 7) 0 0 = 0 ∧ qfPoly (0 : ZMod 7) 1 0 = 0 ∧ qfPoly (1 : ZMod 7) 1 0 = 0 ∧
    qfPoly (1 : ZMod 7) 0 1 = 0 ∧ qfPoly (1 : ZMod 7) 1 1 = 0 ∧ qfPoly (1 : ZMod 7) 6 1 = 0 ∧
    qfPoly (5 : ZMod 7) 3 2 = 0 ∧ qfPoly (1 : ZMod 7) 0 2 = 0 ∧ qfPoly (1 : ZMod 7) 0 3 = 0 ∧
    qfPoly (1 : ZMod 7) 3 4 = 0 ∧ qfPoly (1 : ZMod 7) 6 3 = 0 := by
  decide

/-- Complete enumeration of `Q_f(𝔽_7)`: a nonzero triple `(x, y, z) ∈ 𝔽_7³` lies on `Q_f`
if and only if it is projectively equal to one of the 11 points `P0..P6, V0..V3`. -/
theorem qf_F7_points_iff {x y z : ZMod 7} (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    qfPoly x y z = 0 ↔ IsF7Pt x y z := by
  constructor
  · intro hQ
    by_cases hz : z = 0
    · subst hz
      have hxy : x ≠ 0 ∨ y ≠ 0 := by
        rcases hne with hx | hy | h0
        · exact Or.inl hx
        · exact Or.inr hy
        · exact absurd rfl h0
      rcases (qfPoly_z_eq_zero_iff hxy).mp hQ with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
    · have hQ1 : qfPoly (z⁻¹ * x) (z⁻¹ * y) 1 = 0 := by
        have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
        rw [← h1, qfPoly_homog, hQ, mul_zero]
      have hbase : ProjEq x y z (z⁻¹ * x) (z⁻¹ * y) 1 :=
        ⟨z, hz, (mul_inv_cancel_left₀ hz x).symm, (mul_inv_cancel_left₀ hz y).symm, by ring⟩
      rcases (qf_F7_z1_iff (z⁻¹ * x) (z⁻¹ * y)).mp hQ1 with
        ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
        ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy] at hbase; exact Or.inr (Or.inr (Or.inr (Or.inl hbase)))
      · rw [hx, hy] at hbase; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbase))))
      · rw [hx, hy] at hbase; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbase)))))
      · rw [hx, hy] at hbase
        have h65 : ProjEq (6 : ZMod 7) 5 1 5 3 2 := ⟨4, by decide, by decide, by decide, by decide⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (projEq_trans hbase h65)))))))
      · rw [hx, hy] at hbase
        have h40 : ProjEq (4 : ZMod 7) 0 1 1 0 2 := ⟨4, by decide, by decide, by decide, by decide⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (projEq_trans hbase h40))))))))
      · rw [hx, hy] at hbase
        have h50 : ProjEq (5 : ZMod 7) 0 1 1 0 3 := ⟨5, by decide, by decide, by decide, by decide⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (projEq_trans hbase h50)))))))))
      · rw [hx, hy] at hbase
        have h26 : ProjEq (2 : ZMod 7) 6 1 1 3 4 := ⟨2, by decide, by decide, by decide, by decide⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (projEq_trans hbase h26))))))))))
      · rw [hx, hy] at hbase
        have h52 : ProjEq (5 : ZMod 7) 2 1 1 6 3 := ⟨5, by decide, by decide, by decide, by decide⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (projEq_trans hbase h52))))))))))
  · intro h
    rcases qf_F7_pts_eval with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
    rcases h with h | h | h | h | h | h | h | h | h | h | h
    · exact qfPoly_eq_zero_of_projEq h e0
    · exact qfPoly_eq_zero_of_projEq h e1
    · exact qfPoly_eq_zero_of_projEq h e2
    · exact qfPoly_eq_zero_of_projEq h e3
    · exact qfPoly_eq_zero_of_projEq h e4
    · exact qfPoly_eq_zero_of_projEq h e5
    · exact qfPoly_eq_zero_of_projEq h e6
    · exact qfPoly_eq_zero_of_projEq h e7
    · exact qfPoly_eq_zero_of_projEq h e8
    · exact qfPoly_eq_zero_of_projEq h e9
    · exact qfPoly_eq_zero_of_projEq h e10

/-- Canonical projective representatives in `ℙ²(ZMod p)`:
`Sum.inl (x, y)` encodes `(x : y : 1)`, `Sum.inr (Sum.inl x)` encodes `(x : 1 : 0)`,
and `Sum.inr (Sum.inr ())` encodes `(1 : 0 : 0)`. -/
def projCoord (p : ℕ) : (ZMod p × ZMod p) ⊕ (ZMod p ⊕ Unit) → ZMod p × ZMod p × ZMod p
  | Sum.inl (x, y) => (x, y, 1)
  | Sum.inr (Sum.inl x) => (x, 1, 0)
  | Sum.inr (Sum.inr ()) => (1, 0, 0)

def qfProjCount (p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter fun P : (ZMod p × ZMod p) ⊕ (ZMod p ⊕ Unit) =>
    let c := projCoord p P
    qfPoly c.1 c.2.1 c.2.2 = 0).card

/-- Every nonzero point in `ℙ²(ZMod p)` (for prime `p`) has a unique canonical representative
in `(ZMod p × ZMod p) ⊕ (ZMod p ⊕ Unit)`. -/
theorem existsUnique_projCoord {p : ℕ} [Fact p.Prime] {x y z : ZMod p}
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃! P : (ZMod p × ZMod p) ⊕ (ZMod p ⊕ Unit),
      let c := projCoord p P
      ProjEq x y z c.1 c.2.1 c.2.2 := by
  by_cases hz : z ≠ 0
  · refine ⟨Sum.inl (z⁻¹ * x, z⁻¹ * y),
      ⟨z, hz, (mul_inv_cancel_left₀ hz x).symm, (mul_inv_cancel_left₀ hz y).symm,
        by dsimp only [projCoord]; ring⟩, ?_⟩
    rintro (⟨a, b⟩ | (a | ⟨⟩)) ⟨t, ht, hx, hy, hz'⟩
    · simp only [projCoord] at hx hy hz'
      have htz : t = z := by simpa using hz'.symm
      subst htz
      congr 1; ext
      · rw [hx, inv_mul_cancel_left₀ hz]
      · rw [hy, inv_mul_cancel_left₀ hz]
    · simp only [projCoord, mul_zero] at hz'; exact absurd hz' hz
    · simp only [projCoord, mul_zero] at hz'; exact absurd hz' hz
  · push Not at hz; subst hz
    by_cases hy : y ≠ 0
    · refine ⟨Sum.inr (Sum.inl (y⁻¹ * x)),
        ⟨y, hy, (mul_inv_cancel_left₀ hy x).symm,
          by dsimp only [projCoord]; ring, by dsimp only [projCoord]; ring⟩, ?_⟩
      rintro (⟨a, b⟩ | (a | ⟨⟩)) ⟨t, ht, hx, hy', hz'⟩
      · simp only [projCoord, mul_one] at hz'; exact absurd hz'.symm ht
      · simp only [projCoord] at hx hy'
        have hty : t = y := by simpa using hy'.symm
        subst hty
        congr 2; rw [hx, inv_mul_cancel_left₀ hy]
      · simp only [projCoord, mul_zero] at hy'; exact absurd hy' hy
    · push Not at hy; subst hy
      have hx : x ≠ 0 := by rcases hne with h | h | h <;> simp_all
      refine ⟨Sum.inr (Sum.inr ()),
        ⟨x, hx, by dsimp only [projCoord]; ring,
          by dsimp only [projCoord]; ring, by dsimp only [projCoord]; ring⟩, ?_⟩
      rintro (⟨a, b⟩ | (a | ⟨⟩)) ⟨t, ht, hx', hy', hz'⟩
      · simp only [projCoord, mul_one] at hz'; exact absurd hz'.symm ht
      · simp only [projCoord, mul_one] at hy'; exact absurd hy'.symm ht
      · rfl

theorem qf_F2_card : qfProjCount 2 = 5 := by decide
theorem qf_F3_card : qfProjCount 3 = 6 := by decide
theorem qf_F7_card : qfProjCount 7 = 11 := by decide
theorem qf_F13_card : qfProjCount 13 = 14 := by decide

end Stage2
end BdmtvSplitCartan13

end MergedPart0

section MergedPart1

/-!
# Function Field and Homogeneous Coordinate Ring of `Q_f`

This module constructs:
1. The affine coordinate ring `QfAffRing F := AdjoinRoot (qfPolyY F)` over any field `F`,
   where `qfPolyY F ∈ (Polynomial F)[X]` is the monic cubic `Q_f(X, Y, 1)` in `X` over `F[Y]`.
2. Proof that `qfPolyY_ratFunc F` is irreducible over `RatFunc F` for EVERY field `F`,
   giving the degree-3 function field extension `QfFuncField F := AdjoinRoot (qfPolyY_ratFunc F)`
   of `RatFunc F` together with its algebra norm `qfFuncFieldNorm F : QfFuncField F →* RatFunc F`.
3. Confirmation that the infinite points `Z = 0` are precisely `P_0 = (1,0,0), P_1 = (0,1,0), P_2 = (1,1,0)`.
4. The universal homogeneous coordinate ring `QfHomRing R := MvPolynomial (Fin 3) R ⧸ Ideal.span {qfMvPoly R}`
   and the concrete reduced monomial spaces `V d R` (of dimension `4 * d - 2` for `d ≥ 2`, using
   leading-term `X^3 * Z` reduction), with exact `V 4 R ≃ₗ[R] (Fin 14 → R)`, injective embeddings
   `toQfHomRing d : V d R →ₗ[R] QfHomRing R`, computable bilinear multiplication maps
   `mulV d1 d2 : V d1 R →ₗ[R] V d2 R →ₗ[R] V (d1 + d2) R`, associativity, commutativity,
   evaluation compatibility on `Q_f`, and base-change compatibility along arbitrary ring homomorphisms.
-/

namespace BdmtvSplitCartan13
namespace Stage2

/-! ## Section 1: Monic Cubic `qfPolyY`, Affine Coordinate Ring, and Function Field `QfFuncField` -/

/-- The dehomogenized quartic `Q_f(X, Y, 1)` viewed as a monic cubic in `X` over `F[Y]`. -/
noncomputable def qfPolyY (F : Type*) [Field F] : Polynomial (Polynomial F) :=
  Polynomial.X ^ 3
    + Polynomial.C (-Polynomial.X ^ 2 - 3) * Polynomial.X ^ 2
    + Polynomial.C (Polynomial.X ^ 3 + 2 * Polynomial.X + 1) * Polynomial.X
    + Polynomial.C (Polynomial.X ^ 2 - 3 * Polynomial.X + 1)

theorem qfPolyY_eval (F : Type*) [Field F] (r : Polynomial F) :
    (qfPolyY F).eval r = qfPoly r Polynomial.X 1 := by
  simp only [qfPolyY, qfPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

private lemma qfPolyY_tail_degree_lt (F : Type*) [Field F] :
    (Polynomial.C (-Polynomial.X ^ 2 - 3) * Polynomial.X ^ 2
      + Polynomial.C (Polynomial.X ^ 3 + 2 * Polynomial.X + 1) * Polynomial.X
      + Polynomial.C (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) : Polynomial (Polynomial F)).degree
      < (Polynomial.X ^ 3 : Polynomial (Polynomial F)).degree := by
  rw [Polynomial.degree_X_pow]
  have h1 : (Polynomial.C (-Polynomial.X ^ 2 - 3) * Polynomial.X ^ 2 :
      Polynomial (Polynomial F)).degree ≤ 2 := by
    calc _ ≤ (Polynomial.C (-Polynomial.X ^ 2 - 3) : Polynomial (Polynomial F)).degree
              + (Polynomial.X ^ 2 : Polynomial (Polynomial F)).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
      _ = 2 := by norm_num
  have h2 : (Polynomial.C (Polynomial.X ^ 3 + 2 * Polynomial.X + 1) * Polynomial.X :
      Polynomial (Polynomial F)).degree ≤ 2 := by
    calc _ ≤ (Polynomial.C (Polynomial.X ^ 3 + 2 * Polynomial.X + 1) : Polynomial (Polynomial F)).degree
              + (Polynomial.X : Polynomial (Polynomial F)).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
      _ ≤ 2 := by decide
  have h3 : (Polynomial.C (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) :
      Polynomial (Polynomial F)).degree ≤ 2 :=
    Polynomial.degree_C_le.trans (by decide)
  have hsum : (Polynomial.C (-Polynomial.X ^ 2 - 3) * Polynomial.X ^ 2
      + Polynomial.C (Polynomial.X ^ 3 + 2 * Polynomial.X + 1) * Polynomial.X
      + Polynomial.C (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) :
      Polynomial (Polynomial F)).degree ≤ 2 :=
    (Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_add_le _ _).trans (max_le h1 h2)) h3)
  exact lt_of_le_of_lt hsum (by decide)

theorem qfPolyY_monic (F : Type*) [Field F] : (qfPolyY F).Monic := by
  have hrew : qfPolyY F = Polynomial.X ^ 3
      + (Polynomial.C (-Polynomial.X ^ 2 - 3) * Polynomial.X ^ 2
        + Polynomial.C (Polynomial.X ^ 3 + 2 * Polynomial.X + 1) * Polynomial.X
        + Polynomial.C (Polynomial.X ^ 2 - 3 * Polynomial.X + 1)) := by
    simp only [qfPolyY]; ring
  rw [hrew]
  exact (Polynomial.monic_X_pow 3).add_of_left (qfPolyY_tail_degree_lt F)

theorem qfPolyY_natDegree (F : Type*) [Field F] : (qfPolyY F).natDegree = 3 := by
  have hrew : qfPolyY F = Polynomial.X ^ 3
      + (Polynomial.C (-Polynomial.X ^ 2 - 3) * Polynomial.X ^ 2
        + Polynomial.C (Polynomial.X ^ 3 + 2 * Polynomial.X + 1) * Polynomial.X
        + Polynomial.C (Polynomial.X ^ 2 - 3 * Polynomial.X + 1)) := by
    simp only [qfPolyY]; ring
  rw [hrew, Polynomial.natDegree_add_eq_left_of_degree_lt (qfPolyY_tail_degree_lt F),
    Polynomial.natDegree_X_pow]

/-- The affine coordinate ring `F[Y][X] / (Q_f(X, Y, 1))` of the `Z = 1` chart of `Q_f`. -/
abbrev QfAffRing (F : Type*) [Field F] := AdjoinRoot (qfPolyY F)

/-- `qfPolyY F` lifted to a monic cubic polynomial over the rational function field `RatFunc F`. -/
noncomputable def qfPolyY_ratFunc (F : Type*) [Field F] : Polynomial (RatFunc F) :=
  (qfPolyY F).map (algebraMap (Polynomial F) (RatFunc F))

theorem qfPolyY_ratFunc_monic (F : Type*) [Field F] : (qfPolyY_ratFunc F).Monic :=
  (qfPolyY_monic F).map _

theorem qfPolyY_ratFunc_natDegree (F : Type*) [Field F] : (qfPolyY_ratFunc F).natDegree = 3 := by
  rw [qfPolyY_ratFunc, (qfPolyY_monic F).natDegree_map, qfPolyY_natDegree]

private lemma coeff_quad_base (F : Type*) [Field F] :
    (Polynomial.X ^ 2 - 3 * Polynomial.X + 1 : Polynomial F).coeff 2 = 1 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_one]
  norm_num

private lemma natDegree_quad_base (F : Type*) [Field F] :
    (Polynomial.X ^ 2 - 3 * Polynomial.X + 1 : Polynomial F).natDegree = 2 := by
  set q : Polynomial F := Polynomial.X ^ 2 - 3 * Polynomial.X + 1
  have hle : q.natDegree ≤ 2 := by
    have h1 : (Polynomial.X ^ 2 - 3 * Polynomial.X : Polynomial F).natDegree ≤ 2 :=
      Polynomial.natDegree_sub_le_of_le (by rw [Polynomial.natDegree_X_pow (R := F)]) (by
        have h3 : (3 : Polynomial F) = Polynomial.C 3 := rfl
        calc (3 * Polynomial.X : Polynomial F).natDegree
            ≤ (3 : Polynomial F).natDegree + (Polynomial.X : Polynomial F).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := add_le_add (by rw [h3, Polynomial.natDegree_C]) Polynomial.natDegree_X_le
          _ ≤ 2 := by omega)
    exact Polynomial.natDegree_add_le_of_le h1 (by rw [Polynomial.natDegree_one])
  have hge : 2 ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero (by
    rw [coeff_quad_base]; exact one_ne_zero)
  omega

/-- Over ANY field `F`, `qfPolyY F` has no root in `F[Y]`. -/
theorem qfPolyY_no_poly_root (F : Type*) [Field F] (r : Polynomial F) :
    (qfPolyY F).eval r ≠ 0 := by
  intro hr
  set q0 : Polynomial F := Polynomial.X ^ 2 - 3 * Polynomial.X + 1
  have hq0_ne : q0 ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial F => p.coeff 2) h0
    rw [coeff_quad_base, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  have hq0_deg : q0.natDegree = 2 := natDegree_quad_base F
  have hdvd : r ∣ q0 := by
    refine ⟨-(r ^ 2 + (-Polynomial.X ^ 2 - 3) * r + (Polynomial.X ^ 3 + 2 * Polynomial.X + 1)), ?_⟩
    rw [qfPolyY_eval] at hr
    unfold qfPoly at hr
    linear_combination hr
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at hdvd; exact hq0_ne hdvd
  have hr_deg : r.natDegree ≤ 2 := by
    rw [← hq0_deg]; exact Polynomial.natDegree_le_of_dvd hdvd hq0_ne
  set a : F := r.coeff 2
  set b : F := r.coeff 1
  set c : F := r.coeff 0
  have hr_eq : r = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X
      + Polynomial.C c := by
    ext n
    match n with
    | 0 => simp [a, b, c]
    | 1 => simp [a, b, c]
    | 2 => simp [a, b, c]
    | n + 3 =>
      have hlt : r.natDegree < n + 3 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hrc : r = Polynomial.C c := by simpa [ha, hb] using hr_eq
      rw [hrc, qfPolyY_eval] at hr
      have hexp : qfPoly (Polynomial.C c) Polynomial.X 1 =
          Polynomial.C c * Polynomial.X ^ 3
          + Polynomial.C (1 - c ^ 2) * Polynomial.X ^ 2
          + Polynomial.C (2 * c - 3) * Polynomial.X
          + Polynomial.C (c ^ 3 - 3 * c ^ 2 + c + 1) := by
        unfold qfPoly; simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]; ring
      rw [hexp] at hr
      have hc0 : c = 0 := by
        have h3 := congrArg (fun p : Polynomial F => p.coeff 3) hr
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero] at h3
        simpa using h3
      have h10 : (1 : F) = 0 := by
        have h2 := congrArg (fun p : Polynomial F => p.coeff 2) hr
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero] at h2
        simp [hc0] at h2
      exact one_ne_zero h10
    · have hrbc : r = Polynomial.C b * Polynomial.X + Polynomial.C c := by
        simpa [ha] using hr_eq
      rw [hrbc, qfPolyY_eval] at hr
      have hexp : qfPoly (Polynomial.C b * Polynomial.X + Polynomial.C c) Polynomial.X 1 =
          Polynomial.C (-b ^ 2 + b) * Polynomial.X ^ 4
          + Polynomial.C (b ^ 3 - 2 * b * c + c) * Polynomial.X ^ 3
          + Polynomial.C (3 * b ^ 2 * c - 3 * b ^ 2 + 2 * b - c ^ 2 + 1) * Polynomial.X ^ 2
          + Polynomial.C (3 * b * c ^ 2 - 6 * b * c + b + 2 * c - 3) * Polynomial.X
          + Polynomial.C (c ^ 3 - 3 * c ^ 2 + c + 1) := by
        unfold qfPoly; simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
      rw [hexp] at hr
      have hb4 : -b ^ 2 + b = 0 := by
        have h4 := congrArg (fun p : Polynomial F => p.coeff 4) hr
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero] at h4
        simpa using h4
      have hb1 : b = 1 := by
        have hmul : b * (1 - b) = 0 := by linear_combination hb4
        have h1b : 1 - b = 0 := (mul_eq_zero.mp hmul).resolve_left hb
        linear_combination -h1b
      have hc1 : c = 1 := by
        have h3 := congrArg (fun p : Polynomial F => p.coeff 3) hr
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero] at h3
        have h3' : b ^ 3 - 2 * b * c + c = 0 := by simpa using h3
        rw [hb1] at h3'; linear_combination -h3'
      have h20 : (2 : F) = 0 := by
        have h2 := congrArg (fun p : Polynomial F => p.coeff 2) hr
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero] at h2
        have h2' : 3 * b ^ 2 * c - 3 * b ^ 2 + 2 * b - c ^ 2 + 1 = 0 := by simpa using h2
        rw [hb1, hc1] at h2'; linear_combination h2'
      have h30 : (-3 : F) = 0 := by
        have h1 := congrArg (fun p : Polynomial F => p.coeff 1) hr
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero] at h1
        have h1' : 3 * b * c ^ 2 - 6 * b * c + b + 2 * c - 3 = 0 := by simpa using h1
        rw [hb1, hc1] at h1'; linear_combination h1'
      have h10 : (1 : F) = 0 := by linear_combination 2 * h20 + h30
      exact one_ne_zero h10
  · have hr_deg2 : r.natDegree = 2 := by
      have hge : 2 ≤ r.natDegree := Polynomial.le_natDegree_of_ne_zero ha
      omega
    rcases hdvd with ⟨s, hs⟩
    have hs_ne : s ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hs; exact hq0_ne hs
    have hs_deg : s.natDegree = 0 := by
      have hadd := Polynomial.natDegree_mul hr_ne hs_ne
      rw [← hs, hq0_deg, hr_deg2] at hadd
      omega
    have hs_eq : s = Polynomial.C (s.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hs_deg
    set u : F := s.coeff 0
    have hu : u ≠ 0 := by
      intro h0; rw [h0, map_zero] at hs_eq; exact hs_ne hs_eq
    have hr_q0 : r = Polynomial.C u⁻¹ * q0 := by
      rw [hs_eq] at hs
      calc r = Polynomial.C u⁻¹ * (r * Polynomial.C u) := by
            rw [mul_left_comm, ← map_mul, inv_mul_cancel₀ hu, map_one, mul_one]
        _ = Polynomial.C u⁻¹ * q0 := by rw [← hs]
    set k : F := u⁻¹
    have hk : k ≠ 0 := inv_ne_zero hu
    rw [hr_q0, qfPolyY_eval] at hr
    have hexp : qfPoly (Polynomial.C k * q0) Polynomial.X 1 =
        Polynomial.C (k ^ 3 - k ^ 2) * Polynomial.X ^ 6
        + Polynomial.C (-9 * k ^ 3 + 6 * k ^ 2 + k) * Polynomial.X ^ 5
        + Polynomial.C (30 * k ^ 3 - 14 * k ^ 2 - 3 * k) * Polynomial.X ^ 4
        + Polynomial.C (-45 * k ^ 3 + 24 * k ^ 2 + 3 * k) * Polynomial.X ^ 3
        + Polynomial.C (30 * k ^ 3 - 34 * k ^ 2 - 5 * k + 1) * Polynomial.X ^ 2
        + Polynomial.C (-9 * k ^ 3 + 18 * k ^ 2 - k - 3) * Polynomial.X
        + Polynomial.C (k ^ 3 - 3 * k ^ 2 + k + 1) := by
      simp only [q0, qfPoly, map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]
      ring
    rw [hexp] at hr
    have hk6 : k ^ 3 - k ^ 2 = 0 := by
      have h6 := congrArg (fun p : Polynomial F => p.coeff 6) hr
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, Polynomial.coeff_zero] at h6
      simpa using h6
    have hk1 : k = 1 := by
      have hmul : k ^ 2 * (k - 1) = 0 := by linear_combination hk6
      have hk1' : k - 1 = 0 := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hk)
      linear_combination hk1'
    have h50 : (-2 : F) = 0 := by
      have h5 := congrArg (fun p : Polynomial F => p.coeff 5) hr
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, Polynomial.coeff_zero] at h5
      have h5' : -9 * k ^ 3 + 6 * k ^ 2 + k = 0 := by simpa using h5
      rw [hk1] at h5'; linear_combination h5'
    have h40 : (13 : F) = 0 := by
      have h4 := congrArg (fun p : Polynomial F => p.coeff 4) hr
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, Polynomial.coeff_zero] at h4
      have h4' : 30 * k ^ 3 - 14 * k ^ 2 - 3 * k = 0 := by simpa using h4
      rw [hk1] at h4'; linear_combination h4'
    have h10 : (1 : F) = 0 := by linear_combination h40 + 6 * h50
    exact one_ne_zero h10

/-- Over ANY field `F`, `qfPolyY_ratFunc F` has no root in `RatFunc F`. -/
theorem qfPolyY_ratFunc_no_root (F : Type*) [Field F] (α : RatFunc F) :
    (qfPolyY_ratFunc F).eval α ≠ 0 := by
  intro hα
  have hint : IsIntegral (Polynomial F) α := by
    refine ⟨qfPolyY F, qfPolyY_monic F, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    exact hα
  rcases IsIntegrallyClosed.isIntegral_iff.mp hint with ⟨r, hr⟩
  have hev : algebraMap (Polynomial F) (RatFunc F) ((qfPolyY F).eval r) = 0 := by
    rw [← Polynomial.eval_map_apply, ← qfPolyY_ratFunc, hr, hα]
  have hr0 : (qfPolyY F).eval r = 0 :=
    (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by rw [hev, map_zero])
  exact qfPolyY_no_poly_root F r hr0

/-- Over ANY field `F`, the cubic `qfPolyY_ratFunc F` is irreducible over `RatFunc F`. -/
theorem qfPolyY_ratFunc_irreducible (F : Type*) [Field F] :
    Irreducible (qfPolyY_ratFunc F) := by
  set P := qfPolyY_ratFunc F
  have hdeg : P.natDegree = 3 := qfPolyY_ratFunc_natDegree F
  have hne : P ≠ 0 := (qfPolyY_ratFunc_monic F).ne_zero
  refine ⟨?_, ?_⟩
  · intro hunit
    have h0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  · intro u v huv
    have hu_ne : u ≠ 0 := fun h0 => hne (by rw [huv, h0, zero_mul])
    have hv_ne : v ≠ 0 := fun h0 => hne (by rw [huv, h0, mul_zero])
    have hsum : u.natDegree + v.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hu_ne hv_ne, ← huv, hdeg]
    by_cases hu0 : u.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro h0
        apply hu_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu0, h0, map_zero]))
    · by_cases hv0 : v.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hv0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro h0
          apply hv_ne
          rw [Polynomial.eq_C_of_natDegree_eq_zero hv0, h0, map_zero]))
      · exfalso
        have hlin : u.natDegree = 1 ∨ v.natDegree = 1 := by omega
        rcases hlin with hu1 | hv1
        · have hroot : ∃ α : RatFunc F, u.eval α = 0 := by
            refine ⟨-u.coeff 0 / u.coeff 1, ?_⟩
            have h1 : u = Polynomial.C (u.coeff 1) * Polynomial.X + Polynomial.C (u.coeff 0) :=
              Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hu1))
            have hlc : u.coeff 1 ≠ 0 := by
              rw [← hu1]; exact Polynomial.leadingCoeff_ne_zero.mpr hu_ne
            conv_lhs => rw [h1]
            simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            field_simp [hlc]; ring
          rcases hroot with ⟨α, hα⟩
          apply qfPolyY_ratFunc_no_root F α
          change P.eval α = 0
          rw [huv, Polynomial.eval_mul, hα, zero_mul]
        · have hroot : ∃ α : RatFunc F, v.eval α = 0 := by
            refine ⟨-v.coeff 0 / v.coeff 1, ?_⟩
            have h1 : v = Polynomial.C (v.coeff 1) * Polynomial.X + Polynomial.C (v.coeff 0) :=
              Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hv1))
            have hlc : v.coeff 1 ≠ 0 := by
              rw [← hv1]; exact Polynomial.leadingCoeff_ne_zero.mpr hv_ne
            conv_lhs => rw [h1]
            simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            field_simp [hlc]; ring
          rcases hroot with ⟨α, hα⟩
          apply qfPolyY_ratFunc_no_root F α
          change P.eval α = 0
          rw [huv, Polynomial.eval_mul, hα, mul_zero]

/-- The function field `F(Q_f) = F(Y)[X] / (Q_f(X, Y, 1))`, a degree-3 field extension of `RatFunc F`. -/
abbrev QfFuncField (F : Type*) [Field F] := AdjoinRoot (qfPolyY_ratFunc F)

instance qfPolyY_ratFunc_fact_irreducible (F : Type*) [Field F] :
    Fact (Irreducible (qfPolyY_ratFunc F)) :=
  ⟨qfPolyY_ratFunc_irreducible F⟩

/-- The algebra norm `N : F(Q_f) →* F(Y)` of the degree-3 extension `QfFuncField F / RatFunc F`. -/
noncomputable def qfFuncFieldNorm (F : Type*) [Field F] : QfFuncField F →* RatFunc F :=
  Algebra.norm (RatFunc F)

theorem qfFuncField_finrank (F : Type*) [Field F] :
    Module.finrank (RatFunc F) (QfFuncField F) = 3 := by
  let hpb := AdjoinRoot.powerBasis (qfPolyY_ratFunc_monic F).ne_zero
  rw [hpb.finrank, AdjoinRoot.powerBasis_dim, qfPolyY_ratFunc_natDegree]

/-- The `Z = 0` points at infinity of `Q_f` over any field `F` are precisely
`P_0 = (1, 0, 0)`, `P_1 = (0, 1, 0)`, and `P_2 = (1, 1, 0)`. -/
theorem qf_infinite_points_iff {F : Type*} [Field F] {x y : F} (hne : x ≠ 0 ∨ y ≠ 0) :
    qfPoly x y 0 = 0 ↔
      ProjEq x y 0 1 0 0 ∨ ProjEq x y 0 0 1 0 ∨ ProjEq x y 0 1 1 0 :=
  qfPoly_z_eq_zero_iff hne

/-! ## Section 2: Homogeneous Coordinate Ring `QfHomRing` and Reduced Graded Spaces `V d R` -/

/-- The plane quartic `Q_f` as a multivariate polynomial in `R[X, Y, Z]`. -/
noncomputable def qfMvPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  qfPoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

/-- The homogeneous coordinate ring `R[X, Y, Z] / (Q_f)` over any commutative ring `R`. -/
abbrev QfHomRing (R : Type*) [CommRing R] :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span {qfMvPoly R}

/-- Canonical quotient algebra homomorphism `R[X, Y, Z] →ₐ[R] QfHomRing R`. -/
noncomputable def qfHomMk (R : Type*) [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] QfHomRing R :=
  Ideal.Quotient.mkₐ R (Ideal.span {qfMvPoly R})

/-- Evaluation of elements of `QfHomRing R` at a point `(x, y, z) ∈ R³` lying on `Q_f`. -/
noncomputable def evalQfHomRing {R : Type*} [CommRing R] (x y z : R) (h : qfPoly x y z = 0) :
    QfHomRing R →ₐ[R] R :=
  Ideal.Quotient.liftₐ (Ideal.span {qfMvPoly R}) (MvPolynomial.aeval ![x, y, z]) fun p hp => by
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    have hq : MvPolynomial.aeval ![x, y, z] (qfMvPoly R) = 0 := by
      simp only [qfMvPoly, qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat,
        MvPolynomial.aeval_X]
      simpa [qfPoly] using h
    rw [hq, zero_mul]

/-- Predicate for a degree-`d` monomial `(a, b, c)` reduced with respect to the leading term `X^3 * Z`. -/
def isReducedMon (d : ℕ) (m : ℕ × ℕ × ℕ) : Prop :=
  m.1 + m.2.1 + m.2.2 = d ∧ ¬ (3 ≤ m.1 ∧ 1 ≤ m.2.2)

instance (d : ℕ) (m : ℕ × ℕ × ℕ) : Decidable (isReducedMon d m) := by
  unfold isReducedMon; infer_instance

/-- The subtype of reduced degree-`d` monomials (not divisible by `X^3 * Z`). -/
abbrev ReducedMon (d : ℕ) := { m : ℕ × ℕ × ℕ // isReducedMon d m }

/-- Canonical ordered list of reduced degree-`d` monomials, matching the lexicographic order
`[(a, b, d - a - b) for a in d..0 for b in (d-a)..0 if not (a ≥ 3 and d-a-b ≥ 1)]`. -/
def reducedMonList (d : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (d + 1)).reverse.flatMap fun a =>
    ((List.range (d - a + 1)).reverse.filter fun b =>
      !(decide (3 ≤ a ∧ 1 ≤ d - a - b))).map fun b => (a, b, d - a - b)

theorem mem_reducedMonList_iff {d : ℕ} {m : ℕ × ℕ × ℕ} :
    m ∈ reducedMonList d ↔ isReducedMon d m := by
  rcases m with ⟨a, b, c⟩
  simp only [reducedMonList, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, isReducedMon]
  constructor
  · rintro ⟨a', ha', b', ⟨hb', hred⟩, heq⟩
    injection heq with ha hbc
    injection hbc with hb hc
    subst ha; subst hb; subst hc
    exact ⟨by omega, hred⟩
  · rintro ⟨hsum, hred⟩
    refine ⟨a, by omega, b, ⟨by omega, ?_⟩, ?_⟩
    · have : d - a - b = c := by omega
      rwa [this]
    · have : d - a - b = c := by omega
      simp [this]

theorem nodup_reducedMonList (d : ℕ) : (reducedMonList d).Nodup := by
  unfold reducedMonList
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    refine List.Nodup.map ?_ (List.Nodup.filter _ (List.nodup_reverse.mpr List.nodup_range))
    intro b1 b2 h
    injection h with _ h'
    injection h' with hb _
  · refine List.Pairwise.imp ?_ (List.nodup_reverse.mpr List.nodup_range)
    intro a1 a2 hne
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx1 hx2
    simp only [List.mem_map, List.mem_filter] at hx1 hx2
    rcases hx1 with ⟨b1, _, rfl⟩
    rcases hx2 with ⟨b2, _, h⟩
    injection h with ha _
    exact hne ha.symm

private lemma filter_inner_length (d a : ℕ) (ha : a ≤ d) :
    (((List.range (d - a + 1)).reverse.filter fun b =>
      !(decide (3 ≤ a ∧ 1 ≤ d - a - b))).length) =
      if a < 3 then d - a + 1 else 1 := by
  by_cases ha3 : a < 3
  · simp only [ha3, ↓reduceIte]
    have hfilt : ((List.range (d - a + 1)).reverse.filter fun b =>
        !(decide (3 ≤ a ∧ 1 ≤ d - a - b))) = (List.range (d - a + 1)).reverse := by
      apply List.filter_eq_self.mpr
      intro b _
      simp [show ¬ (3 ≤ a) by omega]
    rw [hfilt, List.length_reverse, List.length_range]
  · simp only [ha3, ↓reduceIte]
    have ha3' : 3 ≤ a := by omega
    have hsub : ∀ b ∈ (List.range (d - a + 1)).reverse,
        (!(decide (3 ≤ a ∧ 1 ≤ d - a - b))) = (b == d - a) := by
      intro b hb
      rw [List.mem_reverse, List.mem_range] at hb
      by_cases hbd : b = d - a
      · subst hbd; simp
      · have h1 : 1 ≤ d - a - b := by omega
        simp [ha3', h1, hbd]
    rw [List.filter_congr hsub]
    have hmem : d - a ∈ (List.range (d - a + 1)).reverse := by
      rw [List.mem_reverse, List.mem_range]; omega
    have hnd : ((List.range (d - a + 1)).reverse).Nodup :=
      List.nodup_reverse.mpr List.nodup_range
    rw [← List.count_eq_length_filter, List.Nodup.count hnd]
    simp [hmem]

theorem length_reducedMonList (d : ℕ) (hd : 2 ≤ d) :
    (reducedMonList d).length = 4 * d - 2 := by
  unfold reducedMonList
  rw [List.length_flatMap]
  have hmap : (((List.range (d + 1)).reverse.map fun a =>
      (((List.range (d - a + 1)).reverse.filter fun b =>
        !(decide (3 ≤ a ∧ 1 ≤ d - a - b))).map fun b => (a, b, d - a - b)).length).sum) =
      ((List.range (d + 1)).map fun a => if a < 3 then d - a + 1 else 1).sum := by
    rw [List.map_reverse, List.sum_reverse]
    congr 1
    apply List.map_congr_left
    intro a ha
    rw [List.mem_range] at ha
    rw [List.length_map, filter_inner_length d a (by omega)]
  rw [hmap]
  have hsum : ∀ n : ℕ, 2 ≤ n →
      ((List.range (n + 1)).map fun a => if a < 3 then d - a + 1 else 1).sum =
        (d + 1) + d + (d - 1) + (n - 2) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk
        simp [List.range_succ]
        omega
      · have hk2 : 2 ≤ k := by omega
        rw [List.range_succ, List.map_append, List.sum_append, ih hk2]
        simp only [List.map_singleton, List.sum_singleton]
        split_ifs <;> omega
  have := hsum d hd
  omega

theorem length_reducedMonList_1 : (reducedMonList 1).length = 3 := by decide
theorem length_reducedMonList_2 : (reducedMonList 2).length = 6 := by decide
theorem length_reducedMonList_3 : (reducedMonList 3).length = 10 := by decide
theorem length_reducedMonList_4 : (reducedMonList 4).length = 14 := by decide
theorem length_reducedMonList_6 : (reducedMonList 6).length = 22 := by decide
theorem length_reducedMonList_8 : (reducedMonList 8).length = 30 := by decide
theorem length_reducedMonList_10 : (reducedMonList 10).length = 38 := by decide

/-- Canonical ordered list of subtype elements `ReducedMon d`. -/
def reducedMonSubtypeList (d : ℕ) : List (ReducedMon d) :=
  (reducedMonList d).pmap (fun m hm => ⟨m, hm⟩) (fun _ h => mem_reducedMonList_iff.mp h)

theorem nodup_reducedMonSubtypeList (d : ℕ) : (reducedMonSubtypeList d).Nodup := by
  unfold reducedMonSubtypeList
  refine (nodup_reducedMonList d).pmap ?_
  intro a _ b _ h
  exact congrArg Subtype.val h

theorem mem_reducedMonSubtypeList (d : ℕ) (m : ReducedMon d) :
    m ∈ reducedMonSubtypeList d := by
  unfold reducedMonSubtypeList
  rw [List.mem_pmap]
  exact ⟨m.1, mem_reducedMonList_iff.mpr m.2, rfl⟩

theorem length_reducedMonSubtypeList (d : ℕ) :
    (reducedMonSubtypeList d).length = (reducedMonList d).length :=
  List.length_pmap

instance instFintypeReducedMon (d : ℕ) : Fintype (ReducedMon d) where
  elems := ⟨↑(reducedMonSubtypeList d), nodup_reducedMonSubtypeList d⟩
  complete := mem_reducedMonSubtypeList d

theorem card_reducedMon (d : ℕ) : Fintype.card (ReducedMon d) = (reducedMonList d).length := by
  change (reducedMonSubtypeList d).length = (reducedMonList d).length
  exact length_reducedMonSubtypeList d

theorem card_reducedMon_eq (d : ℕ) (hd : 2 ≤ d) :
    Fintype.card (ReducedMon d) = 4 * d - 2 := by
  rw [card_reducedMon, length_reducedMonList d hd]

/-- Canonical equivalence indexing `ReducedMon d` by `Fin (reducedMonList d).length`
in the exact lexicographic basis order. -/
def reducedMonEquivFin (d : ℕ) : ReducedMon d ≃ Fin (reducedMonList d).length :=
  let L := reducedMonSubtypeList d
  let hlen : L.length = (reducedMonList d).length := length_reducedMonSubtypeList d
  let e1 : Fin L.length ≃ ReducedMon d :=
    (nodup_reducedMonSubtypeList d).getEquivOfForallMemList L (mem_reducedMonSubtypeList d)
  e1.symm.trans (finCongr hlen)

/-- The concrete degree-`d` reduced homogeneous polynomial space `V_d(R)` over any commutative ring `R`. -/
abbrev V (d : ℕ) (R : Type*) := ReducedMon d → R

theorem finrank_V (F : Type*) [Field F] (d : ℕ) (hd : 2 ≤ d) :
    Module.finrank F (V d F) = 4 * d - 2 := by
  rw [Module.finrank_pi, card_reducedMon_eq d hd]

/-- Concrete linear equivalences `V d R ≃ₗ[R] (Fin n → R)` for the Khuri-Makdisi degrees. -/
def VEquivFin (d n : ℕ) (hn : (reducedMonList d).length = n) (R : Type*) [CommRing R] :
    V d R ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.funCongrLeft R R ((reducedMonEquivFin d).trans (finCongr hn)).symm

def V1Equiv (R : Type*) [CommRing R] : V 1 R ≃ₗ[R] (Fin 3 → R) :=
  VEquivFin 1 3 length_reducedMonList_1 R

def V2Equiv (R : Type*) [CommRing R] : V 2 R ≃ₗ[R] (Fin 6 → R) :=
  VEquivFin 2 6 length_reducedMonList_2 R

def V3Equiv (R : Type*) [CommRing R] : V 3 R ≃ₗ[R] (Fin 10 → R) :=
  VEquivFin 3 10 length_reducedMonList_3 R

def V4Equiv (R : Type*) [CommRing R] : V 4 R ≃ₗ[R] (Fin 14 → R) :=
  VEquivFin 4 14 length_reducedMonList_4 R

def V6Equiv (R : Type*) [CommRing R] : V 6 R ≃ₗ[R] (Fin 22 → R) :=
  VEquivFin 6 22 length_reducedMonList_6 R

def V8Equiv (R : Type*) [CommRing R] : V 8 R ≃ₗ[R] (Fin 30 → R) :=
  VEquivFin 8 30 length_reducedMonList_8 R

def V10Equiv (R : Type*) [CommRing R] : V 10 R ≃ₗ[R] (Fin 38 → R) :=
  VEquivFin 10 38 length_reducedMonList_10 R

/-! ## Section 3: Universal `X^3 * Z` Reduction, Embedding into `QfHomRing`, and `mulV` -/

/-- Exact integer coefficient of the reduced monomial `t` in the `Q_f`-normal form of `X^a Y^b Z^c`,
defined by recursively substituting
`X^3 Z = X^2 Y^2 + 3 X^2 Z^2 - X Y^3 - 2 X Y Z^2 - X Z^3 - Y^2 Z^2 + 3 Y Z^3 - Z^4`. -/
def redMonCoeff : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ → ℤ
  | a, b, c, t =>
    if h : 3 ≤ a ∧ 1 ≤ c then
      redMonCoeff (a - 1) (b + 2) (c - 1) t
      + 3 * redMonCoeff (a - 1) b (c + 1) t
      - redMonCoeff (a - 2) (b + 3) (c - 1) t
      - 2 * redMonCoeff (a - 2) (b + 1) (c + 1) t
      - redMonCoeff (a - 2) b (c + 2) t
      - redMonCoeff (a - 3) (b + 2) (c + 1) t
      + 3 * redMonCoeff (a - 3) (b + 1) (c + 2) t
      - redMonCoeff (a - 3) b (c + 3) t
    else
      if (a, b, c) = t then 1 else 0
termination_by a => a

theorem redMonCoeff_of_reduced {a b c : ℕ} (h : ¬ (3 ≤ a ∧ 1 ≤ c)) (t : ℕ × ℕ × ℕ) :
    redMonCoeff a b c t = if (a, b, c) = t then 1 else 0 := by
  rw [redMonCoeff]
  simp only [h, ↓reduceDIte]

/-- Fundamental `Q_f`-annihilation identity for `redMonCoeff`: for every `(a, b, c)` and `t`,
the reduction linear functional annihilates `X^a Y^b Z^c * Q_f(X, Y, Z)`. -/
theorem redMonCoeff_qf_rel (a b c : ℕ) (t : ℕ × ℕ × ℕ) :
    redMonCoeff (a + 3) b (c + 1) t
      - redMonCoeff (a + 2) (b + 2) c t
      - 3 * redMonCoeff (a + 2) b (c + 2) t
      + redMonCoeff (a + 1) (b + 3) c t
      + 2 * redMonCoeff (a + 1) (b + 1) (c + 2) t
      + redMonCoeff (a + 1) b (c + 3) t
      + redMonCoeff a (b + 2) (c + 2) t
      - 3 * redMonCoeff a (b + 1) (c + 3) t
      + redMonCoeff a b (c + 4) t = 0 := by
  conv_lhs => rw [redMonCoeff]
  have hcond : 3 ≤ a + 3 ∧ 1 ≤ c + 1 := ⟨by omega, by omega⟩
  split_ifs
  have h1 : a + 3 - 1 = a + 2 := by omega
  have h2 : a + 3 - 2 = a + 1 := by omega
  have h3 : a + 3 - 3 = a := by omega
  have hc0 : c + 1 - 1 = c := by omega
  have hc2 : c + 1 + 1 = c + 2 := by omega
  have hc3 : c + 1 + 2 = c + 3 := by omega
  have hc4 : c + 1 + 3 = c + 4 := by omega
  rw [h1, h2, h3, hc0, hc2, hc3, hc4]
  ring

/-- Helper representing the monomial `X^a Y^b Z^c` in `R[X, Y, Z]`. -/
noncomputable def monXYZ (R : Type*) [CommRing R] (a b c : ℕ) : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c

private lemma monXYZ_eq_monomial (R : Type*) [CommRing R] (a b c : ℕ) :
    monXYZ R a b c =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) 1 := by
  simp only [monXYZ, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
    MvPolynomial.monomial_mul_monomial, mul_one, Finsupp.smul_single, smul_eq_mul]

private lemma monXYZ_mul_qfMvPoly (R : Type*) [CommRing R] (a b c : ℕ) :
    monXYZ R a b c * qfMvPoly R =
      monXYZ R (a + 3) b (c + 1)
      - monXYZ R (a + 2) (b + 2) c
      - 3 * monXYZ R (a + 2) b (c + 2)
      + monXYZ R (a + 1) (b + 3) c
      + 2 * monXYZ R (a + 1) (b + 1) (c + 2)
      + monXYZ R (a + 1) b (c + 3)
      + monXYZ R a (b + 2) (c + 2)
      - 3 * monXYZ R a (b + 1) (c + 3)
      + monXYZ R a b (c + 4) := by
  simp only [monXYZ, qfMvPoly, qfPoly, pow_add]
  ring

/-- Every monomial `X^a Y^b Z^c` is congruent modulo `Ideal.span {qfMvPoly R}` to its
`redMonCoeff` reduced combination in `V (a + b + c) R`. -/
theorem monXYZ_sub_red_mem_ideal (R : Type*) [CommRing R] :
    ∀ a b c : ℕ,
      monXYZ R a b c -
        ∑ t : ReducedMon (a + b + c),
          (redMonCoeff a b c t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2
        ∈ Ideal.span {qfMvPoly R} := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b c
    by_cases hred : 3 ≤ a ∧ 1 ≤ c
    · have ha3 : a = (a - 3) + 3 := by omega
      have hc1 : c = (c - 1) + 1 := by omega
      set a' := a - 3
      set c' := c - 1
      have h1 : a - 1 = a' + 2 := by omega
      have h2 : a - 2 = a' + 1 := by omega
      have h3 : a - 3 = a' := rfl
      have hlt1 : a - 1 < a := by omega
      have hlt2 : a - 2 < a := by omega
      have hlt3 : a - 3 < a := by omega
      -- Sum degrees match `a + b + c`
      have hd1 : (a - 1) + (b + 2) + (c - 1) = a + b + c := by omega
      have hd2 : (a - 1) + b + (c + 1) = a + b + c := by omega
      have hd3 : (a - 2) + (b + 3) + (c - 1) = a + b + c := by omega
      have hd4 : (a - 2) + (b + 1) + (c + 1) = a + b + c := by omega
      have hd5 : (a - 2) + b + (c + 2) = a + b + c := by omega
      have hd6 : (a - 3) + (b + 2) + (c + 1) = a + b + c := by omega
      have hd7 : (a - 3) + (b + 1) + (c + 2) = a + b + c := by omega
      have hd8 : (a - 3) + b + (c + 3) = a + b + c := by omega
      have castSum_gen : ∀ {d d' : ℕ} (hd : d = d') (f : ℕ × ℕ × ℕ → MvPolynomial (Fin 3) R),
          (∑ t : ReducedMon d, f t.1) = (∑ t : ReducedMon d', f t.1) := by
        intro d d' hd f; subst hd; rfl
      have castSum : ∀ (x y z : ℕ) (hd : x + y + z = a + b + c),
          (∑ t : ReducedMon (x + y + z),
              (redMonCoeff x y z t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2) =
          (∑ t : ReducedMon (a + b + c),
              (redMonCoeff x y z t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2) :=
        fun x y z hd => castSum_gen hd (fun t => (redMonCoeff x y z t : R) • monXYZ R t.1 t.2.1 t.2.2)
      have m1 := ih (a - 1) hlt1 (b + 2) (c - 1); rw [castSum _ _ _ hd1] at m1
      have m2 := ih (a - 1) hlt1 b (c + 1); rw [castSum _ _ _ hd2] at m2
      have m3 := ih (a - 2) hlt2 (b + 3) (c - 1); rw [castSum _ _ _ hd3] at m3
      have m4 := ih (a - 2) hlt2 (b + 1) (c + 1); rw [castSum _ _ _ hd4] at m4
      have m5 := ih (a - 2) hlt2 b (c + 2); rw [castSum _ _ _ hd5] at m5
      have m6 := ih (a - 3) hlt3 (b + 2) (c + 1); rw [castSum _ _ _ hd6] at m6
      have m7 := ih (a - 3) hlt3 (b + 1) (c + 2); rw [castSum _ _ _ hd7] at m7
      have m8 := ih (a - 3) hlt3 b (c + 3); rw [castSum _ _ _ hd8] at m8
      have hqf : monXYZ R a' b c' * qfMvPoly R ∈ Ideal.span {qfMvPoly R} :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      have hrel : monXYZ R a b c -
          (monXYZ R (a - 1) (b + 2) (c - 1) + 3 * monXYZ R (a - 1) b (c + 1)
           - monXYZ R (a - 2) (b + 3) (c - 1) - 2 * monXYZ R (a - 2) (b + 1) (c + 1)
           - monXYZ R (a - 2) b (c + 2) - monXYZ R (a - 3) (b + 2) (c + 1)
           + 3 * monXYZ R (a - 3) (b + 1) (c + 2) - monXYZ R (a - 3) b (c + 3))
          = monXYZ R a' b c' * qfMvPoly R := by
        rw [monXYZ_mul_qfMvPoly, ← ha3, ← hc1]
        have hc2' : c' + 2 = c + 1 := by omega
        have hc3' : c' + 3 = c + 2 := by omega
        have hc4' : c' + 4 = c + 3 := by omega
        rw [← h1, ← h2, hc2', hc3', hc4']
        ring
      have hcomb :
          (monXYZ R a' b c' * qfMvPoly R)
          + (monXYZ R (a - 1) (b + 2) (c - 1) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 1) (b + 2) (c - 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          + 3 * (monXYZ R (a - 1) b (c + 1) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 1) b (c + 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (monXYZ R (a - 2) (b + 3) (c - 1) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 2) (b + 3) (c - 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - 2 * (monXYZ R (a - 2) (b + 1) (c + 1) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 2) (b + 1) (c + 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (monXYZ R (a - 2) b (c + 2) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 2) b (c + 2) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (monXYZ R (a - 3) (b + 2) (c + 1) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 3) (b + 2) (c + 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          + 3 * (monXYZ R (a - 3) (b + 1) (c + 2) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 3) (b + 1) (c + 2) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (monXYZ R (a - 3) b (c + 3) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 3) b (c + 3) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          ∈ Ideal.span {qfMvPoly R} := by
        refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _
          (Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ hqf m1)
            (Ideal.mul_mem_left _ 3 m2)) m3)
            (Ideal.mul_mem_left _ 2 m4)) m5) m6)
            (Ideal.mul_mem_left _ 3 m7)) m8
      have hsum_eq :
          (∑ t : ReducedMon (a + b + c), (redMonCoeff a b c t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2) =
          (∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 1) (b + 2) (c - 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          + 3 * (∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 1) b (c + 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 2) (b + 3) (c - 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - 2 * (∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 2) (b + 1) (c + 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 2) b (c + 2) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 3) (b + 2) (c + 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          + 3 * (∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 3) (b + 1) (c + 2) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 3) b (c + 3) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        conv_lhs => rw [redMonCoeff]
        split_ifs
        simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
          Algebra.smul_def, map_add, map_sub, map_mul, map_ofNat]
        ring
      have heq : monXYZ R a b c -
          (∑ t : ReducedMon (a + b + c), (redMonCoeff a b c t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2) =
          (monXYZ R a' b c' * qfMvPoly R)
          + (monXYZ R (a - 1) (b + 2) (c - 1) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 1) (b + 2) (c - 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          + 3 * (monXYZ R (a - 1) b (c + 1) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 1) b (c + 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (monXYZ R (a - 2) (b + 3) (c - 1) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 2) (b + 3) (c - 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - 2 * (monXYZ R (a - 2) (b + 1) (c + 1) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 2) (b + 1) (c + 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (monXYZ R (a - 2) b (c + 2) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 2) b (c + 2) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (monXYZ R (a - 3) (b + 2) (c + 1) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 3) (b + 2) (c + 1) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          + 3 * (monXYZ R (a - 3) (b + 1) (c + 2) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 3) (b + 1) (c + 2) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2)
          - (monXYZ R (a - 3) b (c + 3) -
              ∑ t : ReducedMon (a + b + c), (redMonCoeff (a - 3) b (c + 3) t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2) := by
        rw [hsum_eq, ← hrel]; ring
      rw [heq]; exact hcomb
    · set m0 : ReducedMon (a + b + c) := ⟨(a, b, c), ⟨rfl, hred⟩⟩
      have hsum : (∑ t : ReducedMon (a + b + c),
          (redMonCoeff a b c t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2) = monXYZ R a b c := by
        rw [Finset.sum_eq_single m0]
        · rw [redMonCoeff_of_reduced hred]; simp [m0]
        · intro t _ hne
          rw [redMonCoeff_of_reduced hred]
          have hne' : (a, b, c) ≠ t.1 := fun heq => hne (Subtype.ext heq.symm)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ m0) h
      rw [hsum, sub_self]
      exact Ideal.zero_mem _

/-- Linear map lifting a vector `v : V d R` to a degree-`d` homogeneous polynomial in `R[X, Y, Z]`. -/
noncomputable def toMvPoly (d : ℕ) {R : Type*} [CommRing R] :
    V d R →ₗ[R] MvPolynomial (Fin 3) R where
  toFun v := ∑ m : ReducedMon d, v m • monXYZ R m.1.1 m.1.2.1 m.1.2.2
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_smul, Finset.smul_sum]

/-- Canonical `R`-linear embedding `V d R →ₗ[R] QfHomRing R`. -/
noncomputable def toQfHomRing (d : ℕ) {R : Type*} [CommRing R] :
    V d R →ₗ[R] QfHomRing R :=
  (qfHomMk R).toLinearMap.comp (toMvPoly d)

/-- `R`-linear reduction projection from all of `R[X, Y, Z]` to `V d R`. -/
noncomputable def redMvToV (d : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin 3) R →ₗ[R] V d R where
  toFun p t := ∑ m ∈ p.support, p.coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R)
  map_add' p q := by
    ext t
    have hp : (∑ m ∈ p.support, p.coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R)) =
        ∑ m ∈ p.support ∪ q.support, p.coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R) :=
      Finset.sum_subset Finset.subset_union_left fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    have hq : (∑ m ∈ q.support, q.coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R)) =
        ∑ m ∈ p.support ∪ q.support, q.coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R) :=
      Finset.sum_subset Finset.subset_union_right fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    have hpq : (∑ m ∈ (p + q).support, (p + q).coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R)) =
        ∑ m ∈ p.support ∪ q.support, (p + q).coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R) :=
      Finset.sum_subset MvPolynomial.support_add fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    change (∑ m ∈ (p + q).support, (p + q).coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R)) =
      (∑ m ∈ p.support, p.coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R)) +
      (∑ m ∈ q.support, q.coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R))
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [add_mul]
  map_smul' r p := by
    ext t
    change (∑ m ∈ (r • p).support, (r • p).coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R)) =
      r * ∑ m ∈ p.support, p.coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R)
    have hsub : (∑ m ∈ (r • p).support, (r • p).coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R)) =
        ∑ m ∈ p.support, (r • p).coeff m * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R) :=
      Finset.sum_subset MvPolynomial.support_smul fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [mul_assoc]

private lemma redMvToV_monomial (d : ℕ) (R : Type*) [CommRing R] (m : Fin 3 →₀ ℕ) (c : R)
    (t : ReducedMon d) :
    redMvToV d R (MvPolynomial.monomial m c) t = c * (redMonCoeff (m 0) (m 1) (m 2) t.1 : R) := by
  change (∑ k ∈ (MvPolynomial.monomial m c).support,
    (MvPolynomial.monomial m c).coeff k * (redMonCoeff (k 0) (k 1) (k 2) t.1 : R)) = _
  rw [Finset.sum_subset (MvPolynomial.support_monomial_subset (s := m) (a := c)) fun k _ hk => by
    rw [MvPolynomial.notMem_support_iff.mp hk, zero_mul]]
  simp

private lemma redMvToV_monXYZ (d : ℕ) (R : Type*) [CommRing R] (a b c : ℕ) (t : ReducedMon d) :
    redMvToV d R (monXYZ R a b c) t = (redMonCoeff a b c t.1 : R) := by
  rw [monXYZ_eq_monomial, redMvToV_monomial, one_mul]
  set s : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
  have h0 : s 0 = a := by simp [s]
  have h1 : s 1 = b := by simp [s]
  have h2 : s 2 = c := by simp [s]
  rw [h0, h1, h2]

private lemma redMvToV_mul_qfMvPoly (d : ℕ) (R : Type*) [CommRing R] (p : MvPolynomial (Fin 3) R) :
    redMvToV d R (p * qfMvPoly R) = 0 := by
  refine MvPolynomial.induction_on' (p := p) ?_ ?_
  · intro m c
    have hm_eq : m = Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) := by
      ext i
      fin_cases i <;> simp
    have hm : MvPolynomial.monomial m c = c • monXYZ R (m 0) (m 1) (m 2) := by
      rw [monXYZ_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← hm_eq]
    rw [hm, smul_mul_assoc, map_smul, monXYZ_mul_qfMvPoly]
    ext t
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_add, map_sub,
      Pi.add_apply, Pi.sub_apply, redMvToV_monXYZ]
    have h3 : redMvToV d R (3 * monXYZ R (m 0 + 2) (m 1) (m 2 + 2)) t =
        3 * (redMonCoeff (m 0 + 2) (m 1) (m 2 + 2) t.1 : R) := by
      have : (3 : MvPolynomial (Fin 3) R) * monXYZ R (m 0 + 2) (m 1) (m 2 + 2) =
          (3 : R) • monXYZ R (m 0 + 2) (m 1) (m 2 + 2) := by
        rw [Algebra.smul_def, map_ofNat]
      rw [this, map_smul, Pi.smul_apply, smul_eq_mul, redMvToV_monXYZ]
    have h2 : redMvToV d R (2 * monXYZ R (m 0 + 1) (m 1 + 1) (m 2 + 2)) t =
        2 * (redMonCoeff (m 0 + 1) (m 1 + 1) (m 2 + 2) t.1 : R) := by
      have : (2 : MvPolynomial (Fin 3) R) * monXYZ R (m 0 + 1) (m 1 + 1) (m 2 + 2) =
          (2 : R) • monXYZ R (m 0 + 1) (m 1 + 1) (m 2 + 2) := by
        rw [Algebra.smul_def, map_ofNat]
      rw [this, map_smul, Pi.smul_apply, smul_eq_mul, redMvToV_monXYZ]
    have h3' : redMvToV d R (3 * monXYZ R (m 0) (m 1 + 1) (m 2 + 3)) t =
        3 * (redMonCoeff (m 0) (m 1 + 1) (m 2 + 3) t.1 : R) := by
      have : (3 : MvPolynomial (Fin 3) R) * monXYZ R (m 0) (m 1 + 1) (m 2 + 3) =
          (3 : R) • monXYZ R (m 0) (m 1 + 1) (m 2 + 3) := by
        rw [Algebra.smul_def, map_ofNat]
      rw [this, map_smul, Pi.smul_apply, smul_eq_mul, redMvToV_monXYZ]
    rw [h3, h2, h3']
    have hrel := congrArg (Int.cast (R := R)) (redMonCoeff_qf_rel (m 0) (m 1) (m 2) t.1)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_zero] at hrel
    rw [hrel, mul_zero]
  · intro p q hp hq
    rw [add_mul, map_add, hp, hq, add_zero]

/-- Left inverse `QfHomRing R →ₗ[R] V d R` of `toQfHomRing d`. -/
noncomputable def fromQfHomRing (d : ℕ) (R : Type*) [CommRing R] :
    QfHomRing R →ₗ[R] V d R where
  toFun := Quotient.lift (redMvToV d R) fun p q hpq => by
    have hmem : p - q ∈ Ideal.span {qfMvPoly R} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact Quotient.sound hpq
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨g, hg⟩
    have hsub : redMvToV d R (p - q) = 0 := by
      rw [hg, mul_comm]
      exact redMvToV_mul_qfMvPoly d R g
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub
  map_add' x y := by
    refine Quotient.inductionOn₂' x y fun p q => ?_
    exact map_add (redMvToV d R) p q
  map_smul' r x := by
    refine Quotient.inductionOn' x fun p => ?_
    exact map_smul (redMvToV d R) r p

theorem fromQfHomRing_toQfHomRing (d : ℕ) {R : Type*} [CommRing R] (v : V d R) :
    fromQfHomRing d R (toQfHomRing d v) = v := by
  ext t
  change redMvToV d R (toMvPoly d v) t = v t
  simp only [toMvPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, redMvToV_monXYZ]
  rw [Finset.sum_eq_single t]
  · rw [redMonCoeff_of_reduced t.2.2]; simp
  · intro m _ hne
    rw [redMonCoeff_of_reduced m.2.2]
    have hne' : m.1 ≠ t.1 := fun heq => hne (Subtype.ext heq)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ t) h

/-- The canonical embedding `V d R →ₗ[R] QfHomRing R` is injective over ANY commutative ring `R`. -/
theorem toQfHomRing_injective (d : ℕ) {R : Type*} [CommRing R] :
    Function.Injective (toQfHomRing d (R := R)) :=
  Function.LeftInverse.injective (fromQfHomRing_toQfHomRing d)

/-- Universal computable bilinear multiplication map `V d1 R →ₗ[R] V d2 R →ₗ[R] V (d1 + d2) R`
induced by multiplication in `R[X, Y, Z] / (Q_f)`. -/
def mulV (d1 d2 : ℕ) {R : Type*} [CommRing R] :
    V d1 R →ₗ[R] V d2 R →ₗ[R] V (d1 + d2) R :=
  LinearMap.mk₂ R
    (fun u v t =>
      ∑ m1 : ReducedMon d1, ∑ m2 : ReducedMon d2,
        u m1 * v m2 * (redMonCoeff (m1.1.1 + m2.1.1) (m1.1.2.1 + m2.1.2.1) (m1.1.2.2 + m2.1.2.2) t.1 : R))
    (fun u1 u2 v => by
      ext t; simp [add_mul, Finset.sum_add_distrib])
    (fun c u v => by
      ext t; simp [mul_assoc, Finset.mul_sum])
    (fun u v1 v2 => by
      ext t; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by
      ext t; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => by ring)

/-- Named multiplication bilinear maps for the Khuri-Makdisi degrees. -/
def mulV22 (R : Type*) [CommRing R] : V 2 R →ₗ[R] V 2 R →ₗ[R] V 4 R := mulV 2 2
def mulV44 (R : Type*) [CommRing R] : V 4 R →ₗ[R] V 4 R →ₗ[R] V 8 R := mulV 4 4
def mulV26 (R : Type*) [CommRing R] : V 2 R →ₗ[R] V 6 R →ₗ[R] V 8 R := mulV 2 6
def mulV46 (R : Type*) [CommRing R] : V 4 R →ₗ[R] V 6 R →ₗ[R] V 10 R := mulV 4 6

/-- `toQfHomRing` intertwines `mulV` with multiplication in the homogeneous coordinate ring `QfHomRing R`. -/
theorem toQfHomRing_mulV (d1 d2 : ℕ) {R : Type*} [CommRing R] (u : V d1 R) (v : V d2 R) :
    toQfHomRing (d1 + d2) (mulV d1 d2 u v) = toQfHomRing d1 u * toQfHomRing d2 v := by
  have hmon : ∀ (m1 : ReducedMon d1) (m2 : ReducedMon d2),
      qfHomMk R (monXYZ R m1.1.1 m1.1.2.1 m1.1.2.2) * qfHomMk R (monXYZ R m2.1.1 m2.1.2.1 m2.1.2.2) =
      ∑ t : ReducedMon (d1 + d2),
        (redMonCoeff (m1.1.1 + m2.1.1) (m1.1.2.1 + m2.1.2.1) (m1.1.2.2 + m2.1.2.2) t.1 : R) •
          qfHomMk R (monXYZ R t.1.1 t.1.2.1 t.1.2.2) := by
    intro m1 m2
    rw [← map_mul]
    have hprod : monXYZ R m1.1.1 m1.1.2.1 m1.1.2.2 * monXYZ R m2.1.1 m2.1.2.1 m2.1.2.2 =
        monXYZ R (m1.1.1 + m2.1.1) (m1.1.2.1 + m2.1.2.1) (m1.1.2.2 + m2.1.2.2) := by
      simp only [monXYZ, pow_add]; ring
    rw [hprod]
    have hdeg : (m1.1.1 + m2.1.1) + (m1.1.2.1 + m2.1.2.1) + (m1.1.2.2 + m2.1.2.2) = d1 + d2 := by
      have := m1.2.1; have := m2.2.1; omega
    have hmem := monXYZ_sub_red_mem_ideal R (m1.1.1 + m2.1.1) (m1.1.2.1 + m2.1.2.1) (m1.1.2.2 + m2.1.2.2)
    have hcast_gen : ∀ {d d' : ℕ} (hd : d = d') (f : ℕ × ℕ × ℕ → MvPolynomial (Fin 3) R),
        (∑ t : ReducedMon d, f t.1) = (∑ t : ReducedMon d', f t.1) := by
      intro d d' hd f; subst hd; rfl
    rw [hcast_gen hdeg (fun t =>
      (redMonCoeff (m1.1.1 + m2.1.1) (m1.1.2.1 + m2.1.2.1) (m1.1.2.2 + m2.1.2.2) t : R) •
        monXYZ R t.1 t.2.1 t.2.2)] at hmem
    have hq0 : qfHomMk R (monXYZ R (m1.1.1 + m2.1.1) (m1.1.2.1 + m2.1.2.1) (m1.1.2.2 + m2.1.2.2) -
        ∑ t : ReducedMon (d1 + d2),
          (redMonCoeff (m1.1.1 + m2.1.1) (m1.1.2.1 + m2.1.2.1) (m1.1.2.2 + m2.1.2.2) t.1 : R) •
            monXYZ R t.1.1 t.1.2.1 t.1.2.2) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [map_sub, sub_eq_zero] at hq0
    simpa [map_sum, map_smul] using hq0
  simp only [toQfHomRing, LinearMap.comp_apply, AlgHom.toLinearMap_apply, toMvPoly,
    LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  trans ∑ m1 : ReducedMon d1, ∑ m2 : ReducedMon d2,
      (u m1 * v m2) • ∑ t : ReducedMon (d1 + d2),
        (redMonCoeff (m1.1.1 + m2.1.1) (m1.1.2.1 + m2.1.2.1) (m1.1.2.2 + m2.1.2.2) t.1 : R) •
          qfHomMk R (monXYZ R t.1.1 t.1.2.1 t.1.2.2)
  · simp only [mulV, LinearMap.mk₂_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m2 _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [← hmon m1 m2, mul_comm (u m1) (v m2), mul_smul]

/-- Degree cast equivalence `V d1 R ≃ₗ[R] V d2 R` along a degree equality `d1 = d2`. -/
def castV {d1 d2 : ℕ} (h : d1 = d2) {R : Type*} [CommRing R] : V d1 R ≃ₗ[R] V d2 R where
  toFun v t := v ⟨t.1, h.symm ▸ t.2⟩
  invFun v t := v ⟨t.1, h ▸ t.2⟩
  left_inv v := by ext t; rfl
  right_inv v := by ext t; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toQfHomRing_castV {d1 d2 : ℕ} (h : d1 = d2) {R : Type*} [CommRing R] (v : V d1 R) :
    toQfHomRing d2 (castV h v) = toQfHomRing d1 v := by
  subst h; rfl

/-- Commutativity of `mulV`. -/
theorem mulV_comm (d1 d2 : ℕ) {R : Type*} [CommRing R] (u : V d1 R) (v : V d2 R) :
    castV (Nat.add_comm d1 d2) (mulV d1 d2 u v) = mulV d2 d1 v u := by
  apply toQfHomRing_injective (d2 + d1)
  rw [toQfHomRing_castV, toQfHomRing_mulV, toQfHomRing_mulV, mul_comm]

/-- Associativity of `mulV`. -/
theorem mulV_assoc (d1 d2 d3 : ℕ) {R : Type*} [CommRing R] (u : V d1 R) (v : V d2 R) (w : V d3 R) :
    castV (Nat.add_assoc d1 d2 d3) (mulV (d1 + d2) d3 (mulV d1 d2 u v) w) =
      mulV d1 (d2 + d3) u (mulV d2 d3 v w) := by
  apply toQfHomRing_injective (d1 + (d2 + d3))
  rw [toQfHomRing_castV, toQfHomRing_mulV, toQfHomRing_mulV,
    toQfHomRing_mulV, toQfHomRing_mulV, mul_assoc]

/-- Concrete evaluation of a reduced homogeneous polynomial `v : V d R` at `(x, y, z) ∈ R³`. -/
def evalV (d : ℕ) {R : Type*} [CommRing R] (v : V d R) (x y z : R) : R :=
  ∑ m : ReducedMon d, v m * x ^ m.1.1 * y ^ m.1.2.1 * z ^ m.1.2.2

theorem evalV_add (d : ℕ) {R : Type*} [CommRing R] (u v : V d R) (x y z : R) :
    evalV d (u + v) x y z = evalV d u x y z + evalV d v x y z := by
  simp only [evalV, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem evalV_smul (d : ℕ) {R : Type*} [CommRing R] (c : R) (v : V d R) (x y z : R) :
    evalV d (c • v) x y z = c * evalV d v x y z := by
  simp only [evalV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem evalV_zero (d : ℕ) {R : Type*} [CommRing R] (x y z : R) :
    evalV d (0 : V d R) x y z = 0 := by
  simp [evalV]

theorem evalQfHomRing_toQfHomRing (d : ℕ) {R : Type*} [CommRing R] (v : V d R)
    (x y z : R) (h : qfPoly x y z = 0) :
    evalQfHomRing x y z h (toQfHomRing d v) = evalV d v x y z := by
  simp only [evalQfHomRing, toQfHomRing, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    toMvPoly, LinearMap.coe_mk, AddHom.coe_mk, qfHomMk, map_sum, map_smul,
    Ideal.Quotient.liftₐ_apply, Ideal.Quotient.mkₐ_eq_mk,
    monXYZ, map_mul, map_pow, smul_eq_mul, evalV]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [mul_assoc]

/-- Evaluation compatibility: on any point `(x, y, z) ∈ R³` satisfying `qfPoly x y z = 0`,
`evalV` is multiplicative with respect to `mulV`. -/
theorem evalV_mulV (d1 d2 : ℕ) {R : Type*} [CommRing R] (u : V d1 R) (v : V d2 R)
    (x y z : R) (h : qfPoly x y z = 0) :
    evalV (d1 + d2) (mulV d1 d2 u v) x y z = evalV d1 u x y z * evalV d2 v x y z := by
  rw [← evalQfHomRing_toQfHomRing _ _ x y z h, toQfHomRing_mulV, map_mul,
    evalQfHomRing_toQfHomRing _ _ x y z h, evalQfHomRing_toQfHomRing _ _ x y z h]

/-- Base change of vectors in `V d R` along any ring homomorphism `φ : R →+* S`. -/
def mapV (d : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (v : V d R) : V d S :=
  fun m => φ (v m)

theorem mapV_add (d : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : V d R) :
    mapV d φ (u + v) = mapV d φ u + mapV d φ v := by
  ext m; simp [mapV]

theorem mapV_smul (d : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (v : V d R) :
    mapV d φ (c • v) = φ c • mapV d φ v := by
  ext m; simp [mapV]

theorem mapV_zero (d : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapV d φ 0 = 0 := by
  ext m; simp [mapV]

theorem mapV_mulV (d1 d2 : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : V d1 R) (v : V d2 R) :
    mapV (d1 + d2) φ (mulV d1 d2 u v) = mulV d1 d2 (mapV d1 φ u) (mapV d2 φ v) := by
  ext t
  simp [mapV, mulV, map_sum, map_mul, map_intCast]

theorem mapV_evalV (d : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : V d R) (x y z : R) :
    φ (evalV d v x y z) = evalV d (mapV d φ v) (φ x) (φ y) (φ z) := by
  simp [evalV, mapV, map_sum, map_mul, map_pow]

end Stage2
end BdmtvSplitCartan13

end MergedPart1

section MergedPart2

/-!
# Universal Projective Khuri-Makdisi Engine over Any Commutative Ring `R`

This module implements the exact projective Khuri-Makdisi linear algebra engine on `Q_f`
over an arbitrary commutative ring `R` (working uniformly over fields `ℚ, 𝔽_2, 𝔽_3, 𝔽_7`
and over Artinian rings `ZMod (7^k)`):
- Reduced homogeneous polynomial spaces `V d R` for `d = 1, 2, 4, 6, 8, 10` (re-using the
  `X^3 * Z` reduction and `mulV` from `Stage2.FunctionField`).
- Canonical basepoint subspace `W0 R = (X + Y + Z)^2 * V_2` (and `W0_L0L1 R = (Y + 3Z)(X + Y + Z) * V_2`),
  subspace multiplication `mulSubspace`, colon subspace `colonSubspace`, and Khuri-Makdisi
  operations `kmU6`, `kmFlip`, `kmNeg`, and `kmAdd`.
- Exact divisor-certificate lemmas inside the homogeneous coordinate ring
  `QfHomRing R = R[X, Y, Z] / (Q_f)`: whenever `f ∈ kmU6 W_x W_y` defines `W_z = kmFlip W_x W_y f`,
  we prove `W_z * U_6 ⊆ f * V_4` (both as submodules of `QfHomRing R`, elementwise, and upon
  pointwise evaluation on `Q_f(R)`), along with the chained four-inclusion certificate for `kmAdd`.
- Vanishing subspaces at points of `Q_f(R)` and functorial base-change compatibility along
  any ring homomorphism `φ : R →+* S` (such as reduction `ZMod (7^k) →+* ZMod 7`).
-/

namespace BdmtvSplitCartan13
namespace Stage2

/-! ## Section 1: Monomial Constructors and Canonical Lines / Basepoint Conics -/

/-- The reduced vector in `V d R` representing the monomial `X^a Y^b Z^c` modulo `Q_f`. -/
def monToV (d : ℕ) {R : Type*} [CommRing R] (a b c : ℕ) : V d R :=
  fun t => (redMonCoeff a b c t.1 : R)

theorem toQfHomRing_monToV {d a b c : ℕ} (hdeg : a + b + c = d) {R : Type*} [CommRing R] :
    toQfHomRing d (monToV d a b c) = qfHomMk R (monXYZ R a b c) := by
  have hmem := monXYZ_sub_red_mem_ideal R a b c
  have hcast :
      (∑ t : ReducedMon (a + b + c),
        (redMonCoeff a b c t.1 : R) • monXYZ R t.1.1 t.1.2.1 t.1.2.2) =
      toMvPoly d (monToV d a b c) := by
    subst hdeg
    rfl
  rw [hcast] at hmem
  have hq0 : qfHomMk R (monXYZ R a b c - toMvPoly d (monToV d a b c)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [map_sub, sub_eq_zero] at hq0
  exact hq0.symm

theorem evalV_monToV {d a b c : ℕ} (hdeg : a + b + c = d) {R : Type*} [CommRing R]
    (x y z : R) (h : qfPoly x y z = 0) :
    evalV d (monToV d a b c) x y z = x ^ a * y ^ b * z ^ c := by
  rw [← evalQfHomRing_toQfHomRing d (monToV d a b c) x y z h, toQfHomRing_monToV hdeg]
  simp [evalQfHomRing, qfHomMk, monXYZ]

theorem mapV_monToV (d a b c : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapV d φ (monToV d a b c) = monToV d a b c := by
  ext t; simp [mapV, monToV]

/-- Linear form `cX * X + cY * Y + cZ * Z` in `V 1 R`. -/
def linFormV1 {R : Type*} [CommRing R] (cX cY cZ : R) : V 1 R :=
  cX • monToV 1 1 0 0 + cY • monToV 1 0 1 0 + cZ • monToV 1 0 0 1

theorem evalV_linFormV1 {R : Type*} [CommRing R] (cX cY cZ x y z : R) (h : qfPoly x y z = 0) :
    evalV 1 (linFormV1 cX cY cZ) x y z = cX * x + cY * y + cZ * z := by
  simp only [linFormV1, evalV_add, evalV_smul,
    evalV_monToV (by decide : 1 + 0 + 0 = 1) x y z h,
    evalV_monToV (by decide : 0 + 1 + 0 = 1) x y z h,
    evalV_monToV (by decide : 0 + 0 + 1 = 1) x y z h]
  ring

/-- The basepoint line `L_1 = X + Y + Z` in `V 1 R` (which misses all 11 points of `Q_f(𝔽_7)`). -/
def L1_V1 (R : Type*) [CommRing R] : V 1 R := linFormV1 1 1 1

/-- The auxiliary line `L_0 = Y + 3 * Z` in `V 1 R` (passing through `P_0 = (1 : 0 : 0)`). -/
def L0_V1 (R : Type*) [CommRing R] : V 1 R := linFormV1 0 1 3

/-- Canonical basepoint conic `u_0 = (X + Y + Z)^2` in `V 2 R`. -/
def u0_conic (R : Type*) [CommRing R] : V 2 R :=
  mulV 1 1 (L1_V1 R) (L1_V1 R)

/-- Alt basepoint conic `u_0' = (Y + 3 * Z) * (X + Y + Z)` in `V 2 R`
used in 7-adic logarithm computations. -/
def u0_L0L1_conic (R : Type*) [CommRing R] : V 2 R :=
  mulV 1 1 (L0_V1 R) (L1_V1 R)

theorem evalV_L1_V1 {R : Type*} [CommRing R] (x y z : R) (h : qfPoly x y z = 0) :
    evalV 1 (L1_V1 R) x y z = x + y + z := by
  rw [L1_V1, evalV_linFormV1 _ _ _ x y z h]; ring

theorem evalV_L0_V1 {R : Type*} [CommRing R] (x y z : R) (h : qfPoly x y z = 0) :
    evalV 1 (L0_V1 R) x y z = y + 3 * z := by
  rw [L0_V1, evalV_linFormV1 _ _ _ x y z h]; ring

theorem evalV_u0_conic {R : Type*} [CommRing R] (x y z : R) (h : qfPoly x y z = 0) :
    evalV 2 (u0_conic R) x y z = (x + y + z) ^ 2 := by
  rw [u0_conic, evalV_mulV 1 1 _ _ x y z h, evalV_L1_V1 x y z h]; ring

theorem evalV_u0_L0L1_conic {R : Type*} [CommRing R] (x y z : R) (h : qfPoly x y z = 0) :
    evalV 2 (u0_L0L1_conic R) x y z = (y + 3 * z) * (x + y + z) := by
  rw [u0_L0L1_conic, evalV_mulV 1 1 _ _ x y z h, evalV_L0_V1 x y z h, evalV_L1_V1 x y z h]

theorem mapV_L1_V1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapV 1 φ (L1_V1 R) = L1_V1 S := by
  simp [L1_V1, linFormV1, mapV_add, mapV_monToV]

theorem mapV_L0_V1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapV 1 φ (L0_V1 R) = L0_V1 S := by
  simp [L0_V1, linFormV1, mapV_add, mapV_smul, mapV_monToV, map_ofNat]

theorem mapV_u0_conic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapV 2 φ (u0_conic R) = u0_conic S := by
  rw [u0_conic, u0_conic, mapV_mulV 1 1, mapV_L1_V1]

theorem mapV_u0_L0L1_conic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapV 2 φ (u0_L0L1_conic R) = u0_L0L1_conic S := by
  rw [u0_L0L1_conic, u0_L0L1_conic, mapV_mulV 1 1, mapV_L0_V1, mapV_L1_V1]

/-! ## Section 2: Subspace Multiplication, Principal Multiples, Basepoint `W0`, and Colon Subspaces -/

/-- Product of two graded subspaces `W1 ≤ V d1 R` and `W2 ≤ V d2 R` inside `V (d1 + d2) R`. -/
def mulSubspace (d1 d2 : ℕ) {R : Type*} [CommRing R]
    (W1 : Submodule R (V d1 R)) (W2 : Submodule R (V d2 R)) :
    Submodule R (V (d1 + d2) R) :=
  Submodule.map₂ (mulV d1 d2) W1 W2

theorem mulV_mem_mulSubspace {d1 d2 : ℕ} {R : Type*} [CommRing R]
    {W1 : Submodule R (V d1 R)} {W2 : Submodule R (V d2 R)}
    {u : V d1 R} {v : V d2 R} (hu : u ∈ W1) (hv : v ∈ W2) :
    mulV d1 d2 u v ∈ mulSubspace d1 d2 W1 W2 :=
  Submodule.apply_mem_map₂ (mulV d1 d2) hu hv

theorem mulSubspace_le_iff {d1 d2 : ℕ} {R : Type*} [CommRing R]
    {W1 : Submodule R (V d1 R)} {W2 : Submodule R (V d2 R)}
    {T : Submodule R (V (d1 + d2) R)} :
    mulSubspace d1 d2 W1 W2 ≤ T ↔ ∀ u ∈ W1, ∀ v ∈ W2, mulV d1 d2 u v ∈ T :=
  Submodule.map₂_le

theorem mulSubspace_mono {d1 d2 : ℕ} {R : Type*} [CommRing R]
    {W1 W1' : Submodule R (V d1 R)} {W2 W2' : Submodule R (V d2 R)}
    (h1 : W1 ≤ W1') (h2 : W2 ≤ W2') :
    mulSubspace d1 d2 W1 W2 ≤ mulSubspace d1 d2 W1' W2' :=
  Submodule.map₂_le_map₂ h1 h2

theorem mulSubspace_44_comm {R : Type*} [CommRing R] (W1 W2 : Submodule R (V 4 R)) :
    mulSubspace 4 4 W1 W2 = mulSubspace 4 4 W2 W1 := by
  apply le_antisymm
  · rw [mulSubspace_le_iff]
    intro u hu v hv
    have hcomm : mulV 4 4 u v = mulV 4 4 v u := by
      simpa [castV] using mulV_comm 4 4 u v
    rw [hcomm]
    exact mulV_mem_mulSubspace hv hu
  · rw [mulSubspace_le_iff]
    intro u hu v hv
    have hcomm : mulV 4 4 u v = mulV 4 4 v u := by
      simpa [castV] using mulV_comm 4 4 u v
    rw [hcomm]
    exact mulV_mem_mulSubspace hv hu

/-- Left principal multiple subspace `u * V d2 R` inside `V (d1 + d2) R`. -/
def principalMulLeft (d1 d2 : ℕ) {R : Type*} [CommRing R] (u : V d1 R) :
    Submodule R (V (d1 + d2) R) :=
  LinearMap.range (mulV d1 d2 u)

/-- Right principal multiple subspace `V d1 R * v` inside `V (d1 + d2) R`. -/
def principalMulRight (d1 d2 : ℕ) {R : Type*} [CommRing R] (v : V d2 R) :
    Submodule R (V (d1 + d2) R) :=
  LinearMap.range ((mulV d1 d2).flip v)

theorem mem_principalMulLeft_iff {d1 d2 : ℕ} {R : Type*} [CommRing R]
    {u : V d1 R} {w : V (d1 + d2) R} :
    w ∈ principalMulLeft d1 d2 u ↔ ∃ v : V d2 R, mulV d1 d2 u v = w :=
  Iff.rfl

theorem mem_principalMulRight_iff {d1 d2 : ℕ} {R : Type*} [CommRing R]
    {v : V d2 R} {w : V (d1 + d2) R} :
    w ∈ principalMulRight d1 d2 v ↔ ∃ u : V d1 R, mulV d1 d2 u v = w :=
  Iff.rfl

/-- General Khuri-Makdisi basepoint subspace `u * V_2 ⊆ V_4` attached to a conic `u ∈ V 2 R`. -/
def kmBaseSubspace {R : Type*} [CommRing R] (u : V 2 R) : Submodule R (V 4 R) :=
  principalMulLeft 2 2 u

/-- Canonical Khuri-Makdisi basepoint subspace `W_0 = (X + Y + Z)^2 * V_2 ⊆ V_4`. -/
def W0 (R : Type*) [CommRing R] : Submodule R (V 4 R) :=
  kmBaseSubspace (u0_conic R)

/-- Alt Khuri-Makdisi basepoint subspace `W_0' = (Y + 3Z)(X + Y + Z) * V_2 ⊆ V_4`. -/
def W0_L0L1 (R : Type*) [CommRing R] : Submodule R (V 4 R) :=
  kmBaseSubspace (u0_L0L1_conic R)

theorem mem_W0_iff {R : Type*} [CommRing R] {w : V 4 R} :
    w ∈ W0 R ↔ ∃ q : V 2 R, mulV 2 2 (u0_conic R) q = w :=
  Iff.rfl

theorem kmBaseSubspace_eq_mulSubspace {R : Type*} [CommRing R] (u : V 2 R) :
    kmBaseSubspace u = mulSubspace 2 2 (Submodule.span R {u}) ⊤ := by
  apply le_antisymm
  · rintro w ⟨q, rfl⟩
    exact mulV_mem_mulSubspace (Submodule.subset_span rfl) Submodule.mem_top
  · rw [mulSubspace_le_iff]
    intro a ha q _
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    refine ⟨c • q, ?_⟩
    simp [map_smul]

/-- Universal colon subspace `(T : G) = { f ∈ V d1 R | ∀ g ∈ G, mulV d1 d2 f g ∈ T }`. -/
def colonSubspace (d1 d2 : ℕ) {R : Type*} [CommRing R]
    (G : Submodule R (V d2 R)) (T : Submodule R (V (d1 + d2) R)) :
    Submodule R (V d1 R) :=
  ⟨⟨⟨{ f : V d1 R | ∀ g ∈ G, mulV d1 d2 f g ∈ T },
    fun {f1 f2} hf1 hf2 g hg => by
      rw [map_add, LinearMap.add_apply]
      exact T.add_mem (hf1 g hg) (hf2 g hg)⟩,
    fun g _ => by rw [map_zero, LinearMap.zero_apply]; exact T.zero_mem⟩,
    fun c f hf g hg => by rw [map_smul, LinearMap.smul_apply]; exact T.smul_mem c (hf g hg)⟩

theorem mem_colonSubspace_iff {d1 d2 : ℕ} {R : Type*} [CommRing R]
    {G : Submodule R (V d2 R)} {T : Submodule R (V (d1 + d2) R)} {f : V d1 R} :
    f ∈ colonSubspace d1 d2 G T ↔ ∀ g ∈ G, mulV d1 d2 f g ∈ T :=
  Iff.rfl

/-- Exact Galois adjunction between `mulSubspace` and `colonSubspace`. -/
theorem le_colonSubspace_iff {d1 d2 : ℕ} {R : Type*} [CommRing R]
    {U : Submodule R (V d1 R)} {G : Submodule R (V d2 R)} {T : Submodule R (V (d1 + d2) R)} :
    U ≤ colonSubspace d1 d2 G T ↔ mulSubspace d1 d2 U G ≤ T := by
  rw [mulSubspace_le_iff]
  rfl

theorem mulSubspace_colonSubspace_le {d1 d2 : ℕ} {R : Type*} [CommRing R]
    (G : Submodule R (V d2 R)) (T : Submodule R (V (d1 + d2) R)) :
    mulSubspace d1 d2 (colonSubspace d1 d2 G T) G ≤ T :=
  (le_colonSubspace_iff).mp le_rfl

theorem colonSubspace_mono {d1 d2 : ℕ} {R : Type*} [CommRing R]
    {G G' : Submodule R (V d2 R)} {T T' : Submodule R (V (d1 + d2) R)}
    (hG : G' ≤ G) (hT : T ≤ T') :
    colonSubspace d1 d2 G T ≤ colonSubspace d1 d2 G' T' :=
  fun _ hf g hg => hT (hf g (hG hg))

/-! ## Section 3: Khuri-Makdisi Operations `kmU6`, `kmFlip`, `kmNeg`, and `kmAdd` -/

/-- The intermediate degree-6 colon space `U_6(W_x, W_y) = (W_x * W_y : V_2) ⊆ V_6`. -/
def kmU6 {R : Type*} [CommRing R] (Wx Wy : Submodule R (V 4 R)) : Submodule R (V 6 R) :=
  colonSubspace 6 2 ⊤ (mulSubspace 4 4 Wx Wy)

theorem kmU6_comm {R : Type*} [CommRing R] (Wx Wy : Submodule R (V 4 R)) :
    kmU6 Wx Wy = kmU6 Wy Wx := by
  unfold kmU6
  rw [mulSubspace_44_comm]

theorem mem_kmU6_iff {R : Type*} [CommRing R] {Wx Wy : Submodule R (V 4 R)} {f : V 6 R} :
    f ∈ kmU6 Wx Wy ↔ ∀ q : V 2 R, mulV 6 2 f q ∈ mulSubspace 4 4 Wx Wy := by
  simp [kmU6, mem_colonSubspace_iff]

/-- The Khuri-Makdisi flip `kmFlip W_x W_y f = (f * V_4 : U_6(W_x, W_y)) ⊆ V_4`
associated to a section `f ∈ U_6(W_x, W_y)`. -/
def kmFlip {R : Type*} [CommRing R] (Wx Wy : Submodule R (V 4 R)) (f : V 6 R) :
    Submodule R (V 4 R) :=
  colonSubspace 4 6 (kmU6 Wx Wy) (principalMulRight 4 6 f)

theorem kmFlip_comm {R : Type*} [CommRing R] (Wx Wy : Submodule R (V 4 R)) (f : V 6 R) :
    kmFlip Wx Wy f = kmFlip Wy Wx f := by
  unfold kmFlip
  rw [kmU6_comm]

theorem mem_kmFlip_iff {R : Type*} [CommRing R]
    {Wx Wy : Submodule R (V 4 R)} {f : V 6 R} {w : V 4 R} :
    w ∈ kmFlip Wx Wy f ↔ ∀ u ∈ kmU6 Wx Wy, ∃ v : V 4 R, mulV 4 6 v f = mulV 4 6 w u :=
  Iff.rfl

/-- Khuri-Makdisi negation `-W_x` with respect to a basepoint `W_0` and section `f ∈ U_6(W_x, W_0)`. -/
def kmNeg {R : Type*} [CommRing R] (W0_sub Wx : Submodule R (V 4 R)) (f : V 6 R) :
    Submodule R (V 4 R) :=
  kmFlip Wx W0_sub f

/-- Khuri-Makdisi addition `W_x + W_y` with respect to a basepoint `W_0` and sections
`f1 ∈ U_6(W_x, W_y)` and `f2 ∈ U_6(kmFlip W_x W_y f1, W_0)`. -/
def kmAdd {R : Type*} [CommRing R] (W0_sub Wx Wy : Submodule R (V 4 R)) (f1 f2 : V 6 R) :
    Submodule R (V 4 R) :=
  kmFlip (kmFlip Wx Wy f1) W0_sub f2

theorem kmAdd_comm {R : Type*} [CommRing R] (W0_sub Wx Wy : Submodule R (V 4 R)) (f1 f2 : V 6 R) :
    kmAdd W0_sub Wx Wy f1 f2 = kmAdd W0_sub Wy Wx f1 f2 := by
  unfold kmAdd
  rw [kmFlip_comm Wx Wy f1]

/-- Certified Khuri-Makdisi flip relation: `f ∈ U_6(W_x, W_y)` and `W_z = kmFlip W_x W_y f`. -/
def IsKmFlip {R : Type*} [CommRing R] (Wx Wy : Submodule R (V 4 R)) (f : V 6 R)
    (Wz : Submodule R (V 4 R)) : Prop :=
  f ∈ kmU6 Wx Wy ∧ Wz = kmFlip Wx Wy f

/-- Certified Khuri-Makdisi addition relation relative to a basepoint `W_0`. -/
def IsKmAdd {R : Type*} [CommRing R] (W0_sub Wx Wy Wz : Submodule R (V 4 R)) : Prop :=
  ∃ (f1 f2 : V 6 R), f1 ∈ kmU6 Wx Wy ∧ f2 ∈ kmU6 (kmFlip Wx Wy f1) W0_sub ∧
    Wz = kmAdd W0_sub Wx Wy f1 f2

/-! ## Section 4: Exact Divisor-Certificate Lemmas inside `QfHomRing R = R[X, Y, Z] / (Q_f)` -/

/-- Image of a subspace `W ≤ V d R` inside the homogeneous coordinate ring `QfHomRing R`. -/
noncomputable def homSubspace (d : ℕ) {R : Type*} [CommRing R] (W : Submodule R (V d R)) :
    Submodule R (QfHomRing R) :=
  W.map (toQfHomRing d)

/-- Product of two `R`-submodules inside the homogeneous coordinate ring `QfHomRing R`. -/
noncomputable def homProd {R : Type*} [CommRing R]
    (A B : Submodule R (QfHomRing R)) : Submodule R (QfHomRing R) :=
  Submodule.map₂ (LinearMap.mul R (QfHomRing R)) A B

theorem homSubspace_mulSubspace {d1 d2 : ℕ} {R : Type*} [CommRing R]
    (W1 : Submodule R (V d1 R)) (W2 : Submodule R (V d2 R)) :
    homSubspace (d1 + d2) (mulSubspace d1 d2 W1 W2) =
      homProd (homSubspace d1 W1) (homSubspace d2 W2) := by
  apply le_antisymm
  · rw [homSubspace, Submodule.map_le_iff_le_comap, mulSubspace_le_iff]
    intro u hu v hv
    rw [Submodule.mem_comap, toQfHomRing_mulV]
    exact Submodule.apply_mem_map₂ (LinearMap.mul R (QfHomRing R))
      (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)
  · rw [homProd, Submodule.map₂_le]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [LinearMap.mul_apply', ← toQfHomRing_mulV]
    exact Submodule.mem_map_of_mem (mulV_mem_mulSubspace hu hv)

theorem homSubspace_principalMulRight {d1 d2 : ℕ} {R : Type*} [CommRing R] (f : V d2 R) :
    homSubspace (d1 + d2) (principalMulRight d1 d2 f) =
      (homSubspace d1 ⊤).map (LinearMap.mulLeft R (toQfHomRing d2 f)) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [LinearMap.flip_apply, toQfHomRing_mulV, mul_comm]
    exact ⟨toQfHomRing d1 v, ⟨v, Submodule.mem_top, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨v, _, rfl⟩, rfl⟩
    refine ⟨mulV d1 d2 v f, ⟨v, rfl⟩, ?_⟩
    rw [toQfHomRing_mulV, mul_comm]
    rfl

/-- First homogeneous coordinate ring certificate for `kmU6`:
`U_6(W_x, W_y) * V_2 ⊆ W_x * W_y` inside `QfHomRing R = R[X, Y, Z] / (Q_f)`. -/
theorem kmU6_hom_certificate {R : Type*} [CommRing R] (Wx Wy : Submodule R (V 4 R)) :
    homProd (homSubspace 6 (kmU6 Wx Wy)) (homSubspace 2 ⊤) ≤
      homProd (homSubspace 4 Wx) (homSubspace 4 Wy) := by
  rw [← homSubspace_mulSubspace (d1 := 6) (d2 := 2), ← homSubspace_mulSubspace (d1 := 4) (d2 := 4)]
  exact Submodule.map_mono (mulSubspace_colonSubspace_le (d1 := 6) (d2 := 2) ⊤ (mulSubspace 4 4 Wx Wy))

/-- **Exact Divisor-Certificate Lemma** inside `QfHomRing R = R[X, Y, Z] / (Q_f)`:
whenever `W_z = kmFlip W_x W_y f`, the polynomial inclusion `W_z * U_6 ⊆ f * V_4`
holds unconditionally inside the homogeneous coordinate ring `R[X, Y, Z] / (Q_f)`. -/
theorem kmFlip_divisor_certificate {R : Type*} [CommRing R]
    (Wx Wy : Submodule R (V 4 R)) (f : V 6 R) :
    homProd (homSubspace 4 (kmFlip Wx Wy f)) (homSubspace 6 (kmU6 Wx Wy)) ≤
      (homSubspace 4 ⊤).map (LinearMap.mulLeft R (toQfHomRing 6 f)) := by
  rw [← homSubspace_mulSubspace (d1 := 4) (d2 := 6),
    ← homSubspace_principalMulRight (d1 := 4) (d2 := 6) f]
  exact Submodule.map_mono (mulSubspace_colonSubspace_le (kmU6 Wx Wy) (principalMulRight 4 6 f))

/-- Equivalent `homProd` form of the divisor-certificate lemma:
`W_z * U_6 ⊆ (R · f) * V_4` inside `QfHomRing R`. -/
theorem kmFlip_divisor_certificate_prod {R : Type*} [CommRing R]
    (Wx Wy : Submodule R (V 4 R)) (f : V 6 R) :
    homProd (homSubspace 4 (kmFlip Wx Wy f)) (homSubspace 6 (kmU6 Wx Wy)) ≤
      homProd (Submodule.span R {toQfHomRing 6 f}) (homSubspace 4 ⊤) := by
  refine (kmFlip_divisor_certificate Wx Wy f).trans ?_
  rintro _ ⟨a, ha, rfl⟩
  exact Submodule.apply_mem_map₂ (LinearMap.mul R (QfHomRing R))
    (Submodule.subset_span rfl) ha

/-- Elementwise divisor-certificate lemma inside `QfHomRing R = R[X, Y, Z] / (Q_f)`:
for every `w ∈ kmFlip W_x W_y f` and `u ∈ kmU6 W_x W_y`, there exists `v ∈ V 4 R` such that
`toQfHomRing 4 w * toQfHomRing 6 u = toQfHomRing 6 f * toQfHomRing 4 v`. -/
theorem kmFlip_divisor_certificate_mem {R : Type*} [CommRing R]
    {Wx Wy : Submodule R (V 4 R)} {f : V 6 R} {w : V 4 R} {u : V 6 R}
    (hw : w ∈ kmFlip Wx Wy f) (hu : u ∈ kmU6 Wx Wy) :
    ∃ v : V 4 R, toQfHomRing 4 w * toQfHomRing 6 u = toQfHomRing 6 f * toQfHomRing 4 v := by
  rcases hw u hu with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [LinearMap.flip_apply] at hv
  rw [← toQfHomRing_mulV 4 6 w u, ← hv, toQfHomRing_mulV 4 6 v f, mul_comm]

/-- Pointwise evaluation form of the divisor-certificate lemma on any point `(x, y, z)` of `Q_f(R)`. -/
theorem kmFlip_divisor_certificate_eval {R : Type*} [CommRing R]
    {Wx Wy : Submodule R (V 4 R)} {f : V 6 R} {w : V 4 R} {u : V 6 R}
    (hw : w ∈ kmFlip Wx Wy f) (hu : u ∈ kmU6 Wx Wy)
    (x y z : R) (hQ : qfPoly x y z = 0) :
    ∃ v : V 4 R, evalV 4 w x y z * evalV 6 u x y z = evalV 6 f x y z * evalV 4 v x y z := by
  rcases kmFlip_divisor_certificate_mem hw hu with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  have hev := congrArg (evalQfHomRing x y z hQ) hv
  simpa [map_mul, evalQfHomRing_toQfHomRing] using hev

/-- Chained four-inclusion divisor certificate for Khuri-Makdisi addition `W_z = kmAdd W_0 W_x W_y f1 f2`:
1. `U_6(W_x, W_y) * V_2 ⊆ W_x * W_y`
2. `W_flip * U_6(W_x, W_y) ⊆ f1 * V_4`
3. `U_6(W_flip, W_0) * V_2 ⊆ W_flip * W_0`
4. `W_z * U_6(W_flip, W_0) ⊆ f2 * V_4`. -/
theorem kmAdd_divisor_certificates {R : Type*} [CommRing R]
    (W0_sub Wx Wy : Submodule R (V 4 R)) (f1 f2 : V 6 R) :
    let Wflip := kmFlip Wx Wy f1
    let Wz := kmAdd W0_sub Wx Wy f1 f2
    homProd (homSubspace 6 (kmU6 Wx Wy)) (homSubspace 2 ⊤) ≤
        homProd (homSubspace 4 Wx) (homSubspace 4 Wy) ∧
    homProd (homSubspace 4 Wflip) (homSubspace 6 (kmU6 Wx Wy)) ≤
        (homSubspace 4 ⊤).map (LinearMap.mulLeft R (toQfHomRing 6 f1)) ∧
    homProd (homSubspace 6 (kmU6 Wflip W0_sub)) (homSubspace 2 ⊤) ≤
        homProd (homSubspace 4 Wflip) (homSubspace 4 W0_sub) ∧
    homProd (homSubspace 4 Wz) (homSubspace 6 (kmU6 Wflip W0_sub)) ≤
        (homSubspace 4 ⊤).map (LinearMap.mulLeft R (toQfHomRing 6 f2)) :=
  ⟨kmU6_hom_certificate Wx Wy,
   kmFlip_divisor_certificate Wx Wy f1,
   kmU6_hom_certificate (kmFlip Wx Wy f1) W0_sub,
   kmFlip_divisor_certificate (kmFlip Wx Wy f1) W0_sub f2⟩

/-! ## Section 5: Vanishing Subspaces and Functorial Base Change Along Ring Homomorphisms -/

/-- The subspace of `V d R` vanishing at a point `(x, y, z) ∈ R³`. -/
def vanishSubspace (d : ℕ) {R : Type*} [CommRing R] (x y z : R) : Submodule R (V d R) :=
  ⟨⟨⟨{ v : V d R | evalV d v x y z = 0 },
    fun {u v} hu hv => by change evalV d (u + v) x y z = 0; rw [evalV_add, hu, hv, zero_add]⟩,
    evalV_zero d x y z⟩,
    fun c v hv => by change evalV d (c • v) x y z = 0; rw [evalV_smul, hv, mul_zero]⟩

theorem mem_vanishSubspace_iff {d : ℕ} {R : Type*} [CommRing R] {x y z : R} {v : V d R} :
    v ∈ vanishSubspace d x y z ↔ evalV d v x y z = 0 :=
  Iff.rfl

theorem mulV_mem_vanishSubspace_left {d1 d2 : ℕ} {R : Type*} [CommRing R]
    {x y z : R} (hQ : qfPoly x y z = 0) {u : V d1 R} (hu : u ∈ vanishSubspace d1 x y z)
    (v : V d2 R) :
    mulV d1 d2 u v ∈ vanishSubspace (d1 + d2) x y z := by
  rw [mem_vanishSubspace_iff, evalV_mulV d1 d2 u v x y z hQ, hu, zero_mul]

theorem mulV_mem_vanishSubspace_right {d1 d2 : ℕ} {R : Type*} [CommRing R]
    {x y z : R} (hQ : qfPoly x y z = 0) (u : V d1 R)
    {v : V d2 R} (hv : v ∈ vanishSubspace d2 x y z) :
    mulV d1 d2 u v ∈ vanishSubspace (d1 + d2) x y z := by
  rw [mem_vanishSubspace_iff, evalV_mulV d1 d2 u v x y z hQ, hv, mul_zero]

/-- Base change of an `R`-submodule `W ≤ V d R` to an `S`-submodule of `V d S` along `φ : R →+* S`. -/
def mapSubspace (d : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : Submodule R (V d R)) : Submodule S (V d S) :=
  Submodule.span S (mapV d φ '' (W : Set (V d R)))

theorem mapV_mem_mapSubspace {d : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {W : Submodule R (V d R)} {v : V d R} (hv : v ∈ W) :
    mapV d φ v ∈ mapSubspace d φ W :=
  Submodule.subset_span ⟨v, hv, rfl⟩

theorem mapSubspace_mono {d : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {W1 W2 : Submodule R (V d R)} (h : W1 ≤ W2) :
    mapSubspace d φ W1 ≤ mapSubspace d φ W2 :=
  Submodule.span_mono (Set.image_mono h)

/-- Semilinear map induced by `mapV d φ` along `φ : R →+* S`. -/
def mapVSemiLinear (d : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    V d R →ₛₗ[φ] V d S where
  toFun := mapV d φ
  map_add' := mapV_add d φ
  map_smul' := mapV_smul d φ

theorem mapSubspace_mulSubspace {d1 d2 : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (W1 : Submodule R (V d1 R)) (W2 : Submodule R (V d2 R)) :
    mapSubspace (d1 + d2) φ (mulSubspace d1 d2 W1 W2) =
      mulSubspace d1 d2 (mapSubspace d1 φ W1) (mapSubspace d2 φ W2) := by
  apply le_antisymm
  · rw [mapSubspace, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have hle : mulSubspace d1 d2 W1 W2 ≤
        (mulSubspace d1 d2 (mapSubspace d1 φ W1) (mapSubspace d2 φ W2)).comap
          (mapVSemiLinear (d1 + d2) φ) := by
      rw [mulSubspace_le_iff]
      intro u hu v hv
      change mapV (d1 + d2) φ (mulV d1 d2 u v) ∈
        mulSubspace d1 d2 (mapSubspace d1 φ W1) (mapSubspace d2 φ W2)
      rw [mapV_mulV]
      exact mulV_mem_mulSubspace (mapV_mem_mapSubspace φ hu) (mapV_mem_mapSubspace φ hv)
    exact hle hw
  · rw [mulSubspace_le_iff]
    intro u hu v hv
    refine Submodule.span_induction (p := fun u' _ =>
      mulV d1 d2 u' v ∈ mapSubspace (d1 + d2) φ (mulSubspace d1 d2 W1 W2)) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨u0, hu0, rfl⟩
      refine Submodule.span_induction (p := fun v' _ =>
        mulV d1 d2 (mapV d1 φ u0) v' ∈ mapSubspace (d1 + d2) φ (mulSubspace d1 d2 W1 W2))
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨v0, hv0, rfl⟩
        rw [← mapV_mulV]
        exact mapV_mem_mapSubspace φ (mulV_mem_mulSubspace hu0 hv0)
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro a b _ _ iha ihb; rw [map_add]; exact Submodule.add_mem _ iha ihb
      · intro c a _ iha; rw [map_smul]; exact Submodule.smul_mem _ c iha
    · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    · intro a b _ _ iha ihb; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ iha ihb
    · intro c a _ iha; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c iha

theorem mapSubspace_colonSubspace_le {d1 d2 : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (G : Submodule R (V d2 R)) (T : Submodule R (V (d1 + d2) R)) :
    mapSubspace d1 φ (colonSubspace d1 d2 G T) ≤
      colonSubspace d1 d2 (mapSubspace d2 φ G) (mapSubspace (d1 + d2) φ T) := by
  rw [le_colonSubspace_iff, ← mapSubspace_mulSubspace]
  exact mapSubspace_mono φ (mulSubspace_colonSubspace_le G T)

theorem mapSubspace_top {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapSubspace d φ (⊤ : Submodule R (V d R)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ m : ReducedMon d, v m • mapV d φ (Pi.single m (1 : R)) := by
    ext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mapV]
    rw [Finset.sum_eq_single t]
    · simp
    · intro m _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ t) h
  rw [hv]
  exact Submodule.sum_mem _ fun m _ =>
    Submodule.smul_mem _ (v m) (mapV_mem_mapSubspace φ Submodule.mem_top)

theorem mapSubspace_W0 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapSubspace 4 φ (W0 R) = W0 S := by
  rw [W0, W0, kmBaseSubspace_eq_mulSubspace, kmBaseSubspace_eq_mulSubspace,
    mapSubspace_mulSubspace (d1 := 2) (d2 := 2), mapSubspace_top]
  congr 1
  apply le_antisymm
  · rw [mapSubspace, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    rw [mapV_smul, mapV_u0_conic]
    exact Submodule.smul_mem _ (φ c) (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, ← mapV_u0_conic φ]
    exact mapV_mem_mapSubspace φ (Submodule.subset_span rfl)

end Stage2
end BdmtvSplitCartan13

end MergedPart2
