import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCusps

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 2: Rational-Point Relations and Exact Hecke Action `T₂` on `Pic0 ℚ`

Builds on `Stage2.HeckeCusps` and `Stage2.HeckeData` to prove:
1. Universal valuation-order (`HasOrdGe`) + Taylor lifting infrastructure and the degree-pinning
   criterion `divHom_eq_of_le_and_deg`.
2. Rational points `P3_pt, P4_pt, P5_pt, P6_pt` and Mordell-Weil classes `D1_pic0..D6_pic0`.
3. Exact divisor identities for `Z`, `X - Z`, `X - Y - Z`, and `Y² - X Z`, yielding:
   - `D5_pic0_eq : D5_pic0 ℚ = (2 : ℤ) • D1_pic0 ℚ + (2 : ℤ) • D2_pic0 ℚ - (4 : ℤ) • D4_pic0 ℚ`
   - `D3_pic0_eq : D3_pic0 ℚ = (-2 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ + (3 : ℤ) • D4_pic0 ℚ`
   - `D6_pic0_eq : D6_pic0 ℚ = (3 : ℤ) • D1_pic0 ℚ - (3 : ℤ) • D4_pic0 ℚ`
4. Exact divisor identities for `certConicT2D1_V2`, `certCubicT2D2_V3`, `certCubicT2D4_V3` via
   base change to `AlgebraicClosure ℚ` and `T2Place_and_normRes_of_simple_roots`, yielding:
   - `T2Endo_D1 : T2Endo (D1_pic0 ℚ) = -D4_pic0 ℚ`
   - `T2Endo_D2 : T2Endo (D2_pic0 ℚ) = D1_pic0 ℚ - D2_pic0 ℚ - (2 : ℤ) • D4_pic0 ℚ`
   - `T2Endo_D4 : T2Endo (D4_pic0 ℚ) = -D2_pic0 ℚ - D4_pic0 ℚ`
   - `T2Endo_D6 : T2Endo (D6_pic0 ℚ) = (3 : ℤ) • D2_pic0 ℚ`
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-! ## Section 1: Degree-Pinning Criterion & Valuation-Order Taylor Toolkit -/

/-- If `E ≤ divHom d f hf` and `degDiv E = 4 * d`, then `divHom d f hf = E`. -/
theorem divHom_eq_of_le_and_deg {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {f : V d F} (hf : f ≠ 0) {E : Div F} (hle : E ≤ divHom d f hf)
    (hdeg : degDiv E = 4 * (d : ℤ)) :
    divHom d f hf = E := by
  set R : Div F := divHom d f hf - E
  have hRnn : ∀ v : Place F, 0 ≤ R v := fun v => sub_nonneg.mpr (hle v)
  have hRdeg : degDiv R = 0 := by
    rw [show R = divHom d f hf - E from rfl, map_sub, degDiv_divHom, hdeg, sub_self]
  have hR0 : R = 0 := by
    ext v
    by_contra hne
    have hpos : 0 < R v := lt_of_le_of_ne (hRnn v) (Ne.symm hne)
    have hv_supp : v ∈ R.support := Finsupp.mem_support_iff.mpr hne
    have hterm_pos : 0 < (placeDeg v : ℤ) * R v :=
      mul_pos (Nat.cast_pos.mpr (placeDeg_pos v)) hpos
    have hsum_pos : 0 < degDiv R := by
      rw [degDiv_apply]
      exact Finset.sum_pos' (fun u _ => mul_nonneg (Nat.cast_nonneg _) (hRnn u))
        ⟨v, hv_supp, hterm_pos⟩
    omega
  exact sub_eq_zero.mp hR0

/-- Lower bound `ord_v(x) ≥ m` allowing `x = 0` (vacuously true at `0`). -/
def HasOrdGe {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (x : QfFuncField F) (m : ℤ) : Prop :=
  ∀ h : x ≠ 0, m ≤ ordAt v (Units.mk0 x h)

theorem HasOrdGe.zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) (m : ℤ) :
    HasOrdGe v 0 m := fun h => absurd rfl h

theorem HasOrdGe.mono {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {v : Place F}
    {x : QfFuncField F} {m1 m2 : ℤ} (h : HasOrdGe v x m2) (hle : m1 ≤ m2) :
    HasOrdGe v x m1 := fun hx => le_trans hle (h hx)

theorem HasOrdGe.neg {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {v : Place F}
    {x : QfFuncField F} {m : ℤ} (h : HasOrdGe v x m) : HasOrdGe v (-x) m := by
  intro hnx
  have hx : x ≠ 0 := neg_ne_zero.mp hnx
  have heq : Units.mk0 (-x) hnx = -(Units.mk0 x hx) := Units.ext rfl
  rw [heq, ordAt_neg]; exact h hx

theorem HasOrdGe.add {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {v : Place F}
    {a b : QfFuncField F} {m : ℤ} (ha : HasOrdGe v a m) (hb : HasOrdGe v b m) :
    HasOrdGe v (a + b) m := by
  intro hab
  by_cases ha0 : a = 0
  · subst ha0; simp only [zero_add] at hab ⊢; exact hb hab
  · by_cases hb0 : b = 0
    · subst hb0; simp only [add_zero] at hab ⊢; exact ha hab
    · have hmin := ordAt_add_ge v ha0 hb0 hab
      exact le_trans (le_min (ha ha0) (hb hb0)) hmin

theorem HasOrdGe.sub {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {v : Place F}
    {a b : QfFuncField F} {m : ℤ} (ha : HasOrdGe v a m) (hb : HasOrdGe v b m) :
    HasOrdGe v (a - b) m := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem HasOrdGe.mul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {v : Place F}
    {a b : QfFuncField F} {m1 m2 : ℤ} (ha : HasOrdGe v a m1) (hb : HasOrdGe v b m2) :
    HasOrdGe v (a * b) (m1 + m2) := by
  intro hab
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
  have heq : Units.mk0 (a * b) hab = Units.mk0 a ha0 * Units.mk0 b hb0 := Units.ext rfl
  rw [heq, ordAt_mul]; exact add_le_add (ha ha0) (hb hb0)

theorem HasOrdGe.const {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) (c : F) :
    HasOrdGe v (algebraMap F (QfFuncField F) c) 0 := by
  intro hc
  have hc0 : c ≠ 0 := fun h0 => hc (by rw [h0, map_zero])
  rw [ordAt_const v hc0]

theorem HasOrdGe.natCast {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) (n : ℕ) :
    HasOrdGe v (n : QfFuncField F) 0 := by
  simpa only [map_natCast] using HasOrdGe.const v (n : F)

theorem HasOrdGe.intCast {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) (n : ℤ) :
    HasOrdGe v (n : QfFuncField F) 0 := by
  simpa only [map_intCast] using HasOrdGe.const v (n : F)

theorem HasOrdGe.one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) :
    HasOrdGe v (1 : QfFuncField F) 0 := by
  simpa only [map_one] using HasOrdGe.const v (1 : F)

theorem HasOrdGe.pow {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {v : Place F}
    {a : QfFuncField F} {m : ℤ} (ha : HasOrdGe v a m) (k : ℕ) :
    HasOrdGe v (a ^ k) ((k : ℤ) * m) := by
  induction k with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact HasOrdGe.one v
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ha

theorem HasOrdGe.mul_zero_right {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {v : Place F}
    {a b : QfFuncField F} {m : ℤ} (ha : HasOrdGe v a m) (hb : HasOrdGe v b 0) :
    HasOrdGe v (a * b) m := by
  simpa only [add_zero] using ha.mul hb

theorem HasOrdGe.mul_zero_left {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {v : Place F}
    {a b : QfFuncField F} {m : ℤ} (ha : HasOrdGe v a 0) (hb : HasOrdGe v b m) :
    HasOrdGe v (a * b) m := by
  simpa only [zero_add] using ha.mul hb

/-- Every element of `placeValRing v` automatically has `HasOrdGe v r.val 0`. -/
theorem HasOrdGe.of_valRing {F : Type*} [Field F] [CharZero F] {v : Place F}
    (r : placeValRing v) : HasOrdGe v r.val 0 := fun h =>
  (mem_placeValRing_iff v h).mp r.property

theorem mem_valRing_of_HasOrdGe {F : Type*} [Field F] [CharZero F] {v : Place F}
    {x : QfFuncField F} (hx : HasOrdGe v x 0) : x ∈ placeValRing v := by
  by_cases h0 : x = 0
  · rw [h0]; exact (placeValRing v).zero_mem
  · exact (mem_placeValRing_iff v h0).mpr (hx h0)

/-- If `D = algebraMap c + r` with `c ≠ 0` and `ord_v(r) ≥ 1`, then `D ≠ 0` and `ord_v(D) = 0`. -/
theorem ordAt_eq_zero_of_const_add_pos {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {v : Place F} {c : F} (hc : c ≠ 0) {r : QfFuncField F} (hr : HasOrdGe v r 1) :
    ∃ hD : algebraMap F (QfFuncField F) c + r ≠ 0,
      ordAt v (Units.mk0 (algebraMap F (QfFuncField F) c + r) hD) = 0 := by
  have hcK : algebraMap F (QfFuncField F) c ≠ 0 :=
    fun h0 => hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
  have hord_c : ordAt v (Units.mk0 (algebraMap F (QfFuncField F) c) hcK) = 0 :=
    ordAt_const v hc
  by_cases hr0 : r = 0
  · refine ⟨by rwa [hr0, add_zero], ?_⟩
    have hu : Units.mk0 (algebraMap F (QfFuncField F) c + r) (by rwa [hr0, add_zero]) =
        Units.mk0 (algebraMap F (QfFuncField F) c) hcK := Units.ext (by simp [hr0])
    rw [hu, hord_c]
  · have hpos : 0 < ordAt v (Units.mk0 r hr0) := by have := hr hr0; omega
    have hD : algebraMap F (QfFuncField F) c + r ≠ 0 := by
      intro h0
      have hr_eq : r = -algebraMap F (QfFuncField F) c := eq_neg_of_add_eq_zero_right h0
      have hu : Units.mk0 r hr0 = -(Units.mk0 (algebraMap F (QfFuncField F) c) hcK) :=
        Units.ext hr_eq
      rw [hu, ordAt_neg, hord_c] at hpos; omega
    refine ⟨hD, ?_⟩
    have hge : 0 ≤ ordAt v (Units.mk0 (algebraMap F (QfFuncField F) c + r) hD) := by
      have hmin := ordAt_add_ge v hcK hr0 hD
      rw [hord_c] at hmin; omega
    have hle : ordAt v (Units.mk0 (algebraMap F (QfFuncField F) c + r) hD) ≤ 0 := by
      have hc_eq : algebraMap F (QfFuncField F) c = (algebraMap F (QfFuncField F) c + r) + (-r) := by ring
      have hmin := ordAt_add_ge v hD (neg_ne_zero.mpr hr0) (by rw [← hc_eq]; exact hcK)
      have hneg : ordAt v (Units.mk0 (-r) (neg_ne_zero.mpr hr0)) = ordAt v (Units.mk0 r hr0) := by
        have hu : Units.mk0 (-r) (neg_ne_zero.mpr hr0) = -(Units.mk0 r hr0) := Units.ext rfl
        rw [hu, ordAt_neg]
      have hsum : Units.mk0 ((algebraMap F (QfFuncField F) c + r) + (-r)) (by rw [← hc_eq]; exact hcK) =
          Units.mk0 (algebraMap F (QfFuncField F) c) hcK := Units.ext hc_eq.symm
      rw [hsum, hord_c, hneg] at hmin; omega
    omega

/-- Cancellation of a unit factor in `HasOrdGe`. -/
theorem HasOrdGe.of_mul_unit {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {v : Place F}
    {a u : QfFuncField F} {m : ℤ} (h : HasOrdGe v (a * u) m)
    {hu : u ≠ 0} (hu0 : ordAt v (Units.mk0 u hu) = 0) : HasOrdGe v a m := by
  intro ha
  have hau : a * u ≠ 0 := mul_ne_zero ha hu
  have h1 := h hau
  have heq : Units.mk0 (a * u) hau = Units.mk0 a ha * Units.mk0 u hu := Units.ext rfl
  rw [heq, ordAt_mul, hu0, add_zero] at h1
  exact h1

/-- Pure ring Taylor difference of `qfPoly 1 y z` in `z`. -/
theorem qfPoly_1_sub_z {R : Type*} [CommRing R] (y z z0 : R) :
    qfPoly 1 y z - qfPoly 1 y z0 =
      (z - z0) * (1 + (-3 + 2 * y + y ^ 2) * (z + z0) +
        (1 - 3 * y) * (z ^ 2 + z * z0 + z0 ^ 2) + (z ^ 3 + z ^ 2 * z0 + z * z0 ^ 2 + z0 ^ 3)) := by
  unfold qfPoly; ring

/-- Pure ring Taylor difference of `qfPoly 1 y z` in `y`. -/
theorem qfPoly_1_sub_y {R : Type*} [CommRing R] (y y0 z : R) :
    qfPoly 1 y z - qfPoly 1 y0 z =
      (y - y0) * ((y ^ 2 + y * y0 + y0 ^ 2) + (z ^ 2 - 1) * (y + y0) + (2 * z ^ 2 - 3 * z ^ 3)) := by
  unfold qfPoly; ring

/-- Pure ring Taylor difference of `qfPoly x 1 z` in `x`. -/
theorem qfPoly_1_sub_x {R : Type*} [CommRing R] (x x0 z : R) :
    qfPoly x 1 z - qfPoly x0 1 z =
      (x - x0) * ((1 + 2 * z ^ 2 + z ^ 3) + (-1 - 3 * z ^ 2) * (x + x0) +
        z * (x ^ 2 + x * x0 + x0 ^ 2)) := by
  unfold qfPoly; ring

theorem mapV_neg {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : V d R) :
    mapV d φ (-u) = -mapV d φ u := by
  ext m; simp [mapV]

theorem mapV_sub {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : V d R) :
    mapV d φ (u - v) = mapV d φ u - mapV d φ v := by
  ext m; simp [mapV]

/-- `toFuncField d f` equals `evalV d (mapV d (algebraMap F (QfFuncField F)) f) (affXK F) (affYK F) 1`. -/
theorem toFuncField_eq_evalV {d : ℕ} {F : Type*} [Field F] (f : V d F) :
    toFuncField d f =
      evalV d (mapV d (algebraMap F (QfFuncField F)) f) (affXK F) (affYK F) 1 := by
  change algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d f) = _
  rw [toAffFunc_apply, evalV, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow,
    ← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F), ← mul_assoc]
  simp only [mapV, one_pow, mul_one]; rfl

theorem evalV_homog_ring (d : ℕ) {R : Type*} [CommRing R] (f : V d R) (t x y z : R) :
    evalV d f (t * x) (t * y) (t * z) = t ^ d * evalV d f x y z := by
  simp only [evalV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hdeg := m.2.1
  calc f m * (t * x) ^ m.1.1 * (t * y) ^ m.1.2.1 * (t * z) ^ m.1.2.2
      = t ^ (m.1.1 + m.1.2.1 + m.1.2.2) * (f m * x ^ m.1.1 * y ^ m.1.2.1 * z ^ m.1.2.2) := by
          rw [pow_add, pow_add]; ring
    _ = t ^ d * (f m * x ^ m.1.1 * y ^ m.1.2.1 * z ^ m.1.2.2) := by rw [hdeg]

theorem qfPoly_chartX (F : Type*) [Field F] :
    qfPoly 1 (affYK F / affXK F) (1 / affXK F) = 0 := by
  have hx := affXK_ne_zero F
  have h := qfPoly_homog (affXK F)⁻¹ (affXK F) (affYK F) 1
  rw [qfPoly_affXK_affYK, mul_zero, inv_mul_cancel₀ hx, ← div_eq_inv_mul, mul_one, ← one_div] at h
  exact h

theorem qfPoly_chartY (F : Type*) [Field F] :
    qfPoly (affXK F / affYK F) 1 (1 / affYK F) = 0 := by
  have hy := affYK_ne_zero F
  have h := qfPoly_homog (affYK F)⁻¹ (affXK F) (affYK F) 1
  rw [qfPoly_affXK_affYK, mul_zero, ← div_eq_inv_mul, inv_mul_cancel₀ hy, mul_one, ← one_div] at h
  exact h

/-- `divHom` lower bound from `HasOrdGe` on the `X = 1` chart at any place where
`ord_v(affXK) = -H_Z(v)`. -/
theorem divHom_ge_of_chartX {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {f : V d F} (hf : f ≠ 0) {v : Place F}
    (hx_ord : ordAt v (Units.mk0 (affXK F) (affXK_ne_zero F)) = -H_Z F v) {m : ℤ}
    (hord : HasOrdGe v (evalV d (mapV d (algebraMap F (QfFuncField F)) f) 1 (affYK F / affXK F) (1 / affXK F)) m) :
    m ≤ divHom d f hf v := by
  let fK := mapV d (algebraMap F (QfFuncField F)) f
  have hscale : toFuncField d f =
      (affXK F) ^ d * evalV d fK 1 (affYK F / affXK F) (1 / affXK F) := by
    rw [toFuncField_eq_evalV, ← evalV_homog_ring d fK (affXK F) 1 (affYK F / affXK F) (1 / affXK F),
      mul_one, mul_div_cancel₀ _ (affXK_ne_zero F), mul_one_div_cancel (affXK_ne_zero F)]
  have hne : evalV d fK 1 (affYK F / affXK F) (1 / affXK F) ≠ 0 := fun h0 =>
    (toFuncFieldUnit d f hf).ne_zero (by change toFuncField d f = 0; rw [hscale, h0, mul_zero])
  have hu : toFuncFieldUnit d f hf =
      (Units.mk0 (affXK F) (affXK_ne_zero F)) ^ d * Units.mk0 _ hne := Units.ext hscale
  rw [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul,
    hu, ordAt_mul, ordAt_pow, hx_ord]
  have hm := hord hne; linarith

/-- `divHom` lower bound from `HasOrdGe` on the `Y = 1` chart at `P1`. -/
theorem divHom_ge_of_chartY {d : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {f : V d F} (hf : f ≠ 0) {v : Place F}
    (hy_ord : ordAt v (Units.mk0 (affYK F) (affYK_ne_zero F)) = -H_Z F v) {m : ℤ}
    (hord : HasOrdGe v (evalV d (mapV d (algebraMap F (QfFuncField F)) f) (affXK F / affYK F) 1 (1 / affYK F)) m) :
    m ≤ divHom d f hf v := by
  let fK := mapV d (algebraMap F (QfFuncField F)) f
  have hscale : toFuncField d f =
      (affYK F) ^ d * evalV d fK (affXK F / affYK F) 1 (1 / affYK F) := by
    rw [toFuncField_eq_evalV, ← evalV_homog_ring d fK (affYK F) (affXK F / affYK F) 1 (1 / affYK F),
      mul_div_cancel₀ _ (affYK_ne_zero F), mul_one, mul_one_div_cancel (affYK_ne_zero F)]
  have hne : evalV d fK (affXK F / affYK F) 1 (1 / affYK F) ≠ 0 := fun h0 =>
    (toFuncFieldUnit d f hf).ne_zero (by change toFuncField d f = 0; rw [hscale, h0, mul_zero])
  have hu : toFuncFieldUnit d f hf =
      (Units.mk0 (affYK F) (affYK_ne_zero F)) ^ d * Units.mk0 _ hne := Units.ext hscale
  rw [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul,
    hu, ordAt_mul, ordAt_pow, hy_ord]
  have hm := hord hne; linarith

/-- General valuation-ring polynomial Lipschitz lemma in `z`. -/
theorem HasOrdGe_transfer_z {F : Type*} [Field F] [CharZero F] {v : Place F}
    (G : ∀ {R : Type _} [CommRing R], R → R → R → R)
    (hG_map : ∀ {A B : Type _} [CommRing A] [CommRing B] (φ : A →+* B) (x y z : A),
      φ (G x y z) = G (φ x) (φ y) (φ z))
    (hG_sub : ∀ {R : Type _} [CommRing R] (y z z0 : R), ∃ S : R, G 1 y z - G 1 y z0 = (z - z0) * S)
    {y z z0 : placeValRing v} {m : ℤ}
    (hz : HasOrdGe v (z.val - z0.val) m) (h0 : HasOrdGe v (G 1 y.val z0.val) m) :
    HasOrdGe v (G 1 y.val z.val) m := by
  rcases hG_sub y z z0 with ⟨S, hS⟩
  have hS_val := congrArg (placeValRing v).subtype hS
  simp only [map_sub, map_mul, hG_map, map_one] at hS_val
  have hdiff : HasOrdGe v (G 1 y.val z.val - G 1 y.val z0.val) m := by
    change HasOrdGe v (G 1 ((placeValRing v).subtype y) ((placeValRing v).subtype z) -
      G 1 ((placeValRing v).subtype y) ((placeValRing v).subtype z0)) m
    rw [hS_val]; exact hz.mul_zero_right (HasOrdGe.of_valRing S)
  have heq : G 1 y.val z.val = (G 1 y.val z.val - G 1 y.val z0.val) + G 1 y.val z0.val := by ring
  rw [heq]; exact hdiff.add h0

/-- General valuation-ring polynomial Lipschitz lemma in `x`. -/
theorem HasOrdGe_transfer_x {F : Type*} [Field F] [CharZero F] {v : Place F}
    (G : ∀ {R : Type _} [CommRing R], R → R → R → R)
    (hG_map : ∀ {A B : Type _} [CommRing A] [CommRing B] (φ : A →+* B) (x y z : A),
      φ (G x y z) = G (φ x) (φ y) (φ z))
    (hG_sub : ∀ {R : Type _} [CommRing R] (x x0 z : R), ∃ S : R, G x 1 z - G x0 1 z = (x - x0) * S)
    {x x0 z : placeValRing v} {m : ℤ}
    (hx : HasOrdGe v (x.val - x0.val) m) (h0 : HasOrdGe v (G x0.val 1 z.val) m) :
    HasOrdGe v (G x.val 1 z.val) m := by
  rcases hG_sub x x0 z with ⟨S, hS⟩
  have hS_val := congrArg (placeValRing v).subtype hS
  simp only [map_sub, map_mul, hG_map, map_one] at hS_val
  have hdiff : HasOrdGe v (G x.val 1 z.val - G x0.val 1 z.val) m := by
    change HasOrdGe v (G ((placeValRing v).subtype x) 1 ((placeValRing v).subtype z) -
      G ((placeValRing v).subtype x0) 1 ((placeValRing v).subtype z)) m
    rw [hS_val]; exact hx.mul_zero_right (HasOrdGe.of_valRing S)
  have heq : G x.val 1 z.val = (G x.val 1 z.val - G x0.val 1 z.val) + G x0.val 1 z.val := by ring
  rw [heq]; exact hdiff.add h0

/-! ## Section 2: Rational Points `P3..P6`, `D1..D6`, and Local Parametrization Approximations -/

def P3_pt (F : Type*) [Field F] : QfPoint F :=
  mkPt 1 0 1 (Or.inl one_ne_zero) (by unfold qfPoly; ring)

def P4_pt (F : Type*) [Field F] : QfPoint F :=
  mkPt 1 1 1 (Or.inl one_ne_zero) (by unfold qfPoly; ring)

def P5_pt (F : Type*) [Field F] : QfPoint F :=
  mkPt 1 (-1) 1 (Or.inl one_ne_zero) (by unfold qfPoly; ring)

def P6_pt (F : Type*) [Field F] [CharZero F] : QfPoint F :=
  mkPt 5 3 2 (Or.inl (by norm_num)) (by unfold qfPoly; ring)

noncomputable def D1_pic0 (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] : Pic0 F := jEmb (P1_pt F)
noncomputable def D2_pic0 (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] : Pic0 F := jEmb (P2_pt F)
noncomputable def D3_pic0 (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] : Pic0 F := jEmb (P3_pt F)
noncomputable def D4_pic0 (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] : Pic0 F := jEmb (P4_pt F)
noncomputable def D5_pic0 (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] : Pic0 F := jEmb (P5_pt F)
noncomputable def D6_pic0 (F : Type*) [Field F] [CharZero F] : Pic0 F := jEmb (P6_pt F)

theorem mapPt_P1 {F L : Type*} [Field F] [Field L] (φ : F →+* L) : mapPt φ (P1_pt F) = P1_pt L :=
  mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩

theorem mapPt_P2 {F L : Type*} [Field F] [Field L] (φ : F →+* L) : mapPt φ (P2_pt F) = P2_pt L :=
  mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩

theorem mapPt_P3 {F L : Type*} [Field F] [Field L] (φ : F →+* L) : mapPt φ (P3_pt F) = P3_pt L :=
  mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩

theorem mapPt_P4 {F L : Type*} [Field F] [Field L] (φ : F →+* L) : mapPt φ (P4_pt F) = P4_pt L :=
  mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩

theorem mapPt_P5 {F L : Type*} [Field F] [Field L] (φ : F →+* L) : mapPt φ (P5_pt F) = P5_pt L :=
  mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩

theorem mapPt_P6 {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L] (φ : F →+* L) :
    mapPt φ (P6_pt F) = P6_pt L :=
  mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp only [one_mul, map_ofNat],
    by simp only [one_mul, map_ofNat], by simp only [one_mul, map_ofNat]⟩

/-- At any finite point `mkAffPt a b`, `ord_w(affX - a) ≥ 1`, `ord_w(affY - b) ≥ 1`, and if `a ≠ 0`
then `ord_w(affXK) = 0`. -/
theorem affPt_local_ord {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {a b : F} (hQ : qfPoly a b 1 = 0) :
    let v := ptPlace (mkAffPt a b hQ)
    HasOrdGe v (affXK F - algebraMap F (QfFuncField F) a) 1 ∧
    HasOrdGe v (affYK F - algebraMap F (QfFuncField F) b) 1 ∧
    (a ≠ 0 → ordAt v (Units.mk0 (affXK F) (affXK_ne_zero F)) = 0) := by
  intro v
  let w := affPtSpectrum a b hQ
  have hv : v = Place.fin w := ptPlace_mkAffPt a b hQ
  have hmem_ge1 : ∀ r : QfAffRing F, r ∈ w.asIdeal →
      HasOrdGe v (algebraMap (QfAffRing F) (QfFuncField F) r) 1 := by
    intro r hr hrK
    have hr0 : r ≠ 0 := fun h0 => hrK (by rw [h0, map_zero])
    rw [hv, ordAt_fin_algebraMap w hr0]
    have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({r} : Set (QfAffRing F))) :=
      FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hr0)
    have hge1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({r} : Set (QfAffRing F))) := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem]
      exact hr
    omega
  have hx_mem : affX F - algebraMap F (QfAffRing F) a ∈ w.asIdeal := by
    change evAffPt a b hQ (affX F - algebraMap F (QfAffRing F) a) = 0
    rw [map_sub, evAffPt_affX, (evAffPt a b hQ).commutes]; change a - a = 0; exact sub_self _
  have hy_mem : affY F - algebraMap F (QfAffRing F) b ∈ w.asIdeal := by
    change evAffPt a b hQ (affY F - algebraMap F (QfAffRing F) b) = 0
    rw [map_sub, evAffPt_affY, (evAffPt a b hQ).commutes]; change b - b = 0; exact sub_self _
  refine ⟨?_, ?_, fun ha => ?_⟩
  · change HasOrdGe v (algebraMap (QfAffRing F) (QfFuncField F) (affX F) - algebraMap F (QfFuncField F) a) 1
    simpa only [map_sub, ← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F)] using
      hmem_ge1 _ hx_mem
  · change HasOrdGe v (algebraMap (QfAffRing F) (QfFuncField F) (affY F) - algebraMap F (QfFuncField F) b) 1
    simpa only [map_sub, ← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F)] using
      hmem_ge1 _ hy_mem
  · rw [hv]
    change ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (affX F)) _) = 0
    have hx0 : affX F ≠ 0 := fun h0 => affXK_ne_zero F (by change algebraMap _ _ (affX F) = 0; rw [h0, map_zero])
    rw [ordAt_fin_algebraMap w hx0]
    have hnot : affX F ∉ w.asIdeal := by change evAffPt a b hQ (affX F) ≠ 0; rwa [evAffPt_affX]
    have hndvd : ¬ w.asIdeal ∣ Ideal.span ({affX F} : Set (QfAffRing F)) := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hnot
    rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl

/-- Helper: if `y - yc`, `z - zc`, `z0 - zc` all have `ord_v ≥ 1` and `qfDz 1 yc zc ≠ 0`
while `ord_v(qfPoly 1 y z0) ≥ m`, then `ord_v(z - z0) ≥ m`. -/
theorem HasOrdGe_z_sub_of_dz {F : Type*} [Field F] [CharZero F] {v : Place F}
    {y z z0 : QfFuncField F} (hQ : qfPoly 1 y z = 0)
    (yc zc : F) (hdz : qfDz 1 yc zc ≠ 0)
    (hy : HasOrdGe v (y - algebraMap F (QfFuncField F) yc) 1)
    (hz : HasOrdGe v (z - algebraMap F (QfFuncField F) zc) 1)
    (hz0 : HasOrdGe v (z0 - algebraMap F (QfFuncField F) zc) 1)
    {m : ℤ} (hQz0 : HasOrdGe v (qfPoly 1 y z0) m) :
    HasOrdGe v (z - z0) m := by
  let ι := (placeValRing v).subtype
  let dy := y - algebraMap F (QfFuncField F) yc
  let dz := z - algebraMap F (QfFuncField F) zc
  let dz0 := z0 - algebraMap F (QfFuncField F) zc
  have hy_eq : y = algebraMap F (QfFuncField F) yc + dy := by dsimp only [dy]; ring
  have hz_eq : z = algebraMap F (QfFuncField F) zc + dz := by dsimp only [dz]; ring
  have hz0_eq : z0 = algebraMap F (QfFuncField F) zc + dz0 := by dsimp only [dz0]; ring
  let dyR : placeValRing v := ⟨dy, mem_valRing_of_HasOrdGe (hy.mono (by omega))⟩
  let dzR : placeValRing v := ⟨dz, mem_valRing_of_HasOrdGe (hz.mono (by omega))⟩
  let dz0R : placeValRing v := ⟨dz0, mem_valRing_of_HasOrdGe (hz0.mono (by omega))⟩
  let ycR : placeValRing v := ⟨algebraMap F (QfFuncField F) yc, mem_valRing_of_HasOrdGe (HasOrdGe.const v yc)⟩
  let zcR : placeValRing v := ⟨algebraMap F (QfFuncField F) zc, mem_valRing_of_HasOrdGe (HasOrdGe.const v zc)⟩
  let Dval (Y Z Z0 : placeValRing v) : placeValRing v :=
    1 + (-3 + 2 * Y + Y ^ 2) * (Z + Z0) + (1 - 3 * Y) * (Z ^ 2 + Z * Z0 + Z0 ^ 2) +
      (Z ^ 3 + Z ^ 2 * Z0 + Z * Z0 ^ 2 + Z0 ^ 3)
  have hD_decomp : ∃ A B C : placeValRing v,
      Dval (ycR + dyR) (zcR + dzR) (zcR + dz0R) = qfDz 1 ycR zcR + dyR * A + dzR * B + dz0R * C := by
    let Y := ycR + dyR; let Z := zcR + dzR; let Z0 := zcR + dz0R
    refine ⟨(2 + 2 * ycR + dyR) * (Z + Z0) - 3 * (Z ^ 2 + Z * Z0 + Z0 ^ 2),
      (-3 + 2 * ycR + ycR ^ 2) + (1 - 3 * ycR) * (Z + zcR + Z0) +
        (Z ^ 2 + Z * zcR + zcR ^ 2 + (Z + zcR) * Z0 + Z0 ^ 2),
      (-3 + 2 * ycR + ycR ^ 2) + (1 - 3 * ycR) * (2 * zcR + Z0) +
        (3 * zcR ^ 2 + 2 * zcR * Z0 + Z0 ^ 2), ?_⟩
    dsimp only [Dval, qfDz, Y, Z, Z0]; ring
  rcases hD_decomp with ⟨A, B, C, hABC⟩
  have hD_val := congrArg ι hABC
  have hdz_map : ι (qfDz 1 ycR zcR) = algebraMap F (QfFuncField F) (qfDz 1 yc zc) := by
    simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; rfl
  have hL : ι (Dval (ycR + dyR) (zcR + dzR) (zcR + dz0R)) =
      1 + (-3 + 2 * y + y ^ 2) * (z + z0) + (1 - 3 * y) * (z ^ 2 + z * z0 + z0 ^ 2) +
        (z ^ 3 + z ^ 2 * z0 + z * z0 ^ 2 + z0 ^ 3) := by
    dsimp only [Dval]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    change 1 + (-3 + 2 * (algebraMap F _ yc + dy) + (algebraMap F _ yc + dy) ^ 2) *
      ((algebraMap F _ zc + dz) + (algebraMap F _ zc + dz0)) +
      (1 - 3 * (algebraMap F _ yc + dy)) *
        ((algebraMap F _ zc + dz) ^ 2 + (algebraMap F _ zc + dz) * (algebraMap F _ zc + dz0) +
          (algebraMap F _ zc + dz0) ^ 2) +
      ((algebraMap F _ zc + dz) ^ 3 + (algebraMap F _ zc + dz) ^ 2 * (algebraMap F _ zc + dz0) +
        (algebraMap F _ zc + dz) * (algebraMap F _ zc + dz0) ^ 2 + (algebraMap F _ zc + dz0) ^ 3) = _
    rw [← hy_eq, ← hz_eq, ← hz0_eq]
  have hr_ord : HasOrdGe v (dy * A.val + dz * B.val + dz0 * C.val) 1 :=
    ((hy.mul_zero_right (HasOrdGe.of_valRing A)).add
      (hz.mul_zero_right (HasOrdGe.of_valRing B))).add
      (hz0.mul_zero_right (HasOrdGe.of_valRing C))
  obtain ⟨_, hD_ord⟩ := ordAt_eq_zero_of_const_add_pos hdz hr_ord
  have hdiff := qfPoly_1_sub_z y z z0
  rw [hQ, zero_sub] at hdiff
  have hD_eq : 1 + (-3 + 2 * y + y ^ 2) * (z + z0) + (1 - 3 * y) * (z ^ 2 + z * z0 + z0 ^ 2) +
      (z ^ 3 + z ^ 2 * z0 + z * z0 ^ 2 + z0 ^ 3) =
      algebraMap F (QfFuncField F) (qfDz 1 yc zc) + (dy * A.val + dz * B.val + dz0 * C.val) := by
    rw [← hL, hD_val]
    simp only [map_add, map_mul, hdz_map]
    change algebraMap F _ (qfDz 1 yc zc) + dy * A.val + dz * B.val + dz0 * C.val = _
    ring
  rw [hD_eq] at hdiff
  have hprod : HasOrdGe v ((z - z0) *
      (algebraMap F (QfFuncField F) (qfDz 1 yc zc) + (dy * A.val + dz * B.val + dz0 * C.val))) m := by
    rw [← hdiff]; exact hQz0.neg
  exact hprod.of_mul_unit hD_ord

/-- Twin of `HasOrdGe_z_sub_of_dz` for lifting in `y` when `qfDy 1 yc zc ≠ 0` (used for `C₁`!). -/
theorem HasOrdGe_y_sub_of_dy {F : Type*} [Field F] [CharZero F] {v : Place F}
    {y y0 z : QfFuncField F} (hQ : qfPoly 1 y z = 0)
    (yc zc : F) (hdy : qfDy 1 yc zc ≠ 0)
    (hy : HasOrdGe v (y - algebraMap F (QfFuncField F) yc) 1)
    (hy0 : HasOrdGe v (y0 - algebraMap F (QfFuncField F) yc) 1)
    (hz : HasOrdGe v (z - algebraMap F (QfFuncField F) zc) 1)
    {m : ℤ} (hQy0 : HasOrdGe v (qfPoly 1 y0 z) m) :
    HasOrdGe v (y - y0) m := by
  let ι := (placeValRing v).subtype
  let dy := y - algebraMap F (QfFuncField F) yc
  let dy0 := y0 - algebraMap F (QfFuncField F) yc
  let dz := z - algebraMap F (QfFuncField F) zc
  have hy_eq : y = algebraMap F (QfFuncField F) yc + dy := by dsimp only [dy]; ring
  have hy0_eq : y0 = algebraMap F (QfFuncField F) yc + dy0 := by dsimp only [dy0]; ring
  have hz_eq : z = algebraMap F (QfFuncField F) zc + dz := by dsimp only [dz]; ring
  let dyR : placeValRing v := ⟨dy, mem_valRing_of_HasOrdGe (hy.mono (by omega))⟩
  let dy0R : placeValRing v := ⟨dy0, mem_valRing_of_HasOrdGe (hy0.mono (by omega))⟩
  let dzR : placeValRing v := ⟨dz, mem_valRing_of_HasOrdGe (hz.mono (by omega))⟩
  let ycR : placeValRing v := ⟨algebraMap F (QfFuncField F) yc, mem_valRing_of_HasOrdGe (HasOrdGe.const v yc)⟩
  let zcR : placeValRing v := ⟨algebraMap F (QfFuncField F) zc, mem_valRing_of_HasOrdGe (HasOrdGe.const v zc)⟩
  let Dval (Y Y0 Z : placeValRing v) : placeValRing v :=
    (Y ^ 2 + Y * Y0 + Y0 ^ 2) + (Z ^ 2 - 1) * (Y + Y0) + (2 * Z ^ 2 - 3 * Z ^ 3)
  have hD_decomp : ∃ A B C : placeValRing v,
      Dval (ycR + dyR) (ycR + dy0R) (zcR + dzR) = qfDy 1 ycR zcR + dyR * A + dy0R * B + dzR * C := by
    let Y := ycR + dyR; let Y0 := ycR + dy0R; let Z := zcR + dzR
    refine ⟨(2 * ycR + dyR + Y0) + (Z ^ 2 - 1),
      (3 * ycR + dy0R) + (Z ^ 2 - 1),
      (Z + zcR) * (2 * ycR + 2) - 3 * (Z ^ 2 + Z * zcR + zcR ^ 2), ?_⟩
    dsimp only [Dval, qfDy, Y, Y0, Z]; ring
  rcases hD_decomp with ⟨A, B, C, hABC⟩
  have hD_val := congrArg ι hABC
  have hdy_map : ι (qfDy 1 ycR zcR) = algebraMap F (QfFuncField F) (qfDy 1 yc zc) := by
    simp only [qfDy, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]; rfl
  have hL : ι (Dval (ycR + dyR) (ycR + dy0R) (zcR + dzR)) =
      (y ^ 2 + y * y0 + y0 ^ 2) + (z ^ 2 - 1) * (y + y0) + (2 * z ^ 2 - 3 * z ^ 3) := by
    dsimp only [Dval]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    change ((algebraMap F _ yc + dy) ^ 2 + (algebraMap F _ yc + dy) * (algebraMap F _ yc + dy0) +
        (algebraMap F _ yc + dy0) ^ 2) +
      ((algebraMap F _ zc + dz) ^ 2 - 1) * ((algebraMap F _ yc + dy) + (algebraMap F _ yc + dy0)) +
      (2 * (algebraMap F _ zc + dz) ^ 2 - 3 * (algebraMap F _ zc + dz) ^ 3) = _
    rw [← hy_eq, ← hy0_eq, ← hz_eq]
  have hr_ord : HasOrdGe v (dy * A.val + dy0 * B.val + dz * C.val) 1 :=
    ((hy.mul_zero_right (HasOrdGe.of_valRing A)).add
      (hy0.mul_zero_right (HasOrdGe.of_valRing B))).add
      (hz.mul_zero_right (HasOrdGe.of_valRing C))
  obtain ⟨_, hD_ord⟩ := ordAt_eq_zero_of_const_add_pos hdy hr_ord
  have hdiff := qfPoly_1_sub_y y y0 z
  rw [hQ, zero_sub] at hdiff
  have hD_eq : (y ^ 2 + y * y0 + y0 ^ 2) + (z ^ 2 - 1) * (y + y0) + (2 * z ^ 2 - 3 * z ^ 3) =
      algebraMap F (QfFuncField F) (qfDy 1 yc zc) + (dy * A.val + dy0 * B.val + dz * C.val) := by
    rw [← hL, hD_val]
    simp only [map_add, map_mul, hdy_map]
    change algebraMap F _ (qfDy 1 yc zc) + dy * A.val + dy0 * B.val + dz * C.val = _
    ring
  rw [hD_eq] at hdiff
  have hprod : HasOrdGe v ((y - y0) *
      (algebraMap F (QfFuncField F) (qfDy 1 yc zc) + (dy * A.val + dy0 * B.val + dz * C.val))) m := by
    rw [← hdiff]; exact hQy0.neg
  exact hprod.of_mul_unit hD_ord

/-- Local approximation at `P0`: `t = affYK / affXK` has `ord ≥ 1`, `1/affXK - zP0(t)` has `ord ≥ 6`. -/
private lemma local_approx_P0 (F : Type*) [Field F] [CharZero F] :
    let v : Place F := Place.inf .P0
    let t : QfFuncField F := affYK F / affXK F
    let z : QfFuncField F := 1 / affXK F
    let z0 : QfFuncField F := t ^ 2 - t ^ 3 + 3 * t ^ 4 - 8 * t ^ 5
    HasOrdGe v t 1 ∧ HasOrdGe v z 1 ∧ HasOrdGe v z0 1 ∧ HasOrdGe v (z - z0) 6 := by
  intro v t z z0
  let ι := (placeValRing v).subtype
  have ht_ne : t ≠ 0 := div_ne_zero (affYK_ne_zero F) (affXK_ne_zero F)
  have hz_ne : z ≠ 0 := one_div_ne_zero (affXK_ne_zero F)
  have ht_ord : ordAt v (Units.mk0 t ht_ne) = 1 := by
    have hu : Units.mk0 t ht_ne =
        Units.mk0 (affYK F) (affYK_ne_zero F) / Units.mk0 (affXK F) (affXK_ne_zero F) := Units.ext rfl
    rw [hu, ordAt_div, ordAt_inf_affYK F .P0, ordAt_inf_affXK_P0 F]; norm_num
  have hz_ord : ordAt v (Units.mk0 z hz_ne) = 2 := by
    have hu : Units.mk0 z hz_ne = (Units.mk0 (affXK F) (affXK_ne_zero F))⁻¹ := Units.ext (one_div _)
    rw [hu, ordAt_inv, ordAt_inf_affXK_P0 F]; norm_num
  have ht1 : HasOrdGe v t 1 := fun h => by rw [show Units.mk0 t h = Units.mk0 t ht_ne from rfl, ht_ord]
  have hz1 : HasOrdGe v z 1 := fun h => by rw [show Units.mk0 z h = Units.mk0 z hz_ne from rfl, hz_ord]; omega
  let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let qz0 : placeValRing v := tR - tR ^ 2 + 3 * tR ^ 3 - 8 * tR ^ 4
  have hz0_1 : HasOrdGe v z0 1 := by
    have heq : z0 = t * qz0.val := by
      change z0 = t * ι qz0
      dsimp only [z0, qz0]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; change _ = t * (t - t ^ 2 + 3 * t ^ 3 - 8 * t ^ 4); ring
    rw [heq]; exact ht1.mul_zero_right (HasOrdGe.of_valRing qz0)
  refine ⟨ht1, hz1, hz0_1, ?_⟩
  let qR : placeValRing v := 4096 * tR ^ 14 - 6144 * tR ^ 13 + 5504 * tR ^ 12 - 5216 * tR ^ 11 +
      5169 * tR ^ 10 - 4268 * tR ^ 9 + 2954 * tR ^ 8 - 2001 * tR ^ 7 + 1199 * tR ^ 6 - 439 * tR ^ 5 -
      32 * tR ^ 4 + 89 * tR ^ 3 - 90 * tR ^ 2 + 72 * tR - 23
  have hQ0 : qfPoly 1 t z0 = t ^ 6 * qR.val := by
    change qfPoly 1 t z0 = t ^ 6 * ι qR
    dsimp only [qR]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    change qfPoly 1 t z0 = t ^ 6 * (4096 * t ^ 14 - 6144 * t ^ 13 + 5504 * t ^ 12 - 5216 * t ^ 11 +
      5169 * t ^ 10 - 4268 * t ^ 9 + 2954 * t ^ 8 - 2001 * t ^ 7 + 1199 * t ^ 6 - 439 * t ^ 5 -
      32 * t ^ 4 + 89 * t ^ 3 - 90 * t ^ 2 + 72 * t - 23)
    dsimp only [z0, qfPoly]; ring
  have hQz0 : HasOrdGe v (qfPoly 1 t z0) 6 := by
    rw [hQ0]; simpa using (ht1.pow 6).mul_zero_right (HasOrdGe.of_valRing qR)
  exact HasOrdGe_z_sub_of_dz (qfPoly_chartX F) 0 0 (by unfold qfDz; norm_num)
    (by rw [map_zero, sub_zero]; exact ht1)
    (by rw [map_zero, sub_zero]; exact hz1)
    (by rw [map_zero, sub_zero]; exact hz0_1) hQz0

/-- Local approximation at `P1`: `t = 1 / affYK` has `ord ≥ 1`, `affXK/affYK - xP1(t)` has `ord ≥ 6`. -/
private lemma local_approx_P1 (F : Type*) [Field F] [CharZero F] :
    let v : Place F := Place.inf .P1
    let t : QfFuncField F := 1 / affYK F
    let x : QfFuncField F := affXK F / affYK F
    let x0 : QfFuncField F := -t ^ 2 + 3 * t ^ 3 + 2 * t ^ 4 - 11 * t ^ 5
    HasOrdGe v t 1 ∧ HasOrdGe v x 1 ∧ HasOrdGe v x0 1 ∧ HasOrdGe v (x - x0) 6 := by
  intro v t x x0
  let ι := (placeValRing v).subtype
  have ht_ne : t ≠ 0 := one_div_ne_zero (affYK_ne_zero F)
  have hx_ne : x ≠ 0 := div_ne_zero (affXK_ne_zero F) (affYK_ne_zero F)
  have ht_ord : ordAt v (Units.mk0 t ht_ne) = 1 := by
    have hu : Units.mk0 t ht_ne = (Units.mk0 (affYK F) (affYK_ne_zero F))⁻¹ := Units.ext (one_div _)
    rw [hu, ordAt_inv, ordAt_inf_affYK F .P1]; norm_num
  have hx_ord : ordAt v (Units.mk0 x hx_ne) = 2 := by
    have hu : Units.mk0 x hx_ne =
        Units.mk0 (affXK F) (affXK_ne_zero F) / Units.mk0 (affYK F) (affYK_ne_zero F) := Units.ext rfl
    rw [hu, ordAt_div, ordAt_inf_affXK_P1 F, ordAt_inf_affYK F .P1]; norm_num
  have ht1 : HasOrdGe v t 1 := fun h => by rw [show Units.mk0 t h = Units.mk0 t ht_ne from rfl, ht_ord]
  have hx1 : HasOrdGe v x 1 := fun h => by rw [show Units.mk0 x h = Units.mk0 x hx_ne from rfl, hx_ord]; omega
  let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let xR : placeValRing v := ⟨x, mem_valRing_of_HasOrdGe (hx1.mono (by omega))⟩
  let qx0 : placeValRing v := -tR + 3 * tR ^ 2 + 2 * tR ^ 3 - 11 * tR ^ 4
  have hx0_1 : HasOrdGe v x0 1 := by
    have heq : x0 = t * qx0.val := by
      change x0 = t * ι qx0; dsimp only [x0, qx0]
      simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      change _ = t * (-t + 3 * t ^ 2 + 2 * t ^ 3 - 11 * t ^ 4); ring
    rw [heq]; exact ht1.mul_zero_right (HasOrdGe.of_valRing qx0)
  let x0R : placeValRing v := ⟨x0, mem_valRing_of_HasOrdGe (hx0_1.mono (by omega))⟩
  refine ⟨ht1, hx1, hx0_1, ?_⟩
  let qR : placeValRing v := -1331 * tR ^ 10 + 726 * tR ^ 9 + 957 * tR ^ 8 - 751 * tR ^ 7 -
      492 * tR ^ 6 + 372 * tR ^ 5 + 23 * tR ^ 4 - 79 * tR ^ 3 + 45 * tR ^ 2 - 37 * tR - 1
  have hQ0 : qfPoly x0 1 t = t ^ 6 * qR.val := by
    change qfPoly x0 1 t = t ^ 6 * ι qR; dsimp only [qR]
    simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_one, map_ofNat]
    change qfPoly x0 1 t = t ^ 6 * (-1331 * t ^ 10 + 726 * t ^ 9 + 957 * t ^ 8 - 751 * t ^ 7 -
      492 * t ^ 6 + 372 * t ^ 5 + 23 * t ^ 4 - 79 * t ^ 3 + 45 * t ^ 2 - 37 * t - 1)
    dsimp only [x0, qfPoly]; ring
  have hQx0 : HasOrdGe v (qfPoly x0 1 t) 6 := by
    rw [hQ0]; simpa using (ht1.pow 6).mul_zero_right (HasOrdGe.of_valRing qR)
  let dA : placeValRing v := 2 * tR + tR ^ 2 + xR ^ 2 + xR * x0R + x0R ^ 2
  let dB : placeValRing v := -1 - 3 * tR ^ 2
  have hD_pos : HasOrdGe v ((2 * t ^ 2 + t ^ 3) + (-1 - 3 * t ^ 2) * (x + x0) +
      t * (x ^ 2 + x * x0 + x0 ^ 2)) 1 := by
    have heq : (2 * t ^ 2 + t ^ 3) + (-1 - 3 * t ^ 2) * (x + x0) + t * (x ^ 2 + x * x0 + x0 ^ 2) =
        t * dA.val + (x + x0) * dB.val := by
      change _ = t * ι dA + (x + x0) * ι dB; dsimp only [dA, dB]
      simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_one, map_ofNat]
      change _ = t * (2 * t + t ^ 2 + x ^ 2 + x * x0 + x0 ^ 2) + (x + x0) * (-1 - 3 * t ^ 2); ring
    rw [heq]
    exact (ht1.mul_zero_right (HasOrdGe.of_valRing dA)).add ((hx1.add hx0_1).mul_zero_right (HasOrdGe.of_valRing dB))
  obtain ⟨_, hD_ord⟩ := ordAt_eq_zero_of_const_add_pos (c := (1 : F)) one_ne_zero hD_pos
  have hdiff := qfPoly_1_sub_x x x0 t
  rw [qfPoly_chartY F, zero_sub] at hdiff
  have hprod : HasOrdGe v ((x - x0) * (algebraMap F (QfFuncField F) 1 +
      ((2 * t ^ 2 + t ^ 3) + (-1 - 3 * t ^ 2) * (x + x0) + t * (x ^ 2 + x * x0 + x0 ^ 2)))) 6 := by
    have heq : (x - x0) * (algebraMap F (QfFuncField F) 1 +
        ((2 * t ^ 2 + t ^ 3) + (-1 - 3 * t ^ 2) * (x + x0) + t * (x ^ 2 + x * x0 + x0 ^ 2))) =
        -qfPoly x0 1 t := by rw [map_one]; linear_combination -hdiff
    rw [heq]; exact hQx0.neg
  exact hprod.of_mul_unit hD_ord

/-- Local approximation at `P2`: `t = affYK/affXK - 1` has `ord ≥ 1`, `1/affXK - zP2(t)` has `ord ≥ 6`. -/
private lemma local_approx_P2 (F : Type*) [Field F] [CharZero F] :
    let v : Place F := Place.inf .P2
    let t : QfFuncField F := affYK F / affXK F - 1
    let z : QfFuncField F := 1 / affXK F
    let z0 : QfFuncField F := -t - 2 * t ^ 2 - 7 * t ^ 3 - 33 * t ^ 4 - 168 * t ^ 5
    HasOrdGe v t 1 ∧ HasOrdGe v z 1 ∧ HasOrdGe v z0 1 ∧ HasOrdGe v (z - z0) 6 := by
  intro v t z z0
  let ι := (placeValRing v).subtype
  have hz_ne : z ≠ 0 := one_div_ne_zero (affXK_ne_zero F)
  have hz_ord : ordAt v (Units.mk0 z hz_ne) = 1 := by
    have hu : Units.mk0 z hz_ne = (Units.mk0 (affXK F) (affXK_ne_zero F))⁻¹ := Units.ext (one_div _)
    rw [hu, ordAt_inv, ordAt_inf_affXK_P2 F]; norm_num
  have hz1 : HasOrdGe v z 1 := fun h => by rw [show Units.mk0 z h = Units.mk0 z hz_ne from rfl, hz_ord]
  have ht1 : HasOrdGe v t 1 := by
    let L : V 1 F := linFormV1 (-1) 1 0
    have hL_ev : ∀ a b c : F, qfPoly a b c = 0 → evalV 1 L a b c = b - a := fun a b c hQ => by
      dsimp only [L]; rw [evalV_linFormV1 (-1 : F) 1 0 a b c hQ]; ring
    have hL_ne : L ≠ 0 := fun h0 => by
      have h1 := hL_ev 0 1 0 (by unfold qfPoly; ring)
      rw [h0, evalV_zero] at h1; norm_num at h1
    have hL_pos : 0 < divHom 1 L hL_ne v := by
      have hpt : ptPlace (mkPt (1 : F) 1 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)) = v := ptPlace_P2 F
      rw [← hpt, divHom_ptPlace_pos_iff, hL_ev 1 1 0 (by unfold qfPoly; ring)]; ring
    have hL_ff : toFuncField 1 L = affYK F - affXK F := by
      rw [toFuncField_eq_evalV]
      have hm : mapV 1 (algebraMap F (QfFuncField F)) L = linFormV1 (-1) 1 0 := by
        simp [L, linFormV1, mapV_add, mapV_neg, mapV_monToV]
      rw [hm, evalV_linFormV1 (-1 : QfFuncField F) 1 0 _ _ _ (qfPoly_affXK_affYK F)]; ring
    intro ht_ne
    have hu : Units.mk0 t ht_ne =
        toFuncFieldUnit 1 L hL_ne / Units.mk0 (affXK F) (affXK_ne_zero F) := by
      ext; change affYK F / affXK F - 1 = (toFuncField 1 L) / affXK F
      rw [hL_ff, sub_div, div_self (affXK_ne_zero F)]
    rw [hu, ordAt_div, ordAt_inf_affXK_P2 F]
    rw [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul, H_Z_apply_P2] at hL_pos
    omega
  let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let qz0 : placeValRing v := -1 - 2 * tR - 7 * tR ^ 2 - 33 * tR ^ 3 - 168 * tR ^ 4
  have hz0_1 : HasOrdGe v z0 1 := by
    have heq : z0 = t * qz0.val := by
      change z0 = t * ι qz0; dsimp only [z0, qz0]
      simp only [map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]
      change _ = t * (-1 - 2 * t - 7 * t ^ 2 - 33 * t ^ 3 - 168 * t ^ 4); ring
    rw [heq]; exact ht1.mul_zero_right (HasOrdGe.of_valRing qz0)
  refine ⟨ht1, hz1, hz0_1, ?_⟩
  let qR : placeValRing v := 796594176 * tR ^ 14 + 625895424 * tR ^ 13 + 317181312 * tR ^ 12 +
      140319648 * tR ^ 11 + 80396577 * tR ^ 10 + 42441084 * tR ^ 9 + 16957590 * tR ^ 8 +
      6041931 * tR ^ 7 + 2250286 * tR ^ 6 + 885521 * tR ^ 5 + 255079 * tR ^ 4 + 67870 * tR ^ 3 +
      18740 * tR ^ 2 + 5329 * tR + 927
  have hQ0 : qfPoly 1 (1 + t) z0 = t ^ 6 * qR.val := by
    change qfPoly 1 (1 + t) z0 = t ^ 6 * ι qR; dsimp only [qR]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    change qfPoly 1 (1 + t) z0 = t ^ 6 * (796594176 * t ^ 14 + 625895424 * t ^ 13 + 317181312 * t ^ 12 +
      140319648 * t ^ 11 + 80396577 * t ^ 10 + 42441084 * t ^ 9 + 16957590 * t ^ 8 +
      6041931 * t ^ 7 + 2250286 * t ^ 6 + 885521 * t ^ 5 + 255079 * t ^ 4 + 67870 * t ^ 3 +
      18740 * t ^ 2 + 5329 * t + 927)
    dsimp only [z0, qfPoly]; ring
  have hQz0 : HasOrdGe v (qfPoly 1 (affYK F / affXK F) z0) 6 := by
    have hy : affYK F / affXK F = 1 + t := by dsimp only [t]; ring
    rw [hy, hQ0]; simpa using (ht1.pow 6).mul_zero_right (HasOrdGe.of_valRing qR)
  exact HasOrdGe_z_sub_of_dz (qfPoly_chartX F) 1 0 (by unfold qfDz; norm_num)
    (by rw [map_one]; exact ht1)
    (by rw [map_zero, sub_zero]; exact hz1)
    (by rw [map_zero, sub_zero]; exact hz0_1) hQz0

/-- Local approximation at `P4 = (1, 1, 1)`: `t = affYK/affXK - 1` has `ord ≥ 1`, `1/affXK - zP4(t)` has `ord ≥ 7`. -/
private lemma local_approx_P4 (F : Type*) [Field F] [CharZero F] :
    let v : Place F := ptPlace (P4_pt F)
    let t : QfFuncField F := affYK F / affXK F - 1
    let z : QfFuncField F := 1 / affXK F
    let z0 : QfFuncField F := 1 + 2 * t + t ^ 2 + 2 * t ^ 4 + 5 * t ^ 5 + 16 * t ^ 6
    ordAt v (Units.mk0 (affXK F) (affXK_ne_zero F)) = 0 ∧
    HasOrdGe v t 1 ∧ HasOrdGe v (z - 1) 1 ∧ HasOrdGe v (z0 - 1) 1 ∧ HasOrdGe v (z - z0) 7 := by
  intro v t z z0
  have hQ4 : qfPoly (1 : F) 1 1 = 0 := by unfold qfPoly; ring
  have hv_eq : v = ptPlace (mkAffPt 1 1 hQ4) := rfl
  rw [hv_eq]
  rcases affPt_local_ord hQ4 with ⟨hx1, hy1, hx0_fn⟩
  let v' := ptPlace (mkAffPt (1 : F) 1 hQ4)
  let ι := (placeValRing v').subtype
  have hx0 : ordAt v' (Units.mk0 (affXK F) (affXK_ne_zero F)) = 0 := hx0_fn one_ne_zero
  have hinv_ord : ordAt v' (Units.mk0 (affXK F)⁻¹ (inv_ne_zero (affXK_ne_zero F))) = 0 := by
    have hu : Units.mk0 (affXK F)⁻¹ (inv_ne_zero (affXK_ne_zero F)) =
        (Units.mk0 (affXK F) (affXK_ne_zero F))⁻¹ := Units.ext rfl
    rw [hu, ordAt_inv, hx0, neg_zero]
  have hinv0 : HasOrdGe v' (affXK F)⁻¹ 0 := fun h => by
    rw [show Units.mk0 (affXK F)⁻¹ h = Units.mk0 (affXK F)⁻¹ (inv_ne_zero (affXK_ne_zero F)) from rfl, hinv_ord]
  have hz1 : HasOrdGe v' (z - 1) 1 := by
    have heq : z - 1 = -(affXK F - algebraMap F (QfFuncField F) 1) * (affXK F)⁻¹ := by
      dsimp only [z]; rw [map_one]; field_simp [affXK_ne_zero F]; ring
    rw [heq]; exact hx1.neg.mul_zero_right hinv0
  have ht1 : HasOrdGe v' t 1 := by
    have heq : t = ((affYK F - algebraMap F (QfFuncField F) 1) -
        (affXK F - algebraMap F (QfFuncField F) 1)) * (affXK F)⁻¹ := by
      dsimp only [t]; rw [map_one]; field_simp [affXK_ne_zero F]; ring
    rw [heq]; exact (hy1.sub hx1).mul_zero_right hinv0
  let tR : placeValRing v' := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let qz0 : placeValRing v' := 2 + tR + 2 * tR ^ 3 + 5 * tR ^ 4 + 16 * tR ^ 5
  have hz0_1 : HasOrdGe v' (z0 - 1) 1 := by
    have heq : z0 - 1 = t * qz0.val := by
      change z0 - 1 = t * ι qz0; dsimp only [z0, qz0]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      change _ = t * (2 + t + 2 * t ^ 3 + 5 * t ^ 4 + 16 * t ^ 5); ring
    rw [heq]; exact ht1.mul_zero_right (HasOrdGe.of_valRing qz0)
  refine ⟨hx0, ht1, hz1, hz0_1, ?_⟩
  rcases (local_orders_divisor_certs tR).1 with ⟨q, hq⟩
  have hq_val := congrArg ι hq
  simp only [map_qfPoly, map_add, map_mul, map_pow, map_one, map_ofNat] at hq_val
  have hQz0 : HasOrdGe v' (qfPoly 1 (affYK F / affXK F) z0) 7 := by
    have hy : affYK F / affXK F = 1 + t := by dsimp only [t]; ring
    rw [hy, show qfPoly 1 (1 + t) z0 = t ^ 7 * q.val from hq_val]
    simpa using (ht1.pow 7).mul_zero_right (HasOrdGe.of_valRing q)
  exact HasOrdGe_z_sub_of_dz (qfPoly_chartX F) 1 1 (by unfold qfDz; norm_num)
    (by rw [map_one]; exact ht1)
    (by rw [map_one]; exact hz1)
    (by rw [map_one]; exact hz0_1) hQz0

/-- Local approximation at `P5 = (1, -1, 1)`: `t = (affYK/affXK + 1) / 81` has `ord ≥ 1`,
`1/affXK - zP5(t)` has `ord ≥ 3`. -/
private lemma local_approx_P5 (F : Type*) [Field F] [CharZero F] :
    let v : Place F := ptPlace (P5_pt F)
    let t : QfFuncField F := (affYK F / affXK F + 1) / 81
    let z : QfFuncField F := 1 / affXK F
    let z0 : QfFuncField F := 1 - 18 * t + 225 * t ^ 2
    ordAt v (Units.mk0 (affXK F) (affXK_ne_zero F)) = 0 ∧
    HasOrdGe v t 1 ∧ HasOrdGe v (z - 1) 1 ∧ HasOrdGe v (z0 - 1) 1 ∧ HasOrdGe v (z - z0) 3 := by
  intro v t z z0
  have hQ5 : qfPoly (1 : F) (-1) 1 = 0 := by unfold qfPoly; ring
  have hv_eq : v = ptPlace (mkAffPt 1 (-1) hQ5) := rfl
  rw [hv_eq]
  rcases affPt_local_ord hQ5 with ⟨hx1, hy1, hx0_fn⟩
  let v' := ptPlace (mkAffPt (1 : F) (-1) hQ5)
  let ι := (placeValRing v').subtype
  have hx0 : ordAt v' (Units.mk0 (affXK F) (affXK_ne_zero F)) = 0 := hx0_fn one_ne_zero
  have hinv_ord : ordAt v' (Units.mk0 (affXK F)⁻¹ (inv_ne_zero (affXK_ne_zero F))) = 0 := by
    have hu : Units.mk0 (affXK F)⁻¹ (inv_ne_zero (affXK_ne_zero F)) =
        (Units.mk0 (affXK F) (affXK_ne_zero F))⁻¹ := Units.ext rfl
    rw [hu, ordAt_inv, hx0, neg_zero]
  have hinv0 : HasOrdGe v' (affXK F)⁻¹ 0 := fun h => by
    rw [show Units.mk0 (affXK F)⁻¹ h = Units.mk0 (affXK F)⁻¹ (inv_ne_zero (affXK_ne_zero F)) from rfl, hinv_ord]
  have hz1 : HasOrdGe v' (z - 1) 1 := by
    have heq : z - 1 = -(affXK F - algebraMap F (QfFuncField F) 1) * (affXK F)⁻¹ := by
      dsimp only [z]; rw [map_one]; field_simp [affXK_ne_zero F]; ring
    rw [heq]; exact hx1.neg.mul_zero_right hinv0
  have hy_p1 : HasOrdGe v' (affYK F / affXK F + 1) 1 := by
    have heq : affYK F / affXK F + 1 =
        ((affYK F - algebraMap F (QfFuncField F) (-1)) +
          (affXK F - algebraMap F (QfFuncField F) 1)) * (affXK F)⁻¹ := by
      rw [map_neg, map_one]; field_simp [affXK_ne_zero F]; ring
    rw [heq]; exact (hy1.add hx1).mul_zero_right hinv0
  have ht1 : HasOrdGe v' t 1 := by
    have heq : t = (affYK F / affXK F + 1) * algebraMap F (QfFuncField F) ((81 : F)⁻¹) := by
      dsimp only [t]; rw [map_inv₀, map_ofNat, div_eq_mul_inv]
    rw [heq]; exact hy_p1.mul_zero_right (HasOrdGe.const v' _)
  let tR : placeValRing v' := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let qz0 : placeValRing v' := -18 + 225 * tR
  have hz0_1 : HasOrdGe v' (z0 - 1) 1 := by
    have heq : z0 - 1 = t * qz0.val := by
      change z0 - 1 = t * ι qz0; dsimp only [z0, qz0]
      simp only [map_add, map_neg, map_mul, map_ofNat]
      change _ = t * (-18 + 225 * t); ring
    rw [heq]; exact ht1.mul_zero_right (HasOrdGe.of_valRing qz0)
  refine ⟨hx0, ht1, hz1, hz0_1, ?_⟩
  rcases (local_orders_divisor_certs tR).2.1 with ⟨q, hq⟩
  have hq_val := congrArg ι hq
  simp only [map_qfPoly, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat] at hq_val
  have hy_eq : affYK F / affXK F = -1 + 81 * t := by
    dsimp only [t]; have h81 : (81 : QfFuncField F) ≠ 0 := by norm_num
    field_simp [h81]; ring
  have hQz0 : HasOrdGe v' (qfPoly 1 (affYK F / affXK F) z0) 3 := by
    rw [hy_eq, show qfPoly 1 (-1 + 81 * t) z0 = t ^ 3 * q.val from hq_val]
    simpa using (ht1.pow 3).mul_zero_right (HasOrdGe.of_valRing q)
  exact HasOrdGe_z_sub_of_dz (qfPoly_chartX F) (-1) 1 (by unfold qfDz; norm_num)
    (by rw [map_neg, map_one, sub_neg_eq_add]; exact hy_p1)
    (by rw [map_one]; exact hz1)
    (by rw [map_one]; exact hz0_1) hQz0

/-! ## Section 3: Fundamental Line & Conic Divisors (`D3`, `D5`, `D6` Relations in `Pic0 ℚ`) -/

private lemma ptPlace_ne_of_coords {F : Type*} [Field F] {x1 y1 z1 x2 y2 z2 : F}
    {hne1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0} {hQ1 : qfPoly x1 y1 z1 = 0}
    {hne2 : x2 ≠ 0 ∨ y2 ≠ 0 ∨ z2 ≠ 0} {hQ2 : qfPoly x2 y2 z2 = 0}
    (h : ¬ ProjEq x1 y1 z1 x2 y2 z2) :
    ptPlace (mkPt x1 y1 z1 hne1 hQ1) ≠ ptPlace (mkPt x2 y2 z2 hne2 hQ2) :=
  fun heq => h (mkPt_eq_iff.mp (ptPlace_injective F heq))

private lemma mkPic0_eq_of_eq {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {D1 D2 : Div F} (h1 : degDiv D1 = 0) (h2 : degDiv D2 = 0) (heq : D1 = D2) :
    mkPic0 D1 h1 = mkPic0 D2 h2 := by subst heq; rfl

private lemma mkPic0_add' {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {D1 D2 : Div F} (h1 : degDiv D1 = 0) (h2 : degDiv D2 = 0) :
    mkPic0 (D1 + D2) (by rw [map_add, h1, h2, add_zero]) = mkPic0 D1 h1 + mkPic0 D2 h2 := rfl

private lemma mkPic0_sub' {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {D1 D2 : Div F} (h1 : degDiv D1 = 0) (h2 : degDiv D2 = 0) :
    mkPic0 (D1 - D2) (by rw [map_sub, h1, h2, sub_self]) = mkPic0 D1 h1 - mkPic0 D2 h2 := rfl

private lemma certLineZ_ne_zero : certLineZ_V1 ≠ 0 := fun h0 => by
  have h := evalV_linFormV1 (0 : ℚ) 0 1 1 0 1 (by unfold qfPoly; ring)
  change evalV 1 certLineZ_V1 1 0 1 = _ at h
  rw [h0, evalV_zero] at h; norm_num at h

private lemma certLineXmZ_ne_zero : certLineXmZ_V1 ≠ 0 := fun h0 => by
  have h := evalV_linFormV1 (1 : ℚ) 0 (-1) 1 0 0 (by unfold qfPoly; ring)
  change evalV 1 certLineXmZ_V1 1 0 0 = _ at h
  rw [h0, evalV_zero] at h; norm_num at h

private lemma certLineXmYmZ_ne_zero : certLineXmYmZ_V1 ≠ 0 := fun h0 => by
  have h := evalV_linFormV1 (1 : ℚ) (-1) (-1) 1 0 0 (by unfold qfPoly; ring)
  change evalV 1 certLineXmYmZ_V1 1 0 0 = _ at h
  rw [h0, evalV_zero] at h; norm_num at h

private lemma certConicY2mXZ_ne_zero : certConicY2mXZ_V2 ≠ 0 := fun h0 => by
  have h := evalV_certConicY2mXZ 0 1 0 (by unfold qfPoly; ring)
  rw [h0, evalV_zero] at h; norm_num at h

private lemma certConicT2D1_ne_zero : certConicT2D1_V2 ≠ 0 := fun h0 => by
  have h := evalV_certConicT2D1 1 0 0 (by unfold qfPoly; ring)
  rw [h0, evalV_zero, certConicT2D1] at h; norm_num at h

private lemma certCubicT2D2_ne_zero : certCubicT2D2_V3 ≠ 0 := fun h0 => by
  have h := evalV_certCubicT2D2 1 0 0 (by unfold qfPoly; ring)
  rw [h0, evalV_zero, certCubicT2D2] at h; norm_num at h

private lemma certCubicT2D4_ne_zero : certCubicT2D4_V3 ≠ 0 := fun h0 => by
  have h := evalV_certCubicT2D4 1 0 0 (by unfold qfPoly; ring)
  rw [h0, evalV_zero, certCubicT2D4] at h; norm_num at h

theorem divHom_certLineZ :
    divHom 1 certLineZ_V1 certLineZ_ne_zero = H_Z ℚ := by
  have h1 : toFuncField 1 certLineZ_V1 = 1 := by
    rw [toFuncField_eq_evalV]
    have hm : ∀ (φ : ℚ →+* QfFuncField ℚ), mapV 1 φ certLineZ_V1 = linFormV1 0 0 1 := fun φ => by
      simp [certLineZ_V1, linFormV1, mapV_monToV]
    rw [hm, evalV_linFormV1 (0 : QfFuncField ℚ) 0 1 _ _ _ (qfPoly_affXK_affYK ℚ)]; ring
  have hu : toFuncFieldUnit 1 certLineZ_V1 certLineZ_ne_zero = 1 := Units.ext h1
  rw [divHom, hu, divFuncRaw_one, zero_add, one_smul]

theorem divHom_certLineXmZ :
    divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero =
      Finsupp.single (ptPlace (P1_pt ℚ)) 1 + Finsupp.single (ptPlace (P3_pt ℚ)) 1 +
      Finsupp.single (ptPlace (P4_pt ℚ)) 1 + Finsupp.single (ptPlace (P5_pt ℚ)) 1 := by
  have h13 : ptPlace (P1_pt ℚ) ≠ ptPlace (P3_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linarith)
  have h14 : ptPlace (P1_pt ℚ) ≠ ptPlace (P4_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linarith)
  have h15 : ptPlace (P1_pt ℚ) ≠ ptPlace (P5_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linarith)
  have h34 : ptPlace (P3_pt ℚ) ≠ ptPlace (P4_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, _, h1, h2, _⟩ => by linarith
  have h35 : ptPlace (P3_pt ℚ) ≠ ptPlace (P5_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, _, h1, h2, _⟩ => by linarith
  have h45 : ptPlace (P4_pt ℚ) ≠ ptPlace (P5_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, _, h1, h2, _⟩ => by linarith
  have hp1 : 0 < divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero (ptPlace (P1_pt ℚ)) := by
    rw [P1_pt, divHom_ptPlace_pos_iff, certLineXmZ_V1, evalV_linFormV1 (1 : ℚ) 0 (-1) _ _ _ (by unfold qfPoly; ring)]; ring
  have hp3 : 0 < divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero (ptPlace (P3_pt ℚ)) := by
    rw [P3_pt, divHom_ptPlace_pos_iff, certLineXmZ_V1, evalV_linFormV1 (1 : ℚ) 0 (-1) _ _ _ (by unfold qfPoly; ring)]; ring
  have hp4 : 0 < divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero (ptPlace (P4_pt ℚ)) := by
    rw [P4_pt, divHom_ptPlace_pos_iff, certLineXmZ_V1, evalV_linFormV1 (1 : ℚ) 0 (-1) _ _ _ (by unfold qfPoly; ring)]; ring
  have hp5 : 0 < divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero (ptPlace (P5_pt ℚ)) := by
    rw [P5_pt, divHom_ptPlace_pos_iff, certLineXmZ_V1, evalV_linFormV1 (1 : ℚ) 0 (-1) _ _ _ (by unfold qfPoly; ring)]; ring
  refine divHom_eq_of_le_and_deg certLineXmZ_ne_zero (fun v => ?_) ?_
  · simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hv1 : ptPlace (P1_pt ℚ) = v
    · subst hv1; simp [h13.symm, h14.symm, h15.symm]; omega
    · by_cases hv3 : ptPlace (P3_pt ℚ) = v
      · subst hv3; simp [hv1, h34.symm, h35.symm]; omega
      · by_cases hv4 : ptPlace (P4_pt ℚ) = v
        · subst hv4; simp [hv1, hv3, h45.symm]; omega
        · by_cases hv5 : ptPlace (P5_pt ℚ) = v
          · subst hv5; simp [hv1, hv3, hv4]; omega
          · simp [hv1, hv3, hv4, hv5]; exact divHom_nonneg 1 _ _ v
  · simp [degDiv_single, placeDeg_ptPlace]

theorem divHom_certLineXmYmZ :
    divHom 1 certLineXmYmZ_V1 certLineXmYmZ_ne_zero =
      (2 : ℤ) • Finsupp.single (ptPlace (P2_pt ℚ)) 1 +
      Finsupp.single (ptPlace (P3_pt ℚ)) 1 + Finsupp.single (ptPlace (P6_pt ℚ)) 1 := by
  have h23 : ptPlace (P2_pt ℚ) ≠ ptPlace (P3_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linarith)
  have h26 : ptPlace (P2_pt ℚ) ≠ ptPlace (P6_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linarith)
  have h36 : ptPlace (P3_pt ℚ) ≠ ptPlace (P6_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, _, h1, h2, _⟩ => by linarith
  have hp3 : 0 < divHom 1 certLineXmYmZ_V1 certLineXmYmZ_ne_zero (ptPlace (P3_pt ℚ)) := by
    rw [P3_pt, divHom_ptPlace_pos_iff, certLineXmYmZ_V1, evalV_linFormV1 (1 : ℚ) (-1) (-1) _ _ _ (by unfold qfPoly; ring)]; ring
  have hp6 : 0 < divHom 1 certLineXmYmZ_V1 certLineXmYmZ_ne_zero (ptPlace (P6_pt ℚ)) := by
    rw [P6_pt, divHom_ptPlace_pos_iff, certLineXmYmZ_V1, evalV_linFormV1 (1 : ℚ) (-1) (-1) _ _ _ (by unfold qfPoly; ring)]; ring
  have hp2 : (2 : ℤ) ≤ divHom 1 certLineXmYmZ_V1 certLineXmYmZ_ne_zero (ptPlace (P2_pt ℚ)) := by
    rw [ptPlace_P2]
    refine divHom_ge_of_chartX certLineXmYmZ_ne_zero (by rw [H_Z_apply_P2, ordAt_inf_affXK_P2]) ?_
    have hm : ∀ (φ : ℚ →+* QfFuncField ℚ), mapV 1 φ certLineXmYmZ_V1 = linFormV1 1 (-1) (-1) := fun φ => by
      simp [certLineXmYmZ_V1, linFormV1, mapV_add, mapV_neg, mapV_monToV]
    rw [hm, evalV_linFormV1 (1 : QfFuncField ℚ) (-1) (-1) _ _ _ (qfPoly_chartX ℚ)]
    rcases local_approx_P2 ℚ with ⟨ht1, _, _, hz_sub⟩
    let v : Place ℚ := Place.inf .P2
    let ι := (placeValRing v).subtype
    let t : QfFuncField ℚ := affYK ℚ / affXK ℚ - 1
    let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
    let z0 : QfFuncField ℚ := -t - 2 * t ^ 2 - 7 * t ^ 3 - 33 * t ^ 4 - 168 * t ^ 5
    let qR : placeValRing v := 2 + 7 * tR + 33 * tR ^ 2 + 168 * tR ^ 3
    have h1 : 1 * (1 : QfFuncField ℚ) + -1 * (affYK ℚ / affXK ℚ) + -1 * (1 / affXK ℚ) =
        -(1 / affXK ℚ - z0) + t ^ 2 * qR.val := by
      change _ = -(1 / affXK ℚ - z0) + t ^ 2 * ι qR; dsimp only [qR]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      change _ = -(1 / affXK ℚ - z0) + t ^ 2 * (2 + 7 * t + 33 * t ^ 2 + 168 * t ^ 3)
      dsimp only [t, z0]; ring
    rw [h1]
    exact (hz_sub.mono (by omega)).neg.add (by simpa using (ht1.pow 2).mul_zero_right (HasOrdGe.of_valRing qR))
  refine divHom_eq_of_le_and_deg certLineXmYmZ_ne_zero (fun v => ?_) ?_
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hv2 : ptPlace (P2_pt ℚ) = v
    · subst hv2; simp [h23.symm, h26.symm]; omega
    · by_cases hv3 : ptPlace (P3_pt ℚ) = v
      · subst hv3; simp [hv2, h36.symm]; omega
      · by_cases hv6 : ptPlace (P6_pt ℚ) = v
        · subst hv6; simp [hv2, hv3]; omega
        · simp [hv2, hv3, hv6]; exact divHom_nonneg 1 _ _ v
  · simp [degDiv_single, placeDeg_ptPlace]

private lemma evalV_mapV_certConicY2mXZ {L : Type*} [CommRing L] (φ : ℚ →+* L)
    (x y z : L) (hQ : qfPoly x y z = 0) :
    evalV 2 (mapV 2 φ certConicY2mXZ_V2) x y z = y ^ 2 - x * z := by
  have hm : mapV 2 φ certConicY2mXZ_V2 = monToV 2 0 2 0 - monToV 2 1 0 1 := by
    simp [certConicY2mXZ_V2, mapV_sub, mapV_monToV]
  rw [hm, sub_eq_add_neg, evalV_add,
    show evalV 2 (-monToV 2 1 0 1) x y z = -evalV 2 (monToV 2 1 0 1) x y z by
      have h : -(monToV 2 1 0 1 : V 2 L) = (-1 : L) • monToV 2 1 0 1 := by ext; simp
      rw [h, evalV_smul]; ring,
    evalV_monToV (by decide : 0 + 2 + 0 = 2) x y z hQ,
    evalV_monToV (by decide : 1 + 0 + 1 = 2) x y z hQ]
  ring

theorem divHom_certConicY2mXZ :
    divHom 2 certConicY2mXZ_V2 certConicY2mXZ_ne_zero =
      (3 : ℤ) • Finsupp.single (ptPlace (P0_pt ℚ)) 1 +
      (4 : ℤ) • Finsupp.single (ptPlace (P4_pt ℚ)) 1 +
      Finsupp.single (ptPlace (P5_pt ℚ)) 1 := by
  have h04 : ptPlace (P0_pt ℚ) ≠ ptPlace (P4_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linarith)
  have h05 : ptPlace (P0_pt ℚ) ≠ ptPlace (P5_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linarith)
  have h45 : ptPlace (P4_pt ℚ) ≠ ptPlace (P5_pt ℚ) :=
    ptPlace_ne_of_coords fun ⟨t, _, h1, h2, _⟩ => by linarith
  have hp0 : (3 : ℤ) ≤ divHom 2 certConicY2mXZ_V2 certConicY2mXZ_ne_zero (ptPlace (P0_pt ℚ)) := by
    rw [ptPlace_P0]
    refine divHom_ge_of_chartX certConicY2mXZ_ne_zero (by rw [H_Z_apply_P0, ordAt_inf_affXK_P0]) ?_
    rw [evalV_mapV_certConicY2mXZ _ _ _ _ (qfPoly_chartX ℚ)]
    rcases local_approx_P0 ℚ with ⟨ht1, _, _, hz_sub⟩
    let v : Place ℚ := Place.inf .P0
    let ι := (placeValRing v).subtype
    let t : QfFuncField ℚ := affYK ℚ / affXK ℚ
    let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
    let z0 : QfFuncField ℚ := t ^ 2 - t ^ 3 + 3 * t ^ 4 - 8 * t ^ 5
    rcases (local_orders_divisor_certs tR).2.2.1 with ⟨q, hq⟩
    have hq_val := congrArg ι hq
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat] at hq_val
    let uR : placeValRing v := 1 + tR * q
    have h1 : t ^ 2 - 1 * (1 / affXK ℚ) = -(1 / affXK ℚ - z0) + t ^ 3 * uR.val := by
      have hq' : t ^ 2 - 1 * z0 = t ^ 3 * uR.val := by
        change t ^ 2 - 1 * z0 = t ^ 3 * ι uR; dsimp only [uR]
        simp only [map_add, map_mul, map_one]; exact hq_val
      rw [← hq']; ring
    rw [h1]
    exact (hz_sub.mono (by omega)).neg.add ((ht1.pow 3).mul_zero_right (HasOrdGe.of_valRing uR))
  have hp4 : (4 : ℤ) ≤ divHom 2 certConicY2mXZ_V2 certConicY2mXZ_ne_zero (ptPlace (P4_pt ℚ)) := by
    rcases local_approx_P4 ℚ with ⟨hx0, ht1, _, _, hz_sub⟩
    have hH4 : H_Z ℚ (ptPlace (P4_pt ℚ)) = 0 := by
      have hQ4 : qfPoly (1 : ℚ) 1 1 = 0 := by unfold qfPoly; ring
      rw [show P4_pt ℚ = mkAffPt 1 1 hQ4 from rfl, ptPlace_mkAffPt]; exact H_Z_apply_fin _
    refine divHom_ge_of_chartX certConicY2mXZ_ne_zero (by rw [hH4, neg_zero]; exact hx0) ?_
    rw [evalV_mapV_certConicY2mXZ _ _ _ _ (qfPoly_chartX ℚ)]
    let v := ptPlace (P4_pt ℚ)
    let ι := (placeValRing v).subtype
    let t : QfFuncField ℚ := affYK ℚ / affXK ℚ - 1
    let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
    let z0 : QfFuncField ℚ := 1 + 2 * t + t ^ 2 + 2 * t ^ 4 + 5 * t ^ 5 + 16 * t ^ 6
    rcases (local_orders_divisor_certs tR).2.2.2.1 with ⟨q, hq⟩
    have hq_val := congrArg ι hq
    simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_one, map_ofNat] at hq_val
    let uR : placeValRing v := -2 + tR * q
    have h1 : (affYK ℚ / affXK ℚ) ^ 2 - 1 * (1 / affXK ℚ) =
        -(1 / affXK ℚ - z0) + t ^ 4 * uR.val := by
      have hy : affYK ℚ / affXK ℚ = 1 + t := by dsimp only [t]; ring
      have hq' : (1 + t) ^ 2 - 1 * z0 = t ^ 4 * uR.val := by
        change (1 + t) ^ 2 - 1 * z0 = t ^ 4 * ι uR; dsimp only [uR]
        simp only [map_add, map_neg, map_mul, map_ofNat]; exact hq_val
      rw [hy, ← hq']; ring
    rw [h1]
    exact (hz_sub.mono (by omega)).neg.add ((ht1.pow 4).mul_zero_right (HasOrdGe.of_valRing uR))
  have hp5 : 0 < divHom 2 certConicY2mXZ_V2 certConicY2mXZ_ne_zero (ptPlace (P5_pt ℚ)) := by
    rw [P5_pt, divHom_ptPlace_pos_iff, evalV_certConicY2mXZ _ _ _ (by unfold qfPoly; ring)]; ring
  refine divHom_eq_of_le_and_deg certConicY2mXZ_ne_zero (fun v => ?_) ?_
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hv0 : ptPlace (P0_pt ℚ) = v
    · subst hv0; simp [h04.symm, h05.symm]; omega
    · by_cases hv4 : ptPlace (P4_pt ℚ) = v
      · subst hv4; simp [hv0, h45.symm]; omega
      · by_cases hv5 : ptPlace (P5_pt ℚ) = v
        · subst hv5; simp [hv0, hv4]; omega
        · simp [hv0, hv4, hv5]; exact divHom_nonneg 2 _ _ v
  · simp [degDiv_single, placeDeg_ptPlace]

/-- Fundamental rational-point linear relations in `Pic0 ℚ`: `D₅, D₃, D₆` in terms of `D₁, D₂, D₄`! -/
theorem D5_pic0_eq :
    D5_pic0 ℚ = (2 : ℤ) • D1_pic0 ℚ + (2 : ℤ) • D2_pic0 ℚ - (4 : ℤ) • D4_pic0 ℚ := by
  have hZ2 : divHom 2 (mulV 1 1 certLineZ_V1 certLineZ_V1) (mulV_ne_zero certLineZ_ne_zero certLineZ_ne_zero) =
      (2 : ℤ) • H_Z ℚ := by
    rw [divHom_mulV 1 1 _ _ certLineZ_ne_zero certLineZ_ne_zero, divHom_certLineZ, two_zsmul]
  have hrel := divHom_sub_mem_Prin 2 certConicY2mXZ_V2 (mulV 1 1 certLineZ_V1 certLineZ_V1)
    certConicY2mXZ_ne_zero (mulV_ne_zero certLineZ_ne_zero certLineZ_ne_zero)
  have hdiv : divHom 2 certConicY2mXZ_V2 certConicY2mXZ_ne_zero -
      divHom 2 (mulV 1 1 certLineZ_V1 certLineZ_V1) (mulV_ne_zero certLineZ_ne_zero certLineZ_ne_zero) =
      (4 : ℤ) • (Finsupp.single (ptPlace (P4_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (Finsupp.single (ptPlace (P5_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) -
      (2 : ℤ) • (Finsupp.single (ptPlace (P1_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) -
      (2 : ℤ) • (Finsupp.single (ptPlace (P2_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) := by
    rw [divHom_certConicY2mXZ, hZ2]
    simp only [H_Z, ptPlace_P0, ptPlace_P1, ptPlace_P2]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hpic : (4 : ℤ) • D4_pic0 ℚ + D5_pic0 ℚ - (2 : ℤ) • D1_pic0 ℚ - (2 : ℤ) • D2_pic0 ℚ = 0 := by
    rw [← hrel]
    simp only [D1_pic0, D2_pic0, D4_pic0, D5_pic0, jEmb, ← mkPic0_zsmul, ← mkPic0_add', ← mkPic0_sub']
    exact mkPic0_eq_of_eq _ _ hdiv.symm
  calc D5_pic0 ℚ = ((4 : ℤ) • D4_pic0 ℚ + D5_pic0 ℚ - (2 : ℤ) • D1_pic0 ℚ - (2 : ℤ) • D2_pic0 ℚ) +
        ((2 : ℤ) • D1_pic0 ℚ + (2 : ℤ) • D2_pic0 ℚ - (4 : ℤ) • D4_pic0 ℚ) := by abel
    _ = (2 : ℤ) • D1_pic0 ℚ + (2 : ℤ) • D2_pic0 ℚ - (4 : ℤ) • D4_pic0 ℚ := by rw [hpic, zero_add]

theorem D3_pic0_eq :
    D3_pic0 ℚ = (-2 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ + (3 : ℤ) • D4_pic0 ℚ := by
  have hrel := divHom_sub_mem_Prin 1 certLineXmZ_V1 certLineZ_V1 certLineXmZ_ne_zero certLineZ_ne_zero
  have hdiv : divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero - divHom 1 certLineZ_V1 certLineZ_ne_zero =
      (Finsupp.single (ptPlace (P3_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (Finsupp.single (ptPlace (P4_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (Finsupp.single (ptPlace (P5_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) -
      (Finsupp.single (ptPlace (P2_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) := by
    rw [divHom_certLineXmZ, divHom_certLineZ]
    simp only [H_Z, ptPlace_P1, ptPlace_P2]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul]
    ring
  have hpic : D3_pic0 ℚ + D4_pic0 ℚ + D5_pic0 ℚ - D2_pic0 ℚ = 0 := by
    rw [← hrel]
    simp only [D2_pic0, D3_pic0, D4_pic0, D5_pic0, jEmb, ← mkPic0_add', ← mkPic0_sub']
    exact mkPic0_eq_of_eq _ _ hdiv.symm
  rw [D5_pic0_eq] at hpic
  calc D3_pic0 ℚ = (D3_pic0 ℚ + D4_pic0 ℚ + ((2 : ℤ) • D1_pic0 ℚ + (2 : ℤ) • D2_pic0 ℚ - (4 : ℤ) • D4_pic0 ℚ) -
        D2_pic0 ℚ) + ((-2 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ + (3 : ℤ) • D4_pic0 ℚ) := by abel
    _ = (-2 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ + (3 : ℤ) • D4_pic0 ℚ := by rw [hpic, zero_add]

theorem D6_pic0_eq :
    D6_pic0 ℚ = (3 : ℤ) • D1_pic0 ℚ - (3 : ℤ) • D4_pic0 ℚ := by
  have hrel := divHom_sub_mem_Prin 1 certLineXmYmZ_V1 certLineZ_V1 certLineXmYmZ_ne_zero certLineZ_ne_zero
  have hdiv : divHom 1 certLineXmYmZ_V1 certLineXmYmZ_ne_zero - divHom 1 certLineZ_V1 certLineZ_ne_zero =
      (Finsupp.single (ptPlace (P2_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (Finsupp.single (ptPlace (P3_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (Finsupp.single (ptPlace (P6_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) -
      (Finsupp.single (ptPlace (P1_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) := by
    rw [divHom_certLineXmYmZ, divHom_certLineZ]
    simp only [H_Z, ptPlace_P1, ptPlace_P2]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hpic : D2_pic0 ℚ + D3_pic0 ℚ + D6_pic0 ℚ - D1_pic0 ℚ = 0 := by
    rw [← hrel]
    simp only [D1_pic0, D2_pic0, D3_pic0, D6_pic0, jEmb, ← mkPic0_add', ← mkPic0_sub']
    exact mkPic0_eq_of_eq _ _ hdiv.symm
  rw [D3_pic0_eq] at hpic
  calc D6_pic0 ℚ = (D2_pic0 ℚ + ((-2 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ + (3 : ℤ) • D4_pic0 ℚ) +
        D6_pic0 ℚ - D1_pic0 ℚ) + ((3 : ℤ) • D1_pic0 ℚ - (3 : ℤ) • D4_pic0 ℚ) := by abel
    _ = (3 : ℤ) • D1_pic0 ℚ - (3 : ℤ) • D4_pic0 ℚ := by rw [hpic, zero_add]

/-! ## Section 4: Splitting Cubics/Quadratics over `AlgebraicClosure ℚ` & Exact `T₂` Action -/

/-- Split any quadratic `a * X^2 + b * X + c` over an algebraically closed field `L` (`a ≠ 0`). -/
theorem exists_roots_quadratic {L : Type*} [Field L] [IsAlgClosed L]
    {a b c : L} (ha : a ≠ 0) :
    ∃ r1 r2 : L, r1 + r2 = -b / a ∧ r1 * r2 = c / a ∧
      ∀ z : L, a * z ^ 2 + b * z + c = a * (z - r1) * (z - r2) := by
  let p : Polynomial L := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp_deg : p.natDegree = 2 := by
    dsimp only [p]
    have h1 : (Polynomial.C a * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hp_ne0 : p.degree ≠ 0 := by
    intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root p hp_ne0
  have hr1_ev : a * r1 ^ 2 + b * r1 + c = 0 := by
    simpa [p, Polynomial.IsRoot] using hr1
  set r2 : L := -b / a - r1
  have h1 : a * (r1 + r2) = -b := by dsimp only [r2]; field_simp [ha]; ring
  have h2 : a * (r1 * r2) = c := by
    calc a * (r1 * r2) = a * (r1 + r2) * r1 - a * r1 ^ 2 := by ring
      _ = -b * r1 - a * r1 ^ 2 := by rw [h1]
      _ = c := by linear_combination -hr1_ev
  refine ⟨r1, r2, by dsimp only [r2]; ring, ?_, fun z => ?_⟩
  · exact (eq_div_iff ha).mpr (by rw [mul_comm, h2])
  · calc a * z ^ 2 + b * z + c = a * z ^ 2 - (-b) * z + c := by ring
      _ = a * z ^ 2 - a * (r1 + r2) * z + a * (r1 * r2) := by rw [← h1, ← h2]
      _ = a * (z - r1) * (z - r2) := by ring

/-- Split any cubic `d * X^3 - e1 * X^2 + e2 * X - e3` over an algebraically closed field `L` (`d ≠ 0`). -/
theorem exists_roots_cubic {L : Type*} [Field L] [IsAlgClosed L]
    {d e1 e2 e3 : L} (hd : d ≠ 0) :
    ∃ z : Fin 3 → L,
      d * (z 0 + z 1 + z 2) = e1 ∧
      d * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) = e2 ∧
      d * (z 0 * z 1 * z 2) = e3 ∧
      ∀ t : L, d * t ^ 3 - e1 * t ^ 2 + e2 * t - e3 = d * (t - z 0) * (t - z 1) * (t - z 2) := by
  let p : Polynomial L := Polynomial.C d * Polynomial.X ^ 3 - Polynomial.C e1 * Polynomial.X ^ 2 +
    Polynomial.C e2 * Polynomial.X - Polynomial.C e3
  have hp_deg : p.natDegree = 3 := by
    have hlead : (Polynomial.C d * Polynomial.X ^ 3).natDegree = 3 := by
      rw [Polynomial.natDegree_C_mul hd, Polynomial.natDegree_X_pow]
    have htail : (-(Polynomial.C e1 * Polynomial.X ^ 2) + Polynomial.C e2 * Polynomial.X - Polynomial.C e3).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_neg]; exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have hp_eq : p = Polynomial.C d * Polynomial.X ^ 3 +
        (-(Polynomial.C e1 * Polynomial.X ^ 2) + Polynomial.C e2 * Polynomial.X - Polynomial.C e3) := by
      dsimp only [p]; ring
    rw [hp_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
  have hp_ne0 : p.degree ≠ 0 := by
    intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_root p hp_ne0
  have hz0_ev : d * z0 ^ 3 - e1 * z0 ^ 2 + e2 * z0 - e3 = 0 := by
    simpa [p, Polynomial.IsRoot] using hz0
  obtain ⟨z1, z2, hsum, hprod, hq⟩ := exists_roots_quadratic (a := d)
    (b := d * z0 - e1) (c := d * z0 ^ 2 - e1 * z0 + e2) hd
  refine ⟨![z0, z1, z2], ?_, ?_, ?_, fun t => ?_⟩
  · dsimp; field_simp [hd] at hsum; linear_combination hsum
  · dsimp; field_simp [hd] at hsum hprod; linear_combination z0 * hsum + hprod
  · dsimp; field_simp [hd] at hprod; linear_combination z0 * hprod + hz0_ev
  · dsimp
    have hq_t := hq t
    have hfac : d * t ^ 3 - e1 * t ^ 2 + e2 * t - e3 =
        (t - z0) * (d * t ^ 2 + (d * z0 - e1) * t + (d * z0 ^ 2 - e1 * z0 + e2)) := by
      linear_combination hz0_ev
    rw [hfac, hq_t]; ring

private lemma evalV_mapV_certConicT2D1 {L : Type*} [CommRing L] (φ : ℚ →+* L)
    (x y z : L) (hQ : qfPoly x y z = 0) :
    evalV 2 (mapV 2 φ certConicT2D1_V2) x y z = certConicT2D1 x y z := by
  have hm : mapV 2 φ certConicT2D1_V2 =
      monToV 2 2 0 0 - monToV 2 1 1 0 - monToV 2 1 0 1 + monToV 2 0 0 2 := by
    simp [certConicT2D1_V2, mapV_add, mapV_sub, mapV_monToV]
  have hsub : ∀ u v : V 2 L, evalV 2 (u - v) x y z = evalV 2 u x y z - evalV 2 v x y z := fun u v => by
    rw [sub_eq_add_neg, evalV_add]
    have h : -v = (-1 : L) • v := by ext; simp
    rw [h, evalV_smul]; ring
  rw [hm, evalV_add, hsub, hsub,
    evalV_monToV (by decide : 2 + 0 + 0 = 2) x y z hQ,
    evalV_monToV (by decide : 1 + 1 + 0 = 2) x y z hQ,
    evalV_monToV (by decide : 1 + 0 + 1 = 2) x y z hQ,
    evalV_monToV (by decide : 0 + 0 + 2 = 2) x y z hQ]
  unfold certConicT2D1; ring

private lemma evalV_mapV_certCubicT2D2 {L : Type*} [CommRing L] (φ : ℚ →+* L)
    (x y z : L) (hQ : qfPoly x y z = 0) :
    evalV 3 (mapV 3 φ certCubicT2D2_V3) x y z = certCubicT2D2 x y z := by
  have hm : mapV 3 φ certCubicT2D2_V3 =
      -(monToV 3 3 0 0) + (4 : L) • monToV 3 2 1 0 + monToV 3 2 0 1 - (6 : L) • monToV 3 1 2 0 -
      (3 : L) • monToV 3 1 1 1 + (2 : L) • monToV 3 1 0 2 + (3 : L) • monToV 3 0 3 0 +
      (3 : L) • monToV 3 0 2 1 - (4 : L) • monToV 3 0 1 2 + monToV 3 0 0 3 := by
    ext m
    simp [certCubicT2D2_V3, mapV, monToV, map_ofNat]
  have hneg : ∀ u : V 3 L, evalV 3 (-u) x y z = -evalV 3 u x y z := fun u => by
    have h : -u = (-1 : L) • u := by ext; simp
    rw [h, evalV_smul]; ring
  have hsub : ∀ u v : V 3 L, evalV 3 (u - v) x y z = evalV 3 u x y z - evalV 3 v x y z := fun u v => by
    rw [sub_eq_add_neg, evalV_add, hneg]; ring
  rw [hm]
  simp only [evalV_add, hsub, hneg, evalV_smul,
    evalV_monToV (by decide : 3 + 0 + 0 = 3) x y z hQ,
    evalV_monToV (by decide : 2 + 1 + 0 = 3) x y z hQ,
    evalV_monToV (by decide : 2 + 0 + 1 = 3) x y z hQ,
    evalV_monToV (by decide : 1 + 2 + 0 = 3) x y z hQ,
    evalV_monToV (by decide : 1 + 1 + 1 = 3) x y z hQ,
    evalV_monToV (by decide : 1 + 0 + 2 = 3) x y z hQ,
    evalV_monToV (by decide : 0 + 3 + 0 = 3) x y z hQ,
    evalV_monToV (by decide : 0 + 2 + 1 = 3) x y z hQ,
    evalV_monToV (by decide : 0 + 1 + 2 = 3) x y z hQ,
    evalV_monToV (by decide : 0 + 0 + 3 = 3) x y z hQ]
  unfold certCubicT2D2; ring

private lemma evalV_mapV_certCubicT2D4 {L : Type*} [CommRing L] (φ : ℚ →+* L)
    (x y z : L) (hQ : qfPoly x y z = 0) :
    evalV 3 (mapV 3 φ certCubicT2D4_V3) x y z = certCubicT2D4 x y z := by
  have hm : mapV 3 φ certCubicT2D4_V3 =
      monToV 3 3 0 0 - (3 : L) • monToV 3 2 1 0 + (2 : L) • monToV 3 1 2 0 + (2 : L) • monToV 3 1 1 1 -
      (2 : L) • monToV 3 1 0 2 - monToV 3 0 2 1 + monToV 3 0 1 2 := by
    ext m
    simp [certCubicT2D4_V3, mapV, monToV, map_ofNat]
  have hneg : ∀ u : V 3 L, evalV 3 (-u) x y z = -evalV 3 u x y z := fun u => by
    have h : -u = (-1 : L) • u := by ext; simp
    rw [h, evalV_smul]; ring
  have hsub : ∀ u v : V 3 L, evalV 3 (u - v) x y z = evalV 3 u x y z - evalV 3 v x y z := fun u v => by
    rw [sub_eq_add_neg, evalV_add, hneg]; ring
  rw [hm]
  simp only [evalV_add, hsub, evalV_smul,
    evalV_monToV (by decide : 3 + 0 + 0 = 3) x y z hQ,
    evalV_monToV (by decide : 2 + 1 + 0 = 3) x y z hQ,
    evalV_monToV (by decide : 1 + 2 + 0 = 3) x y z hQ,
    evalV_monToV (by decide : 1 + 1 + 1 = 3) x y z hQ,
    evalV_monToV (by decide : 1 + 0 + 2 = 3) x y z hQ,
    evalV_monToV (by decide : 0 + 2 + 1 = 3) x y z hQ,
    evalV_monToV (by decide : 0 + 1 + 2 = 3) x y z hQ]
  unfold certCubicT2D4; ring

private lemma map_certConicT2D1 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (x y z : A) :
    φ (certConicT2D1 x y z) = certConicT2D1 (φ x) (φ y) (φ z) := by
  simp only [certConicT2D1, map_add, map_sub, map_mul, map_pow]

private lemma map_certCubicT2D2 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (x y z : A) :
    φ (certCubicT2D2 x y z) = certCubicT2D2 (φ x) (φ y) (φ z) := by
  simp only [certCubicT2D2, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma map_certCubicT2D4 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (x y z : A) :
    φ (certCubicT2D4 x y z) = certCubicT2D4 (φ x) (φ y) (φ z) := by
  simp only [certCubicT2D4, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma certConicT2D1_sub_x {R : Type*} [CommRing R] (x x0 z : R) :
    ∃ S : R, certConicT2D1 x 1 z - certConicT2D1 x0 1 z = (x - x0) * S :=
  ⟨x + x0 - 1 - z, by unfold certConicT2D1; ring⟩

private lemma certConicT2D1_sub_z {R : Type*} [CommRing R] (y z z0 : R) :
    ∃ S : R, certConicT2D1 1 y z - certConicT2D1 1 y z0 = (z - z0) * S :=
  ⟨z + z0 - 1, by unfold certConicT2D1; ring⟩

private lemma certCubicT2D2_sub_z {R : Type*} [CommRing R] (y z z0 : R) :
    ∃ S : R, certCubicT2D2 1 y z - certCubicT2D2 1 y z0 = (z - z0) * S :=
  ⟨1 - 3 * y + 3 * y ^ 2 + (2 - 4 * y) * (z + z0) + (z ^ 2 + z * z0 + z0 ^ 2), by
    unfold certCubicT2D2; ring⟩

private lemma certCubicT2D4_sub_z {R : Type*} [CommRing R] (y z z0 : R) :
    ∃ S : R, certCubicT2D4 1 y z - certCubicT2D4 1 y z0 = (z - z0) * S :=
  ⟨2 * y - y ^ 2 + (y - 2) * (z + z0), by unfold certCubicT2D4; ring⟩

/-- Helper: map `V d ℚ` across `ℚ → L → QfFuncField L` equals `mapV d (algebraMap ℚ (QfFuncField L))`. -/
private lemma mapV_comp_funcField {d : ℕ} {L : Type*} [Field L] (φ : ℚ →+* L) (f : V d ℚ) :
    mapV d (algebraMap L (QfFuncField L)) (mapV d φ f) =
      mapV d ((algebraMap L (QfFuncField L)).comp φ) f := by
  ext m; simp [mapV]

private lemma certConicT2D1_ord_P1 (F : Type*) [Field F] [CharZero F] (φ : ℚ →+* F)
    (hf : mapV 2 φ certConicT2D1_V2 ≠ 0) :
    (2 : ℤ) ≤ divHom 2 (mapV 2 φ certConicT2D1_V2) hf (ptPlace (P1_pt F)) := by
  rw [ptPlace_P1]
  refine divHom_ge_of_chartY hf (by rw [H_Z_apply_P1, ordAt_inf_affYK]) ?_
  rw [mapV_comp_funcField, evalV_mapV_certConicT2D1 _ _ _ _ (qfPoly_chartY F)]
  rcases local_approx_P1 F with ⟨ht1, hx1, hx0_1, hx_sub⟩
  let v : Place F := Place.inf .P1
  let ι := (placeValRing v).subtype
  let t : QfFuncField F := 1 / affYK F
  let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let xR : placeValRing v := ⟨affXK F / affYK F, mem_valRing_of_HasOrdGe (hx1.mono (by omega))⟩
  let x0R : placeValRing v := ⟨-t ^ 2 + 3 * t ^ 3 + 2 * t ^ 4 - 11 * t ^ 5,
    mem_valRing_of_HasOrdGe (hx0_1.mono (by omega))⟩
  refine HasOrdGe_transfer_x (fun {R} _ a b c => certConicT2D1 a b c) (fun f => map_certConicT2D1 f)
    certConicT2D1_sub_x (x := xR) (x0 := x0R) (z := tR) (hx_sub.mono (by omega)) ?_
  rcases (local_orders_divisor_certs tR).2.2.2.2.2.1 with ⟨q, hq⟩
  have hq_val := congrArg ι hq
  simp only [map_certConicT2D1, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat] at hq_val
  let uR : placeValRing v := 2 + tR * q
  have hq' : certConicT2D1 x0R.val 1 tR.val = t ^ 2 * uR.val := by
    change certConicT2D1 x0R.val 1 tR.val = t ^ 2 * ι uR; dsimp only [uR]
    simp only [map_add, map_mul, map_ofNat]; exact hq_val
  rw [hq']; exact (ht1.pow 2).mul_zero_right (HasOrdGe.of_valRing uR)

private lemma certConicT2D1_ord_P2 (F : Type*) [Field F] [CharZero F] (φ : ℚ →+* F)
    (hf : mapV 2 φ certConicT2D1_V2 ≠ 0) :
    (2 : ℤ) ≤ divHom 2 (mapV 2 φ certConicT2D1_V2) hf (ptPlace (P2_pt F)) := by
  rw [ptPlace_P2]
  refine divHom_ge_of_chartX hf (by rw [H_Z_apply_P2, ordAt_inf_affXK_P2]) ?_
  rw [mapV_comp_funcField, evalV_mapV_certConicT2D1 _ _ _ _ (qfPoly_chartX F)]
  rcases local_approx_P2 F with ⟨ht1, hz1, hz0_1, hz_sub⟩
  let v : Place F := Place.inf .P2
  let ι := (placeValRing v).subtype
  let t : QfFuncField F := affYK F / affXK F - 1
  let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let yR : placeValRing v := ⟨affYK F / affXK F, mem_valRing_of_HasOrdGe (by
    have heq : affYK F / affXK F = 1 + t := by dsimp only [t]; ring
    rw [heq]; exact (HasOrdGe.one v).add (ht1.mono (by omega)))⟩
  let zR : placeValRing v := ⟨1 / affXK F, mem_valRing_of_HasOrdGe (hz1.mono (by omega))⟩
  let z0R : placeValRing v := ⟨-t - 2 * t ^ 2 - 7 * t ^ 3 - 33 * t ^ 4 - 168 * t ^ 5,
    mem_valRing_of_HasOrdGe (hz0_1.mono (by omega))⟩
  refine HasOrdGe_transfer_z (fun {R} _ a b c => certConicT2D1 a b c) (fun f => map_certConicT2D1 f)
    certConicT2D1_sub_z (y := yR) (z := zR) (z0 := z0R) (hz_sub.mono (by omega)) ?_
  rcases (local_orders_divisor_certs tR).2.2.2.2.2.2.1 with ⟨q, hq⟩
  have hq_val := congrArg ι hq
  simp only [map_certConicT2D1, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat] at hq_val
  let uR : placeValRing v := 3 + tR * q
  have hy : yR.val = 1 + t := by dsimp only [yR, t]; ring
  have hq' : certConicT2D1 1 (1 + t) z0R.val = t ^ 2 * uR.val := by
    change certConicT2D1 1 (1 + t) z0R.val = t ^ 2 * ι uR; dsimp only [uR]
    simp only [map_add, map_mul, map_ofNat]; exact hq_val
  rw [hy, hq']; exact (ht1.pow 2).mul_zero_right (HasOrdGe.of_valRing uR)

private lemma certCubicT2D2_ord_P2 (F : Type*) [Field F] [CharZero F] (φ : ℚ →+* F)
    (hf : mapV 3 φ certCubicT2D2_V3 ≠ 0) :
    (2 : ℤ) ≤ divHom 3 (mapV 3 φ certCubicT2D2_V3) hf (ptPlace (P2_pt F)) := by
  rw [ptPlace_P2]
  refine divHom_ge_of_chartX hf (by rw [H_Z_apply_P2, ordAt_inf_affXK_P2]) ?_
  rw [mapV_comp_funcField, evalV_mapV_certCubicT2D2 _ _ _ _ (qfPoly_chartX F)]
  rcases local_approx_P2 F with ⟨ht1, hz1, hz0_1, hz_sub⟩
  let v : Place F := Place.inf .P2
  let ι := (placeValRing v).subtype
  let t : QfFuncField F := affYK F / affXK F - 1
  let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let yR : placeValRing v := ⟨affYK F / affXK F, mem_valRing_of_HasOrdGe (by
    have heq : affYK F / affXK F = 1 + t := by dsimp only [t]; ring
    rw [heq]; exact (HasOrdGe.one v).add (ht1.mono (by omega)))⟩
  let zR : placeValRing v := ⟨1 / affXK F, mem_valRing_of_HasOrdGe (hz1.mono (by omega))⟩
  let z0R : placeValRing v := ⟨-t - 2 * t ^ 2 - 7 * t ^ 3 - 33 * t ^ 4 - 168 * t ^ 5,
    mem_valRing_of_HasOrdGe (hz0_1.mono (by omega))⟩
  refine HasOrdGe_transfer_z (fun {R} _ a b c => certCubicT2D2 a b c) (fun f => map_certCubicT2D2 f)
    certCubicT2D2_sub_z (y := yR) (z := zR) (z0 := z0R) (hz_sub.mono (by omega)) ?_
  rcases (local_orders_divisor_certs tR).2.2.2.2.2.2.2.2.1 with ⟨q, hq⟩
  have hq_val := congrArg ι hq
  simp only [map_certCubicT2D2, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat] at hq_val
  let uR : placeValRing v := -4 + tR * q
  have hy : yR.val = 1 + t := by dsimp only [yR, t]; ring
  have hq' : certCubicT2D2 1 (1 + t) z0R.val = t ^ 2 * uR.val := by
    change certCubicT2D2 1 (1 + t) z0R.val = t ^ 2 * ι uR; dsimp only [uR]
    simp only [map_add, map_neg, map_mul, map_ofNat]; exact hq_val
  rw [hy, hq']; exact (ht1.pow 2).mul_zero_right (HasOrdGe.of_valRing uR)

private lemma certCubicT2D2_ord_P4 (F : Type*) [Field F] [CharZero F] (φ : ℚ →+* F)
    (hf : mapV 3 φ certCubicT2D2_V3 ≠ 0) :
    (6 : ℤ) ≤ divHom 3 (mapV 3 φ certCubicT2D2_V3) hf (ptPlace (P4_pt F)) := by
  rcases local_approx_P4 F with ⟨hx0, ht1, hz1, hz0_1, hz_sub⟩
  have hH4 : H_Z F (ptPlace (P4_pt F)) = 0 := by
    have hQ4 : qfPoly (1 : F) 1 1 = 0 := by unfold qfPoly; ring
    rw [show P4_pt F = mkAffPt 1 1 hQ4 from rfl, ptPlace_mkAffPt]; exact H_Z_apply_fin _
  refine divHom_ge_of_chartX hf (by rw [hH4, neg_zero]; exact hx0) ?_
  rw [mapV_comp_funcField, evalV_mapV_certCubicT2D2 _ _ _ _ (qfPoly_chartX F)]
  let v := ptPlace (P4_pt F)
  let ι := (placeValRing v).subtype
  let t : QfFuncField F := affYK F / affXK F - 1
  let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let yR : placeValRing v := ⟨affYK F / affXK F, mem_valRing_of_HasOrdGe (by
    have heq : affYK F / affXK F = 1 + t := by dsimp only [t]; ring
    rw [heq]; exact (HasOrdGe.one v).add (ht1.mono (by omega)))⟩
  let zR : placeValRing v := ⟨1 / affXK F, mem_valRing_of_HasOrdGe (by
    have heq : 1 / affXK F = 1 + (1 / affXK F - 1) := by ring
    rw [heq]; exact (HasOrdGe.one v).add (hz1.mono (by omega)))⟩
  let z0 : QfFuncField F := 1 + 2 * t + t ^ 2 + 2 * t ^ 4 + 5 * t ^ 5 + 16 * t ^ 6
  let z0R : placeValRing v := ⟨z0, mem_valRing_of_HasOrdGe (by
    have heq : z0 = 1 + (z0 - 1) := by ring
    rw [heq]; exact (HasOrdGe.one v).add (hz0_1.mono (by omega)))⟩
  refine HasOrdGe_transfer_z (fun {R} _ a b c => certCubicT2D2 a b c) (fun f => map_certCubicT2D2 f)
    certCubicT2D2_sub_z (y := yR) (z := zR) (z0 := z0R) (hz_sub.mono (by omega)) ?_
  rcases (local_orders_divisor_certs tR).2.2.2.2.2.2.2.2.2.1 with ⟨q, hq⟩
  have hq_val := congrArg ι hq
  simp only [map_certCubicT2D2, map_add, map_neg, map_mul, map_pow, map_one, map_ofNat] at hq_val
  let uR : placeValRing v := -2 + tR * q
  have hy : yR.val = 1 + t := by dsimp only [yR, t]; ring
  have hq' : certCubicT2D2 1 (1 + t) z0R.val = t ^ 6 * uR.val := by
    change certCubicT2D2 1 (1 + t) z0R.val = t ^ 6 * ι uR; dsimp only [uR]
    simp only [map_add, map_neg, map_mul, map_ofNat]; exact hq_val
  rw [hy, hq']; exact (ht1.pow 6).mul_zero_right (HasOrdGe.of_valRing uR)

private lemma certCubicT2D4_ord_P2 (F : Type*) [Field F] [CharZero F] (φ : ℚ →+* F)
    (hf : mapV 3 φ certCubicT2D4_V3 ≠ 0) :
    (2 : ℤ) ≤ divHom 3 (mapV 3 φ certCubicT2D4_V3) hf (ptPlace (P2_pt F)) := by
  rw [ptPlace_P2]
  refine divHom_ge_of_chartX hf (by rw [H_Z_apply_P2, ordAt_inf_affXK_P2]) ?_
  rw [mapV_comp_funcField, evalV_mapV_certCubicT2D4 _ _ _ _ (qfPoly_chartX F)]
  rcases local_approx_P2 F with ⟨ht1, hz1, hz0_1, hz_sub⟩
  let v : Place F := Place.inf .P2
  let ι := (placeValRing v).subtype
  let t : QfFuncField F := affYK F / affXK F - 1
  let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let yR : placeValRing v := ⟨affYK F / affXK F, mem_valRing_of_HasOrdGe (by
    have heq : affYK F / affXK F = 1 + t := by dsimp only [t]; ring
    rw [heq]; exact (HasOrdGe.one v).add (ht1.mono (by omega)))⟩
  let zR : placeValRing v := ⟨1 / affXK F, mem_valRing_of_HasOrdGe (hz1.mono (by omega))⟩
  let z0R : placeValRing v := ⟨-t - 2 * t ^ 2 - 7 * t ^ 3 - 33 * t ^ 4 - 168 * t ^ 5,
    mem_valRing_of_HasOrdGe (hz0_1.mono (by omega))⟩
  refine HasOrdGe_transfer_z (fun {R} _ a b c => certCubicT2D4 a b c) (fun f => map_certCubicT2D4 f)
    certCubicT2D4_sub_z (y := yR) (z := zR) (z0 := z0R) (hz_sub.mono (by omega)) ?_
  rcases (local_orders_divisor_certs tR).2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨q, hq⟩
  have hq_val := congrArg ι hq
  simp only [map_certCubicT2D4, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat] at hq_val
  let uR : placeValRing v := -1 + tR * q
  have hy : yR.val = 1 + t := by dsimp only [yR, t]; ring
  have hq' : certCubicT2D4 1 (1 + t) z0R.val = t ^ 2 * uR.val := by
    change certCubicT2D4 1 (1 + t) z0R.val = t ^ 2 * ι uR; dsimp only [uR]
    simp only [map_add, map_neg, map_mul, map_one]; exact hq_val
  rw [hy, hq']; exact (ht1.pow 2).mul_zero_right (HasOrdGe.of_valRing uR)

private lemma certCubicT2D4_ord_P4 (F : Type*) [Field F] [CharZero F] (φ : ℚ →+* F)
    (hf : mapV 3 φ certCubicT2D4_V3 ≠ 0) :
    (5 : ℤ) ≤ divHom 3 (mapV 3 φ certCubicT2D4_V3) hf (ptPlace (P4_pt F)) := by
  rcases local_approx_P4 F with ⟨hx0, ht1, hz1, hz0_1, hz_sub⟩
  have hH4 : H_Z F (ptPlace (P4_pt F)) = 0 := by
    have hQ4 : qfPoly (1 : F) 1 1 = 0 := by unfold qfPoly; ring
    rw [show P4_pt F = mkAffPt 1 1 hQ4 from rfl, ptPlace_mkAffPt]; exact H_Z_apply_fin _
  refine divHom_ge_of_chartX hf (by rw [hH4, neg_zero]; exact hx0) ?_
  rw [mapV_comp_funcField, evalV_mapV_certCubicT2D4 _ _ _ _ (qfPoly_chartX F)]
  let v := ptPlace (P4_pt F)
  let ι := (placeValRing v).subtype
  let t : QfFuncField F := affYK F / affXK F - 1
  let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  let yR : placeValRing v := ⟨affYK F / affXK F, mem_valRing_of_HasOrdGe (by
    have heq : affYK F / affXK F = 1 + t := by dsimp only [t]; ring
    rw [heq]; exact (HasOrdGe.one v).add (ht1.mono (by omega)))⟩
  let zR : placeValRing v := ⟨1 / affXK F, mem_valRing_of_HasOrdGe (by
    have heq : 1 / affXK F = 1 + (1 / affXK F - 1) := by ring
    rw [heq]; exact (HasOrdGe.one v).add (hz1.mono (by omega)))⟩
  let z0 : QfFuncField F := 1 + 2 * t + t ^ 2 + 2 * t ^ 4 + 5 * t ^ 5 + 16 * t ^ 6
  let z0R : placeValRing v := ⟨z0, mem_valRing_of_HasOrdGe (by
    have heq : z0 = 1 + (z0 - 1) := by ring
    rw [heq]; exact (HasOrdGe.one v).add (hz0_1.mono (by omega)))⟩
  refine HasOrdGe_transfer_z (fun {R} _ a b c => certCubicT2D4 a b c) (fun f => map_certCubicT2D4 f)
    certCubicT2D4_sub_z (y := yR) (z := zR) (z0 := z0R) (hz_sub.mono (by omega)) ?_
  rcases (local_orders_divisor_certs tR).2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨q, hq⟩
  have hq_val := congrArg ι hq
  simp only [map_certCubicT2D4, map_add, map_neg, map_mul, map_pow, map_one, map_ofNat] at hq_val
  let uR : placeValRing v := -8 + tR * q
  have hy : yR.val = 1 + t := by dsimp only [yR, t]; ring
  have hq' : certCubicT2D4 1 (1 + t) z0R.val = t ^ 5 * uR.val := by
    change certCubicT2D4 1 (1 + t) z0R.val = t ^ 5 * ι uR; dsimp only [uR]
    simp only [map_add, map_neg, map_mul, map_ofNat]; exact hq_val
  rw [hy, hq']; exact (ht1.pow 5).mul_zero_right (HasOrdGe.of_valRing uR)

private lemma certCubicT2D4_ord_P5 (F : Type*) [Field F] [CharZero F] (φ : ℚ →+* F)
    (hf : mapV 3 φ certCubicT2D4_V3 ≠ 0) :
    (2 : ℤ) ≤ divHom 3 (mapV 3 φ certCubicT2D4_V3) hf (ptPlace (P5_pt F)) := by
  rcases local_approx_P5 F with ⟨hx0, ht1, hz1, hz0_1, hz_sub⟩
  have hH5 : H_Z F (ptPlace (P5_pt F)) = 0 := by
    have hQ5 : qfPoly (1 : F) (-1) 1 = 0 := by unfold qfPoly; ring
    rw [show P5_pt F = mkAffPt 1 (-1) hQ5 from rfl, ptPlace_mkAffPt]; exact H_Z_apply_fin _
  refine divHom_ge_of_chartX hf (by rw [hH5, neg_zero]; exact hx0) ?_
  rw [mapV_comp_funcField, evalV_mapV_certCubicT2D4 _ _ _ _ (qfPoly_chartX F)]
  let v := ptPlace (P5_pt F)
  let ι := (placeValRing v).subtype
  let t : QfFuncField F := (affYK F / affXK F + 1) / 81
  let tR : placeValRing v := ⟨t, mem_valRing_of_HasOrdGe (ht1.mono (by omega))⟩
  have hy_eq : affYK F / affXK F = -1 + 81 * t := by
    dsimp only [t]; have h81 : (81 : QfFuncField F) ≠ 0 := by norm_num
    field_simp [h81]; ring
  let yR : placeValRing v := ⟨affYK F / affXK F, by
    rw [hy_eq]
    have hmem : (-1 + 81 * tR : placeValRing v).val = -1 + 81 * t := by
      change ι (-1 + 81 * tR) = -1 + 81 * t; simp only [map_add, map_neg, map_one, map_mul, map_ofNat]; rfl
    rw [← hmem]; exact (-1 + 81 * tR : placeValRing v).property⟩
  let zR : placeValRing v := ⟨1 / affXK F, mem_valRing_of_HasOrdGe (by
    have heq : 1 / affXK F = 1 + (1 / affXK F - 1) := by ring
    rw [heq]; exact (HasOrdGe.one v).add (hz1.mono (by omega)))⟩
  let z0 : QfFuncField F := 1 - 18 * t + 225 * t ^ 2
  let z0R : placeValRing v := ⟨z0, mem_valRing_of_HasOrdGe (by
    have heq : z0 = 1 + (z0 - 1) := by ring
    rw [heq]; exact (HasOrdGe.one v).add (hz0_1.mono (by omega)))⟩
  refine HasOrdGe_transfer_z (fun {R} _ a b c => certCubicT2D4 a b c) (fun f => map_certCubicT2D4 f)
    certCubicT2D4_sub_z (y := yR) (z := zR) (z0 := z0R) (hz_sub.mono (by omega)) ?_
  rcases (local_orders_divisor_certs tR).2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨q, hq⟩
  have hq_val := congrArg ι hq
  simp only [map_certCubicT2D4, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat] at hq_val
  let uR : placeValRing v := -5184 + tR * q
  have hq' : certCubicT2D4 1 (-1 + 81 * t) z0R.val = t ^ 2 * uR.val := by
    change certCubicT2D4 1 (-1 + 81 * t) z0R.val = t ^ 2 * ι uR; dsimp only [uR]
    simp only [map_add, map_neg, map_mul, map_ofNat]; exact hq_val
  rw [show yR.val = -1 + 81 * t from hy_eq, hq']
  exact (ht1.pow 2).mul_zero_right (HasOrdGe.of_valRing uR)

/-- Exact divisor `div(certConicT2D1) = T₂(P₁) + 2 P₁ + 2 P₂ + P₄` over `ℚ`! -/
theorem divHom_certConicT2D1 :
    divHom 2 certConicT2D1_V2 certConicT2D1_ne_zero =
      T2Place (ptPlace (P1_pt ℚ)) +
      (2 : ℤ) • Finsupp.single (ptPlace (P1_pt ℚ)) 1 +
      (2 : ℤ) • Finsupp.single (ptPlace (P2_pt ℚ)) 1 +
      Finsupp.single (ptPlace (P4_pt ℚ)) 1 := by
  let L := AlgebraicClosure ℚ
  let φ : ℚ →+* L := algebraMap ℚ L
  apply mapDiv_injective φ
  rw [mapDiv_divHom, map_add, map_add, map_add, map_zsmul, map_zsmul,
    ← T2Div_single_one, mapDiv_T2Div]
  simp only [mapDiv_ptPlace, mapPt_P1, mapPt_P2, mapPt_P4, T2Div_single_one]
  set fL := mapV 2 φ certConicT2D1_V2
  have hfL : fL ≠ 0 := fun h0 => certConicT2D1_ne_zero (by
    ext m; exact φ.injective (by simpa [fL, mapV] using congrFun h0 m))
  obtain ⟨z, hV1', hV2', hV3', hfac⟩ := exists_roots_cubic (L := L)
    (d := (16 : L)) (e1 := 48) (e2 := 64) (e3 := 24) (by norm_num)
  have hden : t2Den (0 : L) 1 0 = 16 := by simp [t2Den]
  have he1 : t2E1z (0 : L) 1 0 = 48 := by simp [t2E1z]
  have he2 : t2E2z (0 : L) 1 0 = 64 := by simp [t2E2z]
  have he3 : t2E3z (0 : L) 1 0 = 24 := by simp [t2E3z]
  have hp3 : t2P3 (0 : L) 1 0 = -162 := by simp [t2P3]
  have hcub_z : ∀ k : Fin 3, 2 * z k ^ 3 - 6 * z k ^ 2 + 8 * z k - 3 = 0 := fun k => by
    have h := hfac (z k)
    have h0 : (16 : L) * (z k - z 0) * (z k - z 1) * (z k - z 2) = 0 := by fin_cases k <;> dsimp <;> ring
    rw [h0] at h; linear_combination (1 / 8 : L) * h
  have hz_ne : ∀ k : Fin 3, z k ≠ 0 := fun k h0 => by
    have h := hcub_z k; rw [h0] at h; norm_num at h
  have hz_ne1 : ∀ k : Fin 3, z k ≠ 1 := fun k h1 => by
    have h := hcub_z k; rw [h1] at h; norm_num at h
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hderiv0 : 6 * z i ^ 2 - 12 * z i + 8 = 0 := by
      have hderiv : ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m →
          48 * z k ^ 2 - 96 * z k + 64 = 16 * ((z k - z l) * (z k - z m)) := by
        intro k l m hkl hkm hlm
        have hperm : z k + z l + z m = z 0 + z 1 + z 2 ∧
            z k * z l + z k * z m + z l * z m = z 0 * z 1 + z 0 * z 2 + z 1 * z 2 := by
          fin_cases k <;> fin_cases l <;> fin_cases m <;> simp_all <;> constructor <;> ring
        linear_combination 2 * z k * hV1' - hV2' + 32 * z k * hperm.1 - 16 * hperm.2
      have hex_m : ∃ m : Fin 3, m ≠ i ∧ m ≠ j := by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hne | exact ⟨0, by decide, by decide⟩ |
            exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
      rcases hex_m with ⟨m, hmi, hmj⟩
      have hd := hderiv i j m hne hmi.symm hmj.symm
      rw [← hij, sub_self, zero_mul, mul_zero] at hd; linear_combination (1 / 8 : L) * hd
    have hbez : (-36 * z i + 63) * (2 * z i ^ 3 - 6 * z i ^ 2 + 8 * z i - 3) +
        (12 * z i ^ 2 - 33 * z i + 29) * (6 * z i ^ 2 - 12 * z i + 8) = (43 : L) := by ring
    rw [hcub_z i, hderiv0] at hbez; norm_num at hbez
  let y : Fin 3 → L := fun k => z k ^ 2 - z k + 1
  have hY : ∀ k : Fin 3, t2YRel (0 : L) 1 0 (y k) (z k) = 0 := fun k => by
    rw [(t2_at_P1 (y k) (z k)).2]; dsimp only [y]; ring
  have hT2 := (T2Place_and_normRes_of_simple_roots (x0 := (0 : L)) (y0 := 1) (z0 := 0)
    (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring) (by rw [hden]; norm_num) (by rw [hp3]; norm_num)
    z y hz_ne hz_inj (by rw [hden, he1]; exact hV1') (by rw [hden, he2]; exact hV2')
    (by rw [hden, he3]; exact hV3') hY).1
  set Q : Fin 3 → QfPoint L := fun k => mkAffPt (z k)⁻¹ (y k / z k) _
  have hP1_eq : mkPt (0 : L) 1 0 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring) = P1_pt L := rfl
  rw [hP1_eq] at hT2
  rw [hT2]
  have hQ_inj : Function.Injective (fun k => ptPlace (Q k)) := fun i j hij => by
    rcases mkPt_eq_iff.mp (ptPlace_injective L hij) with ⟨t, _, h1, _, h3⟩
    have ht1 : t = 1 := by linear_combination -h3
    rw [ht1, one_mul] at h1; exact hz_inj (inv_injective h1)
  have hQ_ne_P1 : ∀ k, ptPlace (Q k) ≠ ptPlace (P1_pt L) := fun k h => by
    rw [ptPlace_P1] at h; exact absurd h (by simp [Q, ptPlace_mkAffPt])
  have hQ_ne_P2 : ∀ k, ptPlace (Q k) ≠ ptPlace (P2_pt L) := fun k h => by
    rw [ptPlace_P2] at h; exact absurd h (by simp [Q, ptPlace_mkAffPt])
  have hQ_ne_P4 : ∀ k, ptPlace (Q k) ≠ ptPlace (P4_pt L) := fun k h => by
    rcases mkPt_eq_iff.mp (ptPlace_injective L h) with ⟨t, _, h1, _, h3⟩
    have ht1 : t = 1 := by linear_combination -h3
    rw [ht1, mul_one] at h1; exact hz_ne1 k (inv_eq_one.mp h1)
  have hP1_P2 : ptPlace (P1_pt L) ≠ ptPlace (P2_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, ht, h1, _, _⟩ => ht (by linear_combination -h1)
  have hP1_P4 : ptPlace (P1_pt L) ≠ ptPlace (P4_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linear_combination -h3)
  have hP2_P4 : ptPlace (P2_pt L) ≠ ptPlace (P4_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linear_combination -h3)
  have hdiv_Q : ∀ k : Fin 3, 0 < divHom 2 fL hfL (ptPlace (Q k)) := fun k => by
    dsimp only [Q, mkAffPt]
    rw [divHom_ptPlace_pos_iff, evalV_mapV_certConicT2D1 φ _ _ _ (by
      have h1 : qfPoly 1 (y k) (z k) = 0 := t2_incidence_proj (by unfold qfPoly; ring)
        (by rw [(t2_at_P1 (y k) (z k)).1, hcub_z k, mul_zero]) (hY k) (by rw [hden]; norm_num) (by rw [hp3]; norm_num)
      have h2 := qfPoly_homog (z k)⁻¹ 1 (y k) (z k)
      rw [h1, mul_zero, mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (hz_ne k)] at h2; exact h2)]
    have hhom : certConicT2D1 (z k)⁻¹ (y k / z k) 1 = (z k)⁻¹ ^ 2 * certConicT2D1 1 (y k) (z k) := by
      unfold certConicT2D1; field_simp [hz_ne k]
    rw [hhom, (cert_vanishes_on_T2_orbits (z k)).1, mul_zero]
  have hdiv_P1 : (2 : ℤ) ≤ divHom 2 fL hfL (ptPlace (P1_pt L)) := certConicT2D1_ord_P1 L φ hfL
  have hdiv_P2 : (2 : ℤ) ≤ divHom 2 fL hfL (ptPlace (P2_pt L)) := certConicT2D1_ord_P2 L φ hfL
  have hdiv_P4 : 0 < divHom 2 fL hfL (ptPlace (P4_pt L)) := by
    rw [P4_pt, divHom_ptPlace_pos_iff, evalV_mapV_certConicT2D1 φ _ _ _ (by unfold qfPoly; ring)]
    unfold certConicT2D1; ring
  refine divHom_eq_of_le_and_deg hfL (fun v => ?_) ?_
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Finsupp.single_apply]
    by_cases hv0 : ptPlace (Q 0) = v
    · subst hv0
      simp [show ptPlace (Q 1) ≠ ptPlace (Q 0) from fun h => by have := hQ_inj h; omega,
        show ptPlace (Q 2) ≠ ptPlace (Q 0) from fun h => by have := hQ_inj h; omega,
        (hQ_ne_P1 0).symm, (hQ_ne_P2 0).symm, (hQ_ne_P4 0).symm]
      have := hdiv_Q 0; omega
    · by_cases hv1 : ptPlace (Q 1) = v
      · subst hv1
        simp [hv0, show ptPlace (Q 2) ≠ ptPlace (Q 1) from fun h => by have := hQ_inj h; omega,
          (hQ_ne_P1 1).symm, (hQ_ne_P2 1).symm, (hQ_ne_P4 1).symm]
        have := hdiv_Q 1; omega
      · by_cases hv2 : ptPlace (Q 2) = v
        · subst hv2
          simp [hv0, hv1, (hQ_ne_P1 2).symm, (hQ_ne_P2 2).symm, (hQ_ne_P4 2).symm]
          have := hdiv_Q 2; omega
        · by_cases hp1 : ptPlace (P1_pt L) = v
          · subst hp1; simp [hv0, hv1, hv2, hP1_P2.symm, hP1_P4.symm]; omega
          · by_cases hp2 : ptPlace (P2_pt L) = v
            · subst hp2; simp [hv0, hv1, hv2, hp1, hP2_P4.symm]; omega
            · by_cases hp4 : ptPlace (P4_pt L) = v
              · subst hp4; simp [hv0, hv1, hv2, hp1, hp2]; omega
              · simp [hv0, hv1, hv2, hp1, hp2, hp4]; exact divHom_nonneg 2 _ _ v
  · simp [map_sum, degDiv_single, placeDeg_ptPlace]

/-- Exact divisor `div(certCubicT2D2) = T₂(P₂) + 2 P₂ + 6 P₄ + P₅` over `ℚ`! -/
theorem divHom_certCubicT2D2 :
    divHom 3 certCubicT2D2_V3 certCubicT2D2_ne_zero =
      T2Place (ptPlace (P2_pt ℚ)) +
      (2 : ℤ) • Finsupp.single (ptPlace (P2_pt ℚ)) 1 +
      (6 : ℤ) • Finsupp.single (ptPlace (P4_pt ℚ)) 1 +
      Finsupp.single (ptPlace (P5_pt ℚ)) 1 := by
  let L := AlgebraicClosure ℚ
  let φ : ℚ →+* L := algebraMap ℚ L
  apply mapDiv_injective φ
  rw [mapDiv_divHom, map_add, map_add, map_add, map_zsmul, map_zsmul,
    ← T2Div_single_one, mapDiv_T2Div]
  simp only [mapDiv_ptPlace, mapPt_P2, mapPt_P4, mapPt_P5, T2Div_single_one]
  set fL := mapV 3 φ certCubicT2D2_V3
  have hfL : fL ≠ 0 := fun h0 => certCubicT2D2_ne_zero (by
    ext m; exact φ.injective (by simpa [fL, mapV] using congrFun h0 m))
  obtain ⟨r1, r2, hr_sum, hr_prod, hr_fac⟩ := exists_roots_quadratic (L := L)
    (a := (3 : L)) (b := -6) (c := 2) (by norm_num)
  let z : Fin 3 → L := ![2 / 5, r1, r2]
  have hden : t2Den (1 : L) 1 0 = 105 := by simp [t2Den]; norm_num
  have he1 : t2E1z (1 : L) 1 0 = 252 := by simp [t2E1z]; norm_num
  have he2 : t2E2z (1 : L) 1 0 = 154 := by simp [t2E2z]; norm_num
  have he3 : t2E3z (1 : L) 1 0 = 28 := by simp [t2E3z]; norm_num
  have hp3 : t2P3 (1 : L) 1 0 = -149 := by simp [t2P3]; norm_num
  have hr_sum' : r1 + r2 = 2 := by rw [hr_sum]; norm_num
  have hr_prod' : r1 * r2 = 2 / 3 := hr_prod
  have hquad_r1 : 3 * r1 ^ 2 - 6 * r1 + 2 = 0 := by
    have := hr_fac r1; simp only [sub_self, mul_zero, zero_mul] at this; linear_combination this
  have hquad_r2 : 3 * r2 ^ 2 - 6 * r2 + 2 = 0 := by
    have := hr_fac r2; simp only [sub_self, mul_zero] at this; linear_combination this
  have hz_ne : ∀ k : Fin 3, z k ≠ 0 := fun k h0 => by
    fin_cases k
    · dsimp [z] at h0; norm_num at h0
    · dsimp [z] at h0; rw [h0] at hquad_r1; norm_num at hquad_r1
    · dsimp [z] at h0; rw [h0] at hquad_r2; norm_num at hquad_r2
  have hz_ne1 : ∀ k : Fin 3, z k ≠ 1 := fun k h1 => by
    fin_cases k
    · dsimp [z] at h1; norm_num at h1
    · dsimp [z] at h1; rw [h1] at hquad_r1; norm_num at hquad_r1
    · dsimp [z] at h1; rw [h1] at hquad_r2; norm_num at hquad_r2
  have hr1_ne_r2 : r1 ≠ r2 := fun h => by
    have hdisc : (r1 - r2) ^ 2 = (r1 + r2) ^ 2 - 4 * (r1 * r2) := by ring
    rw [hr_sum', hr_prod', h, sub_self] at hdisc; norm_num at hdisc
  have hr1_ne_0 : (2 / 5 : L) ≠ r1 := fun h => by rw [← h] at hquad_r1; norm_num at hquad_r1
  have hr2_ne_0 : (2 / 5 : L) ≠ r2 := fun h => by rw [← h] at hquad_r2; norm_num at hquad_r2
  have hz_inj : Function.Injective z := fun i j hij => by
    fin_cases i <;> fin_cases j <;> dsimp [z] at hij <;>
      first | rfl | exact absurd hij hr1_ne_0 | exact absurd hij.symm hr1_ne_0 |
        exact absurd hij hr2_ne_0 | exact absurd hij.symm hr2_ne_0 |
        exact absurd hij hr1_ne_r2 | exact absurd hij.symm hr1_ne_r2
  let y : Fin 3 → L := fun k => 20 * z k ^ 2 - 39 * z k + 13
  have hY : ∀ k : Fin 3, t2YRel (1 : L) 1 0 (y k) (z k) = 0 := fun k => by
    rw [(t2_at_P2 (y k) (z k)).2]; dsimp only [y]; ring
  have hV1 : t2Den (1 : L) 1 0 * (z 0 + z 1 + z 2) = t2E1z (1 : L) 1 0 := by
    rw [hden, he1]; dsimp [z]; linear_combination 105 * hr_sum'
  have hV2 : t2Den (1 : L) 1 0 * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) = t2E2z (1 : L) 1 0 := by
    rw [hden, he2]; dsimp [z]; linear_combination 42 * hr_sum' + 105 * hr_prod'
  have hV3 : t2Den (1 : L) 1 0 * (z 0 * z 1 * z 2) = t2E3z (1 : L) 1 0 := by
    rw [hden, he3]; dsimp [z]; linear_combination 42 * hr_prod'
  have hT2 := (T2Place_and_normRes_of_simple_roots (x0 := (1 : L)) (y0 := 1) (z0 := 0)
    (Or.inl one_ne_zero) (by unfold qfPoly; ring) (by rw [hden]; norm_num) (by rw [hp3]; norm_num)
    z y hz_ne hz_inj hV1 hV2 hV3 hY).1
  set Q : Fin 3 → QfPoint L := fun k => mkAffPt (z k)⁻¹ (y k / z k) _
  have hP2_eq : mkPt (1 : L) 1 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) = P2_pt L := rfl
  rw [hP2_eq] at hT2
  rw [hT2]
  have hQ_inj : Function.Injective (fun k => ptPlace (Q k)) := fun i j hij => by
    rcases mkPt_eq_iff.mp (ptPlace_injective L hij) with ⟨t, _, h1, _, h3⟩
    have ht1 : t = 1 := by linear_combination -h3
    rw [ht1, one_mul] at h1; exact hz_inj (inv_injective h1)
  have hQ_ne_P2 : ∀ k, ptPlace (Q k) ≠ ptPlace (P2_pt L) := fun k h => by
    rw [ptPlace_P2] at h; exact absurd h (by simp [Q, ptPlace_mkAffPt])
  have hQ_ne_P4 : ∀ k, ptPlace (Q k) ≠ ptPlace (P4_pt L) := fun k h => by
    rcases mkPt_eq_iff.mp (ptPlace_injective L h) with ⟨t, _, h1, _, h3⟩
    have ht1 : t = 1 := by linear_combination -h3
    rw [ht1, mul_one] at h1; exact hz_ne1 k (inv_eq_one.mp h1)
  have hQ_ne_P5 : ∀ k, ptPlace (Q k) ≠ ptPlace (P5_pt L) := fun k h => by
    rcases mkPt_eq_iff.mp (ptPlace_injective L h) with ⟨t, _, h1, _, h3⟩
    have ht1 : t = 1 := by linear_combination -h3
    rw [ht1, mul_one] at h1; exact hz_ne1 k (inv_eq_one.mp h1)
  have hP2_P4 : ptPlace (P2_pt L) ≠ ptPlace (P4_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linear_combination -h3)
  have hP2_P5 : ptPlace (P2_pt L) ≠ ptPlace (P5_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linear_combination -h3)
  have hP4_P5 : ptPlace (P4_pt L) ≠ ptPlace (P5_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, _, h1, h2, _⟩ => by
      have : (2 : L) = 0 := by linear_combination h1 + h2
      norm_num at this
  have hdiv_Q : ∀ k : Fin 3, 0 < divHom 3 fL hfL (ptPlace (Q k)) := fun k => by
    dsimp only [Q, mkAffPt]
    rw [divHom_ptPlace_pos_iff, evalV_mapV_certCubicT2D2 φ _ _ _ (by
      have h1 : qfPoly 1 (y k) (z k) = 0 := t2_incidence_proj (by unfold qfPoly; ring)
        (by rw [(t2_at_P2 (y k) (z k)).1]; fin_cases k <;> dsimp [z]
            · ring
            · rw [hquad_r1, mul_zero]
            · rw [hquad_r2, mul_zero])
        (hY k) (by rw [hden]; norm_num) (by rw [hp3]; norm_num)
      have h2 := qfPoly_homog (z k)⁻¹ 1 (y k) (z k)
      rw [h1, mul_zero, mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (hz_ne k)] at h2; exact h2)]
    have hhom : certCubicT2D2 (z k)⁻¹ (y k / z k) 1 = (z k)⁻¹ ^ 3 * certCubicT2D2 1 (y k) (z k) := by
      unfold certCubicT2D2; field_simp [hz_ne k]
    rw [hhom, (cert_vanishes_on_T2_orbits (z k)).2.1]
    fin_cases k <;> dsimp [z]
    · ring
    · rw [hquad_r1]; ring
    · rw [hquad_r2]; ring
  have hdiv_P2 : (2 : ℤ) ≤ divHom 3 fL hfL (ptPlace (P2_pt L)) := certCubicT2D2_ord_P2 L φ hfL
  have hdiv_P4 : (6 : ℤ) ≤ divHom 3 fL hfL (ptPlace (P4_pt L)) := certCubicT2D2_ord_P4 L φ hfL
  have hdiv_P5 : 0 < divHom 3 fL hfL (ptPlace (P5_pt L)) := by
    rw [P5_pt, divHom_ptPlace_pos_iff, evalV_mapV_certCubicT2D2 φ _ _ _ (by unfold qfPoly; ring)]
    unfold certCubicT2D2; ring
  refine divHom_eq_of_le_and_deg hfL (fun v => ?_) ?_
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Finsupp.single_apply]
    by_cases hv0 : ptPlace (Q 0) = v
    · subst hv0
      simp [show ptPlace (Q 1) ≠ ptPlace (Q 0) from fun h => by have := hQ_inj h; omega,
        show ptPlace (Q 2) ≠ ptPlace (Q 0) from fun h => by have := hQ_inj h; omega,
        (hQ_ne_P2 0).symm, (hQ_ne_P4 0).symm, (hQ_ne_P5 0).symm]
      have := hdiv_Q 0; omega
    · by_cases hv1 : ptPlace (Q 1) = v
      · subst hv1
        simp [hv0, show ptPlace (Q 2) ≠ ptPlace (Q 1) from fun h => by have := hQ_inj h; omega,
          (hQ_ne_P2 1).symm, (hQ_ne_P4 1).symm, (hQ_ne_P5 1).symm]
        have := hdiv_Q 1; omega
      · by_cases hv2 : ptPlace (Q 2) = v
        · subst hv2
          simp [hv0, hv1, (hQ_ne_P2 2).symm, (hQ_ne_P4 2).symm, (hQ_ne_P5 2).symm]
          have := hdiv_Q 2; omega
        · by_cases hp2 : ptPlace (P2_pt L) = v
          · subst hp2; simp [hv0, hv1, hv2, hP2_P4.symm, hP2_P5.symm]; omega
          · by_cases hp4 : ptPlace (P4_pt L) = v
            · subst hp4; simp [hv0, hv1, hv2, hp2, hP4_P5.symm]; omega
            · by_cases hp5 : ptPlace (P5_pt L) = v
              · subst hp5; simp [hv0, hv1, hv2, hp2, hp4]; omega
              · simp [hv0, hv1, hv2, hp2, hp4, hp5]; exact divHom_nonneg 3 _ _ v
  · simp [map_sum, degDiv_single, placeDeg_ptPlace]

/-- Exact divisor `div(certCubicT2D4) = T₂(P₄) + P₁ + 2 P₂ + 5 P₄ + P₅` over `ℚ`! -/
theorem divHom_certCubicT2D4 :
    divHom 3 certCubicT2D4_V3 certCubicT2D4_ne_zero =
      T2Place (ptPlace (P4_pt ℚ)) +
      Finsupp.single (ptPlace (P1_pt ℚ)) 1 +
      (2 : ℤ) • Finsupp.single (ptPlace (P2_pt ℚ)) 1 +
      (5 : ℤ) • Finsupp.single (ptPlace (P4_pt ℚ)) 1 +
      Finsupp.single (ptPlace (P5_pt ℚ)) 1 := by
  let L := AlgebraicClosure ℚ
  let φ : ℚ →+* L := algebraMap ℚ L
  apply mapDiv_injective φ
  rw [mapDiv_divHom, map_add, map_add, map_add, map_add, map_zsmul, map_zsmul,
    ← T2Div_single_one, mapDiv_T2Div]
  simp only [mapDiv_ptPlace, mapPt_P1, mapPt_P2, mapPt_P4, mapPt_P5, T2Div_single_one]
  set fL := mapV 3 φ certCubicT2D4_V3
  have hfL : fL ≠ 0 := fun h0 => certCubicT2D4_ne_zero (by
    ext m; exact φ.injective (by simpa [fL, mapV] using congrFun h0 m))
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
  have hT2 := (T2Place_and_normRes_of_simple_roots (x0 := (1 : L)) (y0 := 1) (z0 := 1)
    (Or.inl one_ne_zero) (by unfold qfPoly; ring) (by rw [hden]; norm_num) (by rw [hp3]; norm_num)
    z y hz_ne hz_inj hV1 hV2 hV3 hY).1
  set Q : Fin 3 → QfPoint L := fun k => mkAffPt (z k)⁻¹ (y k / z k) _
  have hP4_eq : mkPt (1 : L) 1 1 (Or.inl one_ne_zero) (by unfold qfPoly; ring) = P4_pt L := rfl
  rw [hP4_eq] at hT2
  rw [hT2]
  have hQ0_P5 : Q 0 = P5_pt L := mkPt_eq_iff.mpr ⟨1, one_ne_zero, by dsimp [Q, z]; norm_num,
    by dsimp [Q, y, z]; norm_num, by simp⟩
  have hQ_inj : Function.Injective (fun k => ptPlace (Q k)) := fun i j hij => by
    rcases mkPt_eq_iff.mp (ptPlace_injective L hij) with ⟨t, _, h1, _, h3⟩
    have ht1 : t = 1 := by linear_combination -h3
    rw [ht1, one_mul] at h1; exact hz_inj (inv_injective h1)
  have hQ_ne_P1 : ∀ k, ptPlace (Q k) ≠ ptPlace (P1_pt L) := fun k h => by
    rw [ptPlace_P1] at h; exact absurd h (by simp [Q, ptPlace_mkAffPt])
  have hQ_ne_P2 : ∀ k, ptPlace (Q k) ≠ ptPlace (P2_pt L) := fun k h => by
    rw [ptPlace_P2] at h; exact absurd h (by simp [Q, ptPlace_mkAffPt])
  have hQ12_ne_P4 : ∀ k : Fin 3, k ≠ 0 → ptPlace (Q k) ≠ ptPlace (P4_pt L) := fun k hk h => by
    rcases mkPt_eq_iff.mp (ptPlace_injective L h) with ⟨t, _, h1, _, h3⟩
    have ht1 : t = 1 := by linear_combination -h3
    rw [ht1, mul_one] at h1
    have hzk : z k = 1 := inv_eq_one.mp h1
    fin_cases k
    · exact absurd rfl hk
    · exact hr1_ne_1 hzk.symm
    · exact hr2_ne_1 hzk.symm
  have hQ12_ne_P5 : ∀ k : Fin 3, k ≠ 0 → ptPlace (Q k) ≠ ptPlace (P5_pt L) := fun k hk h => by
    rw [← hQ0_P5] at h; exact hk (hQ_inj h)
  have hP1_P2 : ptPlace (P1_pt L) ≠ ptPlace (P2_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, ht, h1, _, _⟩ => ht (by linear_combination -h1)
  have hP1_P4 : ptPlace (P1_pt L) ≠ ptPlace (P4_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linear_combination -h3)
  have hP1_P5 : ptPlace (P1_pt L) ≠ ptPlace (P5_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linear_combination -h3)
  have hP2_P4 : ptPlace (P2_pt L) ≠ ptPlace (P4_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linear_combination -h3)
  have hP2_P5 : ptPlace (P2_pt L) ≠ ptPlace (P5_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, ht, _, _, h3⟩ => ht (by linear_combination -h3)
  have hP4_P5 : ptPlace (P4_pt L) ≠ ptPlace (P5_pt L) :=
    ptPlace_ne_of_coords fun ⟨t, _, h1, h2, _⟩ => by
      have : (2 : L) = 0 := by linear_combination h1 + h2
      norm_num at this
  have hdiv_Q : ∀ k : Fin 3, 0 < divHom 3 fL hfL (ptPlace (Q k)) := fun k => by
    dsimp only [Q, mkAffPt]
    rw [divHom_ptPlace_pos_iff, evalV_mapV_certCubicT2D4 φ _ _ _ (by
      have h1 : qfPoly 1 (y k) (z k) = 0 := t2_incidence_proj (by unfold qfPoly; ring)
        (by rw [(t2_at_P4 (y k) (z k)).1]; fin_cases k <;> dsimp [z]
            · ring
            · rw [hquad_r1, mul_zero]
            · rw [hquad_r2, mul_zero])
        (hY k) (by rw [hden]; norm_num) (by rw [hp3]; norm_num)
      have h2 := qfPoly_homog (z k)⁻¹ 1 (y k) (z k)
      rw [h1, mul_zero, mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (hz_ne k)] at h2; exact h2)]
    have hhom : certCubicT2D4 (z k)⁻¹ (y k / z k) 1 =
        (4 * z k)⁻¹ ^ 3 * certCubicT2D4 4 (3 * z k ^ 2 - 12 * z k + 5) (4 * z k) := by
      dsimp only [y]; unfold certCubicT2D4; field_simp [hz_ne k]
    rw [hhom, (cert_vanishes_on_T2_orbits (z k)).2.2]
    fin_cases k <;> dsimp [z]
    · ring
    · rw [hquad_r1]; ring
    · rw [hquad_r2]; ring
  have hdiv_P1 : 0 < divHom 3 fL hfL (ptPlace (P1_pt L)) := by
    rw [P1_pt, divHom_ptPlace_pos_iff, evalV_mapV_certCubicT2D4 φ _ _ _ (by unfold qfPoly; ring)]
    unfold certCubicT2D4; ring
  have hdiv_P2 : (2 : ℤ) ≤ divHom 3 fL hfL (ptPlace (P2_pt L)) := certCubicT2D4_ord_P2 L φ hfL
  have hdiv_P4 : (5 : ℤ) ≤ divHom 3 fL hfL (ptPlace (P4_pt L)) := certCubicT2D4_ord_P4 L φ hfL
  have hdiv_P5 : (2 : ℤ) ≤ divHom 3 fL hfL (ptPlace (P5_pt L)) := certCubicT2D4_ord_P5 L φ hfL
  refine divHom_eq_of_le_and_deg hfL (fun v => ?_) ?_
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Finsupp.single_apply, hQ0_P5]
    by_cases hv1 : ptPlace (Q 1) = v
    · subst hv1
      simp [show ptPlace (Q 2) ≠ ptPlace (Q 1) from fun h => by have := hQ_inj h; omega,
        (hQ_ne_P1 1).symm, (hQ_ne_P2 1).symm, (hQ12_ne_P4 1 (by decide)).symm,
        (hQ12_ne_P5 1 (by decide)).symm]
      have := hdiv_Q 1; omega
    · by_cases hv2 : ptPlace (Q 2) = v
      · subst hv2
        simp [hv1, (hQ_ne_P1 2).symm, (hQ_ne_P2 2).symm, (hQ12_ne_P4 2 (by decide)).symm,
          (hQ12_ne_P5 2 (by decide)).symm]
        have := hdiv_Q 2; omega
      · by_cases hp1 : ptPlace (P1_pt L) = v
        · subst hp1; simp [hv1, hv2, hP1_P2.symm, hP1_P4.symm, hP1_P5.symm]; omega
        · by_cases hp2 : ptPlace (P2_pt L) = v
          · subst hp2; simp [hv1, hv2, hp1, hP2_P4.symm, hP2_P5.symm]; omega
          · by_cases hp4 : ptPlace (P4_pt L) = v
            · subst hp4; simp [hv1, hv2, hp1, hp2, hP4_P5.symm]; omega
            · by_cases hp5 : ptPlace (P5_pt L) = v
              · subst hp5; simp [hv1, hv2, hp1, hp2, hp4]; omega
              · simp [hv1, hv2, hp1, hp2, hp4, hp5]; exact divHom_nonneg 3 _ _ v
  · simp [map_sum, degDiv_single, placeDeg_ptPlace]

/-! ### Exact Action of `T2Endo` on `D₁, D₂, D₄, D₆` in `Pic0 ℚ` -/

theorem T2Endo_D1 : T2Endo (D1_pic0 ℚ) = -D4_pic0 ℚ := by
  have hZ2 : divHom 2 (mulV 1 1 certLineZ_V1 certLineZ_V1) (mulV_ne_zero certLineZ_ne_zero certLineZ_ne_zero) =
      (2 : ℤ) • H_Z ℚ := by
    rw [divHom_mulV 1 1 _ _ certLineZ_ne_zero certLineZ_ne_zero, divHom_certLineZ, two_zsmul]
  have hrel := divHom_sub_mem_Prin 2 certConicT2D1_V2 (mulV 1 1 certLineZ_V1 certLineZ_V1)
    certConicT2D1_ne_zero (mulV_ne_zero certLineZ_ne_zero certLineZ_ne_zero)
  have hdiv : divHom 2 certConicT2D1_V2 certConicT2D1_ne_zero -
      divHom 2 (mulV 1 1 certLineZ_V1 certLineZ_V1) (mulV_ne_zero certLineZ_ne_zero certLineZ_ne_zero) =
      T2Div (Finsupp.single (ptPlace (P1_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (Finsupp.single (ptPlace (P4_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) := by
    rw [divHom_certConicT2D1, hZ2, map_sub, T2Div_single_one, T2Div_single_one, T2Place_P0 ℚ]
    simp only [H_Z, ptPlace_P1, ptPlace_P2]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hsum : T2Endo (D1_pic0 ℚ) + D4_pic0 ℚ = 0 := by
    rw [← hrel]
    simp only [D1_pic0, D4_pic0, jEmb, T2Endo_mkPic0, ← mkPic0_add']
    exact mkPic0_eq_of_eq _ _ hdiv.symm
  exact eq_neg_of_add_eq_zero_left hsum

theorem T2Endo_D2 : T2Endo (D2_pic0 ℚ) = D1_pic0 ℚ - D2_pic0 ℚ - (2 : ℤ) • D4_pic0 ℚ := by
  let Z3 := mulV 2 1 (mulV 1 1 certLineZ_V1 certLineZ_V1) certLineZ_V1
  have hZ3_ne : Z3 ≠ 0 := mulV_ne_zero (mulV_ne_zero certLineZ_ne_zero certLineZ_ne_zero) certLineZ_ne_zero
  have hZ3 : divHom 3 Z3 hZ3_ne = (3 : ℤ) • H_Z ℚ := by
    change divHom (2 + 1) (mulV 2 1 (mulV 1 1 certLineZ_V1 certLineZ_V1) certLineZ_V1) hZ3_ne = _
    rw [divHom_mulV 2 1 _ _ (mulV_ne_zero certLineZ_ne_zero certLineZ_ne_zero) certLineZ_ne_zero,
      divHom_mulV 1 1 _ _ certLineZ_ne_zero certLineZ_ne_zero, divHom_certLineZ]
    ext v; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  have hrel := divHom_sub_mem_Prin 3 certCubicT2D2_V3 Z3 certCubicT2D2_ne_zero hZ3_ne
  have hdiv : divHom 3 certCubicT2D2_V3 certCubicT2D2_ne_zero - divHom 3 Z3 hZ3_ne =
      T2Div (Finsupp.single (ptPlace (P2_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) -
      (3 : ℤ) • (Finsupp.single (ptPlace (P1_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) -
      (Finsupp.single (ptPlace (P2_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (6 : ℤ) • (Finsupp.single (ptPlace (P4_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (Finsupp.single (ptPlace (P5_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) := by
    rw [divHom_certCubicT2D2, hZ3, map_sub, T2Div_single_one, T2Div_single_one, T2Place_P0 ℚ]
    simp only [H_Z, ptPlace_P1, ptPlace_P2]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hsum : T2Endo (D2_pic0 ℚ) - (3 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ +
      (6 : ℤ) • D4_pic0 ℚ + D5_pic0 ℚ = 0 := by
    rw [← hrel]
    simp only [D1_pic0, D2_pic0, D4_pic0, D5_pic0, jEmb, T2Endo_mkPic0,
      ← mkPic0_zsmul, ← mkPic0_add', ← mkPic0_sub']
    exact mkPic0_eq_of_eq _ _ hdiv.symm
  rw [D5_pic0_eq] at hsum
  calc T2Endo (D2_pic0 ℚ) =
        (T2Endo (D2_pic0 ℚ) - (3 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ + (6 : ℤ) • D4_pic0 ℚ +
          ((2 : ℤ) • D1_pic0 ℚ + (2 : ℤ) • D2_pic0 ℚ - (4 : ℤ) • D4_pic0 ℚ)) +
        (D1_pic0 ℚ - D2_pic0 ℚ - (2 : ℤ) • D4_pic0 ℚ) := by abel
    _ = D1_pic0 ℚ - D2_pic0 ℚ - (2 : ℤ) • D4_pic0 ℚ := by rw [hsum, zero_add]

theorem T2Endo_D4 : T2Endo (D4_pic0 ℚ) = -D2_pic0 ℚ - D4_pic0 ℚ := by
  let Z3 := mulV 2 1 (mulV 1 1 certLineZ_V1 certLineZ_V1) certLineZ_V1
  have hZ3_ne : Z3 ≠ 0 := mulV_ne_zero (mulV_ne_zero certLineZ_ne_zero certLineZ_ne_zero) certLineZ_ne_zero
  have hZ3 : divHom 3 Z3 hZ3_ne = (3 : ℤ) • H_Z ℚ := by
    change divHom (2 + 1) (mulV 2 1 (mulV 1 1 certLineZ_V1 certLineZ_V1) certLineZ_V1) hZ3_ne = _
    rw [divHom_mulV 2 1 _ _ (mulV_ne_zero certLineZ_ne_zero certLineZ_ne_zero) certLineZ_ne_zero,
      divHom_mulV 1 1 _ _ certLineZ_ne_zero certLineZ_ne_zero, divHom_certLineZ]
    ext v; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  have hrel := divHom_sub_mem_Prin 3 certCubicT2D4_V3 Z3 certCubicT2D4_ne_zero hZ3_ne
  have hdiv : divHom 3 certCubicT2D4_V3 certCubicT2D4_ne_zero - divHom 3 Z3 hZ3_ne =
      T2Div (Finsupp.single (ptPlace (P4_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) -
      (2 : ℤ) • (Finsupp.single (ptPlace (P1_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) -
      (Finsupp.single (ptPlace (P2_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (5 : ℤ) • (Finsupp.single (ptPlace (P4_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) +
      (Finsupp.single (ptPlace (P5_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) := by
    rw [divHom_certCubicT2D4, hZ3, map_sub, T2Div_single_one, T2Div_single_one, T2Place_P0 ℚ]
    simp only [H_Z, ptPlace_P1, ptPlace_P2]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hsum : T2Endo (D4_pic0 ℚ) - (2 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ +
      (5 : ℤ) • D4_pic0 ℚ + D5_pic0 ℚ = 0 := by
    rw [← hrel]
    simp only [D1_pic0, D2_pic0, D4_pic0, D5_pic0, jEmb, T2Endo_mkPic0,
      ← mkPic0_zsmul, ← mkPic0_add', ← mkPic0_sub']
    exact mkPic0_eq_of_eq _ _ hdiv.symm
  rw [D5_pic0_eq] at hsum
  calc T2Endo (D4_pic0 ℚ) =
        (T2Endo (D4_pic0 ℚ) - (2 : ℤ) • D1_pic0 ℚ - D2_pic0 ℚ + (5 : ℤ) • D4_pic0 ℚ +
          ((2 : ℤ) • D1_pic0 ℚ + (2 : ℤ) • D2_pic0 ℚ - (4 : ℤ) • D4_pic0 ℚ)) +
        (-D2_pic0 ℚ - D4_pic0 ℚ) := by abel
    _ = -D2_pic0 ℚ - D4_pic0 ℚ := by rw [hsum, zero_add]

theorem T2Endo_D6 : T2Endo (D6_pic0 ℚ) = (3 : ℤ) • D2_pic0 ℚ := by
  rw [D6_pic0_eq, map_sub, map_zsmul, map_zsmul, T2Endo_D1, T2Endo_D4]
  abel

end Stage2
end BdmtvSplitCartan13
