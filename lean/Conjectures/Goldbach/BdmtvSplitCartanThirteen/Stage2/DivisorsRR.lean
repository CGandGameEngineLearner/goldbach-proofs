import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.DivisorsGeom

-- SPDX-License-Identifier: Apache-2.0

/-!
# Riemann-Roch Consequences for the Plane Quartic `Q_f`

This module builds on `Stage2.DivisorsGeom` over any field `F` with `(13 : F) ≠ 0`:
1. Residue evaluation `resAtFin` at finite places and uniformizer existence `exists_uniformizer_fin`,
   yielding the Step-1 upper bound `finrank L(D + v) ≤ finrank L(D) + deg(v)` and lower bound
   `finrank homSpace d E ≥ 4d - 2 - deg E`.
2. Effective degree-3 surjectivity `exists_eff_deg3_rep`: every `x : Pic0 F` equals `[E - 3 • P0]`
   for an effective divisor `E ≥ 0` of degree `3`.
3. Euler trace formula for `Q_X = ∂Q_f/∂X`, codifferent characterization, residue functional
   `resFunc`, and the **Residue-Trace Upper Bound** `finrank L(H_Z + E) ≤ deg E + 2` for every
   nonzero effective `E > 0`.
4. Exact dimension formula `finrank homSpace d E = 4d - 2 - deg E` for `4d ≥ deg E + 7`.
5. Bezout bound for two linearly independent lines `deg(divHom 1 L1 ⊓ divHom 1 L2) ≤ 1`,
   deducing **non-collinear degree-3 rigidity** (`noncollinear_deg3_ne_zero`) and injectivity
   of the Abel-Jacobi map (`jEmb_injective`).
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-! ## Section 5.1: Finite-Place Residue Evaluation `resAtFin` and Step-1 Bound -/

/-- Uniformizer existence at every affine closed point `w` of `QfAffRing F`. -/
theorem exists_uniformizer_fin {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    ∃ (π : QfAffRing F) (hπ : π ≠ 0),
      ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
        (fun h0 => hπ (affToFuncField_injective F (by rwa [map_zero])))) = 1 := by
  have hlt : w.asIdeal ^ 2 < w.asIdeal := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) ?_
    intro heq
    have hmul : w.asIdeal * w.asIdeal = w.asIdeal * ⊤ := by
      rw [← sq, heq, Ideal.mul_top]
    have htop : w.asIdeal = ⊤ := mul_left_cancel₀ w.ne_bot hmul
    exact w.isPrime.ne_top htop
  have hnotle : ¬ (w.asIdeal ≤ w.asIdeal ^ 2) := not_le_of_gt hlt
  rw [IsConcreteLE.not_le_iff_exists] at hnotle
  rcases hnotle with ⟨π, hπ_mem, hπ_not2⟩
  have hπ_ne : π ≠ 0 := by rintro rfl; exact hπ_not2 (Ideal.zero_mem _)
  refine ⟨π, hπ_ne, ?_⟩
  rw [ordAt_fin_algebraMap w hπ_ne]
  have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) :=
    FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hπ_ne)
  have hge1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) := by
    rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem]
    exact hπ_mem
  have hlt2 : ¬ (2 ≤ multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F)))) := by
    rw [← hfin.pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hπ_not2
  have heq1 : multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) = 1 := by omega
  rw [heq1]; rfl

/-- Any function `g ∈ F(Q_f)` with `ord_w(g) ≥ 0` can be written as `a / b` with `b ∉ w.asIdeal`. -/
theorem exists_denom_notMem_of_ordAt_fin_nonneg {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) {g : QfFuncField F}
    (hg : ∀ hg0 : g ≠ 0, 0 ≤ ordAt (Place.fin w) (Units.mk0 g hg0)) :
    ∃ (a b : QfAffRing F), b ∉ w.asIdeal ∧
      algebraMap (QfAffRing F) (QfFuncField F) b * g =
        algebraMap (QfAffRing F) (QfFuncField F) a := by
  by_cases hg0 : g = 0
  · subst hg0
    exact ⟨0, 1, w.isPrime.one_notMem, by simp⟩
  · obtain ⟨a0, b0, hb0, hab⟩ := IsFractionRing.div_surjective (A := QfAffRing F) g
    have hb0_ne : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0
    have ha0_ne : a0 ≠ 0 := by
      rintro rfl; rw [map_zero, zero_div] at hab; exact hg0 hab.symm
    let I0 := Ideal.span ({a0} : Set (QfAffRing F))
    let J0 := Ideal.span ({b0} : Set (QfAffRing F))
    let G := I0 ⊔ J0
    have hI0_ne : I0 ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha0_ne
    have hJ0_ne : J0 ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hb0_ne
    have hfinI : FiniteMultiplicity w.asIdeal I0 := FiniteMultiplicity.of_prime_left w.prime hI0_ne
    have hfinJ : FiniteMultiplicity w.asIdeal J0 := FiniteMultiplicity.of_prime_left w.prime hJ0_ne
    -- Show `multiplicity w J0 ≤ multiplicity w I0` from `0 ≤ ord_w(a0 / b0)`!
    have hmul_le : multiplicity w.asIdeal J0 ≤ multiplicity w.asIdeal I0 := by
      let ua : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a0)
        (fun h => ha0_ne (affToFuncField_injective F (by rwa [map_zero])))
      let ub : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b0)
        (fun h => hb0_ne (affToFuncField_injective F (by rwa [map_zero])))
      have hgu : Units.mk0 g hg0 = ua / ub := by
        ext; exact hab.symm
      have h0 := hg hg0
      rw [hgu, ordAt_div, ordAt_fin_algebraMap w ha0_ne, ordAt_fin_algebraMap w hb0_ne] at h0
      change multiplicity w.asIdeal (Ideal.span {b0}) ≤ multiplicity w.asIdeal (Ideal.span {a0})
      exact Int.ofNat_le.mp (by omega)
    let k := multiplicity w.asIdeal J0
    have hwk_J : w.asIdeal ^ k ∣ J0 := (hfinJ.pow_dvd_iff_le_multiplicity).mpr le_rfl
    have hwk_I : w.asIdeal ^ k ∣ I0 := (hfinI.pow_dvd_iff_le_multiplicity).mpr hmul_le
    have hwk_G : w.asIdeal ^ k ∣ G := by
      rw [Ideal.dvd_iff_le] at hwk_I hwk_J ⊢
      exact sup_le hwk_I hwk_J
    obtain ⟨A', hI0_eq⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : I0 ≤ G)
    obtain ⟨B, hJ0_eq⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : J0 ≤ G)
    have hB_notle : ¬ (B ≤ w.asIdeal) := by
      intro hBle
      have hwk1_J : w.asIdeal ^ (k + 1) ∣ J0 := by
        rw [pow_succ, hJ0_eq]
        exact mul_dvd_mul hwk_G (Ideal.dvd_iff_le.mpr hBle)
      have hle1 : k + 1 ≤ k := (hfinJ.pow_dvd_iff_le_multiplicity).mp hwk1_J
      omega
    rw [IsConcreteLE.not_le_iff_exists] at hB_notle
    rcases hB_notle with ⟨b, hbB, hbw⟩
    have hba0_mem : b * a0 ∈ J0 := by
      have h1 : b * a0 ∈ B * I0 := Ideal.mul_mem_mul hbB (Ideal.subset_span rfl)
      have h2 : B * I0 ≤ J0 := by
        rw [hI0_eq, ← mul_assoc, mul_comm B G, ← hJ0_eq]
        exact Ideal.mul_le_left
      exact h2 h1
    rw [Ideal.mem_span_singleton] at hba0_mem
    rcases hba0_mem with ⟨a, hba0_eq⟩
    refine ⟨a, b, hbw, ?_⟩
    have hb0_ff : algebraMap (QfAffRing F) (QfFuncField F) b0 ≠ 0 :=
      fun h => hb0_ne (affToFuncField_injective F (by rwa [map_zero]))
    rw [← hab, mul_div_assoc', ← map_mul, hba0_eq, mul_comm b0 a, map_mul,
      mul_div_cancel_right₀ _ hb0_ff]

/-- Residue evaluation at an affine closed point `w : HeightOneSpectrum (QfAffRing F)`:
returns `a / b mod w.asIdeal` in the residue field `QfAffRing F ⧸ w.asIdeal` when `ord_w(g) ≥ 0`,
and `0` otherwise. -/
noncomputable def resAtFin {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) (g : QfFuncField F) :
    QfAffRing F ⧸ w.asIdeal :=
  let _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  if h : ∀ hg0 : g ≠ 0, 0 ≤ ordAt (Place.fin w) (Units.mk0 g hg0) then
    let ex := exists_denom_notMem_of_ordAt_fin_nonneg w h
    let a := Classical.choose ex
    let b := Classical.choose (Classical.choose_spec ex)
    Ideal.Quotient.mk w.asIdeal a * (Ideal.Quotient.mk w.asIdeal b)⁻¹
  else 0

theorem resAtFin_eq_of_mul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) {g : QfFuncField F}
    {a b : QfAffRing F} (hbw : b ∉ w.asIdeal)
    (hbg : algebraMap (QfAffRing F) (QfFuncField F) b * g =
      algebraMap (QfAffRing F) (QfFuncField F) a) :
    let _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    resAtFin w g = Ideal.Quotient.mk w.asIdeal a * (Ideal.Quotient.mk w.asIdeal b)⁻¹ := by
  have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have hb_ne : b ≠ 0 := by rintro rfl; exact hbw (Ideal.zero_mem _)
  have hord_b : ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b)
      (fun h => hb_ne (affToFuncField_injective F (by rwa [map_zero])))) = 0 := by
    rw [ordAt_fin_algebraMap w hb_ne]
    have hndvd : ¬ (w.asIdeal ∣ Ideal.span ({b} : Set (QfAffRing F))) := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hbw
    rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl
  have hg_nn : ∀ hg0 : g ≠ 0, 0 ≤ ordAt (Place.fin w) (Units.mk0 g hg0) := by
    intro hg0
    have ha_ne : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at hbg
      rcases mul_eq_zero.mp hbg with hb0 | hg'
      · exact hb_ne (affToFuncField_injective F (by rwa [map_zero]))
      · exact hg0 hg'
    let ub : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b)
      (fun h => hb_ne (affToFuncField_injective F (by rwa [map_zero])))
    let ua : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
      (fun h => ha_ne (affToFuncField_injective F (by rwa [map_zero])))
    have hprod : ub * Units.mk0 g hg0 = ua := by ext; exact hbg
    have h1 := congrArg (ordAt (Place.fin w)) hprod
    rw [ordAt_mul, hord_b, zero_add, ordAt_fin_algebraMap w ha_ne] at h1
    rw [h1]; exact Nat.cast_nonneg _
  dsimp only [resAtFin]
  rw [dite_eq_left_of_eq_true (eq_true hg_nn)]
  set ex := exists_denom_notMem_of_ordAt_fin_nonneg w hg_nn
  set a' := Classical.choose ex
  set b' := Classical.choose (Classical.choose_spec ex)
  have hb'w : b' ∉ w.asIdeal := (Classical.choose_spec (Classical.choose_spec ex)).1
  have hb'g : algebraMap (QfAffRing F) (QfFuncField F) b' * g =
      algebraMap (QfAffRing F) (QfFuncField F) a' :=
    (Classical.choose_spec (Classical.choose_spec ex)).2
  have hcross : a' * b = a * b' := by
    apply affToFuncField_injective F
    change algebraMap (QfAffRing F) (QfFuncField F) (a' * b) =
      algebraMap (QfAffRing F) (QfFuncField F) (a * b')
    rw [map_mul, map_mul, ← hb'g, ← hbg]; ring
  have hmk := congrArg (Ideal.Quotient.mk w.asIdeal) hcross
  rw [map_mul, map_mul] at hmk
  have hmk_b : Ideal.Quotient.mk w.asIdeal b ≠ 0 := by
    intro h0; exact hbw (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hmk_b' : Ideal.Quotient.mk w.asIdeal b' ≠ 0 := by
    intro h0; exact hb'w (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have h1 : Ideal.Quotient.mk w.asIdeal a' * (Ideal.Quotient.mk w.asIdeal b')⁻¹ =
      Ideal.Quotient.mk w.asIdeal a * (Ideal.Quotient.mk w.asIdeal b)⁻¹ := by
    field_simp [hmk_b, hmk_b']
    rw [mul_comm (Ideal.Quotient.mk w.asIdeal b')]; exact hmk
  exact h1

theorem resAtFin_algebraMap {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) (a : QfAffRing F) :
    resAtFin w (algebraMap (QfAffRing F) (QfFuncField F) a) = Ideal.Quotient.mk w.asIdeal a := by
  have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  rw [resAtFin_eq_of_mul w w.isPrime.one_notMem (a := a) (b := 1) (by simp)]
  simp

theorem resAtFin_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    resAtFin w 0 = 0 := by
  simpa using resAtFin_algebraMap w 0

theorem resAtFin_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    resAtFin w 1 = 1 := by
  simpa using resAtFin_algebraMap w 1

theorem resAtFin_add {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) {g1 g2 : QfFuncField F}
    (h1 : ∀ h : g1 ≠ 0, 0 ≤ ordAt (Place.fin w) (Units.mk0 g1 h))
    (h2 : ∀ h : g2 ≠ 0, 0 ≤ ordAt (Place.fin w) (Units.mk0 g2 h)) :
    resAtFin w (g1 + g2) = resAtFin w g1 + resAtFin w g2 := by
  have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  obtain ⟨a1, b1, hb1, heq1⟩ := exists_denom_notMem_of_ordAt_fin_nonneg w h1
  obtain ⟨a2, b2, hb2, heq2⟩ := exists_denom_notMem_of_ordAt_fin_nonneg w h2
  have hb12 : b1 * b2 ∉ w.asIdeal := w.isPrime.mul_notMem hb1 hb2
  have hsum : algebraMap (QfAffRing F) (QfFuncField F) (b1 * b2) * (g1 + g2) =
      algebraMap (QfAffRing F) (QfFuncField F) (a1 * b2 + a2 * b1) := by
    rw [map_mul, map_add, map_mul, map_mul, mul_add]
    calc algebraMap (QfAffRing F) (QfFuncField F) b1 * algebraMap (QfAffRing F) (QfFuncField F) b2 * g1 +
          algebraMap (QfAffRing F) (QfFuncField F) b1 * algebraMap (QfAffRing F) (QfFuncField F) b2 * g2
        = (algebraMap (QfAffRing F) (QfFuncField F) b1 * g1) * algebraMap (QfAffRing F) (QfFuncField F) b2 +
          (algebraMap (QfAffRing F) (QfFuncField F) b2 * g2) * algebraMap (QfAffRing F) (QfFuncField F) b1 := by ring
      _ = _ := by rw [heq1, heq2]
  rw [resAtFin_eq_of_mul w hb12 hsum, resAtFin_eq_of_mul w hb1 heq1, resAtFin_eq_of_mul w hb2 heq2]
  have hm1 : Ideal.Quotient.mk w.asIdeal b1 ≠ 0 := fun h => hb1 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hm2 : Ideal.Quotient.mk w.asIdeal b2 ≠ 0 := fun h => hb2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  rw [map_add, map_mul, map_mul, map_mul]
  field_simp [hm1, hm2]

theorem resAtFin_mul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) {g1 g2 : QfFuncField F}
    (h1 : ∀ h : g1 ≠ 0, 0 ≤ ordAt (Place.fin w) (Units.mk0 g1 h))
    (h2 : ∀ h : g2 ≠ 0, 0 ≤ ordAt (Place.fin w) (Units.mk0 g2 h)) :
    resAtFin w (g1 * g2) = resAtFin w g1 * resAtFin w g2 := by
  have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  obtain ⟨a1, b1, hb1, heq1⟩ := exists_denom_notMem_of_ordAt_fin_nonneg w h1
  obtain ⟨a2, b2, hb2, heq2⟩ := exists_denom_notMem_of_ordAt_fin_nonneg w h2
  have hb12 : b1 * b2 ∉ w.asIdeal := w.isPrime.mul_notMem hb1 hb2
  have hprod : algebraMap (QfAffRing F) (QfFuncField F) (b1 * b2) * (g1 * g2) =
      algebraMap (QfAffRing F) (QfFuncField F) (a1 * a2) := by
    rw [map_mul, map_mul]
    calc algebraMap (QfAffRing F) (QfFuncField F) b1 * algebraMap (QfAffRing F) (QfFuncField F) b2 * (g1 * g2)
        = (algebraMap (QfAffRing F) (QfFuncField F) b1 * g1) *
          (algebraMap (QfAffRing F) (QfFuncField F) b2 * g2) := by ring
      _ = _ := by rw [heq1, heq2]
  rw [resAtFin_eq_of_mul w hb12 hprod, resAtFin_eq_of_mul w hb1 heq1, resAtFin_eq_of_mul w hb2 heq2]
  rw [map_mul, map_mul]
  ring

theorem resAtFin_smul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) (c : F) {g : QfFuncField F}
    (hg : ∀ h : g ≠ 0, 0 ≤ ordAt (Place.fin w) (Units.mk0 g h)) :
    resAtFin w (c • g) = c • resAtFin w g := by
  rw [Algebra.smul_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F)]
  have hc : ∀ h : algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) c) ≠ 0,
      0 ≤ ordAt (Place.fin w) (Units.mk0 _ h) := by
    intro h
    have hc0 : algebraMap F (QfAffRing F) c ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    have heq : Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) c)) h =
        Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) c))
          (fun h0 => hc0 (affToFuncField_injective F (by rwa [map_zero]))) := rfl
    rw [heq, ordAt_fin_algebraMap w hc0]; exact Nat.cast_nonneg _
  rw [resAtFin_mul w hc hg, resAtFin_algebraMap]
  rfl

theorem resAtFin_eq_zero_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) {g : QfFuncField F}
    (hg : ∀ h : g ≠ 0, 0 ≤ ordAt (Place.fin w) (Units.mk0 g h)) :
    resAtFin w g = 0 ↔ ∀ h : g ≠ 0, 1 ≤ ordAt (Place.fin w) (Units.mk0 g h) := by
  have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  obtain ⟨a, b, hbw, hbg⟩ := exists_denom_notMem_of_ordAt_fin_nonneg w hg
  rw [resAtFin_eq_of_mul w hbw hbg]
  have hb_ne : b ≠ 0 := by rintro rfl; exact hbw (Ideal.zero_mem _)
  have hmk_b : Ideal.Quotient.mk w.asIdeal b ≠ 0 := fun h => hbw (Ideal.Quotient.eq_zero_iff_mem.mp h)
  rw [mul_eq_zero, or_iff_left (inv_ne_zero hmk_b), Ideal.Quotient.eq_zero_iff_mem]
  have hord_b : ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b)
      (fun h => hb_ne (affToFuncField_injective F (by rwa [map_zero])))) = 0 := by
    rw [ordAt_fin_algebraMap w hb_ne]
    have hndvd : ¬ (w.asIdeal ∣ Ideal.span ({b} : Set (QfAffRing F))) := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hbw
    rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl
  constructor
  · intro haw hg0
    have ha_ne : a ≠ 0 := by
      rintro rfl; rw [map_zero] at hbg
      rcases mul_eq_zero.mp hbg with hb0 | hg'
      · exact hb_ne (affToFuncField_injective F (by rwa [map_zero]))
      · exact hg0 hg'
    let ub : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b)
      (fun h => hb_ne (affToFuncField_injective F (by rwa [map_zero])))
    let ua : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
      (fun h => ha_ne (affToFuncField_injective F (by rwa [map_zero])))
    have h1 := congrArg (ordAt (Place.fin w)) (show ub * Units.mk0 g hg0 = ua by ext; exact hbg)
    rw [ordAt_mul, hord_b, zero_add, ordAt_fin_algebraMap w ha_ne] at h1
    rw [h1]
    have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
      FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp ha_ne)
    have hge1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem]
      exact haw
    omega
  · intro hge
    by_cases hg0 : g = 0
    · subst hg0
      rw [mul_zero] at hbg
      have ha0 : a = 0 := affToFuncField_injective F (by
        change algebraMap (QfAffRing F) (QfFuncField F) a = algebraMap (QfAffRing F) (QfFuncField F) 0
        rw [← hbg, map_zero])
      rw [ha0]; exact Ideal.zero_mem _
    · have ha_ne : a ≠ 0 := by
        rintro rfl; rw [map_zero] at hbg
        rcases mul_eq_zero.mp hbg with hb0 | hg'
        · exact hb_ne (affToFuncField_injective F (by rwa [map_zero]))
        · exact hg0 hg'
      let ub : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b)
        (fun h => hb_ne (affToFuncField_injective F (by rwa [map_zero])))
      let ua : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
        (fun h => ha_ne (affToFuncField_injective F (by rwa [map_zero])))
      have h1 := congrArg (ordAt (Place.fin w)) (show ub * Units.mk0 g hg0 = ua by ext; exact hbg)
      rw [ordAt_mul, hord_b, zero_add, ordAt_fin_algebraMap w ha_ne] at h1
      have hge1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) := by
        have := hge hg0; omega
      have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
        FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp ha_ne)
      have hdvd := (hfin.pow_dvd_iff_le_multiplicity).mpr hge1
      rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
      exact hdvd

theorem rrSpace_mono {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {D1 D2 : Div F}
    (h : D1 ≤ D2) : rrSpace D1 ≤ rrSpace D2 := fun _ hf hf0 v =>
  le_trans (neg_le_neg (h v)) (hf hf0 v)

noncomputable def rrSpace_zero_equiv_F (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] :
    F ≃ₗ[F] rrSpace (0 : Div F) :=
  LinearEquiv.ofBijective
    ((Algebra.linearMap F (QfFuncField F)).codRestrict (rrSpace (0 : Div F))
      (fun c => (mem_rrSpace_zero_iff _).mpr ⟨c, rfl⟩))
    ⟨fun _ _ h => (algebraMap F (QfFuncField F)).injective (congrArg Subtype.val h),
     fun ⟨r, hr⟩ => by
       obtain ⟨c, hc⟩ := (mem_rrSpace_zero_iff r).mp hr
       exact ⟨c, Subtype.ext hc⟩⟩

theorem finrank_rrSpace_zero (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] :
    Module.finrank F (rrSpace (0 : Div F)) = 1 := by
  rw [← (rrSpace_zero_equiv_F F).finrank_eq, Module.finrank_self]

/-- Step-1 bound: adding a single place `v` increases `dim L(D)` by at most `placeDeg v`. -/
theorem rrSpace_step_fd_and_finrank {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (D : Div F) (v : Place F) [FiniteDimensional F (rrSpace D)] :
    FiniteDimensional F (rrSpace (D + Finsupp.single v 1)) ∧
    Module.finrank F (rrSpace (D + Finsupp.single v 1)) ≤
      Module.finrank F (rrSpace D) + placeDeg v := by
  have hle : rrSpace D ≤ rrSpace (D + Finsupp.single v 1) :=
    rrSpace_mono (by intro u; simp [Finsupp.single_apply]; split_ifs <;> omega)
  let Ksub : Submodule F (rrSpace (D + Finsupp.single v 1)) :=
    (rrSpace D).comap (rrSpace (D + Finsupp.single v 1)).subtype
  have hK_equiv : Ksub ≃ₗ[F] rrSpace D :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have _ : FiniteDimensional F Ksub := hK_equiv.symm.finiteDimensional
  have hK_dim : Module.finrank F Ksub = Module.finrank F (rrSpace D) := hK_equiv.finrank_eq
  cases v with
  | inr p =>
    let φ : rrSpace (D + Finsupp.single (Place.inf p) 1) →ₗ[F] F :=
      { toFun := fun f => (infEmb F p f.1).coeff (-(D (Place.inf p) + 1))
        map_add' := fun f g => by simp [map_add, HahnSeries.coeff_add]
        map_smul' := fun c f => by
          change (infEmb F p (c • f.1)).coeff _ = c * _
          rw [Algebra.smul_def, map_mul, infEmb_algebraMap_F, HahnSeries.C_apply,
            HahnSeries.coeff_single_mul, sub_zero] }
    have hker : LinearMap.ker φ = Ksub := by
      ext ⟨f, hf⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Ksub, φ,
        LinearMap.coe_mk, AddHom.coe_mk, mem_rrSpace_iff]
      constructor
      · intro hc0 hf0 u
        by_cases hu : u = Place.inf p
        · subst hu
          have hge := hf hf0 (Place.inf p)
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hge
          change -(D (Place.inf p) + 1) ≤ (infEmb F p f).order at hge
          by_contra hlt
          push Not at hlt
          have heq : (infEmb F p f).order = -(D (Place.inf p) + 1) := by
            change (infEmb F p f).order < -D (Place.inf p) at hlt; omega
          have hne_s : infEmb F p f ≠ 0 := fun h => hf0 (infEmb_injective F p (by rwa [map_zero]))
          have htop := HahnSeries.order_eq_orderTop_of_ne_zero hne_s
          rw [heq] at htop
          exact HahnSeries.coeff_orderTop_ne htop.symm hc0
        · have hge := hf hf0 u
          simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hu, ↓reduceIte, add_zero] at hge
          exact hge
      · intro hmem
        by_cases hf0 : f = 0
        · subst hf0; simp
        · have hge := hmem hf0 (Place.inf p)
          exact HahnSeries.coeff_eq_zero_of_lt_order (by
            change -(D (Place.inf p) + 1) < (infEmb F p f).order
            change -D (Place.inf p) ≤ (infEmb F p f).order at hge
            omega)
    have _ : FiniteDimensional F (LinearMap.ker φ) := by rw [hker]; infer_instance
    have _ : FiniteDimensional F (rrSpace (D + Finsupp.single (Place.inf p) 1) ⧸ LinearMap.ker φ) :=
      φ.quotKerEquivRange.symm.finiteDimensional
    have _ : FiniteDimensional F (rrSpace (D + Finsupp.single (Place.inf p) 1)) :=
      Module.Finite.of_submodule_quotient (LinearMap.ker φ)
    refine ⟨inferInstance, ?_⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hleW : Module.finrank F (LinearMap.range φ) ≤ Module.finrank F F := Submodule.finrank_le _
    rw [Module.finrank_self] at hleW
    rw [hker, hK_dim] at hrn
    change Module.finrank F (rrSpace (D + Finsupp.single (Place.inf p) 1)) ≤
      Module.finrank F (rrSpace D) + 1
    omega
  | inl w =>
    have _ : Module.Finite F (QfAffRing F ⧸ w.asIdeal) := qfAffRing_quot_finite w.asIdeal
    obtain ⟨π, hπ_ne, hπ_ord⟩ := exists_uniformizer_fin w
    let uπ : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
      (fun h => hπ_ne (affToFuncField_injective F (by rwa [map_zero])))
    let m : ℤ := D (Place.fin w) + 1
    have hnn : ∀ f : rrSpace (D + Finsupp.single (Place.fin w) 1),
        ∀ h0 : f.1 * (uπ : QfFuncField F) ^ m ≠ 0,
        0 ≤ ordAt (Place.fin w) (Units.mk0 (f.1 * (uπ : QfFuncField F) ^ m) h0) := by
      intro f h0
      have hf0 : f.1 ≠ 0 := left_ne_zero_of_mul h0
      have hu_eq : Units.mk0 (f.1 * (uπ : QfFuncField F) ^ m) h0 = Units.mk0 f.1 hf0 * uπ ^ m := by
        ext; simp
      rw [hu_eq, ordAt_mul, ordAt_zpow, hπ_ord, mul_one]
      have hge := f.2 hf0 (Place.fin w)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hge
      omega
    let φ : rrSpace (D + Finsupp.single (Place.fin w) 1) →ₗ[F] (QfAffRing F ⧸ w.asIdeal) :=
      { toFun := fun f => resAtFin w (f.1 * (uπ : QfFuncField F) ^ m)
        map_add' := fun f g => by
          change resAtFin w ((f.1 + g.1) * (uπ : QfFuncField F) ^ m) = _
          rw [add_mul]
          exact resAtFin_add w (hnn f) (hnn g)
        map_smul' := fun c f => by
          change resAtFin w ((c • f.1) * (uπ : QfFuncField F) ^ m) = c • _
          rw [smul_mul_assoc]
          exact resAtFin_smul w c (hnn f) }
    have hker : LinearMap.ker φ = Ksub := by
      ext ⟨f, hf⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Ksub, φ,
        LinearMap.coe_mk, AddHom.coe_mk, mem_rrSpace_iff]
      rw [resAtFin_eq_zero_iff w (hnn ⟨f, hf⟩)]
      constructor
      · intro h1 hf0 u
        by_cases hu : u = Place.fin w
        · subst hu
          have h0 : f * (uπ : QfFuncField F) ^ m ≠ 0 := mul_ne_zero hf0 (zpow_ne_zero m uπ.ne_zero)
          have hge1 := h1 h0
          have hu_eq : Units.mk0 (f * (uπ : QfFuncField F) ^ m) h0 = Units.mk0 f hf0 * uπ ^ m := by
            ext; simp
          rw [hu_eq, ordAt_mul, ordAt_zpow, hπ_ord, mul_one] at hge1
          omega
        · have hge := hf hf0 u
          simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hu, ↓reduceIte, add_zero] at hge
          exact hge
      · intro hmem h0
        have hf0 : f ≠ 0 := left_ne_zero_of_mul h0
        have hu_eq : Units.mk0 (f * (uπ : QfFuncField F) ^ m) h0 = Units.mk0 f hf0 * uπ ^ m := by
          ext; simp
        rw [hu_eq, ordAt_mul, ordAt_zpow, hπ_ord, mul_one]
        have hge := hmem hf0 (Place.fin w)
        omega
    have _ : FiniteDimensional F (LinearMap.ker φ) := by rw [hker]; infer_instance
    have _ : FiniteDimensional F (rrSpace (D + Finsupp.single (Place.fin w) 1) ⧸ LinearMap.ker φ) :=
      φ.quotKerEquivRange.symm.finiteDimensional
    have _ : FiniteDimensional F (rrSpace (D + Finsupp.single (Place.fin w) 1)) :=
      Module.Finite.of_submodule_quotient (LinearMap.ker φ)
    refine ⟨inferInstance, ?_⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hleW : Module.finrank F (LinearMap.range φ) ≤
        Module.finrank F (QfAffRing F ⧸ w.asIdeal) := Submodule.finrank_le _
    rw [hker, hK_dim] at hrn
    change Module.finrank F (rrSpace (D + Finsupp.single (Place.fin w) 1)) ≤
      Module.finrank F (rrSpace D) + Module.finrank F (QfAffRing F ⧸ w.asIdeal)
    omega

/-- Every Riemann-Roch space `rrSpace D` on `Q_f` is finite-dimensional over `F`. -/
instance rrSpace_finiteDimensional {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (D : Div F) : FiniteDimensional F (rrSpace D) := by
  have heff : ∀ (n : ℕ) (E : Div F), 0 ≤ E → (degDiv E).toNat = n → FiniteDimensional F (rrSpace E) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E hE hn
      by_cases hE0 : E = 0
      · subst hE0; exact (rrSpace_zero_equiv_F F).finiteDimensional
      · have hex : ∃ v : Place F, 0 < E v := by
          by_contra h; push Not at h
          exact hE0 (Finsupp.ext fun v => le_antisymm (h v) (hE v))
        rcases hex with ⟨v, hv⟩
        let E' : Div F := E - Finsupp.single v 1
        have hE' : 0 ≤ E' := fun u => by
          simp only [E', Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply]
          have hEu : (0 : ℤ) ≤ E u := hE u
          split_ifs with h
          · subst h; omega
          · omega
        have hEq : E = E' + Finsupp.single v 1 := by simp [E']
        have hdeg_lt : (degDiv E').toNat < n := by
          have hnn' := degDiv_nonneg_of_nonneg hE'
          have hpos := placeDeg_pos v
          have h1 : degDiv E = degDiv E' + (placeDeg v : ℤ) := by
            rw [hEq, map_add, degDiv_single]; ring
          omega
        have _ : FiniteDimensional F (rrSpace E') := ih _ hdeg_lt E' hE' rfl
        rw [hEq]
        exact (rrSpace_step_fd_and_finrank E' v).1
  let E : Div F := D ⊔ 0
  have hE : 0 ≤ E := le_sup_right
  have _ : FiniteDimensional F (rrSpace E) := heff (degDiv E).toNat E hE rfl
  let incl : rrSpace D →ₗ[F] rrSpace E := Submodule.inclusion (rrSpace_mono le_sup_left)
  exact Module.Finite.of_injective incl (Submodule.inclusion_injective _)

theorem finrank_rrSpace_add_single_le {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (D : Div F) (v : Place F) :
    Module.finrank F (rrSpace (D + Finsupp.single v 1)) ≤
      Module.finrank F (rrSpace D) + placeDeg v :=
  (rrSpace_step_fd_and_finrank D v).2

/-- Monotone Riemann-Roch upper bound: for any `E ≥ 0`, `dim L(D + E) ≤ dim L(D) + deg E`. -/
theorem finrank_rrSpace_add_le {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (D E : Div F) (hE : 0 ≤ E) :
    Module.finrank F (rrSpace (D + E)) ≤ Module.finrank F (rrSpace D) + (degDiv E).toNat := by
  have haux : ∀ (n : ℕ) (E : Div F), 0 ≤ E → (degDiv E).toNat = n →
      Module.finrank F (rrSpace (D + E)) ≤ Module.finrank F (rrSpace D) + n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E hE hn
      by_cases hE0 : E = 0
      · subst hE0; rw [add_zero, ← hn, map_zero]; simp
      · have hex : ∃ v : Place F, 0 < E v := by
          by_contra h; push Not at h
          exact hE0 (Finsupp.ext fun v => le_antisymm (h v) (hE v))
        rcases hex with ⟨v, hv⟩
        let E' : Div F := E - Finsupp.single v 1
        have hE' : 0 ≤ E' := fun u => by
          simp only [E', Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply]
          have hEu : (0 : ℤ) ≤ E u := hE u
          split_ifs with h
          · subst h; omega
          · omega
        have hEq : E = E' + Finsupp.single v 1 := by simp [E']
        have hnn' := degDiv_nonneg_of_nonneg hE'
        have hpos := placeDeg_pos v
        have hdeg_eq : degDiv E = degDiv E' + (placeDeg v : ℤ) := by
          rw [hEq, map_add, degDiv_single]; ring
        have hlt : (degDiv E').toNat < n := by omega
        have h1 := ih _ hlt E' hE' rfl
        have h2 := finrank_rrSpace_add_single_le (D + E') v
        rw [hEq, ← add_assoc]
        omega
  exact haux (degDiv E).toNat E hE rfl

/-- Dimension lower bound for `homSpace d E`: `dim homSpace d E ≥ 4d - 2 - deg E` (`d ≥ 2`). -/
theorem finrank_homSpace_ge (d : ℕ) (hd : 2 ≤ d) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Div F} (hE : 0 ≤ E) :
    (4 * (d : ℤ) - 2) - degDiv E ≤ (Module.finrank F (homSpace d E) : ℤ) := by
  have h1 := finrank_rrSpace_add_le (d • H_Z F - E) E hE
  rw [sub_add_cancel, ← (toFuncFieldEquivRRSpace d).finrank_eq, finrank_V F d hd,
    ← (homSpaceEquivRRSpace d hE).finrank_eq] at h1
  have hnn := degDiv_nonneg_of_nonneg hE
  omega

/-- Dimension lower bound for `homSpace 1 E`: `dim homSpace 1 E ≥ 3 - deg E`. -/
theorem finrank_homSpace_one_ge {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Div F} (hE : 0 ≤ E) :
    3 - degDiv E ≤ (Module.finrank F (homSpace 1 E) : ℤ) := by
  have h1 := finrank_rrSpace_add_le (1 • H_Z F - E) E hE
  rw [sub_add_cancel, ← (toFuncFieldEquivRRSpace 1).finrank_eq, Module.finrank_pi,
    card_reducedMon 1, length_reducedMonList_1, ← (homSpaceEquivRRSpace 1 hE).finrank_eq] at h1
  have hnn := degDiv_nonneg_of_nonneg hE
  omega

/-! ## Section 5.2: Effective Degree-3 Surjectivity (`exists_eff_deg3_rep`) -/

private lemma exists_nonzero_of_finrank_pos {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] {S : Submodule F M} (h : 0 < Module.finrank F S) :
    ∃ x : M, x ∈ S ∧ x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hbot : S = ⊥ := eq_bot_iff.mpr fun x hx => hall x hx
  rw [hbot, finrank_bot] at h
  omega

/-- **Effective Degree-3 Surjectivity on `Pic0 F`**:
Every class `x : Pic0 F` can be represented as `[E - 3 • P0]` for an effective divisor
`E ≥ 0` of degree `3`! -/
theorem exists_eff_deg3_rep {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (x : Pic0 F) :
    ∃ (E : Div F) (_ : 0 ≤ E) (hdeg : degDiv E = 3),
      x = mkPic0 (E - 3 • Finsupp.single (Place.inf .P0) 1) (by
        rw [map_sub, map_nsmul, degDiv_single, hdeg]; simp [placeDeg]) := by
  induction x using QuotientAddGroup.induction_on with
  | H D0 =>
    let D : Div F := D0.1 + 3 • Finsupp.single (Place.inf .P0) 1
    have hD0_deg : degDiv D0.1 = 0 := D0.2
    have hdegD : degDiv D = 3 := by
      simp [D, hD0_deg, degDiv_single, placeDeg]
    let Dp : Div F := D ⊔ 0
    let Dm : Div F := (-D) ⊔ 0
    have hDp : 0 ≤ Dp := le_sup_right
    have hDm : 0 ≤ Dm := le_sup_right
    have hD_eq : D = Dp - Dm := by
      ext v
      simp only [Dp, Dm, Finsupp.sub_apply, Finsupp.sup_apply, Finsupp.zero_apply, Finsupp.neg_apply]
      omega
    have hdegDm_nn : 0 ≤ degDiv Dm := degDiv_nonneg_of_nonneg hDm
    let d : ℕ := (degDiv Dm).toNat + 2
    have hd2 : 2 ≤ d := by omega
    have hdim_g : 0 < Module.finrank F (homSpace d Dm) := by
      have hge := finrank_homSpace_ge d hd2 hDm
      omega
    obtain ⟨g, hg_mem, hg_ne⟩ := exists_nonzero_of_finrank_pos hdim_g
    have hDm_le : Dm ≤ divHom d g hg_ne := hg_mem hg_ne
    let A : Div F := Dp + (divHom d g hg_ne - Dm)
    have hA_nn : 0 ≤ A := add_nonneg hDp (sub_nonneg.mpr hDm_le)
    have hA_deg : degDiv A = 4 * (d : ℤ) + 3 := by
      have h1 : degDiv Dp - degDiv Dm = 3 := by
        rw [← map_sub, ← hD_eq, hdegD]
      rw [show A = Dp + (divHom d g hg_ne - Dm) from rfl, map_add, map_sub, degDiv_divHom]
      omega
    have hdim_h : 0 < Module.finrank F (homSpace (d + 2) A) := by
      have hge := finrank_homSpace_ge (d + 2) (by omega) hA_nn
      rw [hA_deg] at hge
      push_cast at hge
      omega
    obtain ⟨h, hh_mem, hh_ne⟩ := exists_nonzero_of_finrank_pos hdim_h
    have hA_le : A ≤ divHom (d + 2) h hh_ne := hh_mem hh_ne
    let R : Div F := divHom (d + 2) h hh_ne - A
    have hR_nn : 0 ≤ R := sub_nonneg.mpr hA_le
    have hR_deg : degDiv R = 5 := by
      rw [show R = divHom (d + 2) h hh_ne - A from rfl, map_sub, degDiv_divHom, hA_deg]
      push_cast; ring
    have hdim_q : 0 < Module.finrank F (homSpace 2 R) := by
      have hge := finrank_homSpace_ge 2 (by omega) hR_nn
      rw [hR_deg] at hge
      omega
    obtain ⟨q, hq_mem, hq_ne⟩ := exists_nonzero_of_finrank_pos hdim_q
    have hR_le : R ≤ divHom 2 q hq_ne := hq_mem hq_ne
    let E : Div F := divHom 2 q hq_ne - R
    have hE_nn : 0 ≤ E := sub_nonneg.mpr hR_le
    have hE_deg : degDiv E = 3 := by
      rw [show E = divHom 2 q hq_ne - R from rfl, map_sub, degDiv_divHom, hR_deg]; norm_num
    refine ⟨E, hE_nn, hE_deg, ?_⟩
    -- Check `D0.1 - (E - 3 P0) = D - E = divHom (d+2) h - divHom (d+2) (mulV d 2 g q)`!
    have hgq_ne : mulV d 2 g q ≠ 0 := mulV_ne_zero hg_ne hq_ne
    have hdiff : D0.1 - (E - 3 • Finsupp.single (Place.inf .P0) 1) =
        divHom (d + 2) h hh_ne - divHom (d + 2) (mulV d 2 g q) hgq_ne := by
      rw [divHom_mulV d 2 g q hg_ne hq_ne hgq_ne]
      have h1 : D0.1 - (E - 3 • Finsupp.single (Place.inf .P0) 1) = D - E := by
        simp only [D]; abel
      rw [h1, hD_eq]
      simp only [E, R, A]
      abel
    have hD0_eq : (QuotientAddGroup.mk D0 : Pic0 F) = mkPic0 D0.1 hD0_deg := rfl
    rw [hD0_eq]
    symm
    rw [eq_comm, ← sub_eq_zero, ← mkPic0_sub]
    have hsub := divHom_sub_mem_Prin (d + 2) h (mulV d 2 g q) hh_ne hgq_ne
    have hmk_eq : mkPic0 (D0.1 - (E - 3 • Finsupp.single (Place.inf .P0) 1))
        (by rw [map_sub, hD0_deg, map_sub, map_nsmul, degDiv_single]; simp [placeDeg, hE_deg]) =
        mkPic0 (divHom (d + 2) h hh_ne - divHom (d + 2) (mulV d 2 g q) hgq_ne)
        (by rw [map_sub, degDiv_divHom, degDiv_divHom, sub_self]) := by
      congr 1
    rw [hmk_eq]
    exact hsub

/-! ## Section 5.3: Euler Trace Formula, Codifferent & Residue-Trace Upper Bound -/

/-- The `X`-coord derivative `Q_X = ∂Q_f/∂X(X, Y, 1)` in `QfAffRing F`. -/
noncomputable def Q_X_aff (F : Type*) [Field F] : QfAffRing F :=
  qfDx (affX F) (affY F) 1

/-- `Q_X` in `QfFuncField F`. -/
noncomputable def Q_X_func (F : Type*) [Field F] : QfFuncField F :=
  algebraMap (QfAffRing F) (QfFuncField F) (Q_X_aff F)

/-- In `LaurentSeries F[T]`, `qfPolyY(T, t⁻¹) = (T - α₀)(T - α₁)(T - α₂)`. -/
private lemma qfPolyY_laurent_factor (F : Type*) [Field F] :
    (qfPolyY_ratFunc F).map (ratFuncToLaurent F) =
      (Polynomial.X - Polynomial.C (infAlpha F .P0)) *
      (Polynomial.X - Polynomial.C (infAlpha F .P1)) *
      (Polynomial.X - Polynomial.C (infAlpha F .P2)) := by
  set P : Polynomial (LaurentSeries F) := (qfPolyY_ratFunc F).map (ratFuncToLaurent F)
  set α0 := infAlpha F .P0
  set α1 := infAlpha F .P1
  set α2 := infAlpha F .P2
  have hP_monic : P.Monic := (qfPolyY_ratFunc_monic F).map (ratFuncToLaurent F)
  have hP_deg : P.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective (ratFuncToLaurent F).injective,
      qfPolyY_ratFunc_natDegree]
  have hroot : ∀ p : InfPlace, P.eval (infAlpha F p) = 0 := fun p => by
    rw [Polynomial.eval_map]; exact infAlpha_is_root F p
  have hdvd0 : Polynomial.X - Polynomial.C α0 ∣ P := Polynomial.dvd_iff_isRoot.mpr (hroot .P0)
  rcases hdvd0 with ⟨Q1, hQ1⟩
  have h10 : α1 - α0 ≠ 0 := sub_ne_zero.mpr fun h => by cases infAlpha_injective F h
  have h20 : α2 - α0 ≠ 0 := sub_ne_zero.mpr fun h => by cases infAlpha_injective F h
  have h21 : α2 - α1 ≠ 0 := sub_ne_zero.mpr fun h => by cases infAlpha_injective F h
  have hQ1_r1 : Q1.eval α1 = 0 := by
    have h := hroot .P1; rw [hQ1, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left h10
  rcases Polynomial.dvd_iff_isRoot.mpr hQ1_r1 with ⟨Q2, hQ2⟩
  have hQ2_r2 : Q2.eval α2 = 0 := by
    have h := hroot .P2
    rw [hQ1, hQ2, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h20)).resolve_left h21
  rcases Polynomial.dvd_iff_isRoot.mpr hQ2_r2 with ⟨Q3, hQ3⟩
  have hfac : P = (Polynomial.X - Polynomial.C α0) * (Polynomial.X - Polynomial.C α1) *
      (Polynomial.X - Polynomial.C α2) * Q3 := by
    rw [hQ1, hQ2, hQ3]; ring
  have hQ3_ne : Q3 ≠ 0 := by rintro rfl; rw [mul_zero] at hfac; exact hP_monic.ne_zero hfac
  have hM_monic : ((Polynomial.X - Polynomial.C α0) * (Polynomial.X - Polynomial.C α1) *
      (Polynomial.X - Polynomial.C α2)).Monic :=
    ((Polynomial.monic_X_sub_C α0).mul (Polynomial.monic_X_sub_C α1)).mul (Polynomial.monic_X_sub_C α2)
  have hM_deg : ((Polynomial.X - Polynomial.C α0) * (Polynomial.X - Polynomial.C α1) *
      (Polynomial.X - Polynomial.C α2)).natDegree = 3 := by
    rw [Polynomial.Monic.natDegree_mul ((Polynomial.monic_X_sub_C α0).mul (Polynomial.monic_X_sub_C α1))
        (Polynomial.monic_X_sub_C α2),
      Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C α0) (Polynomial.monic_X_sub_C α1),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hQ3_deg : Q3.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hfac
    rw [hP_deg, Polynomial.natDegree_mul hM_monic.ne_zero hQ3_ne, hM_deg] at h
    omega
  have hQ3_lc : Q3.leadingCoeff = 1 := by
    have h := congrArg Polynomial.leadingCoeff hfac
    rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hM_monic.leadingCoeff, one_mul] at h
    exact h.symm
  have hQ3_eq : Q3 = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ3_deg] at hQ3_lc ⊢
    rw [Polynomial.leadingCoeff_C] at hQ3_lc
    rw [hQ3_lc, map_one]
  rw [hfac, hQ3_eq, mul_one]

/-- Exact Laurent expansions of `Q_X` at `P0, P1, P2`: `infEmb i Q_X = ∏_{j ≠ i} (α_i - α_j)`. -/
theorem infEmb_Q_X (F : Type*) [Field F] :
    infEmb F .P0 (Q_X_func F) = (infAlpha F .P0 - infAlpha F .P1) * (infAlpha F .P0 - infAlpha F .P2) ∧
    infEmb F .P1 (Q_X_func F) = (infAlpha F .P1 - infAlpha F .P0) * (infAlpha F .P1 - infAlpha F .P2) ∧
    infEmb F .P2 (Q_X_func F) = (infAlpha F .P2 - infAlpha F .P0) * (infAlpha F .P2 - infAlpha F .P1) := by
  have hderiv : Polynomial.derivative ((qfPolyY_ratFunc F).map (ratFuncToLaurent F)) =
      (Polynomial.X - Polynomial.C (infAlpha F .P1)) * (Polynomial.X - Polynomial.C (infAlpha F .P2)) +
      (Polynomial.X - Polynomial.C (infAlpha F .P0)) * (Polynomial.X - Polynomial.C (infAlpha F .P2)) +
      (Polynomial.X - Polynomial.C (infAlpha F .P0)) * (Polynomial.X - Polynomial.C (infAlpha F .P1)) := by
    rw [qfPolyY_laurent_factor F, Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_X_sub_C, Polynomial.derivative_X_sub_C, Polynomial.derivative_X_sub_C]
    ring
  have hderiv_lhs : ∀ p : InfPlace,
      (Polynomial.derivative ((qfPolyY_ratFunc F).map (ratFuncToLaurent F))).eval (infAlpha F p) =
        infEmb F p (Q_X_func F) := by
    intro p
    have hmap : (qfPolyY_ratFunc F).map (ratFuncToLaurent F) =
        Polynomial.X ^ 3
        + Polynomial.C (-((laurentTInv F) ^ 2 + 3)) * Polynomial.X ^ 2
        + Polynomial.C ((laurentTInv F) ^ 3 + 2 * laurentTInv F + 1) * Polynomial.X
        + Polynomial.C ((laurentTInv F) ^ 2 - 3 * laurentTInv F + 1) := by
      unfold qfPolyY_ratFunc qfPolyY
      rw [Polynomial.map_map]
      have hcomp : (ratFuncToLaurent F).comp (algebraMap (Polynomial F) (RatFunc F)) =
          polyToLaurentInfty F := RingHom.ext (ratFuncToLaurent_algebraMap F)
      rw [hcomp]
      have hX : polyToLaurentInfty F Polynomial.X = laurentTInv F := by simp [polyToLaurentInfty]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_neg, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
        Polynomial.map_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hX]
      ring
    rw [hmap]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, zero_mul, zero_add, add_zero, mul_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change 3 * (infAlpha F p) ^ 2 + (-((laurentTInv F) ^ 2 + 3)) * (2 * infAlpha F p) +
        ((laurentTInv F) ^ 3 + 2 * laurentTInv F + 1) =
      infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) (qfDx (affX F) (affY F) 1))
    simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, infEmb_affX, infEmb_affY]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hderiv_lhs .P0, hderiv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero]
  · rw [← hderiv_lhs .P1, hderiv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, mul_zero, zero_add, add_zero]
  · rw [← hderiv_lhs .P2, hderiv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, mul_zero, zero_add]

theorem Q_X_func_ne_zero (F : Type*) [Field F] : Q_X_func F ≠ 0 := by
  intro h0
  have h := (infEmb_Q_X F).1
  rw [h0, map_zero] at h
  have h01 : infAlpha F .P0 - infAlpha F .P1 ≠ 0 := sub_ne_zero.mpr fun he => by cases infAlpha_injective F he
  have h02 : infAlpha F .P0 - infAlpha F .P2 ≠ 0 := sub_ne_zero.mpr fun he => by cases infAlpha_injective F he
  exact mul_ne_zero h01 h02 h.symm

theorem infEmb_Q_X_orders (F : Type*) [Field F] :
    (infEmb F .P0 (Q_X_func F)).order = -4 ∧
    (infEmb F .P1 (Q_X_func F)).order = -3 ∧
    (infEmb F .P2 (Q_X_func F)).order = -3 := by
  set α0 := infAlpha F .P0
  set α1 := infAlpha F .P1
  set α2 := infAlpha F .P2
  have hα0_ne : α0 ≠ 0 := fun h => by have := infAlpha_order_P0 F; rw [show infAlpha F .P0 = 0 from h, HahnSeries.order_zero] at this; omega
  have hα1_ne : α1 ≠ 0 := fun h => by have := infAlpha_order_P1 F; rw [show infAlpha F .P1 = 0 from h, HahnSeries.order_zero] at this; omega
  have hα2_ne : α2 ≠ 0 := fun h => by have := infAlpha_order_P2 F; rw [show infAlpha F .P2 = 0 from h, HahnSeries.order_zero] at this; omega
  have hsub : ∀ {s1 s2 : LaurentSeries F}, s1 ≠ 0 → s1.order < s2.order → (s1 - s2).order = s1.order := by
    intro s1 s2 hs1 hlt
    refine laurent_order_eq ?_ ?_
    · rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order hlt, sub_zero]
      exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hs1).symm
    · intro j hj
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order hj,
        HahnSeries.coeff_eq_zero_of_lt_order (lt_trans hj hlt), sub_zero]
  have h01_ne : α0 - α1 ≠ 0 := sub_ne_zero.mpr fun h => by cases infAlpha_injective F h
  have h02_ne : α0 - α2 ≠ 0 := sub_ne_zero.mpr fun h => by cases infAlpha_injective F h
  have h21_ne : α2 - α1 ≠ 0 := sub_ne_zero.mpr fun h => by cases infAlpha_injective F h
  have h10_ne : α1 - α0 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h01_ne
  have h20_ne : α2 - α0 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h02_ne
  have h12_ne : α1 - α2 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h21_ne
  have h01 : (α0 - α1).order = -2 := by
    rw [hsub hα0_ne (by simp [α0, α1, infAlpha_order_P0, infAlpha_order_P1]), infAlpha_order_P0]
  have h02 : (α0 - α2).order = -2 := by
    rw [hsub hα0_ne (by simp [α0, α2, infAlpha_order_P0, infAlpha_order_P2]), infAlpha_order_P0]
  have h21 : (α2 - α1).order = -1 := by
    rw [hsub hα2_ne (by simp [α2, α1, infAlpha_order_P2, infAlpha_order_P1]), infAlpha_order_P2]
  have h10 : (α1 - α0).order = -2 := by rw [← neg_sub, HahnSeries.order_neg, h01]
  have h20 : (α2 - α0).order = -2 := by rw [← neg_sub, HahnSeries.order_neg, h02]
  have h12 : (α1 - α2).order = -1 := by rw [← neg_sub, HahnSeries.order_neg, h21]
  rcases infEmb_Q_X F with ⟨e0, e1, e2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, HahnSeries.order_mul h01_ne h02_ne, h01, h02]; rfl
  · rw [e1, HahnSeries.order_mul h10_ne h12_ne, h10, h12]; rfl
  · rw [e2, HahnSeries.order_mul h20_ne h21_ne, h20, h21]; rfl

/-- **Euler Trace Formula**: `Tr(1/Q_X) = 0`, `Tr(x/Q_X) = 0`, `Tr(x²/Q_X) = 1`. -/
theorem euler_trace_Q_X (F : Type*) [Field F] :
    Algebra.trace (RatFunc F) (QfFuncField F) ((Q_X_func F)⁻¹) = 0 ∧
    Algebra.trace (RatFunc F) (QfFuncField F)
      (AdjoinRoot.root (qfPolyY_ratFunc F) * (Q_X_func F)⁻¹) = 0 ∧
    Algebra.trace (RatFunc F) (QfFuncField F)
      ((AdjoinRoot.root (qfPolyY_ratFunc F)) ^ 2 * (Q_X_func F)⁻¹) = 1 := by
  have h01 : infAlpha F .P0 - infAlpha F .P1 ≠ 0 := sub_ne_zero.mpr fun h => by cases infAlpha_injective F h
  have h02 : infAlpha F .P0 - infAlpha F .P2 ≠ 0 := sub_ne_zero.mpr fun h => by cases infAlpha_injective F h
  have h21 : infAlpha F .P2 - infAlpha F .P1 ≠ 0 := sub_ne_zero.mpr fun h => by cases infAlpha_injective F h
  have h10 : infAlpha F .P1 - infAlpha F .P0 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h01
  have h20 : infAlpha F .P2 - infAlpha F .P0 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h02
  have h12 : infAlpha F .P1 - infAlpha F .P2 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h21
  rcases infEmb_Q_X F with ⟨e0, e1, e2⟩
  refine ⟨?_, ?_, ?_⟩
  · apply (ratFuncToLaurent F).injective
    rw [infEmb_trace, map_zero, map_inv₀, map_inv₀, map_inv₀, e0, e1, e2]
    field_simp [h01, h02, h21, h10, h20, h12]; ring
  · apply (ratFuncToLaurent F).injective
    rw [infEmb_trace, map_zero, map_mul, map_mul, map_mul, map_inv₀, map_inv₀, map_inv₀,
      infEmb_root, infEmb_root, infEmb_root, e0, e1, e2]
    field_simp [h01, h02, h21, h10, h20, h12]; ring
  · apply (ratFuncToLaurent F).injective
    rw [infEmb_trace, map_one, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_inv₀, map_inv₀, map_inv₀, infEmb_root, infEmb_root, infEmb_root, e0, e1, e2]
    field_simp [h01, h02, h21, h10, h20, h12]; ring

/-- For every `a ∈ QfAffRing F`, `Tr(a / Q_X) ∈ F[Y]`. -/
theorem trace_div_Q_X_mem_poly {F : Type*} [Field F] (a : QfAffRing F) :
    Algebra.trace (RatFunc F) (QfFuncField F)
      (algebraMap (QfAffRing F) (QfFuncField F) a / Q_X_func F) ∈
      (algebraMap (Polynomial F) (RatFunc F)).range := by
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  let p0 : Polynomial F := pbA.basis.repr a ⟨0, by omega⟩
  let p1 : Polynomial F := pbA.basis.repr a ⟨1, by omega⟩
  let p2 : Polynomial F := pbA.basis.repr a ⟨2, by omega⟩
  have ha_eq : a = AdjoinRoot.of (qfPolyY F) p0 + AdjoinRoot.of (qfPolyY F) p1 * affX F +
      AdjoinRoot.of (qfPolyY F) p2 * (affX F) ^ 2 := by
    have hsum := (pbA.basis.sum_repr a).symm
    have h3 : (∑ i : Fin pbA.dim, pbA.basis.repr a i • pbA.basis i) =
        ∑ i : Fin 3, pbA.basis.repr a ⟨i.1, by omega⟩ • pbA.basis ⟨i.1, by omega⟩ :=
      Finset.sum_equiv (finCongr hdimA) (fun _ => by simp) (fun _ _ => rfl)
    rw [h3, Fin.sum_univ_three] at hsum
    have hgen : pbA.gen = affX F := AdjoinRoot.powerBasis'_gen (qfPolyY_monic F)
    simpa [p0, p1, p2, pbA.basis_eq_pow, Algebra.smul_def, hgen] using hsum
  refine ⟨p2, ?_⟩
  have hof : ∀ q : Polynomial F, algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q) =
      algebraMap (RatFunc F) (QfFuncField F) (algebraMap (Polynomial F) (RatFunc F) q) := fun q => by
    change affToFuncField F (AdjoinRoot.of (qfPolyY F) q) = _
    exact affToFuncField_of F q
  have hroot : algebraMap (QfAffRing F) (QfFuncField F) (affX F) = AdjoinRoot.root (qfPolyY_ratFunc F) :=
    affToFuncField_root F
  rw [ha_eq, map_add, map_add, map_mul, map_mul, map_pow, hof p0, hof p1, hof p2, hroot,
    div_eq_mul_inv, add_mul, add_mul, mul_assoc, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def,
    ← Algebra.smul_def, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
  rcases euler_trace_Q_X F with ⟨t0, t1, t2⟩
  rw [t0, t1, t2]
  simp

/-- **Codifferent Converse**: if `Tr(a * g / Q_X) ∈ F[Y]` for all `a ∈ QfAffRing F`, then `g ∈ QfAffRing F`. -/
theorem mem_affRing_of_trace_div_Q_X_mem_poly {F : Type*} [Field F] {g : QfFuncField F}
    (hg : ∀ a : QfAffRing F,
      Algebra.trace (RatFunc F) (QfFuncField F)
        (algebraMap (QfAffRing F) (QfFuncField F) a * g / Q_X_func F) ∈
        (algebraMap (Polynomial F) (RatFunc F)).range) :
    g ∈ (algebraMap (QfAffRing F) (QfFuncField F)).range := by
  let pbK := AdjoinRoot.powerBasis (qfPolyY_ratFunc_monic F).ne_zero
  have hdimK : pbK.dim = 3 := by simp [pbK, qfPolyY_ratFunc_natDegree]
  let r0 : RatFunc F := pbK.basis.repr g ⟨0, by omega⟩
  let r1 : RatFunc F := pbK.basis.repr g ⟨1, by omega⟩
  let r2 : RatFunc F := pbK.basis.repr g ⟨2, by omega⟩
  set x : QfFuncField F := AdjoinRoot.root (qfPolyY_ratFunc F)
  have hg_eq : g = r0 • (1 : QfFuncField F) + r1 • x + r2 • x ^ 2 := by
    have hsum := (pbK.basis.sum_repr g).symm
    have h3 : (∑ i : Fin pbK.dim, pbK.basis.repr g i • pbK.basis i) =
        ∑ i : Fin 3, pbK.basis.repr g ⟨i.1, by omega⟩ • pbK.basis ⟨i.1, by omega⟩ :=
      Finset.sum_equiv (finCongr hdimK) (fun _ => by simp) (fun _ _ => rfl)
    rw [h3, Fin.sum_univ_three] at hsum
    have hgen : pbK.gen = x := AdjoinRoot.powerBasis_gen (qfPolyY_ratFunc_monic F).ne_zero
    simpa [r0, r1, r2, pbK.basis_eq_pow, hgen] using hsum
  rcases euler_trace_Q_X F with ⟨t0, t1, t2⟩
  -- Step 1: test `a = 1` -> `r2 ∈ F[Y]`!
  have hr2_mem : r2 ∈ (algebraMap (Polynomial F) (RatFunc F)).range := by
    have h1 := hg 1
    rw [map_one, one_mul, hg_eq, div_eq_mul_inv, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, one_mul, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul,
      LinearMap.map_smul, t0, t1, t2] at h1
    simpa using h1
  obtain ⟨p2, hp2⟩ := hr2_mem
  -- Define polynomials `c2, c1, c0 ∈ F[Y]` in `x^3 = c2 * x^2 - c1 * x - c0`!
  let c2 : Polynomial F := Polynomial.X ^ 2 + 3
  let c1 : Polynomial F := Polynomial.X ^ 3 + 2 * Polynomial.X + 1
  let c0 : Polynomial F := Polynomial.X ^ 2 - 3 * Polynomial.X + 1
  let rc2 : RatFunc F := algebraMap (Polynomial F) (RatFunc F) c2
  let rc1 : RatFunc F := algebraMap (Polynomial F) (RatFunc F) c1
  let rc0 : RatFunc F := algebraMap (Polynomial F) (RatFunc F) c0
  have hx3 : x ^ 3 = algebraMap (RatFunc F) (QfFuncField F) rc2 * x ^ 2 -
      algebraMap (RatFunc F) (QfFuncField F) rc1 * x -
      algebraMap (RatFunc F) (QfFuncField F) rc0 := by
    have hqf := congrArg (algebraMap (QfAffRing F) (QfFuncField F)) (qfPoly_affX_affY F)
    have hX : algebraMap (QfAffRing F) (QfFuncField F) (affX F) = x := affToFuncField_root F
    have hY : algebraMap (QfAffRing F) (QfFuncField F) (affY F) =
        algebraMap (RatFunc F) (QfFuncField F) (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) :=
      affToFuncField_of F Polynomial.X
    simp only [qfPoly, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, hX, hY] at hqf
    simp only [rc2, rc1, rc0, c2, c1, c0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    linear_combination hqf
  -- Step 2: test `a = affX` -> `r1 + r2 * rc2 ∈ F[Y]` -> `r1 ∈ F[Y]`!
  have hr1_mem : r1 ∈ (algebraMap (Polynomial F) (RatFunc F)).range := by
    have h1 := hg (affX F)
    have haffX : algebraMap (QfAffRing F) (QfFuncField F) (affX F) = x := affToFuncField_root F
    rw [haffX, hg_eq] at h1
    have hmul : x * (r0 • (1 : QfFuncField F) + r1 • x + r2 • x ^ 2) =
        (-r2 * rc0) • (1 : QfFuncField F) + (r0 - r2 * rc1) • x + (r1 + r2 * rc2) • x ^ 2 := by
      simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_neg, mul_one]
      linear_combination algebraMap (RatFunc F) (QfFuncField F) r2 * hx3
    rw [hmul, div_eq_mul_inv, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      one_mul, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      t0, t1, t2] at h1
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h1
    obtain ⟨q1, hq1⟩ := h1
    refine ⟨q1 - p2 * c2, ?_⟩
    rw [map_sub, map_mul, hq1, hp2]; change r1 + r2 * rc2 - r2 * rc2 = r1; ring
  obtain ⟨p1, hp1⟩ := hr1_mem
  -- Step 3: test `a = affX ^ 2` -> `r0 + r1 * rc2 + r2 * (rc2^2 - rc1) ∈ F[Y]` -> `r0 ∈ F[Y]`!
  have hr0_mem : r0 ∈ (algebraMap (Polynomial F) (RatFunc F)).range := by
    have h1 := hg ((affX F) ^ 2)
    have haffX : algebraMap (QfAffRing F) (QfFuncField F) (affX F) = x := affToFuncField_root F
    have haffX2 : algebraMap (QfAffRing F) (QfFuncField F) ((affX F) ^ 2) = x ^ 2 := by
      rw [map_pow, haffX]
    rw [haffX2, hg_eq] at h1
    have hmul : x ^ 2 * (r0 • (1 : QfFuncField F) + r1 • x + r2 • x ^ 2) =
        (-(r1 * rc0) - r2 * (rc2 * rc0)) • (1 : QfFuncField F) +
        (-(r1 * rc1) - r2 * (rc2 * rc1 + rc0)) • x +
        (r0 + r1 * rc2 + r2 * (rc2 ^ 2 - rc1)) • x ^ 2 := by
      simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_pow, map_neg, mul_one]
      linear_combination
        (algebraMap (RatFunc F) (QfFuncField F) r1 +
          algebraMap (RatFunc F) (QfFuncField F) r2 *
            (x + algebraMap (RatFunc F) (QfFuncField F) rc2)) * hx3
    rw [hmul, div_eq_mul_inv, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      one_mul, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      t0, t1, t2] at h1
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h1
    obtain ⟨q0, hq0⟩ := h1
    refine ⟨q0 - p1 * c2 - p2 * (c2 ^ 2 - c1), ?_⟩
    rw [map_sub, map_sub, map_mul, map_mul, map_sub, map_pow, hq0, hp1, hp2]
    change r0 + r1 * rc2 + r2 * (rc2 ^ 2 - rc1) - r1 * rc2 - r2 * (rc2 ^ 2 - rc1) = r0
    ring
  obtain ⟨p0, hp0⟩ := hr0_mem
  refine ⟨AdjoinRoot.of (qfPolyY F) p0 + AdjoinRoot.of (qfPolyY F) p1 * affX F +
      AdjoinRoot.of (qfPolyY F) p2 * (affX F) ^ 2, ?_⟩
  have haffX : algebraMap (QfAffRing F) (QfFuncField F) (affX F) = x := affToFuncField_root F
  rw [map_add, map_add, map_mul, map_mul, map_pow, haffX, hg_eq]
  have hof : ∀ q : Polynomial F, algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q) =
      algebraMap (RatFunc F) (QfFuncField F) (algebraMap (Polynomial F) (RatFunc F) q) := fun q =>
    affToFuncField_of F q
  rw [hof p0, hof p1, hof p2, hp0, hp1, hp2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
    mul_one]

/-- The residue-at-infinity `F`-linear functional `resFunc g = coeff_1(Tr(g / Q_X))`. -/
noncomputable def resFunc (F : Type*) [Field F] : QfFuncField F →ₗ[F] F where
  toFun g := (ratFuncToLaurent F (Algebra.trace (RatFunc F) (QfFuncField F) (g / Q_X_func F))).coeff 1
  map_add' g1 g2 := by
    rw [add_div, map_add, map_add, HahnSeries.coeff_add]
  map_smul' c g := by
    rw [smul_div_assoc, Algebra.smul_def,
      IsScalarTower.algebraMap_apply F (RatFunc F) (QfFuncField F),
      ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, map_mul]
    have hc : ratFuncToLaurent F (algebraMap F (RatFunc F) c) = HahnSeries.C c := by
      change ratFuncToLaurent F (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c)) = _
      rw [ratFuncToLaurent_algebraMap]; simp [polyToLaurentInfty]
    rw [hc, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, RingHom.id_apply, smul_eq_mul]

theorem resFunc_affRing {F : Type*} [Field F] (a : QfAffRing F) :
    resFunc F (algebraMap (QfAffRing F) (QfFuncField F) a) = 0 := by
  obtain ⟨p, hp⟩ := trace_div_Q_X_mem_poly a
  change (ratFuncToLaurent F (Algebra.trace (RatFunc F) (QfFuncField F)
    (algebraMap (QfAffRing F) (QfFuncField F) a / Q_X_func F))).coeff 1 = 0
  rw [← hp, ratFuncToLaurent_algebraMap, polyToLaurentInfty_coeff]
  simp

theorem resFunc_eq_sum_inf {F : Type*} [Field F] (g : QfFuncField F) :
    resFunc F g =
      (infEmb F .P0 (g / Q_X_func F)).coeff 1 +
      (infEmb F .P1 (g / Q_X_func F)).coeff 1 +
      (infEmb F .P2 (g / Q_X_func F)).coeff 1 := by
  change (ratFuncToLaurent F (Algebra.trace (RatFunc F) (QfFuncField F) (g / Q_X_func F))).coeff 1 = _
  rw [infEmb_trace, HahnSeries.coeff_add, HahnSeries.coeff_add]

/-- If `g ∈ F(Q_f) \ QfAffRing F`, then `resFunc (a * g) ≠ 0` for some `a ∈ QfAffRing F`. -/
theorem exists_resFunc_mul_ne_zero {F : Type*} [Field F] {g : QfFuncField F}
    (hg : g ∉ (algebraMap (QfAffRing F) (QfFuncField F)).range) :
    ∃ a : QfAffRing F, resFunc F (algebraMap (QfAffRing F) (QfFuncField F) a * g) ≠ 0 := by
  have hnot : ¬ (∀ a : QfAffRing F,
      Algebra.trace (RatFunc F) (QfFuncField F)
        (algebraMap (QfAffRing F) (QfFuncField F) a * g / Q_X_func F) ∈
        (algebraMap (Polynomial F) (RatFunc F)).range) :=
    fun h => hg (mem_affRing_of_trace_div_Q_X_mem_poly h)
  push Not at hnot
  rcases hnot with ⟨a0, ha0⟩
  set r : RatFunc F := Algebra.trace (RatFunc F) (QfFuncField F)
    (algebraMap (QfAffRing F) (QfFuncField F) a0 * g / Q_X_func F)
  -- Division by monic `r.denom`: `r.num = r.denom * q + rem` with `rem ≠ 0` and `deg rem < deg denom`!
  have hden_mon : r.denom.Monic := RatFunc.monic_denom r
  have hden_ne : r.denom ≠ 0 := hden_mon.ne_zero
  let q : Polynomial F := Polynomial.divByMonic r.num r.denom
  let rem : Polynomial F := Polynomial.modByMonic r.num r.denom
  have hdiv : r.denom * q + rem = r.num := by
    rw [add_comm]; exact Polynomial.modByMonic_add_div r.num r.denom
  have hrem_ne : rem ≠ 0 := by
    intro h0
    apply ha0
    refine ⟨q, ?_⟩
    rw [h0, add_zero] at hdiv
    have hden_rf : algebraMap (Polynomial F) (RatFunc F) r.denom ≠ 0 :=
      fun h => hden_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))
    calc algebraMap (Polynomial F) (RatFunc F) q
        = algebraMap (Polynomial F) (RatFunc F) (r.denom * q) /
            algebraMap (Polynomial F) (RatFunc F) r.denom := by
            rw [map_mul, mul_div_cancel_left₀ _ hden_rf]
      _ = algebraMap (Polynomial F) (RatFunc F) r.num /
            algebraMap (Polynomial F) (RatFunc F) r.denom := by rw [hdiv]
      _ = r := RatFunc.num_div_denom r
  have hrem_deg : rem.natDegree < r.denom.natDegree := by
    have hden_n1 : r.denom ≠ 1 := by
      intro h1
      apply hrem_ne
      simp [rem, h1]
    have hlt := Polynomial.degree_modByMonic_lt r.num hden_mon
    exact Polynomial.natDegree_lt_natDegree hrem_ne hlt
  let s : RatFunc F := algebraMap (Polynomial F) (RatFunc F) rem /
      algebraMap (Polynomial F) (RatFunc F) r.denom
  have hr_eq : r = algebraMap (Polynomial F) (RatFunc F) q + s := by
    have hden_rf : algebraMap (Polynomial F) (RatFunc F) r.denom ≠ 0 :=
      fun h => hden_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))
    conv_lhs => rw [← RatFunc.num_div_denom r, ← hdiv]
    rw [map_add, map_mul, add_div, mul_div_cancel_left₀ _ hden_rf]
  have hs_ne : s ≠ 0 := div_ne_zero
    (fun h => hrem_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
    (fun h => hden_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  have hs_deg : s.intDegree = (rem.natDegree : ℤ) - (r.denom.natDegree : ℤ) := by
    rw [RatFunc.intDegree_div (by simpa) (by simpa), RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial]
  let k : ℕ := r.denom.natDegree - rem.natDegree
  have hk_pos : 1 ≤ k := by omega
  have hs_ord : (ratFuncToLaurent F s).order = (k : ℤ) := by
    rw [ratFuncToLaurent_order F hs_ne, hs_deg]; omega
  refine ⟨(affY F) ^ (k - 1) * a0, ?_⟩
  change (ratFuncToLaurent F (Algebra.trace (RatFunc F) (QfFuncField F)
    (algebraMap (QfAffRing F) (QfFuncField F) ((affY F) ^ (k - 1) * a0) * g / Q_X_func F))).coeff 1 ≠ 0
  have hYpow : algebraMap (QfAffRing F) (QfFuncField F) ((affY F) ^ (k - 1)) =
      algebraMap (RatFunc F) (QfFuncField F)
        (algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ (k - 1))) := by
    rw [map_pow, map_pow, map_pow]
    congr 1
    exact affToFuncField_of F Polynomial.X
  rw [map_mul, mul_assoc, mul_div_assoc, hYpow, ← Algebra.smul_def, LinearMap.map_smul,
    smul_eq_mul, show Algebra.trace (RatFunc F) (QfFuncField F)
      (algebraMap (QfAffRing F) (QfFuncField F) a0 * g / Q_X_func F) = r from rfl,
    hr_eq, mul_add, map_add, HahnSeries.coeff_add]
  have hq_zero : (ratFuncToLaurent F (algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ (k - 1)) *
      algebraMap (Polynomial F) (RatFunc F) q)).coeff 1 = 0 := by
    rw [← map_mul, ratFuncToLaurent_algebraMap, polyToLaurentInfty_coeff]; simp
  rw [hq_zero, zero_add, map_mul, ratFuncToLaurent_algebraMap, map_pow]
  have hX : polyToLaurentInfty F Polynomial.X = laurentTInv F := by simp [polyToLaurentInfty]
  rw [hX, laurentTInv_pow, HahnSeries.coeff_single_mul, one_mul]
  have hidx : (1 : ℤ) - -((k - 1 : ℕ) : ℤ) = (k : ℤ) := by omega
  rw [hidx, ← hs_ord]
  have hsl_ne : ratFuncToLaurent F s ≠ 0 := fun h => hs_ne ((ratFuncToLaurent F).injective (by rwa [map_zero]))
  exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hsl_ne).symm

/-- Affine fractional ideal space `affRRSpace E_fin = {g ∈ F(Q_f) | ∀ w, -E_fin(w) ≤ ord_w(g)}`. -/
private noncomputable def affRRSpace {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (E : Div F) : Submodule F (QfFuncField F) :=
  { carrier := { g : QfFuncField F | ∀ hg0 : g ≠ 0,
      ∀ w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F),
        -E (Place.fin w) ≤ ordAt (Place.fin w) (Units.mk0 g hg0) }
    zero_mem' := fun hg0 => absurd rfl hg0, add_mem' := by
      intro f g hf hg hfg w
      by_cases hf0 : f = 0
      · subst hf0; simpa using hg (by simpa using hfg) w
      · by_cases hg0 : g = 0
        · subst hg0; simpa using hf (by simpa using hfg) w
        · exact le_trans (le_min (hf hf0 w) (hg hg0 w)) (ordAt_add_ge (Place.fin w) hf0 hg0 hfg)
    smul_mem' := by
      intro c f hf hcf w
      have hc : c ≠ 0 := by rintro rfl; exact hcf (zero_smul F f)
      have hf0 : f ≠ 0 := by rintro rfl; exact hcf (smul_zero c)
      have heq : Units.mk0 (c • f) hcf =
          Units.mk0 (algebraMap F (QfFuncField F) c)
            (fun h0 => hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))) *
          Units.mk0 f hf0 := by ext; simp [Algebra.smul_def]
      rw [heq, ordAt_mul, ordAt_const (Place.fin w) hc, zero_add]
      exact hf hf0 w }

private lemma affRRSpace_zero_eq_range (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] :
    (affRRSpace (0 : Div F) : Set (QfFuncField F)) =
      Set.range (algebraMap (QfAffRing F) (QfFuncField F)) := by
  ext g
  constructor
  · intro hg
    change g ∈ (algebraMap (QfAffRing F) (QfFuncField F)).range
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (QfFuncField F) g ?_
    intro w
    by_cases hg0 : g = 0
    · subst hg0; simp
    · have hw := hg hg0 w
      simp only [Finsupp.zero_apply, neg_zero] at hw
      change 0 ≤ -(w.valuation (QfFuncField F) g).log at hw
      have hv_ne : w.valuation (QfFuncField F) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
      rw [← WithZero.exp_log hv_ne, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
  · rintro ⟨a, rfl⟩ hg0 w
    have ha0 : a ≠ 0 := by rintro rfl; exact hg0 (map_zero _)
    have heq : Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a) hg0 =
        Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
          (fun h0 => ha0 (affToFuncField_injective F (by rwa [map_zero]))) := rfl
    rw [heq, ordAt_fin_algebraMap w ha0]
    simp

private lemma affRRSpace_quot_finrank_le {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Div F} (hE : 0 ≤ E) (hinf : ∀ p : InfPlace, E (Place.inf p) = 0) :
    let A0 : Submodule F (affRRSpace E) := (affRRSpace (0 : Div F)).comap (affRRSpace E).subtype
    FiniteDimensional F (affRRSpace E ⧸ A0) ∧
    Module.finrank F (affRRSpace E ⧸ A0) ≤ (degDiv E).toNat := by
  have haux : ∀ (n : ℕ) (E : Div F), 0 ≤ E → (∀ p : InfPlace, E (Place.inf p) = 0) →
      (degDiv E).toNat = n →
      let A0 : Submodule F (affRRSpace E) := (affRRSpace (0 : Div F)).comap (affRRSpace E).subtype
      FiniteDimensional F (affRRSpace E ⧸ A0) ∧
      Module.finrank F (affRRSpace E ⧸ A0) ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E hE hinf hn A0
      by_cases hE0 : E = 0
      · subst hE0
        have htop : A0 = ⊤ := by
          ext ⟨x, hx⟩; simp [A0]
        have _ : Subsingleton (affRRSpace (0 : Div F) ⧸ A0) := by
          rw [htop]; infer_instance
        exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; omega⟩
      · have hex : ∃ w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F), 0 < E (Place.fin w) := by
          by_contra h; push Not at h
          apply hE0; ext v; cases v with
          | inl w => exact le_antisymm (h w) (hE (Place.fin w))
          | inr p => exact hinf p
        rcases hex with ⟨w, hw⟩
        let E' : Div F := E - Finsupp.single (Place.fin w) 1
        have hE' : 0 ≤ E' := fun u => by
          simp only [E', Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply]
          have hEu : (0 : ℤ) ≤ E u := hE u
          split_ifs with h
          · subst h; omega
          · omega
        have hinf' : ∀ p : InfPlace, E' (Place.inf p) = 0 := fun p => by
          simp [E', hinf p, Place.fin, Place.inf]
        have hEq : E = E' + Finsupp.single (Place.fin w) 1 := by simp [E']
        have hnn' := degDiv_nonneg_of_nonneg hE'
        have hpos := placeDeg_pos (Place.fin w)
        have hdeg_eq : degDiv E = degDiv E' + (placeDeg (Place.fin w) : ℤ) := by
          rw [hEq, map_add, degDiv_single]; ring
        have hlt : (degDiv E').toNat < n := by omega
        obtain ⟨hfd', hle'⟩ := ih _ hlt E' hE' hinf' rfl
        have hle_sub : affRRSpace E' ≤ affRRSpace E := fun f hf hf0 u => by
          have h1 := hf hf0 u
          have hu : E' (Place.fin u) ≤ E (Place.fin u) := by
            rw [hEq]; simp [Finsupp.single_apply]; split_ifs <;> omega
          omega
        -- Build linear map `φ : affRRSpace E →ₗ[F] (QfAffRing F ⧸ w.asIdeal)` with `ker φ = affRRSpace E'`!
        have _ : Module.Finite F (QfAffRing F ⧸ w.asIdeal) := qfAffRing_quot_finite w.asIdeal
        obtain ⟨π, hπ_ne, hπ_ord⟩ := exists_uniformizer_fin w
        let uπ : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
          (fun h => hπ_ne (affToFuncField_injective F (by rwa [map_zero])))
        let m : ℤ := E (Place.fin w)
        have hnn_m : ∀ f : affRRSpace E, ∀ h0 : f.1 * (uπ : QfFuncField F) ^ m ≠ 0,
            0 ≤ ordAt (Place.fin w) (Units.mk0 (f.1 * (uπ : QfFuncField F) ^ m) h0) := by
          intro f h0
          have hf0 : f.1 ≠ 0 := left_ne_zero_of_mul h0
          have hu_eq : Units.mk0 (f.1 * (uπ : QfFuncField F) ^ m) h0 = Units.mk0 f.1 hf0 * uπ ^ m := by
            ext; simp
          rw [hu_eq, ordAt_mul, ordAt_zpow, hπ_ord, mul_one]
          have := f.2 hf0 w; omega
        let φ : affRRSpace E →ₗ[F] (QfAffRing F ⧸ w.asIdeal) :=
          { toFun := fun f => resAtFin w (f.1 * (uπ : QfFuncField F) ^ m)
            map_add' := fun f g => by
              change resAtFin w ((f.1 + g.1) * (uπ : QfFuncField F) ^ m) = _
              rw [add_mul]; exact resAtFin_add w (hnn_m f) (hnn_m g)
            map_smul' := fun c f => by
              change resAtFin w ((c • f.1) * (uπ : QfFuncField F) ^ m) = c • _
              rw [smul_mul_assoc]; exact resAtFin_smul w c (hnn_m f) }
        have hker_φ : LinearMap.ker φ = (affRRSpace E').comap (affRRSpace E).subtype := by
          ext ⟨f, hf⟩
          simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, φ,
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [resAtFin_eq_zero_iff w (hnn_m ⟨f, hf⟩)]
          constructor
          · intro h1 hf0 u
            by_cases hu : u = w
            · subst hu
              have h0 : f * (uπ : QfFuncField F) ^ m ≠ 0 := mul_ne_zero hf0 (zpow_ne_zero m uπ.ne_zero)
              have hge1 := h1 h0
              have hu_eq : Units.mk0 (f * (uπ : QfFuncField F) ^ m) h0 = Units.mk0 f hf0 * uπ ^ m := by
                ext; simp
              rw [hu_eq, ordAt_mul, ordAt_zpow, hπ_ord, mul_one] at hge1
              simp only [E', Finsupp.sub_apply, Finsupp.single_eq_same]; omega
            · have hge := hf hf0 u
              have hne : Place.fin w ≠ Place.fin u := fun h => hu (Sum.inl.inj h).symm
              simp only [E', Finsupp.sub_apply, Finsupp.single_apply, hne, ↓reduceIte, sub_zero]
              exact hge
          · intro hmem h0
            have hf0 : f ≠ 0 := left_ne_zero_of_mul h0
            have hu_eq : Units.mk0 (f * (uπ : QfFuncField F) ^ m) h0 = Units.mk0 f hf0 * uπ ^ m := by
              ext; simp
            rw [hu_eq, ordAt_mul, ordAt_zpow, hπ_ord, mul_one]
            have hge := hmem hf0 w
            simp only [E', Finsupp.sub_apply, Finsupp.single_eq_same] at hge
            omega
        -- Descend `φ` to `φ̄ : (affRRSpace E ⧸ A0) →ₗ[F] (QfAffRing F ⧸ w.asIdeal)`!
        have hA0_le : A0 ≤ LinearMap.ker φ := by
          rw [hker_φ]
          intro ⟨f, hf⟩ hf0
          exact fun hfne u => le_trans (neg_le_neg (hE' (Place.fin u))) (hf0 hfne u)
        let φbar : (affRRSpace E ⧸ A0) →ₗ[F] (QfAffRing F ⧸ w.asIdeal) :=
          Submodule.liftQ A0 φ hA0_le
        -- Kernel of `φbar` is isomorphic to `affRRSpace E' ⧸ A0'`!
        let A0' : Submodule F (affRRSpace E') := (affRRSpace (0 : Div F)).comap (affRRSpace E').subtype
        let incl : affRRSpace E' →ₗ[F] affRRSpace E := Submodule.inclusion hle_sub
        let ψ : (affRRSpace E' ⧸ A0') →ₗ[F] LinearMap.ker φbar :=
          Submodule.liftQ A0'
            ((A0.mkQ.comp incl).codRestrict (LinearMap.ker φbar) (fun x => by
              change φ (incl x) = 0
              rw [← LinearMap.mem_ker, hker_φ]
              exact x.2))
            (fun x hx => Subtype.ext (by
              change A0.mkQ (incl x) = 0
              rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              exact hx))
        have hψ_surj : Function.Surjective ψ := by
          rintro ⟨q, hq⟩
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective A0 q
          have hx : x ∈ LinearMap.ker φ := hq
          rw [hker_φ] at hx
          refine ⟨Submodule.Quotient.mk ⟨x.1, hx⟩, Subtype.ext rfl⟩
        have _ : FiniteDimensional F (affRRSpace E' ⧸ A0') := hfd'
        have _ : FiniteDimensional F (LinearMap.ker φbar) :=
          Module.Finite.of_surjective ψ hψ_surj
        have hker_dim : Module.finrank F (LinearMap.ker φbar) ≤
            Module.finrank F (affRRSpace E' ⧸ A0') :=
          LinearMap.finrank_le_finrank_of_surjective hψ_surj
        have _ : FiniteDimensional F ((affRRSpace E ⧸ A0) ⧸ LinearMap.ker φbar) :=
          φbar.quotKerEquivRange.symm.finiteDimensional
        have _ : FiniteDimensional F (affRRSpace E ⧸ A0) :=
          Module.Finite.of_submodule_quotient (LinearMap.ker φbar)
        refine ⟨inferInstance, ?_⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker φbar
        have hrg : Module.finrank F (LinearMap.range φbar) ≤ placeDeg (Place.fin w) :=
          Submodule.finrank_le _
        have hle'' : Module.finrank F (affRRSpace E' ⧸ A0') ≤ (degDiv E').toNat := hle'
        omega
  exact haux (degDiv E).toNat E hE hinf rfl

/-- **Residue-Trace Upper Bound on `Q_f`**:
For every nonzero effective divisor `E > 0`, `dim L(H_Z + E) ≤ deg E + 2`! -/
theorem finrank_rrSpace_H_Z_add_le {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Div F} (hE : 0 ≤ E) (hE_ne : E ≠ 0) :
    Module.finrank F (rrSpace (H_Z F + E)) ≤ (degDiv E).toNat + 2 := by
  -- Split `E = E_fin + E_inf`
  let Efin : Div F := E.filter fun v => v.isLeft
  have hEfin_apply_fin : ∀ w, Efin (Place.fin w) = E (Place.fin w) := fun w => by
    simp [Efin, Place.fin, Finsupp.filter_apply]
  have hEfin_apply_inf : ∀ p, Efin (Place.inf p) = 0 := fun p => by
    simp [Efin, Place.inf]
  have hEfin_nn : 0 ≤ Efin := fun v => by
    cases v with
    | inl w => rw [hEfin_apply_fin]; exact hE (Place.fin w)
    | inr p => rw [hEfin_apply_inf]; exact le_refl 0
  let n0 : ℕ := (E (Place.inf .P0)).toNat
  let n1 : ℕ := (E (Place.inf .P1)).toNat
  let n2 : ℕ := (E (Place.inf .P2)).toNat
  have hE_split : E = Efin + (n0 : ℤ) • Finsupp.single (Place.inf .P0) 1 +
      (n1 : ℤ) • Finsupp.single (Place.inf .P1) 1 +
      (n2 : ℤ) • Finsupp.single (Place.inf .P2) 1 := by
    ext v
    cases v with
    | inl w => simp [hEfin_apply_fin, Place.fin, Place.inf]
    | inr p =>
      have h0 : (0 : ℤ) ≤ E (Place.inf .P0) := hE (Place.inf .P0)
      have h1 : (0 : ℤ) ≤ E (Place.inf .P1) := hE (Place.inf .P1)
      have h2 : (0 : ℤ) ≤ E (Place.inf .P2) := hE (Place.inf .P2)
      cases p <;> simp [hEfin_apply_inf, Place.inf, n0, n1, n2] <;> omega
  have hdeg_split : (degDiv E).toNat = (degDiv Efin).toNat + n0 + n1 + n2 := by
    have hnn_fin := degDiv_nonneg_of_nonneg hEfin_nn
    have h1 := congrArg degDiv hE_split
    simp only [map_add, map_zsmul, degDiv_single, placeDeg, Nat.cast_one, mul_one, smul_eq_mul] at h1
    omega
  -- Quotient `Qfin = affRRSpace Efin ⧸ A0`
  let A0 : Submodule F (affRRSpace Efin) := (affRRSpace (0 : Div F)).comap (affRRSpace Efin).subtype
  obtain ⟨hfdQ, hdimQ⟩ := affRRSpace_quot_finrank_le hEfin_nn hEfin_apply_inf
  have _ : FiniteDimensional F (affRRSpace Efin ⧸ A0) := hfdQ
  have hdimQ' : Module.finrank F (affRRSpace Efin ⧸ A0) ≤ (degDiv Efin).toNat := hdimQ
  -- Codomain `W = Qfin × (Fin n0 → F) × (Fin n1 → F) × (Fin n2 → F)`
  let W := (affRRSpace Efin ⧸ A0) × (Fin n0 → F) × (Fin n1 → F) × (Fin n2 → F)
  have hW_dim : Module.finrank F W ≤ (degDiv E).toNat := by
    simp only [W, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega
  -- Inclusion `rrSpace (H_Z + E) →ₗ[F] affRRSpace Efin`
  have hinc_mem : ∀ g : rrSpace (H_Z F + E), g.1 ∈ affRRSpace Efin := fun g hg0 w => by
    have h1 := g.2 hg0 (Place.fin w)
    rw [hEfin_apply_fin]
    simpa [H_Z_apply_fin] using h1
  let qMap : rrSpace (H_Z F + E) →ₗ[F] (affRRSpace Efin ⧸ A0) :=
    { toFun := fun g => Submodule.Quotient.mk ⟨g.1, hinc_mem g⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Infinite principal-part linear maps `g ↦ (j ↦ coeff (1 - j) (infEmb p (g / Q_X)))`
  let infMap (p : InfPlace) (n : ℕ) : rrSpace (H_Z F + E) →ₗ[F] (Fin n → F) :=
    { toFun := fun g j => (infEmb F p (g.1 / Q_X_func F)).coeff (1 - (j.1 : ℤ))
      map_add' := fun g1 g2 => by
        ext j; change (infEmb F p ((g1.1 + g2.1) / Q_X_func F)).coeff _ = _
        rw [add_div, map_add, HahnSeries.coeff_add]; rfl
      map_smul' := fun c g => by
        ext j; change (infEmb F p ((c • g.1) / Q_X_func F)).coeff _ = c * _
        rw [smul_div_assoc, Algebra.smul_def, map_mul, infEmb_algebraMap_F, HahnSeries.C_apply,
          HahnSeries.coeff_single_mul, sub_zero] }
  let Φ : rrSpace (H_Z F + E) →ₗ[F] W :=
    qMap.prod ((infMap .P0 n0).prod ((infMap .P1 n1).prod (infMap .P2 n2)))
  -- Order lower bound for `infEmb p (g / Q_X)`: `≥ 2 - n_p`!
  rcases infEmb_Q_X_orders F with ⟨hQX0, hQX1, hQX2⟩
  have hord_div : ∀ (g : rrSpace (H_Z F + E)) (hg0 : g.1 ≠ 0) (p : InfPlace),
      2 - (E (Place.inf p)) ≤ (infEmb F p (g.1 / Q_X_func F)).order := by
    intro g hg0 p
    have hg_ne : infEmb F p g.1 ≠ 0 := fun h => hg0 (infEmb_injective F p (by rwa [map_zero]))
    have hqx_ne : infEmb F p (Q_X_func F) ≠ 0 := fun h =>
      Q_X_func_ne_zero F (infEmb_injective F p (by rwa [map_zero]))
    have hdiv_ne : infEmb F p g.1 / infEmb F p (Q_X_func F) ≠ 0 := div_ne_zero hg_ne hqx_ne
    have hmul : (infEmb F p g.1 / infEmb F p (Q_X_func F)) * infEmb F p (Q_X_func F) = infEmb F p g.1 :=
      div_mul_cancel₀ _ hqx_ne
    have hord := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul hdiv_ne hqx_ne] at hord
    rw [map_div₀]
    have hge := g.2 hg0 (Place.inf p)
    simp only [Finsupp.add_apply] at hge
    change -(H_Z F (Place.inf p) + E (Place.inf p)) ≤ (infEmb F p g.1).order at hge
    cases p with
    | P0 => rw [H_Z_apply_P0] at hge; rw [hQX0] at hord; omega
    | P1 => rw [H_Z_apply_P1] at hge; rw [hQX1] at hord; omega
    | P2 => rw [H_Z_apply_P2] at hge; rw [hQX2] at hord; omega
  -- Identify `ker Φ = (rrSpace (H_Z F)).comap subtype` (dimension 3!)
  have hker_Φ : LinearMap.ker Φ = (rrSpace (H_Z F)).comap (rrSpace (H_Z F + E)).subtype := by
    ext ⟨g, hg⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    have hΦ_zero : Φ ⟨g, hg⟩ = 0 ↔ qMap ⟨g, hg⟩ = 0 ∧ infMap .P0 n0 ⟨g, hg⟩ = 0 ∧
        infMap .P1 n1 ⟨g, hg⟩ = 0 ∧ infMap .P2 n2 ⟨g, hg⟩ = 0 := by
      change (qMap ⟨g, hg⟩, infMap .P0 n0 ⟨g, hg⟩, infMap .P1 n1 ⟨g, hg⟩, infMap .P2 n2 ⟨g, hg⟩) =
        (0, 0, 0, 0) ↔ _
      simp [Prod.mk.injEq]
    rw [hΦ_zero]
    constructor
    · rintro ⟨hq0, hc0, hc1, hc2⟩ hg0 v
      cases v with
      | inl w =>
        have hmemA0 : (⟨g, hinc_mem ⟨g, hg⟩⟩ : affRRSpace Efin) ∈ A0 :=
          (Submodule.Quotient.mk_eq_zero A0).mp hq0
        have hw := hmemA0 hg0 w
        simpa [H_Z_apply_fin] using hw
      | inr p =>
        -- All coefficients of `infEmb p (g / Q_X)` at `2 - n_p .. 1` vanish, so `order ≥ 2`!
        have hge2 : (2 : ℤ) ≤ (infEmb F p (g / Q_X_func F)).order := by
          have hord_lb := hord_div ⟨g, hg⟩ hg0 p
          have hne_s : infEmb F p (g / Q_X_func F) ≠ 0 := fun h =>
            div_ne_zero hg0 (Q_X_func_ne_zero F) (infEmb_injective F p (by rwa [map_zero]))
          by_contra hlt2
          push Not at hlt2
          set k := (infEmb F p (g / Q_X_func F)).order
          have hcoeff_ne : (infEmb F p (g / Q_X_func F)).coeff k ≠ 0 :=
            HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hne_s).symm
          apply hcoeff_ne
          have hEp_nn : (0 : ℤ) ≤ E (Place.inf p) := hE (Place.inf p)
          have hidx : (1 : ℤ) - ((1 - k).toNat : ℤ) = k := by omega
          cases p with
          | P0 =>
            have hkn : (1 - k).toNat < n0 := by omega
            have h1 := congrFun hc0 ⟨(1 - k).toNat, hkn⟩
            change (infEmb F .P0 (g / Q_X_func F)).coeff (1 - ((1 - k).toNat : ℤ)) = 0 at h1
            rwa [hidx] at h1
          | P1 =>
            have hkn : (1 - k).toNat < n1 := by omega
            have h1 := congrFun hc1 ⟨(1 - k).toNat, hkn⟩
            change (infEmb F .P1 (g / Q_X_func F)).coeff (1 - ((1 - k).toNat : ℤ)) = 0 at h1
            rwa [hidx] at h1
          | P2 =>
            have hkn : (1 - k).toNat < n2 := by omega
            have h1 := congrFun hc2 ⟨(1 - k).toNat, hkn⟩
            change (infEmb F .P2 (g / Q_X_func F)).coeff (1 - ((1 - k).toNat : ℤ)) = 0 at h1
            rwa [hidx] at h1
        have hg_ne : infEmb F p g ≠ 0 := fun h => hg0 (infEmb_injective F p (by rwa [map_zero]))
        have hqx_ne : infEmb F p (Q_X_func F) ≠ 0 := fun h =>
          Q_X_func_ne_zero F (infEmb_injective F p (by rwa [map_zero]))
        have hmul : infEmb F p (g / Q_X_func F) * infEmb F p (Q_X_func F) = infEmb F p g := by
          rw [map_div₀, div_mul_cancel₀ _ hqx_ne]
        have hord := congrArg HahnSeries.order hmul
        rw [HahnSeries.order_mul (by rw [map_div₀]; exact div_ne_zero hg_ne hqx_ne) hqx_ne] at hord
        change -H_Z F (Place.inf p) ≤ (infEmb F p g).order
        cases p with
        | P0 => rw [H_Z_apply_P0]; rw [hQX0] at hord; omega
        | P1 => rw [H_Z_apply_P1]; rw [hQX1] at hord; omega
        | P2 => rw [H_Z_apply_P2]; rw [hQX2] at hord; omega
    · intro hmem
      refine ⟨(Submodule.Quotient.mk_eq_zero A0).mpr (fun hg0 w => by
        simpa [H_Z_apply_fin] using hmem hg0 (Place.fin w)), ?_, ?_, ?_⟩
      · ext j
        change (infEmb F .P0 (g / Q_X_func F)).coeff (1 - (j.1 : ℤ)) = 0
        by_cases hg0 : g = 0
        · subst hg0; simp
        · have hge := hmem hg0 (Place.inf .P0)
          rw [H_Z_apply_P0] at hge
          have hqx_ne : infEmb F .P0 (Q_X_func F) ≠ 0 := fun h =>
            Q_X_func_ne_zero F (infEmb_injective F .P0 (by rwa [map_zero]))
          have hg_ne : infEmb F .P0 g ≠ 0 := fun h => hg0 (infEmb_injective F .P0 (by rwa [map_zero]))
          have hmul : infEmb F .P0 (g / Q_X_func F) * infEmb F .P0 (Q_X_func F) = infEmb F .P0 g := by
            rw [map_div₀, div_mul_cancel₀ _ hqx_ne]
          have hord := congrArg HahnSeries.order hmul
          rw [HahnSeries.order_mul (by rw [map_div₀]; exact div_ne_zero hg_ne hqx_ne) hqx_ne, hQX0] at hord
          change -2 ≤ (infEmb F .P0 g).order at hge
          exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      · ext j
        change (infEmb F .P1 (g / Q_X_func F)).coeff (1 - (j.1 : ℤ)) = 0
        by_cases hg0 : g = 0
        · subst hg0; simp
        · have hge := hmem hg0 (Place.inf .P1)
          rw [H_Z_apply_P1] at hge
          have hqx_ne : infEmb F .P1 (Q_X_func F) ≠ 0 := fun h =>
            Q_X_func_ne_zero F (infEmb_injective F .P1 (by rwa [map_zero]))
          have hg_ne : infEmb F .P1 g ≠ 0 := fun h => hg0 (infEmb_injective F .P1 (by rwa [map_zero]))
          have hmul : infEmb F .P1 (g / Q_X_func F) * infEmb F .P1 (Q_X_func F) = infEmb F .P1 g := by
            rw [map_div₀, div_mul_cancel₀ _ hqx_ne]
          have hord := congrArg HahnSeries.order hmul
          rw [HahnSeries.order_mul (by rw [map_div₀]; exact div_ne_zero hg_ne hqx_ne) hqx_ne, hQX1] at hord
          change -1 ≤ (infEmb F .P1 g).order at hge
          exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      · ext j
        change (infEmb F .P2 (g / Q_X_func F)).coeff (1 - (j.1 : ℤ)) = 0
        by_cases hg0 : g = 0
        · subst hg0; simp
        · have hge := hmem hg0 (Place.inf .P2)
          rw [H_Z_apply_P2] at hge
          have hqx_ne : infEmb F .P2 (Q_X_func F) ≠ 0 := fun h =>
            Q_X_func_ne_zero F (infEmb_injective F .P2 (by rwa [map_zero]))
          have hg_ne : infEmb F .P2 g ≠ 0 := fun h => hg0 (infEmb_injective F .P2 (by rwa [map_zero]))
          have hmul : infEmb F .P2 (g / Q_X_func F) * infEmb F .P2 (Q_X_func F) = infEmb F .P2 g := by
            rw [map_div₀, div_mul_cancel₀ _ hqx_ne]
          have hord := congrArg HahnSeries.order hmul
          rw [HahnSeries.order_mul (by rw [map_div₀]; exact div_ne_zero hg_ne hqx_ne) hqx_ne, hQX2] at hord
          change -1 ≤ (infEmb F .P2 g).order at hge
          exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  -- Kernel has dimension `3`!
  have hker_dim : Module.finrank F (LinearMap.ker Φ) = 3 := by
    rw [hker_Φ]
    have hle_HZ : rrSpace (H_Z F) ≤ rrSpace (H_Z F + E) :=
      rrSpace_mono (by intro v; have hEv : (0 : ℤ) ≤ E v := hE v; simp only [Finsupp.add_apply]; omega)
    let eK : (rrSpace (H_Z F)).comap (rrSpace (H_Z F + E)).subtype ≃ₗ[F] rrSpace (H_Z F) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hle_HZ y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eK.finrank_eq, show H_Z F = 1 • H_Z F by simp, ← (toFuncFieldEquivRRSpace 1).finrank_eq,
      Module.finrank_pi, card_reducedMon 1, length_reducedMonList_1]
  -- Construct nonzero linear functional `Λ : W →ₗ[F] F` vanishing on `range Φ`!
  let resQ : (affRRSpace Efin ⧸ A0) →ₗ[F] F :=
    Submodule.liftQ A0 ((resFunc F).comp (affRRSpace Efin).subtype) (fun ⟨g, hg⟩ hA => by
      have hg_rng : g ∈ Set.range (algebraMap (QfAffRing F) (QfFuncField F)) := by
        rw [← affRRSpace_zero_eq_range]; exact hA
      rcases hg_rng with ⟨a, rfl⟩
      exact resFunc_affRing a)
  let pick0 (n : ℕ) : (Fin n → F) →ₗ[F] F :=
    if h : 0 < n then LinearMap.proj ⟨0, h⟩ else 0
  let Λ : W →ₗ[F] F :=
    { toFun := fun x => resQ x.1 - pick0 n0 x.2.1 - pick0 n1 x.2.2.1 - pick0 n2 x.2.2.2
      map_add' := fun x y => by
        change resQ (x.1 + y.1) - pick0 n0 (x.2.1 + y.2.1) - pick0 n1 (x.2.2.1 + y.2.2.1) -
          pick0 n2 (x.2.2.2 + y.2.2.2) = _
        rw [map_add, map_add, map_add, map_add]; ring
      map_smul' := fun c x => by
        change resQ (c • x.1) - pick0 n0 (c • x.2.1) - pick0 n1 (c • x.2.2.1) -
          pick0 n2 (c • x.2.2.2) = c * _
        rw [map_smul, map_smul, map_smul, map_smul]
        simp only [smul_eq_mul]; ring }
  have hΛ_comp : ∀ g : rrSpace (H_Z F + E), Λ (Φ g) = 0 := by
    intro g
    have hpick : ∀ (p : InfPlace) (n : ℕ), (E (Place.inf p)).toNat = n →
        pick0 n (infMap p n g) = (infEmb F p (g.1 / Q_X_func F)).coeff 1 := by
      intro p n hn
      by_cases hpos : 0 < n
      · simp [pick0, hpos, infMap]
      · simp only [pick0, hpos, ↓reduceDIte, LinearMap.zero_apply]
        by_cases hg0 : g.1 = 0
        · rw [hg0]; simp
        · have hlb := hord_div g hg0 p
          have hEp_nn : (0 : ℤ) ≤ E (Place.inf p) := hE (Place.inf p)
          have hEp0 : E (Place.inf p) = 0 := by omega
          rw [hEp0, sub_zero] at hlb
          exact (HahnSeries.coeff_eq_zero_of_lt_order (by omega)).symm
    change resFunc F g.1 - pick0 n0 (infMap .P0 n0 g) - pick0 n1 (infMap .P1 n1 g) -
        pick0 n2 (infMap .P2 n2 g) = 0
    rw [resFunc_eq_sum_inf g.1, hpick .P0 n0 rfl, hpick .P1 n1 rfl, hpick .P2 n2 rfl]
    ring
  have hΛ_ne : Λ ≠ 0 := by
    by_cases h0 : 0 < n0
    · intro hΛ0
      have hv := congrArg (fun f : W →ₗ[F] F => f (0, Pi.single ⟨0, h0⟩ 1, 0, 0)) hΛ0
      simp [Λ, pick0, h0] at hv
    · by_cases h1 : 0 < n1
      · intro hΛ0
        have hv := congrArg (fun f : W →ₗ[F] F => f (0, 0, Pi.single ⟨0, h1⟩ 1, 0)) hΛ0
        simp [Λ, pick0, h1] at hv
      · by_cases h2 : 0 < n2
        · intro hΛ0
          have hv := congrArg (fun f : W →ₗ[F] F => f (0, 0, 0, Pi.single ⟨0, h2⟩ 1)) hΛ0
          simp [Λ, pick0, h2] at hv
        · -- All `n_p = 0`, so `Efin ≠ 0`; pick `w` with `E(fin w) ≥ 1`, construct `g ∈ w⁻¹ \ QfAffRing F`!
          have hex_w : ∃ w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F), 0 < E (Place.fin w) := by
            by_contra hall; push Not at hall
            apply hE_ne; ext v; cases v with
            | inl w => exact le_antisymm (hall w) (hE (Place.fin w))
            | inr p =>
              have hp : (0 : ℤ) ≤ E (Place.inf p) := hE (Place.inf p)
              change E (Place.inf p) = 0
              cases p <;> omega
          rcases hex_w with ⟨w, hw_pos⟩
          obtain ⟨a, ha_mem, ha_ne⟩ := (Submodule.ne_bot_iff w.asIdeal).mp w.ne_bot
          obtain ⟨B, hB_eq⟩ := Ideal.dvd_iff_le.mpr
            ((Ideal.span_singleton_le_iff_mem w.asIdeal).mpr ha_mem)
          have hnotle : ¬ (B ≤ Ideal.span ({a} : Set (QfAffRing F))) := by
            intro hBle
            have hle : Ideal.span ({a} : Set (QfAffRing F)) ≤ B := by
              rw [hB_eq]; exact Ideal.mul_le_right
            have hEq : B = Ideal.span ({a} : Set (QfAffRing F)) := le_antisymm hBle hle
            have hmul : w.asIdeal * B = ⊤ * B := by rw [← hB_eq, hEq, Ideal.top_mul]
            have hB_ne : B ≠ ⊥ := by rw [hEq]; exact mt Ideal.span_singleton_eq_bot.mp ha_ne
            exact w.isPrime.ne_top (mul_right_cancel₀ hB_ne hmul)
          rw [IsConcreteLE.not_le_iff_exists] at hnotle
          rcases hnotle with ⟨b, hbB, hb_not⟩
          let g0 : QfFuncField F := algebraMap (QfAffRing F) (QfFuncField F) b /
              algebraMap (QfAffRing F) (QfFuncField F) a
          have hg0_not_aff : g0 ∉ (algebraMap (QfAffRing F) (QfFuncField F)).range := by
            rintro ⟨c, hc⟩
            apply hb_not
            rw [Ideal.mem_span_singleton]
            refine ⟨c, ?_⟩
            apply affToFuncField_injective F
            have ha_ff : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
              fun h => ha_ne (affToFuncField_injective F (by rwa [map_zero]))
            change algebraMap (QfAffRing F) (QfFuncField F) b =
              algebraMap (QfAffRing F) (QfFuncField F) (a * c)
            rw [map_mul, mul_comm, hc]
            exact (div_mul_cancel₀ _ ha_ff).symm
          -- Show `∀ x ∈ w.asIdeal, algebraMap x * g0 ∈ range(algebraMap)`!
          have hx_mul : ∀ x ∈ w.asIdeal,
              algebraMap (QfAffRing F) (QfFuncField F) x * g0 ∈
                (algebraMap (QfAffRing F) (QfFuncField F)).range := by
            intro x hx
            have hxb : x * b ∈ Ideal.span ({a} : Set (QfAffRing F)) := by
              rw [hB_eq]; exact Ideal.mul_mem_mul hx hbB
            rw [Ideal.mem_span_singleton] at hxb
            rcases hxb with ⟨d, hd⟩
            refine ⟨d, ?_⟩
            have ha_ff : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
              fun h => ha_ne (affToFuncField_injective F (by rwa [map_zero]))
            rw [show g0 = algebraMap (QfAffRing F) (QfFuncField F) b /
              algebraMap (QfAffRing F) (QfFuncField F) a from rfl,
              mul_div_assoc', ← map_mul, hd, mul_comm a d, map_mul, mul_div_cancel_right₀ _ ha_ff]
          -- Hence `∀ c : QfAffRing F, algebraMap c * g0 ∈ affRRSpace Efin`!
          have hcg_mem : ∀ c : QfAffRing F,
              algebraMap (QfAffRing F) (QfFuncField F) c * g0 ∈ affRRSpace Efin := by
            intro c hcg0 u
            have hc0 : c ≠ 0 := by rintro rfl; exact hcg0 (by simp)
            have hg0_ne : g0 ≠ 0 := right_ne_zero_of_mul hcg0
            rw [hEfin_apply_fin]
            by_cases hu : u = w
            · rw [hu]
              obtain ⟨π, hπ_ne, hπ_ord⟩ := exists_uniformizer_fin w
              have hπ_mem : π ∈ w.asIdeal := by
                by_contra hnot
                have hndvd : ¬ (w.asIdeal ∣ Ideal.span ({π} : Set (QfAffRing F))) := by
                  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hnot
                rw [ordAt_fin_algebraMap w hπ_ne, multiplicity_eq_zero_of_not_dvd hndvd] at hπ_ord
                norm_num at hπ_ord
              obtain ⟨d, hd⟩ := hx_mul π hπ_mem
              let uπ : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
                (fun h => hπ_ne (affToFuncField_injective F (by rwa [map_zero])))
              let uprod := uπ * Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) c * g0) hcg0
              have hprod_eq : (uprod : QfFuncField F) =
                  algebraMap (QfAffRing F) (QfFuncField F) (c * d) := by
                change algebraMap _ _ π * (algebraMap _ _ c * g0) = algebraMap _ _ (c * d)
                rw [map_mul, hd]; ring
              have hcd_ne : c * d ≠ 0 := by
                rintro h0; rw [h0, map_zero] at hprod_eq; exact uprod.ne_zero hprod_eq
              have h1 : ordAt (Place.fin w) uprod =
                  ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (c * d))
                    (fun h => hcd_ne (affToFuncField_injective F (by rwa [map_zero])))) := by
                congr 1; ext; exact hprod_eq
              rw [ordAt_mul, hπ_ord, ordAt_fin_algebraMap w hcd_ne] at h1
              omega
            · have hnotle_w : ¬ (w.asIdeal ≤ u.asIdeal) := by
                intro hle
                have hmax_w : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
                have heq : w.asIdeal = u.asIdeal := hmax_w.eq_of_le u.isPrime.ne_top hle
                exact hu (IsDedekindDomain.HeightOneSpectrum.ext heq).symm
              rw [IsConcreteLE.not_le_iff_exists] at hnotle_w
              rcases hnotle_w with ⟨x, hxw, hxu⟩
              have hx_ne : x ≠ 0 := by rintro rfl; exact hxu (Ideal.zero_mem _)
              obtain ⟨d, hd⟩ := hx_mul x hxw
              let ux : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) x)
                (fun h => hx_ne (affToFuncField_injective F (by rwa [map_zero])))
              have hx_ord : ordAt (Place.fin u) ux = 0 := by
                rw [ordAt_fin_algebraMap u hx_ne]
                have hndvd : ¬ (u.asIdeal ∣ Ideal.span ({x} : Set (QfAffRing F))) := by
                  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hxu
                rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl
              let uprod := ux * Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) c * g0) hcg0
              have hprod_eq : (uprod : QfFuncField F) =
                  algebraMap (QfAffRing F) (QfFuncField F) (c * d) := by
                change algebraMap _ _ x * (algebraMap _ _ c * g0) = algebraMap _ _ (c * d)
                rw [map_mul, hd]; ring
              have hcd_ne : c * d ≠ 0 := by
                rintro h0; rw [h0, map_zero] at hprod_eq; exact uprod.ne_zero hprod_eq
              have h1 : ordAt (Place.fin u) uprod =
                  ordAt (Place.fin u) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (c * d))
                    (fun h => hcd_ne (affToFuncField_injective F (by rwa [map_zero])))) := by
                congr 1; ext; exact hprod_eq
              rw [ordAt_mul, hx_ord, zero_add, ordAt_fin_algebraMap u hcd_ne] at h1
              have hEu : (0 : ℤ) ≤ E (Place.fin u) := hE (Place.fin u)
              omega
          obtain ⟨c, hc_res⟩ := exists_resFunc_mul_ne_zero hg0_not_aff
          intro hΛ0
          have hv := congrArg (fun f : W →ₗ[F] F =>
            f (Submodule.Quotient.mk ⟨algebraMap (QfAffRing F) (QfFuncField F) c * g0, hcg_mem c⟩,
              0, 0, 0)) hΛ0
          simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, map_zero, sub_zero,
            resQ, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.coe_subtype] at hv
          exact hc_res hv
  -- Combine rank-nullity on `Φ` and `Λ`!
  have hrg_le : LinearMap.range Φ ≤ LinearMap.ker Λ := by
    rintro _ ⟨g, rfl⟩; exact hΛ_comp g
  have hΛ_rg_pos : 1 ≤ Module.finrank F (LinearMap.range Λ) := by
    by_contra h0
    have hbot : LinearMap.range Λ = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    apply hΛ_ne
    refine LinearMap.ext fun x => ?_
    have : Λ x ∈ (⊥ : Submodule F F) := hbot ▸ LinearMap.mem_range_self Λ x
    exact this
  have hΛ_rn := LinearMap.finrank_range_add_finrank_ker Λ
  have hΦ_rn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrg_dim : Module.finrank F (LinearMap.range Φ) ≤ Module.finrank F (LinearMap.ker Λ) :=
    Submodule.finrank_mono hrg_le
  omega

/-- **Exact Dimension Formula for `homSpace d E`**:
Whenever `E ≥ 0` and `4 * d ≥ (degDiv E).toNat + 7` (in particular `d = 4, deg E = 8` gives `6`!),
`finrank F (homSpace d E) = 4 * d - 2 - (degDiv E).toNat`! -/
theorem finrank_homSpace_eq (d : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Div F} (hE : 0 ≤ E) (hd : (degDiv E).toNat + 7 ≤ 4 * d) :
    Module.finrank F (homSpace d E) = 4 * d - 2 - (degDiv E).toNat := by
  have hd2 : 2 ≤ d := by omega
  have hnn := degDiv_nonneg_of_nonneg hE
  have hlb : 4 * d - 2 - (degDiv E).toNat ≤ Module.finrank F (homSpace d E) := by
    have h := finrank_homSpace_ge d hd2 hE
    omega
  -- Pick nonzero `h ∈ homSpace (d - 1) E`!
  have hdim_h : 0 < Module.finrank F (homSpace (d - 1) E) := by
    by_cases hd_eq2 : d = 2
    · subst hd_eq2
      have h1 := finrank_homSpace_one_ge hE
      change 0 < Module.finrank F (homSpace 1 E)
      omega
    · have h1 := finrank_homSpace_ge (d - 1) (by omega) hE
      omega
  obtain ⟨h, hh_mem, hh_ne⟩ := exists_nonzero_of_finrank_pos hdim_h
  have hE_le : E ≤ divHom (d - 1) h hh_ne := hh_mem hh_ne
  let R : Div F := divHom (d - 1) h hh_ne - E
  have hR_nn : 0 ≤ R := sub_nonneg.mpr hE_le
  have hR_deg : degDiv R = 4 * ((d - 1 : ℕ) : ℤ) - degDiv E := by
    rw [show R = divHom (d - 1) h hh_ne - E from rfl, map_sub, degDiv_divHom]
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, map_zero] at hR_deg; omega
  -- Inject `homSpace d E ↪ rrSpace (H_Z F + R)` via `v ↦ toFuncField d v / toFuncField (d - 1) h`!
  have hh_ff_ne : toFuncField (d - 1) h ≠ 0 := (toFuncFieldUnit (d - 1) h hh_ne).ne_zero
  let ψ : homSpace d E →ₗ[F] rrSpace (H_Z F + R) :=
    { toFun := fun v =>
        ⟨toFuncField d v.1 / toFuncField (d - 1) h, fun hv0 p => by
          have hv_ne : v.1 ≠ 0 := fun hv => hv0 (by rw [hv, map_zero, zero_div])
          have hu_eq : Units.mk0 (toFuncField d v.1 / toFuncField (d - 1) h) hv0 =
              toFuncFieldUnit d v.1 hv_ne / toFuncFieldUnit (d - 1) h hh_ne := by ext; rfl
          rw [hu_eq, ordAt_div]
          have hv_le := v.2 hv_ne p
          simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply,
            nsmul_eq_mul, R, Finsupp.sub_apply] at hv_le ⊢
          have hd_cast : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by omega
          have hHZ : (d : ℤ) * H_Z F p - ((d - 1 : ℕ) : ℤ) * H_Z F p = H_Z F p := by
            linear_combination -hd_cast * H_Z F p
          omega⟩
      map_add' := fun u v => Subtype.ext (by
        change toFuncField d (u.1 + v.1) / toFuncField (d - 1) h =
          toFuncField d u.1 / toFuncField (d - 1) h + toFuncField d v.1 / toFuncField (d - 1) h
        rw [map_add, add_div])
      map_smul' := fun c v => Subtype.ext (by
        change toFuncField d (c • v.1) / toFuncField (d - 1) h =
          c • (toFuncField d v.1 / toFuncField (d - 1) h)
        rw [map_smul, smul_div_assoc]) }
  have hψ_inj : Function.Injective ψ := by
    intro u v huv
    have h1 := congrArg Subtype.val huv
    change toFuncField d u.1 / toFuncField (d - 1) h = toFuncField d v.1 / toFuncField (d - 1) h at h1
    have h2 : toFuncField d u.1 = toFuncField d v.1 := (div_left_inj₀ hh_ff_ne).mp h1
    exact Subtype.ext (toFuncField_injective d h2)
  have hub1 : Module.finrank F (homSpace d E) ≤ Module.finrank F (rrSpace (H_Z F + R)) :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hub2 := finrank_rrSpace_H_Z_add_le hR_nn hR_ne
  omega

end Stage2
end BdmtvSplitCartan13
