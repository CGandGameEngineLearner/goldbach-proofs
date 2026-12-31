import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalThirteenCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 (Bad Prime `q = 13`, Transversality & Smooth-Disk Criterion)

Builds on `Stage4.AwayLocalThirteenCore` to prove:
1. `exists_transversal_linForm_O13`: at any smooth mod-13 point `redPt13 Q ≠ S13_pt`, a primitive
   line `L : V 1 O13` through `Q` avoiding any finite set `S` (not containing `redPt13 Q`), with
   multiplicity `1` at `ptPlace Q` and NO other point of `divHom 1 L` reducing to `redPt13 Q`.
2. `v13_ratio_eval_le_one_and_eq_one_iff`: Weil-reciprocity smooth-disk criterion `Φ_{Q̄}`, showing
   `v13 (normRes (ptPlace Q0) (B / A)) ≤ 1` and `= 1` iff `divHom d B` agrees with `divHom d A`
   on the entire mod-13 disk of `Q0`.
3. `exists_smooth_lift_avoiding`: lifting any smooth `Qbar_13 ≠ S13_pt` to `P0 : QfPoint Qbar`
   avoiding any finite set `T : Finset (QfPoint Qbar)`.
-/

namespace BdmtvSplitCartan13.Stage4

open Stage2
open scoped Classical

/-! ## Section 1: Affine Transversal Multiplicity `1`, Algebraic Identities, and `w2Z_coeff_one` -/

private lemma qf_euler {R : Type*} [CommRing R] (x y z : R) :
    x * qfDx x y z + y * qfDy x y z + z * qfDz x y z = 4 * qfPoly x y z := by
  unfold qfPoly qfDx qfDy qfDz; ring

private lemma qf_cross_xz {R : Type*} [CommRing R] (x y z cX cY cZ gX gY gZ : R)
    (hc : cX * x + cY * y + cZ * z = 0) (hg : gX * x + gY * y + gZ * z = 0) :
    z * (cY * gZ - cZ * gY) = x * (cX * gY - cY * gX) := by
  linear_combination -gY * hc + cY * hg

private lemma qf_cross_yz {R : Type*} [CommRing R] (x y z cX cY cZ gX gY gZ : R)
    (hc : cX * x + cY * y + cZ * z = 0) (hg : gX * x + gY * y + gZ * z = 0) :
    z * (cZ * gX - cX * gZ) = y * (cX * gY - cY * gX) := by
  linear_combination gX * hc - cX * hg

private lemma toAffFunc_linFormV1 {F : Type*} [Field F] (cX cY cZ : F) :
    toAffFunc 1 (linFormV1 cX cY cZ) =
      algebraMap F (QfAffRing F) cX * affX F +
      algebraMap F (QfAffRing F) cY * affY F +
      algebraMap F (QfAffRing F) cZ := by
  have hmon : ∀ (a b c : ℕ) (h : isReducedMon 1 (a, b, c)),
      toAffFunc 1 (monToV 1 a b c) = affX F ^ a * affY F ^ b := by
    intro a b c h
    let m0 : ReducedMon 1 := ⟨(a, b, c), h⟩
    rw [toAffFunc_apply, Finset.sum_eq_single m0]
    · have hred : redMonCoeff a b c (a, b, c) = 1 := by
        rw [redMonCoeff_of_reduced h.2]; simp
      simp [monToV, m0, hred]
    · intro m _ hm
      have hne : m.1 ≠ (a, b, c) := fun he => hm (Subtype.ext he)
      have h0 : redMonCoeff a b c m.1 = 0 := by
        rw [redMonCoeff_of_reduced h.2]; simp [hne.symm]
      simp [monToV, h0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hX : toAffFunc 1 (monToV (R := F) 1 1 0 0) = affX F := by
    simpa using hmon 1 0 0 ⟨by decide, by decide⟩
  have hY : toAffFunc 1 (monToV (R := F) 1 0 1 0) = affY F := by
    simpa using hmon 0 1 0 ⟨by decide, by decide⟩
  have hZ : toAffFunc 1 (monToV (R := F) 1 0 0 1) = 1 := by
    simpa using hmon 0 0 1 ⟨by decide, by decide⟩
  simp only [linFormV1, LinearMap.map_add, LinearMap.map_smul, hX, hY, hZ]
  simp only [Algebra.smul_def, mul_one]

private lemma affPtSpectrum_asIdeal_eq_span {F : Type*} [Field F] (a b : F) (hQ : qfPoly a b 1 = 0) :
    (affPtSpectrum a b hQ).asIdeal =
      Ideal.span {affX F - algebraMap F (QfAffRing F) a, affY F - algebraMap F (QfAffRing F) b} := by
  let I := Ideal.span ({affX F - algebraMap F (QfAffRing F) a,
      affY F - algebraMap F (QfAffRing F) b} : Set (QfAffRing F))
  apply le_antisymm
  · intro r hr
    rw [affPtSpectrum, RingHom.mem_ker] at hr
    have hr0 : evAffPt a b hQ r = 0 := hr
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
    have hdivX : p = (p /ₘ (Polynomial.X - Polynomial.C (Polynomial.C a))) *
        (Polynomial.X - Polynomial.C (Polynomial.C a)) +
        Polynomial.C (p.eval (Polynomial.C a)) := by
      have h1 := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C (Polynomial.C a))
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
      linear_combination h1.symm
    let qY : Polynomial F := p.eval (Polynomial.C a)
    have hdivY : qY = (qY /ₘ (Polynomial.X - Polynomial.C b)) * (Polynomial.X - Polynomial.C b) +
        Polynomial.C (qY.eval b) := by
      have h1 := Polynomial.modByMonic_add_div qY (Polynomial.X - Polynomial.C b)
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
      linear_combination h1.symm
    have hXmem : AdjoinRoot.mk (qfPolyY F) (Polynomial.X - Polynomial.C (Polynomial.C a)) ∈ I := by
      have : AdjoinRoot.mk (qfPolyY F) (Polynomial.X - Polynomial.C (Polynomial.C a)) =
          affX F - algebraMap F (QfAffRing F) a := by
        simp [affX, AdjoinRoot.mk_X, AdjoinRoot.mk_C]; rfl
      rw [this]; exact Ideal.subset_span (by simp)
    have hYmem : AdjoinRoot.of (qfPolyY F) (Polynomial.X - Polynomial.C b) ∈ I := by
      have : AdjoinRoot.of (qfPolyY F) (Polynomial.X - Polynomial.C b) =
          affY F - algebraMap F (QfAffRing F) b := by
        simp [affY]; rfl
      rw [this]; exact Ideal.subset_span (by simp)
    have hval0 : qY.eval b = 0 := by
      have hmk := congrArg (evAffPt a b hQ ∘ AdjoinRoot.mk (qfPolyY F)) hdivX
      simp only [Function.comp_apply, map_add, map_mul, AdjoinRoot.mk_C] at hmk
      have hXa : evAffPt a b hQ (AdjoinRoot.mk (qfPolyY F) (Polynomial.X - Polynomial.C (Polynomial.C a))) = 0 := by
        rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_sub]
        change evAffPt a b hQ (affX F) - evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) (Polynomial.C a)) = 0
        rw [evAffPt_affX]; simp [evAffPt]
      rw [hr0, hXa, mul_zero, zero_add] at hmk
      have hqYev : evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) qY) = qY.eval b := by
        simp [evAffPt]
      exact hqYev.symm.trans hmk.symm
    rw [hdivX, map_add, map_mul]
    refine Ideal.add_mem I (Ideal.mul_mem_left I _ hXmem) ?_
    rw [AdjoinRoot.mk_C]
    change AdjoinRoot.of (qfPolyY F) qY ∈ I
    rw [hdivY, hval0, map_zero, add_zero, map_mul]
    exact Ideal.mul_mem_left I _ hYmem
  · rw [Ideal.span_le]
    intro r hr
    rcases hr with rfl | rfl
    · change evAffPt a b hQ (affX F - algebraMap F (QfAffRing F) a) = 0
      rw [map_sub, evAffPt_affX, AlgHom.commutes]; simp
    · change evAffPt a b hQ (affY F - algebraMap F (QfAffRing F) b) = 0
      rw [map_sub, evAffPt_affY, AlgHom.commutes]; simp

private lemma divHom_linForm_eq_one_affine {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {cX cY cZ a b : F} (hQ : qfPoly a b 1 = 0)
    (hL0 : cX * a + cY * b + cZ = 0)
    (htrans : cX * qfDy a b 1 - cY * qfDx a b 1 ≠ 0) :
    let L : V 1 F := linFormV1 cX cY cZ
    let hL : L ≠ 0 := (linFormV1_ne_zero_iff cX cY cZ).mpr (by
      by_contra h; push Not at h; rcases h with ⟨rfl, rfl, _⟩; simp at htrans)
    divHom 1 L hL (ptPlace (mkAffPt a b hQ)) = 1 := by
  intro L hL
  set w := affPtSpectrum a b hQ
  have hpos : 0 < divHom 1 L hL (ptPlace (mkAffPt a b hQ)) := by
    change 0 < divHom 1 L hL (ptPlace (mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ))
    rw [divHom_ptPlace_pos_iff, evalV_linFormV1 cX cY cZ a b 1 hQ]
    simpa [mul_one] using hL0
  have hle1 : divHom 1 L hL (ptPlace (mkAffPt a b hQ)) ≤ 1 := by
    by_contra hgt
    have hge2 : (2 : ℤ) ≤ divHom 1 L hL (ptPlace (mkAffPt a b hQ)) := by omega
    rw [ptPlace_mkAffPt] at hge2
    have haff_ne : toAffFunc 1 L ≠ 0 := fun h0 => hL (toFuncField_injective 1 (by
      rw [map_zero]
      change algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc 1 L) = 0; rw [h0, map_zero]))
    have hord2 : (2 : ℤ) ≤ (multiplicity w.asIdeal (Ideal.span ({toAffFunc 1 L} : Set (QfAffRing F))) : ℤ) := by
      have h1 : divHom 1 L hL (Place.fin w) = ordAt (Place.fin w) (toFuncFieldUnit 1 L hL) := by
        simp [divHom, divFuncRaw_apply, H_Z_apply_fin]
      rw [h1] at hge2
      have h2 := ordAt_fin_algebraMap w haff_ne
      have hu : toFuncFieldUnit 1 L hL = Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc 1 L))
          (by intro h0; exact haff_ne (affToFuncField_injective F (by rwa [map_zero]))) := by
        ext; rfl
      rw [hu, h2] at hge2
      exact hge2
    have hnat2 : 2 ≤ multiplicity w.asIdeal (Ideal.span ({toAffFunc 1 L} : Set (QfAffRing F))) := by
      exact_mod_cast hord2
    have hdvd2 : w.asIdeal ^ 2 ∣ Ideal.span ({toAffFunc 1 L} : Set (QfAffRing F)) :=
      pow_dvd_of_le_multiplicity (by exact_mod_cast hnat2)
    have hL_mem2 : toAffFunc 1 L ∈ w.asIdeal ^ 2 :=
      Ideal.le_of_dvd hdvd2 (Ideal.subset_span rfl)
    let u : QfAffRing F := affX F - algebraMap F (QfAffRing F) a
    let v : QfAffRing F := affY F - algebraMap F (QfAffRing F) b
    have hu_mem : u ∈ w.asIdeal := by
      rw [affPtSpectrum_asIdeal_eq_span]; exact Ideal.subset_span (by simp [u])
    have hv_mem : v ∈ w.asIdeal := by
      rw [affPtSpectrum_asIdeal_eq_span]; exact Ideal.subset_span (by simp [v])
    have hL_eq : toAffFunc 1 L = algebraMap F (QfAffRing F) cX * u +
        algebraMap F (QfAffRing F) cY * v := by
      have h1 := toAffFunc_linFormV1 cX cY cZ
      have h0 : algebraMap F (QfAffRing F) (cX * a + cY * b + cZ) = 0 := by rw [hL0, map_zero]
      simp only [map_add, map_mul] at h0
      rw [show L = linFormV1 cX cY cZ from rfl, h1]
      dsimp only [u, v]; linear_combination h0
    have hQ_ring : qfPoly (affX F) (affY F) 1 = 0 := by
      have h := AdjoinRoot.eval₂_root (qfPolyY F)
      have hY : AdjoinRoot.of (qfPolyY F) Polynomial.X = affY F := rfl
      have hX : AdjoinRoot.root (qfPolyY F) = affX F := rfl
      conv_lhs at h => arg 3; unfold qfPolyY
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        Polynomial.eval₂_one, Polynomial.eval₂_ofNat, map_add, map_sub, map_neg, map_mul,
        map_pow, map_one, map_ofNat, hY, hX] at h
      unfold qfPoly; linear_combination h
    have hTaylor : algebraMap F (QfAffRing F) (qfDx a b 1) * u +
        algebraMap F (QfAffRing F) (qfDy a b 1) * v ∈ w.asIdeal ^ 2 := by
      have hqa : algebraMap F (QfAffRing F) (qfPoly a b 1) = 0 := by rw [hQ, map_zero]
      set A := algebraMap F (QfAffRing F) a
      set B := algebraMap F (QfAffRing F) b
      have hXeq : affX F = A + u := by simp [u, A]
      have hYeq : affY F = B + v := by simp [v, B]
      have hquad : algebraMap F (QfAffRing F) (qfDx a b 1) * u +
          algebraMap F (QfAffRing F) (qfDy a b 1) * v =
          -(u ^ 2 * (3 * A - B ^ 2 - 2 * B * v + u - v ^ 2 - 3) +
            u * v * (-4 * A * B + 3 * B ^ 2 + v ^ 2 + v * (-2 * A + 3 * B) + 2) +
            v ^ 2 * (-A ^ 2 + 3 * A * B + A * v + 1)) := by
        have hdiff : qfPoly (A + u) (B + v) 1 - qfPoly A B 1 = 0 := by
          rw [← hXeq, ← hYeq, hQ_ring, zero_sub]
          have hAB : qfPoly A B 1 = algebraMap F (QfAffRing F) (qfPoly a b 1) := by
            simp [qfPoly, A, B, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
          rw [hAB, hqa, neg_zero]
        have hdX_eq : algebraMap F (QfAffRing F) (qfDx a b 1) = qfDx A B 1 := by
          simp [qfDx, A, B, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
        have hdY_eq : algebraMap F (QfAffRing F) (qfDy a b 1) = qfDy A B 1 := by
          simp [qfDy, A, B, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
        rw [hdX_eq, hdY_eq]
        unfold qfPoly at hdiff
        unfold qfDx qfDy
        linear_combination hdiff
      rw [hquad]
      have hu2 : u ^ 2 ∈ w.asIdeal ^ 2 := by rw [sq, sq]; exact Ideal.mul_mem_mul hu_mem hu_mem
      have huv : u * v ∈ w.asIdeal ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hu_mem hv_mem
      have hv2 : v ^ 2 ∈ w.asIdeal ^ 2 := by rw [sq, sq]; exact Ideal.mul_mem_mul hv_mem hv_mem
      exact Submodule.neg_mem _ (Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_right _ _ hu2) (Ideal.mul_mem_right _ _ huv)) (Ideal.mul_mem_right _ _ hv2))
    rw [hL_eq] at hL_mem2
    have hdet_u : algebraMap F (QfAffRing F) (cX * qfDy a b 1 - cY * qfDx a b 1) * u ∈ w.asIdeal ^ 2 := by
      have hid : algebraMap F (QfAffRing F) (cX * qfDy a b 1 - cY * qfDx a b 1) * u =
          algebraMap F (QfAffRing F) (qfDy a b 1) *
            (algebraMap F (QfAffRing F) cX * u + algebraMap F (QfAffRing F) cY * v) -
          algebraMap F (QfAffRing F) cY *
            (algebraMap F (QfAffRing F) (qfDx a b 1) * u + algebraMap F (QfAffRing F) (qfDy a b 1) * v) := by
        simp only [map_sub, map_mul]; ring
      rw [hid]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hL_mem2) (Ideal.mul_mem_left _ _ hTaylor)
    have hdet_v : algebraMap F (QfAffRing F) (cX * qfDy a b 1 - cY * qfDx a b 1) * v ∈ w.asIdeal ^ 2 := by
      have hid : algebraMap F (QfAffRing F) (cX * qfDy a b 1 - cY * qfDx a b 1) * v =
          algebraMap F (QfAffRing F) cX *
            (algebraMap F (QfAffRing F) (qfDx a b 1) * u + algebraMap F (QfAffRing F) (qfDy a b 1) * v) -
          algebraMap F (QfAffRing F) (qfDx a b 1) *
            (algebraMap F (QfAffRing F) cX * u + algebraMap F (QfAffRing F) cY * v) := by
        simp only [map_sub, map_mul]; ring
      rw [hid]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hTaylor) (Ideal.mul_mem_left _ _ hL_mem2)
    have hu_mem2 : u ∈ w.asIdeal ^ 2 := by
      have h1 := Ideal.mul_mem_left (w.asIdeal ^ 2)
        (algebraMap F (QfAffRing F) (cX * qfDy a b 1 - cY * qfDx a b 1)⁻¹) hdet_u
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ htrans, map_one, one_mul] at h1
    have hv_mem2 : v ∈ w.asIdeal ^ 2 := by
      have h1 := Ideal.mul_mem_left (w.asIdeal ^ 2)
        (algebraMap F (QfAffRing F) (cX * qfDy a b 1 - cY * qfDx a b 1)⁻¹) hdet_v
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ htrans, map_one, one_mul] at h1
    have hle_sq : w.asIdeal ≤ w.asIdeal ^ 2 := by
      conv_lhs => rw [affPtSpectrum_asIdeal_eq_span]
      rw [Ideal.span_le]
      intro r hr; rcases hr with rfl | rfl; exact hu_mem2; exact hv_mem2
    have hpow_eq : w.asIdeal ^ 2 = w.asIdeal := le_antisymm (Ideal.pow_le_self (by norm_num)) hle_sq
    have h1 : w.asIdeal * w.asIdeal = w.asIdeal * 1 := by rw [← sq, hpow_eq, mul_one]
    have htop : w.asIdeal = 1 := mul_left_cancel₀ w.ne_bot h1
    exact w.isPrime.ne_top (by rwa [Ideal.one_eq_top] at htop)
  omega

private lemma w2Z_coeff_one : PowerSeries.coeff 1 w2Z = 1 := by
  have hmul1 : ∀ f g : PowerSeries ℤ, PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
    intro f g
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
  have hmul0 : ∀ f g : PowerSeries ℤ, PowerSeries.coeff 0 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := fun f g => by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have h0 : PowerSeries.coeff 0 w2Z = 0 := w2Z_coeff_zero
  have hX0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℤ) = 0 := PowerSeries.coeff_zero_X
  have hX1 : PowerSeries.coeff 1 (PowerSeries.X : PowerSeries ℤ) = 1 := PowerSeries.coeff_one_X
  have h10 : PowerSeries.coeff 0 (1 : PowerSeries ℤ) = 1 := PowerSeries.coeff_zero_one
  have h11 : PowerSeries.coeff 1 (1 : PowerSeries ℤ) = 0 := by simp [PowerSeries.coeff_one]
  have h20 : PowerSeries.coeff 0 (2 : PowerSeries ℤ) = 2 := by
    rw [show (2 : PowerSeries ℤ) = 1 + 1 by norm_num, map_add, h10]; ring
  have h21 : PowerSeries.coeff 1 (2 : PowerSeries ℤ) = 0 := by
    rw [show (2 : PowerSeries ℤ) = 1 + 1 by norm_num, map_add, h11]; ring
  have h30 : PowerSeries.coeff 0 (3 : PowerSeries ℤ) = 3 := by
    rw [show (3 : PowerSeries ℤ) = 2 + 1 by norm_num, map_add, h20, h10]; ring
  have h31 : PowerSeries.coeff 1 (3 : PowerSeries ℤ) = 0 := by
    rw [show (3 : PowerSeries ℤ) = 2 + 1 by norm_num, map_add, h21, h11]; ring
  have hX2_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℤ) ^ 2) = 0 := by rw [sq, hmul0, hX0]; ring
  have hX2_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ) ^ 2) = 0 := by rw [sq, hmul1, hX0]; ring
  have hX3_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℤ) ^ 3) = 0 := by rw [pow_succ, hmul0, hX2_0]; ring
  have hX3_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ) ^ 3) = 0 := by rw [pow_succ, hmul1, hX2_0, hX2_1]; ring
  have hX4_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ) ^ 4) = 0 := by rw [pow_succ, hmul1, hX3_0, hX3_1]; ring
  have hw1_0 : PowerSeries.coeff 0 (1 + w2Z) = 1 := by rw [map_add, h10, h0]; ring
  have hw1_1 : PowerSeries.coeff 1 (1 + w2Z) = PowerSeries.coeff 1 w2Z := by rw [map_add, h11, zero_add]
  have hw2_0 : PowerSeries.coeff 0 ((1 + w2Z) ^ 2) = 1 := by rw [sq, hmul0, hw1_0]; ring
  have hw2_1 : PowerSeries.coeff 1 ((1 + w2Z) ^ 2) = 2 * PowerSeries.coeff 1 w2Z := by
    rw [sq, hmul1, hw1_0, hw1_1]; ring
  have hw3_0 : PowerSeries.coeff 0 ((1 + w2Z) ^ 3) = 1 := by rw [pow_succ, hmul0, hw2_0, hw1_0]; ring
  have hstep := congrArg (PowerSeries.coeff 1) w2Z_eq
  have hadd1 : ∀ f g : PowerSeries ℤ, PowerSeries.coeff 1 (f + g) = PowerSeries.coeff 1 f + PowerSeries.coeff 1 g :=
    fun f g => map_add _ f g
  have hsub1 : ∀ f g : PowerSeries ℤ, PowerSeries.coeff 1 (f - g) = PowerSeries.coeff 1 f - PowerSeries.coeff 1 g :=
    fun f g => map_sub _ f g
  have hadd0 : ∀ f g : PowerSeries ℤ, PowerSeries.coeff 0 (f + g) = PowerSeries.coeff 0 f + PowerSeries.coeff 0 g :=
    fun f g => map_add _ f g
  rw [map_zero] at hstep
  simp only [hadd1, hsub1, hmul1, hadd0, hmul0, hX0, hX1, hX2_0, hX2_1, hX3_0, hX3_1, hX4_1,
    hw2_0, hw2_1, hw3_0, h10, h11, h20, h21, h30, h31, h0] at hstep
  omega

/-! ## Section 2: Transversal Line Existence + Unique-Disk-Point + Multiplicity `1` -/

private lemma infEmb_smul_Qbar (p : InfPlace) (a : Qbar) (v : QfFuncField Qbar) :
    infEmb Qbar p (a • v) = HahnSeries.C a * infEmb Qbar p v := by
  rw [Algebra.smul_def, map_mul]
  congr 1
  change infEmb Qbar p (AdjoinRoot.of (qfPolyY_ratFunc Qbar) (algebraMap Qbar (RatFunc Qbar) a)) = _
  rw [infEmb_of]
  change ratFuncToLaurent Qbar (algebraMap (Polynomial Qbar) (RatFunc Qbar) (Polynomial.C a)) = _
  rw [ratFuncToLaurent_algebraMap]; simp [polyToLaurentInfty]

private lemma infEmb_monX (p : InfPlace) :
    infEmb Qbar p (toFuncField 1 (monToV 1 1 0 0)) = infAlpha Qbar p := by
  rw [infEmb_toFuncField]
  let mX : ReducedMon 1 := ⟨(1, 0, 0), ⟨by decide, by decide⟩⟩
  rw [Finset.sum_eq_single mX]
  · have hred : redMonCoeff 1 0 0 (1, 0, 0) = 1 := by
      rw [redMonCoeff_of_reduced (by decide)]; simp
    simp [monToV, mX, hred]
  · intro b _ hb
    have hne : b.1 ≠ (1, 0, 0) := fun h => hb (Subtype.ext h)
    have h0 : redMonCoeff 1 0 0 b.1 = 0 := by
      rw [redMonCoeff_of_reduced (by decide)]; simp [hne.symm]
    simp [monToV, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma infEmb_monY (p : InfPlace) :
    infEmb Qbar p (toFuncField 1 (monToV 1 0 1 0)) = laurentTInv Qbar := by
  rw [infEmb_toFuncField]
  let mY : ReducedMon 1 := ⟨(0, 1, 0), ⟨by decide, by decide⟩⟩
  rw [Finset.sum_eq_single mY]
  · have hred : redMonCoeff 0 1 0 (0, 1, 0) = 1 := by
      rw [redMonCoeff_of_reduced (by decide)]; simp
    simp [monToV, mY, hred]
  · intro b _ hb
    have hne : b.1 ≠ (0, 1, 0) := fun h => hb (Subtype.ext h)
    have h0 : redMonCoeff 0 1 0 b.1 = 0 := by
      rw [redMonCoeff_of_reduced (by decide)]; simp [hne.symm]
    simp [monToV, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma infEmb_monZ (p : InfPlace) :
    infEmb Qbar p (toFuncField 1 (monToV 1 0 0 1)) = 1 := by
  rw [infEmb_toFuncField]
  let mZ : ReducedMon 1 := ⟨(0, 0, 1), ⟨by decide, by decide⟩⟩
  rw [Finset.sum_eq_single mZ]
  · have hred : redMonCoeff 0 0 1 (0, 0, 1) = 1 := by
      rw [redMonCoeff_of_reduced (by decide)]; simp
    simp [monToV, mZ, hred]
  · intro b _ hb
    have hne : b.1 ≠ (0, 0, 1) := fun h => hb (Subtype.ext h)
    have h0 : redMonCoeff 0 0 1 b.1 = 0 := by
      rw [redMonCoeff_of_reduced (by decide)]; simp [hne.symm]
    simp [monToV, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma simple_root_O13_unique (f : Polynomial O13) (r s : O13)
    (hfr : f.eval r = 0) (hfs : f.eval s = 0) (hsr : ψ13 s = ψ13 r)
    (hder : ψ13 (f.derivative.eval r) ≠ 0) : s = r := by
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hfr
  have h1 : f.derivative.eval r = g.eval r := by
    have hderiv := congrArg Polynomial.derivative hg
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hderiv
    have hev := congrArg (Polynomial.eval r) hderiv
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hev
    exact hev
  have hgs0 : (s - r) * g.eval s = 0 := by
    have hev := congrArg (Polynomial.eval s) hg
    rw [hfs, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    exact hev.symm
  have hgs_ne : g.eval s ≠ 0 := by
    intro h0
    have hψ : (g.map ψ13).eval (ψ13 s) = 0 := by
      rw [Polynomial.eval_map_apply, h0, map_zero]
    rw [hsr, Polynomial.eval_map_apply, ← h1] at hψ
    exact hder hψ
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgs0).resolve_right hgs_ne)

set_option maxHeartbeats 800000 in
/-- **Transversal Line Existence + Unique-Disk-Point + Multiplicity-1 Theorem**:
Given `Q : QfPoint Qbar` with smooth mod-13 reduction `redPt13 Q ≠ S13_pt` and a finite set
`S : Finset (QfPoint k13)` with `redPt13 Q ∉ S`, there exists a primitive line `L : V 1 O13` such that:
1. `mapV 1 ψ13 L ≠ 0`,
2. `∀ P ∈ S, ¬ evalVZero (mapV 1 ψ13 L) P`,
3. `divHom 1 (mapV 1 O13.subtype L) hLK (ptPlace Q) = 1`, and
4. For EVERY `P : QfPoint Qbar` with `ptPlace P ∈ (divHom 1 (mapV 1 O13.subtype L) hLK).support`
   and `redPt13 P = redPt13 Q`, we have `P = Q`! -/
theorem exists_transversal_linForm_O13 (Q : QfPoint Qbar) (hQ_sm : redPt13 Q ≠ S13_pt)
    (S : Finset (QfPoint k13)) (hQS : redPt13 Q ∉ S) :
    ∃ (L : V 1 O13) (hLK : mapV 1 O13.subtype L ≠ 0),
      mapV 1 ψ13 L ≠ 0 ∧
      (∀ P ∈ S, ¬ evalVZero (mapV 1 ψ13 L) P) ∧
      divHom 1 (mapV 1 O13.subtype L) hLK (ptPlace Q) = 1 ∧
      (∀ P : QfPoint Qbar, ptPlace P ∈ (divHom 1 (mapV 1 O13.subtype L) hLK).support →
        redPt13 P = redPt13 Q → P = Q) := by
  obtain ⟨pQ⟩ := exists_primPt13 Q
  rcases pQ with ⟨xQ, yQ, zQ, hQQ, hredQ, hneQ, hQQK, rfl⟩
  have hQred : qfPoly (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) = 0 := by
    simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ13 hQQ
  rw [redPt13_mkPt_primitive hQQ hredQ] at hQ_sm hQS
  have hgrad := qf_smooth_mod13_of_ne_S13 hQ_sm
  have hψ_surj : Function.Surjective ψ13 := Ideal.Quotient.mk_surjective
  by_cases hzQ : ψ13 zQ ≠ 0
  · -- Affine mod-13 case: pencil `L(t) = (zQ, t zQ, -(xQ + t yQ))`.
    have hxy_grad : qfDx (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) ≠ 0 ∨ qfDy (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) ≠ 0 := by
      by_contra h0; push Not at h0
      have heu := qf_euler (ψ13 xQ) (ψ13 yQ) (ψ13 zQ)
      simp only [h0.1, h0.2, hQred, mul_zero, add_zero, zero_add] at heu
      have hdz0 : qfDz (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) = 0 := (mul_eq_zero.mp heu).resolve_left hzQ
      rcases hgrad with h | h | h
      · exact h h0.1
      · exact h h0.2
      · exact h hdz0
    let badPoly (P : QfPoint k13) : Polynomial k13 :=
      let p := Quotient.out P
      Polynomial.C (ψ13 zQ * p.x - ψ13 xQ * p.z) +
      Polynomial.C (ψ13 zQ * p.y - ψ13 yQ * p.z) * Polynomial.X
    have hbad_ne : ∀ P ∈ S, badPoly P ≠ 0 := by
      intro P hPS h0
      have hc0 := congrArg (fun q : Polynomial k13 => q.coeff 0) h0
      have hc1 := congrArg (fun q : Polynomial k13 => q.coeff 1) h0
      simp only [badPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_zero, mul_zero, mul_one, add_zero, zero_add,
        ↓reduceIte, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at hc0 hc1
      have hpz : (Quotient.out P).z ≠ 0 := by
        intro hpz0
        rw [hpz0, mul_zero, sub_zero] at hc0 hc1
        have hpx : (Quotient.out P).x = 0 := (mul_eq_zero.mp hc0).resolve_left hzQ
        have hpy : (Quotient.out P).y = 0 := (mul_eq_zero.mp hc1).resolve_left hzQ
        rcases (Quotient.out P).hne with h | h | h <;> contradiction
      have hPeq : mkPt (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) hredQ hQred = P := by
        have hrep : mkPt (Quotient.out P).x (Quotient.out P).y (Quotient.out P).z
            (Quotient.out P).hne (Quotient.out P).hQ = P := Quotient.out_eq P
        rw [← hrep]
        refine (mkPt_eq_iff.mpr ⟨(Quotient.out P).z * (ψ13 zQ)⁻¹,
          mul_ne_zero hpz (inv_ne_zero hzQ), ?_, ?_, ?_⟩).symm
        · field_simp [hzQ]; linear_combination hc0
        · field_simp [hzQ]; linear_combination hc1
        · field_simp [hzQ]
      exact hQS (hPeq ▸ hPS)
    let transPoly : Polynomial k13 :=
      Polynomial.C (qfDy (ψ13 xQ) (ψ13 yQ) (ψ13 zQ)) -
      Polynomial.C (qfDx (ψ13 xQ) (ψ13 yQ) (ψ13 zQ)) * Polynomial.X
    have htp_ne : transPoly ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun q : Polynomial k13 => q.coeff 0) h0
      have hc1 := congrArg (fun q : Polynomial k13 => q.coeff 1) h0
      simp only [transPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_zero, mul_zero, mul_one, sub_zero, zero_sub,
        neg_eq_zero, ↓reduceIte, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at hc0 hc1
      rcases hxy_grad with h | h <;> contradiction
    let bad : Finset k13 := transPoly.roots.toFinset ∪ S.biUnion fun P => (badPoly P).roots.toFinset
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    obtain ⟨tO, htO⟩ := hψ_surj t
    let cX : O13 := zQ
    let cY : O13 := tO * zQ
    let cZ : O13 := -(xQ + tO * yQ)
    let L : V 1 O13 := linFormV1 cX cY cZ
    have hL_bar_ne : mapV 1 ψ13 L ≠ 0 := by
      rw [mapV_linFormV1, linFormV1_ne_zero_iff]; exact Or.inl hzQ
    have hLK : mapV 1 O13.subtype L ≠ 0 := fun h0 => hL_bar_ne (by
      ext j; have := congrFun h0 j; change ψ13 (L j) = 0
      rw [show L j = 0 from Subtype.ext this, map_zero])
    have htrans_k : qfDy (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) - t * qfDx (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) ≠ 0 := by
      intro h0; apply ht; rw [Finset.mem_union]; left
      rw [Multiset.mem_toFinset, Polynomial.mem_roots htp_ne, Polynomial.IsRoot]
      simp only [transPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination h0
    rcases isUnit_iff_exists_inv.mp ((isUnit_O13_iff_ψ13_ne_zero zQ).mpr hzQ) with ⟨zQi, hzQi⟩
    have hzQK_ne : (zQ : Qbar) ≠ 0 := fun h0 => hzQ (by rw [show zQ = 0 from Subtype.ext h0, map_zero])
    refine ⟨L, hLK, hL_bar_ne, ?_, ?_, ?_⟩
    · intro P hPS hev
      rw [mapV_linFormV1] at hev
      have hPeq : P = mkPt (Quotient.out P).x (Quotient.out P).y (Quotient.out P).z
          (Quotient.out P).hne (Quotient.out P).hQ := (Quotient.out_eq P).symm
      rw [hPeq, evalVZero_mkPt, evalV_linFormV1 _ _ _ _ _ _ (Quotient.out P).hQ] at hev
      simp only [cX, cY, cZ, map_neg, map_add, map_mul, htO] at hev
      apply ht; rw [Finset.mem_union]; right; rw [Finset.mem_biUnion]
      refine ⟨P, hPS, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hbad_ne P hPS)).mpr ?_)⟩
      simp only [Polynomial.IsRoot, badPoly, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      linear_combination hev
    · set a : Qbar := (zQ : Qbar)⁻¹ * (xQ : Qbar)
      set b : Qbar := (zQ : Qbar)⁻¹ * (yQ : Qbar)
      have hQab : qfPoly a b 1 = 0 := by
        have h1 : (zQ : Qbar)⁻¹ * (zQ : Qbar) = 1 := inv_mul_cancel₀ hzQK_ne
        rw [← h1, qfPoly_homog, hQQK, mul_zero]
      have hpt : mkPt (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) hneQ hQQK = mkAffPt a b hQab :=
        mkPt_eq_iff.mpr ⟨(zQ : Qbar), hzQK_ne, (mul_inv_cancel_left₀ hzQK_ne _).symm,
          (mul_inv_cancel_left₀ hzQK_ne _).symm, by ring⟩
      have hL0 : (cX : Qbar) * a + (cY : Qbar) * b + (cZ : Qbar) = 0 := by
        have hO : cX * xQ + cY * yQ + cZ * zQ = 0 := by simp [cX, cY, cZ]; ring
        have hK : (cX : Qbar) * (xQ : Qbar) + (cY : Qbar) * (yQ : Qbar) + (cZ : Qbar) * (zQ : Qbar) = 0 := by
          simpa [map_add, map_mul] using congrArg O13.subtype hO
        simp only [a, b]; field_simp [hzQK_ne]; linear_combination hK
      have htrans_K : (cX : Qbar) * qfDy a b 1 - (cY : Qbar) * qfDx a b 1 ≠ 0 := by
        intro h0
        have hscaled : (zQ : Qbar) ^ 3 * ((cX : Qbar) * qfDy a b 1 - (cY : Qbar) * qfDx a b 1) =
            (zQ : Qbar) * (qfDy (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) -
              (tO : Qbar) * qfDx (xQ : Qbar) (yQ : Qbar) (zQ : Qbar)) := by
          have hcY : (cY : Qbar) = (tO : Qbar) * (zQ : Qbar) := rfl
          simp only [cX, hcY, a, b, qfDx, qfDy]; field_simp [hzQK_ne]
        rw [h0, mul_zero] at hscaled
        have hO0 : zQ * (qfDy xQ yQ zQ - tO * qfDx xQ yQ zQ) = 0 := by
          apply Subtype.ext
          change (zQ : Qbar) * (qfDy (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) -
              (tO : Qbar) * qfDx (xQ : Qbar) (yQ : Qbar) (zQ : Qbar)) = 0
          exact hscaled.symm
        have hψ0 := congrArg ψ13 hO0
        simp only [map_zero, map_mul, map_sub, htO] at hψ0
        have hdX_ψ : ψ13 (qfDx xQ yQ zQ) = qfDx (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) := by
          simp [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]
        have hdY_ψ : ψ13 (qfDy xQ yQ zQ) = qfDy (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) := by
          simp [qfDy, map_add, map_sub, map_mul, map_pow, map_ofNat]
        rw [hdX_ψ, hdY_ψ] at hψ0
        exact htrans_k ((mul_eq_zero.mp hψ0).resolve_left hzQ)
      have hdiv1 := divHom_linForm_eq_one_affine hQab hL0 htrans_K
      have hLeq : mapV 1 O13.subtype L = linFormV1 (cX : Qbar) (cY : Qbar) (cZ : Qbar) :=
        mapV_linFormV1 O13.subtype cX cY cZ
      rw [hpt, divHom_congr hLeq hLK _]
      exact hdiv1
    · intro P hPmem hPred
      obtain ⟨pP⟩ := exists_primPt13 P
      rcases pP with ⟨xP, yP, zP, hQP, hredP, hneP, hQPK, rfl⟩
      rw [redPt13_mkPt_primitive hQP hredP, redPt13_mkPt_primitive hQQ hredQ] at hPred
      rcases mkPt_eq_iff.mp hPred with ⟨u, hu, _, huy, huz⟩
      have hzP : ψ13 zP ≠ 0 := by rw [huz]; exact mul_ne_zero hu hzQ
      rcases isUnit_iff_exists_inv.mp ((isUnit_O13_iff_ψ13_ne_zero zP).mpr hzP) with ⟨zPi, hzPi⟩
      let aO : O13 := zQi * xQ
      let bO : O13 := zQi * yQ
      let aP : O13 := zPi * xP
      let bP : O13 := zPi * yP
      have hzQx : zQ * aO = xQ := by dsimp only [aO]; rw [← mul_assoc, hzQi, one_mul]
      have hzQy : zQ * bO = yQ := by dsimp only [bO]; rw [← mul_assoc, hzQi, one_mul]
      have hzPx : zP * aP = xP := by dsimp only [aP]; rw [← mul_assoc, hzPi, one_mul]
      have hzPy : zP * bP = yP := by dsimp only [bP]; rw [← mul_assoc, hzPi, one_mul]
      have hψb : ψ13 bP = ψ13 bO := by
        have h1 : ψ13 zP * ψ13 bP = ψ13 yP := by rw [← map_mul, hzPy]
        have h2 : ψ13 zQ * ψ13 bO = ψ13 yQ := by rw [← map_mul, hzQy]
        rw [huz, huy] at h1
        have h3 : u * ψ13 zQ * ψ13 bP = u * ψ13 zQ * ψ13 bO := by linear_combination h1 - u * h2
        exact mul_left_cancel₀ (mul_ne_zero hu hzQ) h3
      have hLP0 : aP + tO * bP = aO + tO * bO := by
        have hev := evalVZero_of_ptPlace_mem_divHom hLK hPmem
        rw [evalVZero_mkPt, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ hQPK] at hev
        have hO0 : cX * xP + cY * yP + cZ * zP = 0 := by
          apply Subtype.ext; change (cX : Qbar) * (xP : Qbar) + (cY : Qbar) * (yP : Qbar) + (cZ : Qbar) * (zP : Qbar) = 0; exact hev
        have h1 : zQ * (zP * (aP + tO * bP - (aO + tO * bO))) = 0 := by
          calc zQ * (zP * (aP + tO * bP - (aO + tO * bO)))
              = zQ * (zP * aP) + tO * zQ * (zP * bP) - zP * (zQ * aO + tO * (zQ * bO)) := by ring
            _ = cX * xP + cY * yP + cZ * zP := by rw [hzPx, hzPy, hzQx, hzQy]; simp [cX, cY, cZ]; ring
            _ = 0 := hO0
        have hzQ0 : zQ ≠ 0 := fun h => hzQ (by rw [h, map_zero])
        have hzP0 : zP ≠ 0 := fun h => hzP (by rw [h, map_zero])
        exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hzQ0)).resolve_left hzP0)
      let pX : Polynomial O13 := Polynomial.C (aO + tO * bO) - Polynomial.C tO * Polynomial.X
      let f : Polynomial O13 := qfPoly pX Polynomial.X 1
      have hfbO : f.eval bO = 0 := by
        have hpX : pX.eval bO = aO := by simp [pX]
        have h1 : f.eval bO = qfPoly aO bO 1 := by
          simp only [f, qfPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hpX]
        rw [h1]
        have hmul : zQ ^ 4 * qfPoly aO bO 1 = qfPoly xQ yQ zQ := by
          rw [← qfPoly_homog zQ aO bO 1, hzQx, hzQy, mul_one]
        rw [hQQ] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (fun h => hzQ (by rw [h, map_zero])))
      have hfbP : f.eval bP = 0 := by
        have hpX : pX.eval bP = aP := by
          simp only [pX, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination -hLP0
        have h1 : f.eval bP = qfPoly aP bP 1 := by
          simp only [f, qfPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hpX]
        rw [h1]
        have hmul : zP ^ 4 * qfPoly aP bP 1 = qfPoly xP yP zP := by
          rw [← qfPoly_homog zP aP bP 1, hzPx, hzPy, mul_one]
        rw [hQP] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (fun h => hzP (by rw [h, map_zero])))
      have hfder : f.derivative.eval bO = qfDy aO bO 1 - tO * qfDx aO bO 1 := by
        have hpX_ev : pX.eval bO = aO := by simp [pX]
        have hpX_der : pX.derivative = -Polynomial.C tO := by simp [pX]
        simp only [f, qfPoly, Polynomial.derivative_add, Polynomial.derivative_sub,
          Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
          Polynomial.derivative_one, Polynomial.derivative_ofNat, hpX_der,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_zero, Polynomial.eval_ofNat, hpX_ev]
        unfold qfDx qfDy; ring
      have hfder_ne : ψ13 (f.derivative.eval bO) ≠ 0 := by
        rw [hfder]; intro h0
        have hmul : ψ13 zQ ^ 3 * ψ13 (qfDy aO bO 1 - tO * qfDx aO bO 1) =
            qfDy (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) - t * qfDx (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) := by
          have hx' : ψ13 zQ * ψ13 aO = ψ13 xQ := by rw [← map_mul, hzQx]
          have hy' : ψ13 zQ * ψ13 bO = ψ13 yQ := by rw [← map_mul, hzQy]
          simp only [qfDx, qfDy, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_one, htO]
          rw [← hx', ← hy']; ring
        rw [h0, mul_zero] at hmul; exact htrans_k hmul.symm
      have hb_eq : bP = bO := simple_root_O13_unique f bO bP hfbO hfbP hψb hfder_ne
      have ha_eq : aP = aO := by linear_combination hLP0 - tO * hb_eq
      apply mkPt_eq_iff.mpr
      have hzPK_ne : (zP : Qbar) ≠ 0 := fun h0 => hzP (by rw [show zP = 0 from Subtype.ext h0, map_zero])
      refine ⟨(zP : Qbar) * (zQ : Qbar)⁻¹, mul_ne_zero hzPK_ne (inv_ne_zero hzQK_ne), ?_, ?_, ?_⟩
      · have h1 : (zP : Qbar) * (aP : Qbar) = (xP : Qbar) := congrArg O13.subtype hzPx
        have h2 : (zQ : Qbar) * (aO : Qbar) = (xQ : Qbar) := congrArg O13.subtype hzQx
        rw [ha_eq] at h1; field_simp [hzQK_ne]; linear_combination -h1 * (zQ : Qbar) + (zP : Qbar) * h2
      · have h1 : (zP : Qbar) * (bP : Qbar) = (yP : Qbar) := congrArg O13.subtype hzPy
        have h2 : (zQ : Qbar) * (bO : Qbar) = (yQ : Qbar) := congrArg O13.subtype hzQy
        rw [hb_eq] at h1; field_simp [hzQK_ne]; linear_combination -h1 * (zQ : Qbar) + (zP : Qbar) * h2
      · field_simp [hzQK_ne]
  · -- Infinite mod-13 case (`ψ13 zQ = 0`): `redPt13 Q ∈ {P0_pt k13, P1_pt k13, P2_pt k13}`.
    push Not at hzQ
    have hxy_red : ψ13 xQ ≠ 0 ∨ ψ13 yQ ≠ 0 := by
      rcases hredQ with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd hzQ h
    rcases (qfPoly_z_eq_zero_iff hxy_red).mp (hzQ ▸ hQred) with
        ⟨u0, hu0, hux0, huy0, _⟩ | ⟨u1, hu1, hux1, huy1, _⟩ | ⟨u2, hu2, hux2, huy2, _⟩
    · -- Subcase `P0 = (1, 0, 0)`.
      have hxQ : ψ13 xQ ≠ 0 := by rw [hux0, mul_one]; exact hu0
      have hyQ0 : ψ13 yQ = 0 := by rw [huy0, mul_zero]
      rcases isUnit_iff_exists_inv.mp ((isUnit_O13_iff_ψ13_ne_zero xQ).mpr hxQ) with ⟨xQi, hxQi⟩
      let badPoly (P : QfPoint k13) : Polynomial k13 :=
        let p := Quotient.out P
        Polynomial.C p.y + Polynomial.C p.z * Polynomial.X
      have hbad_ne : ∀ P ∈ S, badPoly P ≠ 0 := by
        intro P hPS h0
        have hc0 := congrArg (fun q : Polynomial k13 => q.coeff 0) h0
        have hc1 := congrArg (fun q : Polynomial k13 => q.coeff 1) h0
        simp only [badPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
          Polynomial.coeff_X, Polynomial.coeff_zero, mul_zero, mul_one, add_zero, zero_add,
          ↓reduceIte, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at hc0 hc1
        have hpx : (Quotient.out P).x ≠ 0 := by
          rcases (Quotient.out P).hne with h | h | h; exact h; exact absurd hc0 h; exact absurd hc1 h
        have hPeq : mkPt (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) hredQ hQred = P := by
          have hrep : mkPt (Quotient.out P).x (Quotient.out P).y (Quotient.out P).z
              (Quotient.out P).hne (Quotient.out P).hQ = P := Quotient.out_eq P
          rw [← hrep]
          exact (mkPt_eq_iff.mpr ⟨(Quotient.out P).x * (ψ13 xQ)⁻¹,
            mul_ne_zero hpx (inv_ne_zero hxQ),
            by field_simp [hxQ], by rw [hc0, hyQ0, mul_zero], by rw [hc1, hzQ, mul_zero]⟩).symm
        exact hQS (hPeq ▸ hPS)
      let bad : Finset k13 := S.biUnion fun P => (badPoly P).roots.toFinset
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      obtain ⟨tO, htO⟩ := hψ_surj t
      let cX : O13 := -(yQ + tO * zQ)
      let cY : O13 := xQ
      let cZ : O13 := tO * xQ
      let L : V 1 O13 := linFormV1 cX cY cZ
      have hL_bar_ne : mapV 1 ψ13 L ≠ 0 := by
        rw [mapV_linFormV1, linFormV1_ne_zero_iff]; exact Or.inr (Or.inl hxQ)
      have hLK : mapV 1 O13.subtype L ≠ 0 := fun h0 => hL_bar_ne (by
        ext j; have := congrFun h0 j; change ψ13 (L j) = 0
        rw [show L j = 0 from Subtype.ext this, map_zero])
      have hxQK_ne : (xQ : Qbar) ≠ 0 := fun h0 => hxQ (by rw [show xQ = 0 from Subtype.ext h0, map_zero])
      refine ⟨L, hLK, hL_bar_ne, ?_, ?_, ?_⟩
      · intro P hPS hev
        rw [mapV_linFormV1] at hev
        have hPeq : P = mkPt (Quotient.out P).x (Quotient.out P).y (Quotient.out P).z
            (Quotient.out P).hne (Quotient.out P).hQ := (Quotient.out_eq P).symm
        rw [hPeq, evalVZero_mkPt, evalV_linFormV1 _ _ _ _ _ _ (Quotient.out P).hQ] at hev
        simp only [cX, cY, cZ, map_neg, map_add, map_mul, hyQ0, hzQ, htO, mul_zero, add_zero,
          neg_zero, zero_mul, zero_add] at hev
        apply ht; rw [Finset.mem_biUnion]
        refine ⟨P, hPS, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hbad_ne P hPS)).mpr ?_)⟩
        simp only [Polynomial.IsRoot, badPoly, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        exact (mul_eq_zero.mp (show ψ13 xQ * ((Quotient.out P).y + (Quotient.out P).z * t) = 0 by
          linear_combination hev)).resolve_left hxQ
      · by_cases hzQ_K : (zQ : Qbar) = 0
        · have hyQ_K : (yQ : Qbar) = 0 := by
            have hQ0 : qfPoly (xQ : Qbar) (yQ : Qbar) 0 = 0 := hzQ_K ▸ hQQK
            rcases (qfPoly_z_eq_zero_iff (Or.inl hxQK_ne)).mp hQ0 with
                ⟨c, _, _, hy, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨c, _, hx, hy, _⟩
            · simp [hy]
            · exact absurd (by simpa using hx) hxQK_ne
            · exfalso; have : xQ = yQ := Subtype.ext (by rw [hx, hy])
              rw [this] at hxQ; exact hxQ hyQ0
          have hpt : mkPt (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) hneQ hQQK = P0_pt Qbar :=
            mkPt_eq_iff.mpr ⟨(xQ : Qbar), hxQK_ne, by ring, by simp [hyQ_K], by simp [hzQ_K]⟩
          rw [hpt, ptPlace_P0]
          have hcX0 : (cX : Qbar) = 0 := by
            change -((yQ : Qbar) + (tO : Qbar) * (zQ : Qbar)) = 0; simp [hyQ_K, hzQ_K]
          have hinf : infEmb Qbar .P0 (toFuncField 1 (mapV 1 O13.subtype L)) =
              HahnSeries.C (xQ : Qbar) * laurentTInv Qbar + HahnSeries.C ((tO : Qbar) * (xQ : Qbar)) := by
            rw [mapV_linFormV1, linFormV1]
            simp only [LinearMap.map_smul, map_add,
              infEmb_smul_Qbar, infEmb_monY, infEmb_monZ, mul_one]
            change HahnSeries.C (cX : Qbar) * _ + HahnSeries.C (xQ : Qbar) * laurentTInv Qbar +
              HahnSeries.C ((tO : Qbar) * (xQ : Qbar)) = _
            rw [hcX0, map_zero, zero_mul, zero_add]
          have hord : ordAt (Place.inf .P0) (toFuncFieldUnit 1 (mapV 1 O13.subtype L) hLK) = -1 := by
            change (infEmb Qbar .P0 (toFuncField 1 (mapV 1 O13.subtype L))).order = -1
            rw [hinf]
            refine laurent_order_eq ?_ ?_
            · rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.C_apply,
                laurentTInv, HahnSeries.single_mul_single, zero_add, mul_one,
                HahnSeries.coeff_single, HahnSeries.coeff_single]
              simp [hxQK_ne]
            · intro j hj
              rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.C_apply,
                laurentTInv, HahnSeries.single_mul_single, zero_add, mul_one,
                HahnSeries.coeff_single, HahnSeries.coeff_single]
              simp [ne_of_lt hj, show j ≠ 0 by omega]
          simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul,
            H_Z_apply_P0, hord]; ring
        · set a : Qbar := (zQ : Qbar)⁻¹ * (xQ : Qbar)
          set b : Qbar := (zQ : Qbar)⁻¹ * (yQ : Qbar)
          have hQab : qfPoly a b 1 = 0 := by
            have h1 : (zQ : Qbar)⁻¹ * (zQ : Qbar) = 1 := inv_mul_cancel₀ hzQ_K
            rw [← h1, qfPoly_homog, hQQK, mul_zero]
          have hpt : mkPt (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) hneQ hQQK = mkAffPt a b hQab :=
            mkPt_eq_iff.mpr ⟨(zQ : Qbar), hzQ_K, (mul_inv_cancel_left₀ hzQ_K _).symm,
              (mul_inv_cancel_left₀ hzQ_K _).symm, by ring⟩
          have hc_dot : (cX : Qbar) * (xQ : Qbar) + (cY : Qbar) * (yQ : Qbar) + (cZ : Qbar) * (zQ : Qbar) = 0 := by
            have hO : cX * xQ + cY * yQ + cZ * zQ = 0 := by simp [cX, cY, cZ]; ring
            simpa [map_add, map_mul] using congrArg O13.subtype hO
          have hL0 : (cX : Qbar) * a + (cY : Qbar) * b + (cZ : Qbar) = 0 := by
            simp only [a, b]; field_simp [hzQ_K]; linear_combination hc_dot
          have htrans_K : (cX : Qbar) * qfDy a b 1 - (cY : Qbar) * qfDx a b 1 ≠ 0 := by
            intro h0
            have hscaled : (zQ : Qbar) ^ 3 * ((cX : Qbar) * qfDy a b 1 - (cY : Qbar) * qfDx a b 1) =
                (cX : Qbar) * qfDy (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) -
                (cY : Qbar) * qfDx (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) := by
              simp only [a, b, qfDx, qfDy]; field_simp [hzQ_K]
            rw [h0, mul_zero] at hscaled
            have hcross := qf_cross_xz (xQ : Qbar) (yQ : Qbar) (zQ : Qbar)
              (cX : Qbar) (cY : Qbar) (cZ : Qbar)
              (qfDx (xQ : Qbar) (yQ : Qbar) (zQ : Qbar))
              (qfDy (xQ : Qbar) (yQ : Qbar) (zQ : Qbar))
              (qfDz (xQ : Qbar) (yQ : Qbar) (zQ : Qbar))
              hc_dot (by linear_combination qf_euler (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) + 4 * hQQK)
            rw [← hscaled, mul_zero] at hcross
            have hcz0 : (cY : Qbar) * qfDz (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) -
                (cZ : Qbar) * qfDy (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) = 0 :=
              (mul_eq_zero.mp hcross).resolve_left hzQ_K
            have hO0 : cY * qfDz xQ yQ zQ - cZ * qfDy xQ yQ zQ = 0 :=
              Subtype.ext hcz0
            have hψ0 := congrArg ψ13 hO0
            simp only [map_zero, map_mul, map_sub, cY, cZ, htO, qfDy, qfDz, map_add, map_pow,
              map_ofNat, hyQ0, hzQ] at hψ0
            have : ψ13 xQ ^ 4 = 0 := by linear_combination hψ0
            exact pow_ne_zero 4 hxQ this
          have hdiv1 := divHom_linForm_eq_one_affine hQab hL0 htrans_K
          have hLeq : mapV 1 O13.subtype L = linFormV1 (cX : Qbar) (cY : Qbar) (cZ : Qbar) :=
            mapV_linFormV1 O13.subtype cX cY cZ
          rw [hpt, divHom_congr hLeq hLK _]; exact hdiv1
      · intro P hPmem hPred
        obtain ⟨pP⟩ := exists_primPt13 P
        rcases pP with ⟨xP, yP, zP, hQP, hredP, hneP, hQPK, rfl⟩
        rw [redPt13_mkPt_primitive hQP hredP, redPt13_mkPt_primitive hQQ hredQ] at hPred
        rcases mkPt_eq_iff.mp hPred with ⟨u, hu, hux, _, huz⟩
        have hxP : ψ13 xP ≠ 0 := by rw [hux]; exact mul_ne_zero hu hxQ
        rcases isUnit_iff_exists_inv.mp ((isUnit_O13_iff_ψ13_ne_zero xP).mpr hxP) with ⟨xPi, hxPi⟩
        let bO : O13 := xQi * yQ
        let cO : O13 := xQi * zQ
        let bP : O13 := xPi * yP
        let cP : O13 := xPi * zP
        have hxQy : xQ * bO = yQ := by dsimp only [bO]; rw [← mul_assoc, hxQi, one_mul]
        have hxQz : xQ * cO = zQ := by dsimp only [cO]; rw [← mul_assoc, hxQi, one_mul]
        have hxPy : xP * bP = yP := by dsimp only [bP]; rw [← mul_assoc, hxPi, one_mul]
        have hxPz : xP * cP = zP := by dsimp only [cP]; rw [← mul_assoc, hxPi, one_mul]
        have hψbO : ψ13 bO = 0 := by
          have : ψ13 xQ * ψ13 bO = ψ13 yQ := by rw [← map_mul, hxQy]
          rw [hyQ0] at this; exact (mul_eq_zero.mp this).resolve_left hxQ
        have hψcO : ψ13 cO = 0 := by
          have : ψ13 xQ * ψ13 cO = ψ13 zQ := by rw [← map_mul, hxQz]
          rw [hzQ] at this; exact (mul_eq_zero.mp this).resolve_left hxQ
        have hψcP : ψ13 cP = 0 := by
          have : ψ13 xP * ψ13 cP = ψ13 zP := by rw [← map_mul, hxPz]
          rw [huz, hzQ, mul_zero] at this; exact (mul_eq_zero.mp this).resolve_left hxP
        have hLP0 : bP + tO * cP = bO + tO * cO := by
          have hev := evalVZero_of_ptPlace_mem_divHom hLK hPmem
          rw [evalVZero_mkPt, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ hQPK] at hev
          have hO0 : cX * xP + cY * yP + cZ * zP = 0 := by
            apply Subtype.ext; change (cX : Qbar) * (xP : Qbar) + (cY : Qbar) * (yP : Qbar) + (cZ : Qbar) * (zP : Qbar) = 0; exact hev
          have h1 : xQ * (xP * (bP + tO * cP - (bO + tO * cO))) = 0 := by
            calc xQ * (xP * (bP + tO * cP - (bO + tO * cO)))
                = xQ * (xP * bP) + tO * xQ * (xP * cP) - xP * (xQ * bO + tO * (xQ * cO)) := by ring
              _ = cX * xP + cY * yP + cZ * zP := by rw [hxPy, hxPz, hxQy, hxQz]; simp [cX, cY, cZ]; ring
              _ = 0 := hO0
          have hxQ0 : xQ ≠ 0 := fun h => hxQ (by rw [h, map_zero])
          have hxP0 : xP ≠ 0 := fun h => hxP (by rw [h, map_zero])
          exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hxQ0)).resolve_left hxP0)
        let pY : Polynomial O13 := Polynomial.C (bO + tO * cO) - Polynomial.C tO * Polynomial.X
        let f : Polynomial O13 := qfPoly 1 pY Polynomial.X
        have hfcO : f.eval cO = 0 := by
          have hpY : pY.eval cO = bO := by simp [pY]
          have h1 : f.eval cO = qfPoly 1 bO cO := by
            simp only [f, qfPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hpY]
          rw [h1]
          have hmul : xQ ^ 4 * qfPoly 1 bO cO = qfPoly xQ yQ zQ := by
            rw [← qfPoly_homog xQ 1 bO cO, mul_one, hxQy, hxQz]
          rw [hQQ] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (fun h => hxQ (by rw [h, map_zero])))
        have hfcP : f.eval cP = 0 := by
          have hpY : pY.eval cP = bP := by
            simp only [pY, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination -hLP0
          have h1 : f.eval cP = qfPoly 1 bP cP := by
            simp only [f, qfPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hpY]
          rw [h1]
          have hmul : xP ^ 4 * qfPoly 1 bP cP = qfPoly xP yP zP := by
            rw [← qfPoly_homog xP 1 bP cP, mul_one, hxPy, hxPz]
          rw [hQP] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (fun h => hxP (by rw [h, map_zero])))
        have hfder : f.derivative.eval cO = qfDz 1 bO cO - tO * qfDy 1 bO cO := by
          have hpY_ev : pY.eval cO = bO := by simp [pY]
          have hpY_der : pY.derivative = -Polynomial.C tO := by simp [pY]
          simp only [f, qfPoly, Polynomial.derivative_add, Polynomial.derivative_sub,
            Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
            Polynomial.derivative_one, Polynomial.derivative_ofNat, hpY_der,
            Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
            Polynomial.eval_zero, Polynomial.eval_ofNat, hpY_ev]
          unfold qfDy qfDz; ring
        have hfder_ne : ψ13 (f.derivative.eval cO) ≠ 0 := by
          rw [hfder]
          simp [qfDy, qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, hψbO, hψcO]
        have hc_eq : cP = cO := simple_root_O13_unique f cO cP hfcO hfcP (by rw [hψcP, hψcO]) hfder_ne
        have hb_eq : bP = bO := by linear_combination hLP0 - tO * hc_eq
        apply mkPt_eq_iff.mpr
        have hxPK_ne : (xP : Qbar) ≠ 0 := fun h0 => hxP (by rw [show xP = 0 from Subtype.ext h0, map_zero])
        refine ⟨(xP : Qbar) * (xQ : Qbar)⁻¹, mul_ne_zero hxPK_ne (inv_ne_zero hxQK_ne), ?_, ?_, ?_⟩
        · field_simp [hxQK_ne]
        · have h1 : (xP : Qbar) * (bP : Qbar) = (yP : Qbar) := congrArg O13.subtype hxPy
          have h2 : (xQ : Qbar) * (bO : Qbar) = (yQ : Qbar) := congrArg O13.subtype hxQy
          rw [hb_eq] at h1; field_simp [hxQK_ne]; linear_combination -h1 * (xQ : Qbar) + (xP : Qbar) * h2
        · have h1 : (xP : Qbar) * (cP : Qbar) = (zP : Qbar) := congrArg O13.subtype hxPz
          have h2 : (xQ : Qbar) * (cO : Qbar) = (zQ : Qbar) := congrArg O13.subtype hxQz
          rw [hc_eq] at h1; field_simp [hxQK_ne]; linear_combination -h1 * (xQ : Qbar) + (xP : Qbar) * h2
    · -- Subcase `P1 = (0, 1, 0)`.
      have hyQ : ψ13 yQ ≠ 0 := by rw [huy1, mul_one]; exact hu1
      have hxQ0 : ψ13 xQ = 0 := by rw [hux1, mul_zero]
      rcases isUnit_iff_exists_inv.mp ((isUnit_O13_iff_ψ13_ne_zero yQ).mpr hyQ) with ⟨yQi, hyQi⟩
      let badPoly (P : QfPoint k13) : Polynomial k13 :=
        let p := Quotient.out P
        Polynomial.C p.z + Polynomial.C p.x * Polynomial.X
      have hbad_ne : ∀ P ∈ S, badPoly P ≠ 0 := by
        intro P hPS h0
        have hc0 := congrArg (fun q : Polynomial k13 => q.coeff 0) h0
        have hc1 := congrArg (fun q : Polynomial k13 => q.coeff 1) h0
        simp only [badPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
          Polynomial.coeff_X, Polynomial.coeff_zero, mul_zero, mul_one, add_zero, zero_add,
          ↓reduceIte, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at hc0 hc1
        have hpy : (Quotient.out P).y ≠ 0 := by
          rcases (Quotient.out P).hne with h | h | h; exact absurd hc1 h; exact h; exact absurd hc0 h
        have hPeq : mkPt (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) hredQ hQred = P := by
          have hrep : mkPt (Quotient.out P).x (Quotient.out P).y (Quotient.out P).z
              (Quotient.out P).hne (Quotient.out P).hQ = P := Quotient.out_eq P
          rw [← hrep]
          exact (mkPt_eq_iff.mpr ⟨(Quotient.out P).y * (ψ13 yQ)⁻¹,
            mul_ne_zero hpy (inv_ne_zero hyQ),
            by rw [hc1, hxQ0, mul_zero], by field_simp [hyQ], by rw [hc0, hzQ, mul_zero]⟩).symm
        exact hQS (hPeq ▸ hPS)
      let bad : Finset k13 := S.biUnion fun P => (badPoly P).roots.toFinset
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      obtain ⟨tO, htO⟩ := hψ_surj t
      let cX : O13 := tO * yQ
      let cY : O13 := -(zQ + tO * xQ)
      let cZ : O13 := yQ
      let L : V 1 O13 := linFormV1 cX cY cZ
      have hL_bar_ne : mapV 1 ψ13 L ≠ 0 := by
        rw [mapV_linFormV1, linFormV1_ne_zero_iff]; exact Or.inr (Or.inr hyQ)
      have hLK : mapV 1 O13.subtype L ≠ 0 := fun h0 => hL_bar_ne (by
        ext j; have := congrFun h0 j; change ψ13 (L j) = 0
        rw [show L j = 0 from Subtype.ext this, map_zero])
      have hyQK_ne : (yQ : Qbar) ≠ 0 := fun h0 => hyQ (by rw [show yQ = 0 from Subtype.ext h0, map_zero])
      refine ⟨L, hLK, hL_bar_ne, ?_, ?_, ?_⟩
      · intro P hPS hev
        rw [mapV_linFormV1] at hev
        have hPeq : P = mkPt (Quotient.out P).x (Quotient.out P).y (Quotient.out P).z
            (Quotient.out P).hne (Quotient.out P).hQ := (Quotient.out_eq P).symm
        rw [hPeq, evalVZero_mkPt, evalV_linFormV1 _ _ _ _ _ _ (Quotient.out P).hQ] at hev
        simp only [cX, cY, cZ, map_neg, map_add, map_mul, hxQ0, hzQ, htO, mul_zero, add_zero,
          neg_zero, zero_mul] at hev
        apply ht; rw [Finset.mem_biUnion]
        refine ⟨P, hPS, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hbad_ne P hPS)).mpr ?_)⟩
        simp only [Polynomial.IsRoot, badPoly, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        exact (mul_eq_zero.mp (show ψ13 yQ * ((Quotient.out P).z + (Quotient.out P).x * t) = 0 by
          linear_combination hev)).resolve_left hyQ
      · by_cases hzQ_K : (zQ : Qbar) = 0
        · have hxQ_K : (xQ : Qbar) = 0 := by
            have hQ0 : qfPoly (xQ : Qbar) (yQ : Qbar) 0 = 0 := hzQ_K ▸ hQQK
            rcases (qfPoly_z_eq_zero_iff (Or.inr hyQK_ne)).mp hQ0 with
                ⟨_, _, _, hy, _⟩ | ⟨c, _, hx, _, _⟩ | ⟨c, _, hx, hy, _⟩
            · exact absurd (by simpa using hy) hyQK_ne
            · simp [hx]
            · exfalso; have : xQ = yQ := Subtype.ext (by rw [hx, hy])
              rw [this] at hxQ0; exact hyQ hxQ0
          have hpt : mkPt (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) hneQ hQQK = P1_pt Qbar :=
            mkPt_eq_iff.mpr ⟨(yQ : Qbar), hyQK_ne, by simp [hxQ_K], by ring, by simp [hzQ_K]⟩
          rw [hpt, ptPlace_P1]
          have hcY0 : (cY : Qbar) = 0 := by
            change -((zQ : Qbar) + (tO : Qbar) * (xQ : Qbar)) = 0; simp [hxQ_K, hzQ_K]
          have hinf : infEmb Qbar .P1 (toFuncField 1 (mapV 1 O13.subtype L)) =
              HahnSeries.C ((tO : Qbar) * (yQ : Qbar)) * infAlpha Qbar .P1 + HahnSeries.C (yQ : Qbar) := by
            rw [mapV_linFormV1, linFormV1]
            simp only [LinearMap.map_smul, map_add,
              infEmb_smul_Qbar, infEmb_monX, infEmb_monZ, mul_one]
            change HahnSeries.C ((tO : Qbar) * (yQ : Qbar)) * infAlpha Qbar .P1 +
              HahnSeries.C (cY : Qbar) * _ + HahnSeries.C (yQ : Qbar) = _
            rw [hcY0, map_zero, zero_mul, add_zero]
          have hord : ordAt (Place.inf .P1) (toFuncFieldUnit 1 (mapV 1 O13.subtype L) hLK) = 0 := by
            change (infEmb Qbar .P1 (toFuncField 1 (mapV 1 O13.subtype L))).order = 0
            rw [hinf]
            have hα_ge : ∀ j : ℤ, j ≤ 0 → (infAlpha Qbar .P1).coeff j = 0 := fun j hj =>
              HahnSeries.coeff_eq_zero_of_lt_order (by rw [infAlpha_order_P1 Qbar]; omega)
            refine laurent_order_eq ?_ ?_
            · rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
                sub_zero, hα_ge 0 le_rfl, mul_zero, zero_add, HahnSeries.C_apply,
                HahnSeries.coeff_single_same]
              exact hyQK_ne
            · intro j hj
              rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
                sub_zero, hα_ge j (le_of_lt hj), mul_zero, zero_add, HahnSeries.C_apply,
                HahnSeries.coeff_single]
              simp [ne_of_lt hj]
          simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul,
            H_Z_apply_P1, hord]; ring
        · set a : Qbar := (zQ : Qbar)⁻¹ * (xQ : Qbar)
          set b : Qbar := (zQ : Qbar)⁻¹ * (yQ : Qbar)
          have hQab : qfPoly a b 1 = 0 := by
            have h1 : (zQ : Qbar)⁻¹ * (zQ : Qbar) = 1 := inv_mul_cancel₀ hzQ_K
            rw [← h1, qfPoly_homog, hQQK, mul_zero]
          have hpt : mkPt (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) hneQ hQQK = mkAffPt a b hQab :=
            mkPt_eq_iff.mpr ⟨(zQ : Qbar), hzQ_K, (mul_inv_cancel_left₀ hzQ_K _).symm,
              (mul_inv_cancel_left₀ hzQ_K _).symm, by ring⟩
          have hc_dot : (cX : Qbar) * (xQ : Qbar) + (cY : Qbar) * (yQ : Qbar) + (cZ : Qbar) * (zQ : Qbar) = 0 := by
            have hO : cX * xQ + cY * yQ + cZ * zQ = 0 := by simp [cX, cY, cZ]; ring
            simpa [map_add, map_mul] using congrArg O13.subtype hO
          have hL0 : (cX : Qbar) * a + (cY : Qbar) * b + (cZ : Qbar) = 0 := by
            simp only [a, b]; field_simp [hzQ_K]; linear_combination hc_dot
          have htrans_K : (cX : Qbar) * qfDy a b 1 - (cY : Qbar) * qfDx a b 1 ≠ 0 := by
            intro h0
            have hscaled : (zQ : Qbar) ^ 3 * ((cX : Qbar) * qfDy a b 1 - (cY : Qbar) * qfDx a b 1) =
                (cX : Qbar) * qfDy (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) -
                (cY : Qbar) * qfDx (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) := by
              simp only [a, b, qfDx, qfDy]; field_simp [hzQ_K]
            rw [h0, mul_zero] at hscaled
            have hcross := qf_cross_yz (xQ : Qbar) (yQ : Qbar) (zQ : Qbar)
              (cX : Qbar) (cY : Qbar) (cZ : Qbar)
              (qfDx (xQ : Qbar) (yQ : Qbar) (zQ : Qbar))
              (qfDy (xQ : Qbar) (yQ : Qbar) (zQ : Qbar))
              (qfDz (xQ : Qbar) (yQ : Qbar) (zQ : Qbar))
              hc_dot (by linear_combination qf_euler (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) + 4 * hQQK)
            rw [← hscaled, mul_zero] at hcross
            have hcz0 : (cZ : Qbar) * qfDx (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) -
                (cX : Qbar) * qfDz (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) = 0 :=
              (mul_eq_zero.mp hcross).resolve_left hzQ_K
            have hO0 : cZ * qfDx xQ yQ zQ - cX * qfDz xQ yQ zQ = 0 := Subtype.ext hcz0
            have hψ0 := congrArg ψ13 hO0
            simp only [map_zero, map_mul, map_sub, cX, cZ, htO, qfDx, qfDz, map_add, map_pow,
              map_ofNat, hxQ0, hzQ] at hψ0
            have : ψ13 yQ ^ 4 = 0 := by linear_combination hψ0
            exact pow_ne_zero 4 hyQ this
          have hdiv1 := divHom_linForm_eq_one_affine hQab hL0 htrans_K
          have hLeq : mapV 1 O13.subtype L = linFormV1 (cX : Qbar) (cY : Qbar) (cZ : Qbar) :=
            mapV_linFormV1 O13.subtype cX cY cZ
          rw [hpt, divHom_congr hLeq hLK _]; exact hdiv1
      · intro P hPmem hPred
        obtain ⟨pP⟩ := exists_primPt13 P
        rcases pP with ⟨xP, yP, zP, hQP, hredP, hneP, hQPK, rfl⟩
        rw [redPt13_mkPt_primitive hQP hredP, redPt13_mkPt_primitive hQQ hredQ] at hPred
        rcases mkPt_eq_iff.mp hPred with ⟨u, hu, hux, huy, _⟩
        have hyP : ψ13 yP ≠ 0 := by rw [huy]; exact mul_ne_zero hu hyQ
        rcases isUnit_iff_exists_inv.mp ((isUnit_O13_iff_ψ13_ne_zero yP).mpr hyP) with ⟨yPi, hyPi⟩
        let aO : O13 := yQi * xQ
        let cO : O13 := yQi * zQ
        let aP : O13 := yPi * xP
        let cP : O13 := yPi * zP
        have hyQx : yQ * aO = xQ := by dsimp only [aO]; rw [← mul_assoc, hyQi, one_mul]
        have hyQz : yQ * cO = zQ := by dsimp only [cO]; rw [← mul_assoc, hyQi, one_mul]
        have hyPx : yP * aP = xP := by dsimp only [aP]; rw [← mul_assoc, hyPi, one_mul]
        have hyPz : yP * cP = zP := by dsimp only [cP]; rw [← mul_assoc, hyPi, one_mul]
        have hψaO : ψ13 aO = 0 := by
          have : ψ13 yQ * ψ13 aO = ψ13 xQ := by rw [← map_mul, hyQx]
          rw [hxQ0] at this; exact (mul_eq_zero.mp this).resolve_left hyQ
        have hψcO : ψ13 cO = 0 := by
          have : ψ13 yQ * ψ13 cO = ψ13 zQ := by rw [← map_mul, hyQz]
          rw [hzQ] at this; exact (mul_eq_zero.mp this).resolve_left hyQ
        have hψaP : ψ13 aP = 0 := by
          have : ψ13 yP * ψ13 aP = ψ13 xP := by rw [← map_mul, hyPx]
          rw [hux, hxQ0, mul_zero] at this; exact (mul_eq_zero.mp this).resolve_left hyP
        have hLP0 : cP + tO * aP = cO + tO * aO := by
          have hev := evalVZero_of_ptPlace_mem_divHom hLK hPmem
          rw [evalVZero_mkPt, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ hQPK] at hev
          have hO0 : cX * xP + cY * yP + cZ * zP = 0 := by
            apply Subtype.ext; change (cX : Qbar) * (xP : Qbar) + (cY : Qbar) * (yP : Qbar) + (cZ : Qbar) * (zP : Qbar) = 0; exact hev
          have h1 : yQ * (yP * (cP + tO * aP - (cO + tO * aO))) = 0 := by
            calc yQ * (yP * (cP + tO * aP - (cO + tO * aO)))
                = yQ * (yP * cP) + tO * yQ * (yP * aP) - yP * (yQ * cO + tO * (yQ * aO)) := by ring
              _ = cX * xP + cY * yP + cZ * zP := by rw [hyPx, hyPz, hyQx, hyQz]; simp [cX, cY, cZ]; ring
              _ = 0 := hO0
          have hyQ0 : yQ ≠ 0 := fun h => hyQ (by rw [h, map_zero])
          have hyP0 : yP ≠ 0 := fun h => hyP (by rw [h, map_zero])
          exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hyQ0)).resolve_left hyP0)
        let pZ : Polynomial O13 := Polynomial.C (cO + tO * aO) - Polynomial.C tO * Polynomial.X
        let f : Polynomial O13 := qfPoly Polynomial.X 1 pZ
        have hfaO : f.eval aO = 0 := by
          have hpZ : pZ.eval aO = cO := by simp [pZ]
          have h1 : f.eval aO = qfPoly aO 1 cO := by
            simp only [f, qfPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hpZ]
          rw [h1]
          have hmul : yQ ^ 4 * qfPoly aO 1 cO = qfPoly xQ yQ zQ := by
            rw [← qfPoly_homog yQ aO 1 cO, mul_one, hyQx, hyQz]
          rw [hQQ] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (fun h => hyQ (by rw [h, map_zero])))
        have hfaP : f.eval aP = 0 := by
          have hpZ : pZ.eval aP = cP := by
            simp only [pZ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination -hLP0
          have h1 : f.eval aP = qfPoly aP 1 cP := by
            simp only [f, qfPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hpZ]
          rw [h1]
          have hmul : yP ^ 4 * qfPoly aP 1 cP = qfPoly xP yP zP := by
            rw [← qfPoly_homog yP aP 1 cP, mul_one, hyPx, hyPz]
          rw [hQP] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (fun h => hyP (by rw [h, map_zero])))
        have hfder : f.derivative.eval aO = qfDx aO 1 cO - tO * qfDz aO 1 cO := by
          have hpZ_ev : pZ.eval aO = cO := by simp [pZ]
          have hpZ_der : pZ.derivative = -Polynomial.C tO := by simp [pZ]
          simp only [f, qfPoly, Polynomial.derivative_add, Polynomial.derivative_sub,
            Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
            Polynomial.derivative_one, Polynomial.derivative_ofNat, hpZ_der,
            Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
            Polynomial.eval_zero, Polynomial.eval_ofNat, hpZ_ev]
          unfold qfDx qfDz; ring
        have hfder_ne : ψ13 (f.derivative.eval aO) ≠ 0 := by
          rw [hfder]
          simp [qfDx, qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, hψaO, hψcO]
        have ha_eq : aP = aO := simple_root_O13_unique f aO aP hfaO hfaP (by rw [hψaP, hψaO]) hfder_ne
        have hc_eq : cP = cO := by linear_combination hLP0 - tO * ha_eq
        apply mkPt_eq_iff.mpr
        have hyPK_ne : (yP : Qbar) ≠ 0 := fun h0 => hyP (by rw [show yP = 0 from Subtype.ext h0, map_zero])
        refine ⟨(yP : Qbar) * (yQ : Qbar)⁻¹, mul_ne_zero hyPK_ne (inv_ne_zero hyQK_ne), ?_, ?_, ?_⟩
        · have h1 : (yP : Qbar) * (aP : Qbar) = (xP : Qbar) := congrArg O13.subtype hyPx
          have h2 : (yQ : Qbar) * (aO : Qbar) = (xQ : Qbar) := congrArg O13.subtype hyQx
          rw [ha_eq] at h1; field_simp [hyQK_ne]; linear_combination -h1 * (yQ : Qbar) + (yP : Qbar) * h2
        · field_simp [hyQK_ne]
        · have h1 : (yP : Qbar) * (cP : Qbar) = (zP : Qbar) := congrArg O13.subtype hyPz
          have h2 : (yQ : Qbar) * (cO : Qbar) = (zQ : Qbar) := congrArg O13.subtype hyQz
          rw [hc_eq] at h1; field_simp [hyQK_ne]; linear_combination -h1 * (yQ : Qbar) + (yP : Qbar) * h2
    · -- Subcase `P2 = (1, 1, 0)`.
      have hyQ : ψ13 yQ ≠ 0 := by rw [huy2, mul_one]; exact hu2
      have hxyQ : ψ13 xQ = ψ13 yQ := by rw [hux2, huy2]
      rcases isUnit_iff_exists_inv.mp ((isUnit_O13_iff_ψ13_ne_zero yQ).mpr hyQ) with ⟨yQi, hyQi⟩
      let badPoly (P : QfPoint k13) : Polynomial k13 :=
        let p := Quotient.out P
        Polynomial.C p.z + Polynomial.C (p.x - p.y) * Polynomial.X
      have hbad_ne : ∀ P ∈ S, badPoly P ≠ 0 := by
        intro P hPS h0
        have hc0 := congrArg (fun q : Polynomial k13 => q.coeff 0) h0
        have hc1 := congrArg (fun q : Polynomial k13 => q.coeff 1) h0
        simp only [badPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
          Polynomial.coeff_X, Polynomial.coeff_zero, mul_zero, mul_one, add_zero, zero_add,
          ↓reduceIte, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at hc0 hc1
        have hpxy : (Quotient.out P).x = (Quotient.out P).y := sub_eq_zero.mp hc1
        have hpy : (Quotient.out P).y ≠ 0 := by
          rcases (Quotient.out P).hne with h | h | h; exact hpxy ▸ h; exact h; exact absurd hc0 h
        have hPeq : mkPt (ψ13 xQ) (ψ13 yQ) (ψ13 zQ) hredQ hQred = P := by
          have hrep : mkPt (Quotient.out P).x (Quotient.out P).y (Quotient.out P).z
              (Quotient.out P).hne (Quotient.out P).hQ = P := Quotient.out_eq P
          rw [← hrep]
          exact (mkPt_eq_iff.mpr ⟨(Quotient.out P).y * (ψ13 yQ)⁻¹,
            mul_ne_zero hpy (inv_ne_zero hyQ),
            by rw [hpxy, hxyQ]; field_simp [hyQ], by field_simp [hyQ], by rw [hc0, hzQ, mul_zero]⟩).symm
        exact hQS (hPeq ▸ hPS)
      let bad : Finset k13 := {-1} ∪ S.biUnion fun P => (badPoly P).roots.toFinset
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht_ne_m1 : t + 1 ≠ 0 := by
        intro h0; apply ht; rw [Finset.mem_union]; left
        simp [show t = -1 by linear_combination h0]
      obtain ⟨tO, htO⟩ := hψ_surj t
      let cX : O13 := tO * yQ
      let cY : O13 := -(zQ + tO * xQ)
      let cZ : O13 := yQ
      let L : V 1 O13 := linFormV1 cX cY cZ
      have hL_bar_ne : mapV 1 ψ13 L ≠ 0 := by
        rw [mapV_linFormV1, linFormV1_ne_zero_iff]; exact Or.inr (Or.inr hyQ)
      have hLK : mapV 1 O13.subtype L ≠ 0 := fun h0 => hL_bar_ne (by
        ext j; have := congrFun h0 j; change ψ13 (L j) = 0
        rw [show L j = 0 from Subtype.ext this, map_zero])
      have hyQK_ne : (yQ : Qbar) ≠ 0 := fun h0 => hyQ (by rw [show yQ = 0 from Subtype.ext h0, map_zero])
      refine ⟨L, hLK, hL_bar_ne, ?_, ?_, ?_⟩
      · intro P hPS hev
        rw [mapV_linFormV1] at hev
        have hPeq : P = mkPt (Quotient.out P).x (Quotient.out P).y (Quotient.out P).z
            (Quotient.out P).hne (Quotient.out P).hQ := (Quotient.out_eq P).symm
        rw [hPeq, evalVZero_mkPt, evalV_linFormV1 _ _ _ _ _ _ (Quotient.out P).hQ] at hev
        simp only [cX, cY, cZ, map_neg, map_add, map_mul, hxyQ, hzQ, htO, zero_add] at hev
        apply ht; rw [Finset.mem_union]; right; rw [Finset.mem_biUnion]
        refine ⟨P, hPS, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hbad_ne P hPS)).mpr ?_)⟩
        simp only [Polynomial.IsRoot, badPoly, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        exact (mul_eq_zero.mp (show ψ13 yQ * ((Quotient.out P).z + ((Quotient.out P).x - (Quotient.out P).y) * t) = 0 by
          linear_combination hev)).resolve_left hyQ
      · by_cases hzQ_K : (zQ : Qbar) = 0
        · have hxyQ_K : (xQ : Qbar) = (yQ : Qbar) := by
            have hQ0 : qfPoly (xQ : Qbar) (yQ : Qbar) 0 = 0 := hzQ_K ▸ hQQK
            rcases (qfPoly_z_eq_zero_iff (Or.inr hyQK_ne)).mp hQ0 with
                ⟨_, _, _, hy, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨c, _, hx, hy, _⟩
            · exact absurd (by simpa using hy) hyQK_ne
            · exfalso; have hx0 : xQ = 0 := Subtype.ext (by simpa using hx)
              rw [hx0, map_zero] at hxyQ; exact hyQ hxyQ.symm
            · rw [hx, hy]
          have hpt : mkPt (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) hneQ hQQK = P2_pt Qbar :=
            mkPt_eq_iff.mpr ⟨(yQ : Qbar), hyQK_ne, by rw [hxyQ_K]; ring, by ring, by simp [hzQ_K]⟩
          rw [hpt, ptPlace_P2]
          have hcY_eq : (cY : Qbar) = -((tO : Qbar) * (yQ : Qbar)) := by
            change -((zQ : Qbar) + (tO : Qbar) * (xQ : Qbar)) = _; simp [hzQ_K, hxyQ_K]
          have hinf : infEmb Qbar .P2 (toFuncField 1 (mapV 1 O13.subtype L)) =
              HahnSeries.C ((tO : Qbar) * (yQ : Qbar)) * (infAlpha Qbar .P2 - laurentTInv Qbar) +
              HahnSeries.C (yQ : Qbar) := by
            rw [mapV_linFormV1, linFormV1]
            simp only [LinearMap.map_smul, map_add,
              infEmb_smul_Qbar, infEmb_monX, infEmb_monY, infEmb_monZ, mul_one]
            change HahnSeries.C ((tO : Qbar) * (yQ : Qbar)) * infAlpha Qbar .P2 +
              HahnSeries.C (cY : Qbar) * laurentTInv Qbar +
              HahnSeries.C (yQ : Qbar) = _
            rw [hcY_eq, map_neg]; ring
          have hdiff : infAlpha Qbar .P2 - laurentTInv Qbar = laurentTInv Qbar * psIntToLaurent Qbar w2Z := by
            simp only [infAlpha]; ring
          have hord : ordAt (Place.inf .P2) (toFuncFieldUnit 1 (mapV 1 O13.subtype L) hLK) = 0 := by
            change (infEmb Qbar .P2 (toFuncField 1 (mapV 1 O13.subtype L))).order = 0
            rw [hinf, hdiff]
            have hprod_coeff : ∀ j : ℤ, (laurentTInv Qbar * psIntToLaurent Qbar w2Z).coeff j =
                (psIntToLaurent Qbar w2Z).coeff (j + 1) := fun j => by
              rw [laurentTInv, HahnSeries.coeff_single_mul, sub_neg_eq_add, one_mul]
            have hc0 : (laurentTInv Qbar * psIntToLaurent Qbar w2Z).coeff 0 = 1 := by
              rw [hprod_coeff 0, zero_add]
              have h1 := psIntToLaurent_coeff_ofNat Qbar w2Z 1
              rw [Nat.cast_one, w2Z_coeff_one, Int.cast_one] at h1; exact h1
            have hneg : ∀ j : ℤ, j < 0 → (laurentTInv Qbar * psIntToLaurent Qbar w2Z).coeff j = 0 := by
              intro j hj; rw [hprod_coeff j]
              by_cases hj1 : j + 1 < 0
              · exact psIntToLaurent_coeff_neg Qbar w2Z hj1
              · have hjeq : j + 1 = 0 := by omega
                rw [hjeq]
                have h0 := psIntToLaurent_coeff_ofNat Qbar w2Z 0
                rw [Nat.cast_zero, w2Z_coeff_zero, Int.cast_zero] at h0; exact h0
            have ht1_K : (tO : Qbar) + 1 ≠ 0 := fun h0 => ht_ne_m1 (by
              have hO0 : tO + 1 = 0 := Subtype.ext (by simpa using h0)
              have hψ0 := congrArg ψ13 hO0; simpa [htO] using hψ0)
            refine laurent_order_eq ?_ ?_
            · rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
                sub_zero, hc0, mul_one, HahnSeries.C_apply, HahnSeries.coeff_single_same]
              have : (tO : Qbar) * (yQ : Qbar) + (yQ : Qbar) = ((tO : Qbar) + 1) * (yQ : Qbar) := by ring
              rw [this]; exact mul_ne_zero ht1_K hyQK_ne
            · intro j hj
              rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
                sub_zero, hneg j hj, mul_zero, zero_add, HahnSeries.C_apply,
                HahnSeries.coeff_single]
              simp [ne_of_lt hj]
          simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul,
            H_Z_apply_P2, hord]; ring
        · set a : Qbar := (zQ : Qbar)⁻¹ * (xQ : Qbar)
          set b : Qbar := (zQ : Qbar)⁻¹ * (yQ : Qbar)
          have hQab : qfPoly a b 1 = 0 := by
            have h1 : (zQ : Qbar)⁻¹ * (zQ : Qbar) = 1 := inv_mul_cancel₀ hzQ_K
            rw [← h1, qfPoly_homog, hQQK, mul_zero]
          have hpt : mkPt (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) hneQ hQQK = mkAffPt a b hQab :=
            mkPt_eq_iff.mpr ⟨(zQ : Qbar), hzQ_K, (mul_inv_cancel_left₀ hzQ_K _).symm,
              (mul_inv_cancel_left₀ hzQ_K _).symm, by ring⟩
          have hc_dot : (cX : Qbar) * (xQ : Qbar) + (cY : Qbar) * (yQ : Qbar) + (cZ : Qbar) * (zQ : Qbar) = 0 := by
            have hO : cX * xQ + cY * yQ + cZ * zQ = 0 := by simp [cX, cY, cZ]; ring
            simpa [map_add, map_mul] using congrArg O13.subtype hO
          have hL0 : (cX : Qbar) * a + (cY : Qbar) * b + (cZ : Qbar) = 0 := by
            simp only [a, b]; field_simp [hzQ_K]; linear_combination hc_dot
          have htrans_K : (cX : Qbar) * qfDy a b 1 - (cY : Qbar) * qfDx a b 1 ≠ 0 := by
            intro h0
            have hscaled : (zQ : Qbar) ^ 3 * ((cX : Qbar) * qfDy a b 1 - (cY : Qbar) * qfDx a b 1) =
                (cX : Qbar) * qfDy (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) -
                (cY : Qbar) * qfDx (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) := by
              simp only [a, b, qfDx, qfDy]; field_simp [hzQ_K]
            rw [h0, mul_zero] at hscaled
            have hcross := qf_cross_yz (xQ : Qbar) (yQ : Qbar) (zQ : Qbar)
              (cX : Qbar) (cY : Qbar) (cZ : Qbar)
              (qfDx (xQ : Qbar) (yQ : Qbar) (zQ : Qbar))
              (qfDy (xQ : Qbar) (yQ : Qbar) (zQ : Qbar))
              (qfDz (xQ : Qbar) (yQ : Qbar) (zQ : Qbar))
              hc_dot (by linear_combination qf_euler (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) + 4 * hQQK)
            rw [← hscaled, mul_zero] at hcross
            have hcz0 : (cZ : Qbar) * qfDx (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) -
                (cX : Qbar) * qfDz (xQ : Qbar) (yQ : Qbar) (zQ : Qbar) = 0 :=
              (mul_eq_zero.mp hcross).resolve_left hzQ_K
            have hO0 : cZ * qfDx xQ yQ zQ - cX * qfDz xQ yQ zQ = 0 := Subtype.ext hcz0
            have hψ0 := congrArg ψ13 hO0
            simp only [map_zero, map_mul, map_sub, cX, cZ, htO, qfDx, qfDz, map_add, map_pow,
              map_ofNat, hxyQ, hzQ] at hψ0
            have : -(t + 1) * ψ13 yQ ^ 4 = 0 := by linear_combination hψ0
            exact mul_ne_zero (neg_ne_zero.mpr ht_ne_m1) (pow_ne_zero 4 hyQ) this
          have hdiv1 := divHom_linForm_eq_one_affine hQab hL0 htrans_K
          have hLeq : mapV 1 O13.subtype L = linFormV1 (cX : Qbar) (cY : Qbar) (cZ : Qbar) :=
            mapV_linFormV1 O13.subtype cX cY cZ
          rw [hpt, divHom_congr hLeq hLK _]; exact hdiv1
      · intro P hPmem hPred
        obtain ⟨pP⟩ := exists_primPt13 P
        rcases pP with ⟨xP, yP, zP, hQP, hredP, hneP, hQPK, rfl⟩
        rw [redPt13_mkPt_primitive hQP hredP, redPt13_mkPt_primitive hQQ hredQ] at hPred
        rcases mkPt_eq_iff.mp hPred with ⟨u, hu, hux, huy, _⟩
        have hyP : ψ13 yP ≠ 0 := by rw [huy]; exact mul_ne_zero hu hyQ
        rcases isUnit_iff_exists_inv.mp ((isUnit_O13_iff_ψ13_ne_zero yP).mpr hyP) with ⟨yPi, hyPi⟩
        let aO : O13 := yQi * xQ
        let cO : O13 := yQi * zQ
        let aP : O13 := yPi * xP
        let cP : O13 := yPi * zP
        have hyQx : yQ * aO = xQ := by dsimp only [aO]; rw [← mul_assoc, hyQi, one_mul]
        have hyQz : yQ * cO = zQ := by dsimp only [cO]; rw [← mul_assoc, hyQi, one_mul]
        have hyPx : yP * aP = xP := by dsimp only [aP]; rw [← mul_assoc, hyPi, one_mul]
        have hyPz : yP * cP = zP := by dsimp only [cP]; rw [← mul_assoc, hyPi, one_mul]
        have hψaO : ψ13 aO = 1 := by
          have : ψ13 yQ * ψ13 aO = ψ13 xQ := by rw [← map_mul, hyQx]
          rw [hxyQ] at this; exact mul_left_cancel₀ hyQ (by simpa using this)
        have hψcO : ψ13 cO = 0 := by
          have : ψ13 yQ * ψ13 cO = ψ13 zQ := by rw [← map_mul, hyQz]
          rw [hzQ] at this; exact (mul_eq_zero.mp this).resolve_left hyQ
        have hψaP : ψ13 aP = 1 := by
          have : ψ13 yP * ψ13 aP = ψ13 xP := by rw [← map_mul, hyPx]
          rw [hux, huy, hxyQ] at this
          exact mul_left_cancel₀ (mul_ne_zero hu hyQ) (by simpa using this)
        have hLP0 : cP + tO * aP = cO + tO * aO := by
          have hev := evalVZero_of_ptPlace_mem_divHom hLK hPmem
          rw [evalVZero_mkPt, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ hQPK] at hev
          have hO0 : cX * xP + cY * yP + cZ * zP = 0 := by
            apply Subtype.ext; change (cX : Qbar) * (xP : Qbar) + (cY : Qbar) * (yP : Qbar) + (cZ : Qbar) * (zP : Qbar) = 0; exact hev
          have h1 : yQ * (yP * (cP + tO * aP - (cO + tO * aO))) = 0 := by
            calc yQ * (yP * (cP + tO * aP - (cO + tO * aO)))
                = yQ * (yP * cP) + tO * yQ * (yP * aP) - yP * (yQ * cO + tO * (yQ * aO)) := by ring
              _ = cX * xP + cY * yP + cZ * zP := by rw [hyPx, hyPz, hyQx, hyQz]; simp [cX, cY, cZ]; ring
              _ = 0 := hO0
          have hyQ0 : yQ ≠ 0 := fun h => hyQ (by rw [h, map_zero])
          have hyP0 : yP ≠ 0 := fun h => hyP (by rw [h, map_zero])
          exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hyQ0)).resolve_left hyP0)
        let pZ : Polynomial O13 := Polynomial.C (cO + tO * aO) - Polynomial.C tO * Polynomial.X
        let f : Polynomial O13 := qfPoly Polynomial.X 1 pZ
        have hfaO : f.eval aO = 0 := by
          have hpZ : pZ.eval aO = cO := by simp [pZ]
          have h1 : f.eval aO = qfPoly aO 1 cO := by
            simp only [f, qfPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hpZ]
          rw [h1]
          have hmul : yQ ^ 4 * qfPoly aO 1 cO = qfPoly xQ yQ zQ := by
            rw [← qfPoly_homog yQ aO 1 cO, mul_one, hyQx, hyQz]
          rw [hQQ] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (fun h => hyQ (by rw [h, map_zero])))
        have hfaP : f.eval aP = 0 := by
          have hpZ : pZ.eval aP = cP := by
            simp only [pZ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination -hLP0
          have h1 : f.eval aP = qfPoly aP 1 cP := by
            simp only [f, qfPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hpZ]
          rw [h1]
          have hmul : yP ^ 4 * qfPoly aP 1 cP = qfPoly xP yP zP := by
            rw [← qfPoly_homog yP aP 1 cP, mul_one, hyPx, hyPz]
          rw [hQP] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (fun h => hyP (by rw [h, map_zero])))
        have hfder : f.derivative.eval aO = qfDx aO 1 cO - tO * qfDz aO 1 cO := by
          have hpZ_ev : pZ.eval aO = cO := by simp [pZ]
          have hpZ_der : pZ.derivative = -Polynomial.C tO := by simp [pZ]
          simp only [f, qfPoly, Polynomial.derivative_add, Polynomial.derivative_sub,
            Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
            Polynomial.derivative_one, Polynomial.derivative_ofNat, hpZ_der,
            Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
            Polynomial.eval_zero, Polynomial.eval_ofNat, hpZ_ev]
          unfold qfDx qfDz; ring
        have hfder_ne : ψ13 (f.derivative.eval aO) ≠ 0 := by
          rw [hfder]
          simp only [qfDx, qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
            hψaO, hψcO, htO]
          have : (3 * 1 ^ 2 * 0 - 2 * 1 * 1 ^ 2 - 6 * 1 * 0 ^ 2 + 1 ^ 3 + 2 * 1 * 0 ^ 2 + 0 ^ 3 : k13) -
              t * (1 ^ 3 - 6 * 1 ^ 2 * 0 + 4 * 1 * 1 * 0 + 3 * 1 * 0 ^ 2 + 2 * 1 ^ 2 * 0 - 9 * 1 * 0 ^ 2 + 4 * 0 ^ 3) =
              -(t + 1) := by ring
          rw [this]; exact neg_ne_zero.mpr ht_ne_m1
        have ha_eq : aP = aO := simple_root_O13_unique f aO aP hfaO hfaP (by rw [hψaP, hψaO]) hfder_ne
        have hc_eq : cP = cO := by linear_combination hLP0 - tO * ha_eq
        apply mkPt_eq_iff.mpr
        have hyPK_ne : (yP : Qbar) ≠ 0 := fun h0 => hyP (by rw [show yP = 0 from Subtype.ext h0, map_zero])
        refine ⟨(yP : Qbar) * (yQ : Qbar)⁻¹, mul_ne_zero hyPK_ne (inv_ne_zero hyQK_ne), ?_, ?_, ?_⟩
        · have h1 : (yP : Qbar) * (aP : Qbar) = (xP : Qbar) := congrArg O13.subtype hyPx
          have h2 : (yQ : Qbar) * (aO : Qbar) = (xQ : Qbar) := congrArg O13.subtype hyQx
          rw [ha_eq] at h1; field_simp [hyQK_ne]; linear_combination -h1 * (yQ : Qbar) + (yP : Qbar) * h2
        · field_simp [hyQK_ne]
        · have h1 : (yP : Qbar) * (cP : Qbar) = (zP : Qbar) := congrArg O13.subtype hyPz
          have h2 : (yQ : Qbar) * (cO : Qbar) = (zQ : Qbar) := congrArg O13.subtype hyQz
          rw [hc_eq] at h1; field_simp [hyQK_ne]; linear_combination -h1 * (yQ : Qbar) + (yP : Qbar) * h2

/-! ## Section 3: Crown-Jewel Smooth-Disk Functional `Φ_{Q̄}` & Smooth Lifting -/

/-- **Smooth-Disk Criterion (`Φ_{Q̄}`)**:
Suppose `Q0 : QfPoint Qbar` has smooth reduction `redPt13 Q0 ≠ S13_pt`, and `A, B : V d O13` are
primitive forms (`A_bar ≠ 0, B_bar ≠ 0`) such that `ptPlace Q0 ∉ (divHom d AK hAK).support` and
`B / A` has no poles on the mod-13 disk of `Q0`. Then:
1. `v13 (normRes (ptPlace Q0) (BK / AK)) ≤ 1`, AND
2. `v13 (normRes (ptPlace Q0) (BK / AK)) = 1` IFF `divHom d BK hBK v = divHom d AK hAK v` for
   EVERY `v : Place Qbar` with `redPt13 (ptOfPlaceQbar v) = redPt13 Q0`! -/
theorem v13_ratio_eval_le_one_and_eq_one_iff {d : ℕ} (A B : V d O13)
    (hA_bar : mapV d ψ13 A ≠ 0) (hB_bar : mapV d ψ13 B ≠ 0)
    (hAK : mapV d O13.subtype A ≠ 0) (hBK : mapV d O13.subtype B ≠ 0)
    (Q0 : QfPoint Qbar) (hQ0_sm : redPt13 Q0 ≠ S13_pt)
    (hQ0_notA : ptPlace Q0 ∉ (divHom d (mapV d O13.subtype A) hAK).support)
    (hno_pole : ∀ v : Place Qbar, redPt13 (ptOfPlaceQbar v) = redPt13 Q0 →
      divHom d (mapV d O13.subtype A) hAK v ≤ divHom d (mapV d O13.subtype B) hBK v) :
    v13 (normRes (ptPlace Q0) (toFuncField d (mapV d O13.subtype B) /
      toFuncField d (mapV d O13.subtype A))) ≤ 1 ∧
    (v13 (normRes (ptPlace Q0) (toFuncField d (mapV d O13.subtype B) /
      toFuncField d (mapV d O13.subtype A))) = 1 ↔
      ∀ v : Place Qbar, redPt13 (ptOfPlaceQbar v) = redPt13 Q0 →
        divHom d (mapV d O13.subtype B) hBK v = divHom d (mapV d O13.subtype A) hAK v) := by
  let AK := mapV d O13.subtype A
  let BK := mapV d O13.subtype B
  by_cases hQ0_B : ptPlace Q0 ∈ (divHom d BK hBK).support
  · have hnr0 : normRes (ptPlace Q0) (toFuncField d BK / toFuncField d AK) = 0 := by
      have hB0 : evalVZero BK Q0 := evalVZero_of_ptPlace_mem_divHom hBK hQ0_B
      have hA_ne : ¬ evalVZero AK Q0 := fun h => hQ0_notA (ptPlace_mem_divHom_of_evalVZero hAK h)
      induction Q0 using Quotient.inductionOn with
      | h t =>
        have hB0' : evalV d BK t.x t.y t.z = 0 := hB0
        have hA_ne' : evalV d AK t.x t.y t.z ≠ 0 := hA_ne
        change normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) (toFuncField d BK / toFuncField d AK) = 0
        rw [normRes_ptPlace_divHomRatio BK AK t.hne t.hQ hA_ne', hB0', zero_div]
    rw [hnr0, map_zero]
    refine ⟨zero_le, ⟨fun h => absurd h zero_ne_one, fun hall => ?_⟩⟩
    have heq := hall (ptPlace Q0) (by rw [ptOfPlaceQbar_ptPlace])
    have hA0 : divHom d AK hAK (ptPlace Q0) = 0 := Finsupp.notMem_support_iff.mp hQ0_notA
    exact absurd (heq.trans hA0) (Finsupp.mem_support_iff.mp hQ0_B)
  let ZA : Finset (QfPoint k13) := (finite_zeros_evalV_k13 hA_bar).toFinset
  let ZB : Finset (QfPoint k13) := (finite_zeros_evalV_k13 hB_bar).toFinset
  let SA : Finset (QfPoint k13) := ((divHom d AK hAK).support).image (fun v => redPt13 (ptOfPlaceQbar v))
  let SB : Finset (QfPoint k13) := ((divHom d BK hBK).support).image (fun v => redPt13 (ptOfPlaceQbar v))
  let S_avoid : Finset (QfPoint k13) := (ZA ∪ ZB ∪ SA ∪ SB).erase (redPt13 Q0)
  obtain ⟨L1, hL1K, hL1_bar, hL1_av, hL1_mult1, hL1_uniq⟩ :=
    exists_transversal_linForm_O13 Q0 hQ0_sm S_avoid (Finset.notMem_erase _ _)
  let SL1 : Finset (QfPoint k13) :=
    ((divHom 1 (mapV 1 O13.subtype L1) hL1K).support).image (fun v => redPt13 (ptOfPlaceQbar v))
  obtain ⟨L2, hL2_bar, hL2_av⟩ := exists_linForm_avoiding_O13 (ZA ∪ ZB ∪ SA ∪ SB ∪ SL1)
  have hL2K : mapV 1 O13.subtype L2 ≠ 0 := fun h0 => hL2_bar (by
    ext j; have := congrFun h0 j; change ψ13 (L2 j) = 0
    rw [show L2 j = 0 from Subtype.ext this, map_zero])
  let f : (QfFuncField Qbar)ˣ := toFuncFieldUnit d BK hBK / toFuncFieldUnit d AK hAK
  let g : (QfFuncField Qbar)ˣ := toFuncFieldUnit 1 (mapV 1 O13.subtype L1) hL1K /
      toFuncFieldUnit 1 (mapV 1 O13.subtype L2) hL2K
  have hdiv_f : divFuncRaw f = divHom d BK hBK - divHom d AK hAK := by
    ext v; simp [f, divHom, divFuncRaw_apply, ordAt_div]
  have hdiv_g : divFuncRaw g = divHom 1 (mapV 1 O13.subtype L1) hL1K -
      divHom 1 (mapV 1 O13.subtype L2) hL2K := by
    ext v; simp [g, divHom, divFuncRaw_apply, ordAt_div]
  have hsupp_zero : ∀ {m : ℕ} (X : V m O13) (hXK : mapV m O13.subtype X ≠ 0) (v : Place Qbar),
      v ∈ (divHom m (mapV m O13.subtype X) hXK).support →
      evalVZero (mapV m ψ13 X) (redPt13 (ptOfPlaceQbar v)) := fun X hXK v hv => by
    rw [← ptPlace_ptOfPlaceQbar v] at hv
    exact evalVZero_redPt13_of_evalVZero X (evalVZero_of_ptPlace_mem_divHom hXK hv)
  have hdisj12 : Disjoint (divHom 1 (mapV 1 O13.subtype L1) hL1K).support
      (divHom 1 (mapV 1 O13.subtype L2) hL2K).support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact hL2_av _ (by simp [SL1, Finset.mem_image.mpr ⟨v, hv1, rfl⟩]) (hsupp_zero L2 hL2K v hv2)
  have hdisj : Disjoint (divFuncRaw f).support (divFuncRaw g).support := by
    rw [Finset.disjoint_left]; intro v hvf hvg
    have hvf_AB : v ∈ (divHom d BK hBK).support ∨ v ∈ (divHom d AK hAK).support := by
      rw [hdiv_f, Finsupp.mem_support_iff, Finsupp.sub_apply] at hvf
      by_cases h1 : divHom d BK hBK v = 0
      · right; rw [Finsupp.mem_support_iff]; intro h2; rw [h1, h2] at hvf; simp at hvf
      · left; exact Finsupp.mem_support_iff.mpr h1
    have hred_AB : redPt13 (ptOfPlaceQbar v) ∈ SA ∪ SB := by
      rcases hvf_AB with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, h, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, h, rfl⟩)
    have hvg' : v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support ∨
        v ∈ (divHom 1 (mapV 1 O13.subtype L2) hL2K).support := by
      rw [hdiv_g, Finsupp.mem_support_iff, Finsupp.sub_apply] at hvg
      by_cases h1 : divHom 1 (mapV 1 O13.subtype L1) hL1K v = 0
      · right; rw [Finsupp.mem_support_iff]; intro h2; rw [h1, h2] at hvg; simp at hvg
      · left; exact Finsupp.mem_support_iff.mpr h1
    rcases hvg' with hv1 | hv2
    · by_cases heq : redPt13 (ptOfPlaceQbar v) = redPt13 Q0
      · have hPeq : ptOfPlaceQbar v = Q0 := hL1_uniq (ptOfPlaceQbar v) (by rwa [ptPlace_ptOfPlaceQbar]) heq
        have hvQ0 : v = ptPlace Q0 := by rw [← hPeq, ptPlace_ptOfPlaceQbar]
        subst hvQ0
        rcases hvf_AB with h | h; exact hQ0_B h; exact hQ0_notA h
      · refine hL1_av _ ?_ (hsupp_zero L1 hL1K v hv1)
        exact Finset.mem_erase.mpr ⟨heq, by rcases Finset.mem_union.mp hred_AB with h | h <;> simp [h]⟩
    · refine hL2_av _ ?_ (hsupp_zero L2 hL2K v hv2)
      rcases Finset.mem_union.mp hred_AB with h | h <;> simp [h]
  have hweil := weil_reciprocity hdisj
  have hf_eq : f.val = toFuncField d BK / toFuncField d AK := by
    rw [Units.val_div_eq_div_val]; rfl
  have hLHS : v13 (evalDiv f (divFuncRaw g)) = v13 (normRes (ptPlace Q0) f.val) := by
    have hord_f1 : ∀ v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support, ordAt v f = 0 :=
      fun v hv1 => by
        have hnot : v ∉ (divFuncRaw f).support := fun hvf =>
          Finset.disjoint_left.mp hdisj hvf (by
            rw [hdiv_g, Finsupp.mem_support_iff, Finsupp.sub_apply,
              Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj12 hv1), sub_zero]
            exact Finsupp.mem_support_iff.mp hv1)
        simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
    have hord_f2 : ∀ v ∈ (divHom 1 (mapV 1 O13.subtype L2) hL2K).support, ordAt v f = 0 :=
      fun v hv2 => by
        have hnot : v ∉ (divFuncRaw f).support := fun hvf =>
          Finset.disjoint_left.mp hdisj hvf (by
            rw [hdiv_g, Finsupp.mem_support_iff, Finsupp.sub_apply,
              Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj12 hv2), zero_sub, neg_ne_zero]
            exact Finsupp.mem_support_iff.mp hv2)
        simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
    have hord_neg2 : ∀ v ∈ ((-1 : ℤ) • divHom 1 (mapV 1 O13.subtype L2) hL2K).support, ordAt v f = 0 :=
      fun v hv => hord_f2 v (Finsupp.mem_support_iff.mpr (by
        have h := Finsupp.mem_support_iff.mp hv
        simp only [Finsupp.smul_apply, smul_eq_mul, neg_mul, one_mul, neg_ne_zero] at h; exact h))
    have hev_sub : evalDiv f (divFuncRaw g) =
        evalDiv f (divHom 1 (mapV 1 O13.subtype L1) hL1K) /
        evalDiv f (divHom 1 (mapV 1 O13.subtype L2) hL2K) := by
      rw [hdiv_g, sub_eq_add_neg, show -(divHom 1 (mapV 1 O13.subtype L2) hL2K) =
          (-1 : ℤ) • divHom 1 (mapV 1 O13.subtype L2) hL2K by simp,
        evalDiv_add f hord_f1 hord_neg2,
        evalDiv_zsmul f (-1 : ℤ) hord_f2, zpow_neg_one, div_eq_mul_inv]
    rw [hev_sub, map_div₀]
    have hden1 : v13 (evalDiv f (divHom 1 (mapV 1 O13.subtype L2) hL2K)) = 1 := by
      change v13 (∏ v ∈ (divHom 1 (mapV 1 O13.subtype L2) hL2K).support, normRes v f.val ^ _) = 1
      rw [map_prod]
      refine Finset.prod_eq_one fun v hv2 => ?_
      rw [map_zpow₀, ← ptPlace_ptOfPlaceQbar v, hf_eq]
      have hnotA : ¬ evalVZero (mapV d ψ13 A) (redPt13 (ptOfPlaceQbar v)) := fun h =>
        hL2_av _ (by simp [ZA, Set.Finite.mem_toFinset, h]) (hsupp_zero L2 hL2K v hv2)
      have hnotB : ¬ evalVZero (mapV d ψ13 B) (redPt13 (ptOfPlaceQbar v)) := fun h =>
        hL2_av _ (by simp [ZB, Set.Finite.mem_toFinset, h]) (hsupp_zero L2 hL2K v hv2)
      rw [(v13_normRes_divHomRatio_O13 B A (ptOfPlaceQbar v) hnotA).2.mpr hnotB, one_zpow]
    rw [hden1, div_one]
    change v13 (∏ v ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support, normRes v f.val ^ _) = _
    rw [map_prod, Finset.prod_eq_single (ptPlace Q0)]
    · rw [hL1_mult1, zpow_one]
    · intro v hv1 hvne
      have hred_ne : redPt13 (ptOfPlaceQbar v) ≠ redPt13 Q0 := fun heq =>
        hvne (by rw [← ptPlace_ptOfPlaceQbar v, hL1_uniq (ptOfPlaceQbar v) (by rwa [ptPlace_ptOfPlaceQbar]) heq])
      rw [map_zpow₀, ← ptPlace_ptOfPlaceQbar v, hf_eq]
      have hnotA : ¬ evalVZero (mapV d ψ13 A) (redPt13 (ptOfPlaceQbar v)) := fun h =>
        hL1_av _ (Finset.mem_erase.mpr ⟨hred_ne, by simp [ZA, Set.Finite.mem_toFinset, h]⟩)
          (hsupp_zero L1 hL1K v hv1)
      have hnotB : ¬ evalVZero (mapV d ψ13 B) (redPt13 (ptOfPlaceQbar v)) := fun h =>
        hL1_av _ (Finset.mem_erase.mpr ⟨hred_ne, by simp [ZB, Set.Finite.mem_toFinset, h]⟩)
          (hsupp_zero L1 hL1K v hv1)
      rw [(v13_normRes_divHomRatio_O13 B A (ptOfPlaceQbar v) hnotA).2.mpr hnotB, one_zpow]
    · intro hnot; exact absurd (Finsupp.mem_support_iff.mpr (by rw [hL1_mult1]; norm_num)) hnot
  have hg_eq : g.val = toFuncField 1 (mapV 1 O13.subtype L1) /
      toFuncField 1 (mapV 1 O13.subtype L2) := by
    rw [Units.val_div_eq_div_val]; rfl
  have hRHS_fac : ∀ v ∈ (divFuncRaw f).support,
      (redPt13 (ptOfPlaceQbar v) ≠ redPt13 Q0 → v13 (normRes v g.val) ^ (divFuncRaw f v) = 1) ∧
      (redPt13 (ptOfPlaceQbar v) = redPt13 Q0 → v13 (normRes v g.val) ^ (divFuncRaw f v) < 1) := by
    intro v hvf
    have hvf_AB : v ∈ (divHom d BK hBK).support ∨ v ∈ (divHom d AK hAK).support := by
      rw [hdiv_f, Finsupp.mem_support_iff, Finsupp.sub_apply] at hvf
      by_cases h1 : divHom d BK hBK v = 0
      · right; rw [Finsupp.mem_support_iff]; intro h2; rw [h1, h2] at hvf; simp at hvf
      · left; exact Finsupp.mem_support_iff.mpr h1
    have hred_AB : redPt13 (ptOfPlaceQbar v) ∈ SA ∪ SB := by
      rcases hvf_AB with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, h, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, h, rfl⟩)
    have hnot2 : ¬ evalVZero (mapV 1 ψ13 L2) (redPt13 (ptOfPlaceQbar v)) :=
      hL2_av _ (by rcases Finset.mem_union.mp hred_AB with h | h <;> simp [h])
    have hv_g := v13_normRes_divHomRatio_O13 L1 L2 (ptOfPlaceQbar v) hnot2
    rw [ptPlace_ptOfPlaceQbar, ← hg_eq] at hv_g
    constructor
    · intro hne
      have hnot1 : ¬ evalVZero (mapV 1 ψ13 L1) (redPt13 (ptOfPlaceQbar v)) :=
        hL1_av _ (Finset.mem_erase.mpr ⟨hne, by rcases Finset.mem_union.mp hred_AB with h | h <;> simp [h]⟩)
      rw [hv_g.2.mpr hnot1, one_zpow]
    · intro heq
      have hzero1 : evalVZero (mapV 1 ψ13 L1) (redPt13 (ptOfPlaceQbar v)) := by
        rw [heq]
        have hQ0_L1 : ptPlace Q0 ∈ (divHom 1 (mapV 1 O13.subtype L1) hL1K).support :=
          Finsupp.mem_support_iff.mpr (by rw [hL1_mult1]; norm_num)
        simpa [ptOfPlaceQbar_ptPlace] using hsupp_zero L1 hL1K (ptPlace Q0) hQ0_L1
      have hlt1 : v13 (normRes v g.val) < 1 :=
        lt_of_le_of_ne hv_g.1 (fun h1 => (hv_g.2.mp h1) hzero1)
      have hpos_m : 0 < divFuncRaw f v := by
        rw [hdiv_f, Finsupp.sub_apply]
        have hle : divHom d AK hAK v ≤ divHom d BK hBK v := hno_pole v heq
        have hne0 := Finsupp.mem_support_iff.mp hvf
        rw [hdiv_f, Finsupp.sub_apply] at hne0
        omega
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos_m)
      have hm_pos : 0 < m := by omega
      rw [hm, zpow_natCast]
      exact pow_lt_one₀ zero_le hlt1 (Nat.ne_of_gt hm_pos)
  have hRHS_val : v13 (normRes (ptPlace Q0) (toFuncField d BK / toFuncField d AK)) =
      ∏ v ∈ (divFuncRaw f).support, v13 (normRes v g.val) ^ (divFuncRaw f v) := by
    rw [← hf_eq, ← hLHS, hweil]
    change v13 (∏ v ∈ (divFuncRaw f).support, normRes v g.val ^ divFuncRaw f v) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun v _ => map_zpow₀ v13 _ _
  have hall_le : ∀ v ∈ (divFuncRaw f).support, v13 (normRes v g.val) ^ (divFuncRaw f v) ≤ 1 := by
    intro v hv
    by_cases heq : redPt13 (ptOfPlaceQbar v) = redPt13 Q0
    · exact le_of_lt ((hRHS_fac v hv).2 heq)
    · exact le_of_eq ((hRHS_fac v hv).1 heq)
  rw [hRHS_val]
  refine ⟨Finset.prod_le_one hall_le, ?_⟩
  constructor
  · intro h1 v hv_red
    by_contra hne
    have hv_mem : v ∈ (divFuncRaw f).support := by
      rw [hdiv_f, Finsupp.mem_support_iff, Finsupp.sub_apply]; exact sub_ne_zero.mpr hne
    have hsplit := Finset.mul_prod_erase (divFuncRaw f).support
      (fun u => v13 (normRes u g.val) ^ (divFuncRaw f u)) hv_mem
    have hrest_le : ∏ u ∈ (divFuncRaw f).support.erase v,
        v13 (normRes u g.val) ^ (divFuncRaw f u) ≤ 1 :=
      Finset.prod_le_one (fun u hu => hall_le u (Finset.mem_of_mem_erase hu))
    have hlt := (hRHS_fac v hv_mem).2 hv_red
    have hprod_lt : ∏ u ∈ (divFuncRaw f).support, v13 (normRes u g.val) ^ (divFuncRaw f u) < 1 := by
      rw [← hsplit]
      calc _ ≤ v13 (normRes v g.val) ^ (divFuncRaw f v) * 1 := mul_le_mul_of_nonneg_left hrest_le zero_le
        _ = v13 (normRes v g.val) ^ (divFuncRaw f v) := mul_one _
        _ < 1 := hlt
    rw [h1] at hprod_lt; exact lt_irrefl _ hprod_lt
  · intro hall
    refine Finset.prod_eq_one fun v hv => ?_
    refine (hRHS_fac v hv).1 fun heq => ?_
    have h0 := hall v heq
    rw [hdiv_f, Finsupp.mem_support_iff, Finsupp.sub_apply, h0, sub_self] at hv
    exact hv rfl

/-- **Smooth Point Lifting Avoiding Any Finite Set**:
Given any smooth `Qbar_13 : QfPoint k13` (`Qbar_13 ≠ S13_pt`) and any finite set
`T : Finset (QfPoint Qbar)`, there exists `P0 : QfPoint Qbar` with `redPt13 P0 = Qbar_13`
and `P0 ∉ T`. -/
theorem exists_smooth_lift_avoiding (Qbar_13 : QfPoint k13) (hsm : Qbar_13 ≠ S13_pt)
    (T : Finset (QfPoint Qbar)) :
    ∃ P0 : QfPoint Qbar, redPt13 P0 = Qbar_13 ∧ P0 ∉ T := by
  have hroot_lift : ∀ (f : Polynomial O13) (r0 : k13),
      (f.map ψ13).eval r0 = 0 → (f.map ψ13).derivative.eval r0 ≠ 0 →
      (f.map ψ13).natDegree = f.natDegree →
      ∃ r : O13, ψ13 r = r0 ∧ f.eval r = 0 := by
    intro f r0 hr0 hder0 hdeg_eq
    let fK : Polynomial Qbar := f.map O13.subtype
    have hlc_O : ψ13 f.leadingCoeff ≠ 0 := by
      intro h0
      have hne_f : f.map ψ13 ≠ 0 := fun h => hder0 (by rw [h, Polynomial.derivative_zero, Polynomial.eval_zero])
      have hc0 : (f.map ψ13).coeff f.natDegree = 0 := by
        rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]; exact h0
      rw [← hdeg_eq] at hc0
      exact Polynomial.leadingCoeff_ne_zero.mpr hne_f hc0
    rcases isUnit_iff_exists_inv.mp ((isUnit_O13_iff_ψ13_ne_zero _).mpr hlc_O) with ⟨lci, hlci⟩
    let g : Polynomial O13 := Polynomial.C lci * f
    have hg_monic : g.Monic := by
      have h1 : g.natDegree = f.natDegree := by
        refine le_antisymm (le_trans Polynomial.natDegree_mul_le (by simp)) ?_
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_natDegree, mul_comm lci, hlci]
        exact one_ne_zero
      rw [Polynomial.Monic, Polynomial.leadingCoeff, h1, Polynomial.coeff_C_mul,
        Polynomial.coeff_natDegree, mul_comm lci, hlci]
    let gK : Polynomial Qbar := g.map O13.subtype
    have hgK_monic : gK.Monic := hg_monic.map O13.subtype
    have hgK_splits : gK.Splits := IsAlgClosed.splits gK
    have hgK_prod : gK = (gK.roots.map fun α => Polynomial.X - Polynomial.C α).prod :=
      hgK_splits.eq_prod_roots_of_monic hgK_monic
    have hroot_mem : ∀ α ∈ gK.roots, α ∈ O13 := by
      intro α hα
      have hev : gK.eval α = 0 := (Polynomial.mem_roots hgK_monic.ne_zero).mp hα
      have hint : IsIntegral O13 α := ⟨g, hg_monic, by
        rw [Polynomial.eval₂_eq_eval_map]; exact hev⟩
      exact IsIntegrallyClosed.isIntegral_iff.mp hint |>.elim fun b hb => by
        rw [← hb]; exact b.2
    have hg_eq : g = (gK.roots.attach.map fun α =>
        Polynomial.X - Polynomial.C (⟨α.1, hroot_mem α.1 α.2⟩ : O13)).prod := by
      apply Polynomial.map_injective O13.subtype Subtype.val_injective
      change gK = _
      conv_lhs => rw [hgK_prod]
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      conv_lhs => rw [← Multiset.attach_map_val gK.roots, Multiset.map_map]
      exact Multiset.map_congr rfl fun α _ => by simp
    have hgr0 : (g.map ψ13).eval r0 = 0 := by simp [g, hr0]
    rw [hg_eq, Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.eval_multiset_prod] at hgr0
    have h0mem := Multiset.prod_eq_zero_iff.mp hgr0
    rcases Multiset.mem_map.mp h0mem with ⟨p, hp, hp0⟩
    rcases Multiset.mem_map.mp hp with ⟨⟨α, hα⟩, _, rfl⟩
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
    refine ⟨⟨α, hroot_mem α hα⟩, hp0.symm, ?_⟩
    apply Subtype.ext
    have hev : gK.eval α = 0 := (Polynomial.mem_roots hgK_monic.ne_zero).mp hα
    have hg_ev : gK.eval α = (lci : Qbar) * fK.eval α := by simp [gK, g, fK]
    rw [hg_ev] at hev
    have hlci_ne : (lci : Qbar) ≠ 0 := fun h0 => by
      have h2 := congrArg O13.subtype hlci
      change (f.leadingCoeff : Qbar) * (lci : Qbar) = 1 at h2
      rw [h0, mul_zero] at h2; exact zero_ne_one h2
    have hfK0 := (mul_eq_zero.mp hev).resolve_left hlci_ne
    have hfev : fK.eval α = O13.subtype (f.eval ⟨α, hroot_mem α hα⟩) := by
      change (f.map O13.subtype).eval (O13.subtype ⟨α, hroot_mem α hα⟩) = _
      exact Polynomial.eval_map_apply O13.subtype _
    exact hfev.symm.trans hfK0
  have hex_lift_avoid : ∀ (c : k13) (bad : Finset Qbar), ∃ a : O13, ψ13 a = c ∧ (a : Qbar) ∉ bad := by
    intro c bad
    have hψ_surj : Function.Surjective ψ13 := Ideal.Quotient.mk_surjective
    obtain ⟨cO, hcO⟩ := hψ_surj c
    let f : ℕ → Qbar := fun n => (cO : Qbar) + (n : Qbar) * 13
    have hf_inj : Function.Injective f := fun m n hmn => by
      have h1 : ((m : Qbar) - (n : Qbar)) * 13 = 0 := by linear_combination hmn
      have h2 : (m : Qbar) = (n : Qbar) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (by norm_num))
      exact Nat.cast_injective h2
    have hinf : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hf_inj
    obtain ⟨_, ⟨n, rfl⟩, hnot⟩ := (hinf.sdiff bad.finite_toSet).nonempty
    have hψ13 : ψ13 (13 : O13) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr thirteen_mem_maximalIdeal_O13
    refine ⟨cO + (n : O13) * (13 : O13), ?_, hnot⟩
    rw [map_add, map_mul, hcO, hψ13, mul_zero, add_zero]
  induction Qbar_13 using Quotient.inductionOn with
  | h t =>
    have hgrad := qf_smooth_mod13_of_ne_S13 hsm
    by_cases hz : t.z ≠ 0
    · set a0 := t.z⁻¹ * t.x
      set b0 := t.z⁻¹ * t.y
      have hQ0 : qfPoly a0 b0 1 = 0 := by
        have h1 : t.z⁻¹ * t.z = 1 := inv_mul_cancel₀ hz
        rw [← h1, qfPoly_homog, t.hQ, mul_zero]
      have hpt_eq : mkPt t.x t.y t.z t.hne t.hQ = mkAffPt a0 b0 hQ0 :=
        mkPt_eq_iff.mpr ⟨t.z, hz, (mul_inv_cancel_left₀ hz _).symm, (mul_inv_cancel_left₀ hz _).symm, by ring⟩
      have hgrad0 : qfDx a0 b0 1 ≠ 0 ∨ qfDy a0 b0 1 ≠ 0 := by
        by_contra h0; push Not at h0
        have heu := qf_euler a0 b0 1
        rw [h0.1, h0.2, hQ0] at heu
        have hdz0 : qfDz a0 b0 1 = 0 := by linear_combination heu
        have hdx_sc : qfDx t.x t.y t.z = t.z ^ 3 * qfDx a0 b0 1 := by
          unfold qfDx; simp only [a0, b0]; field_simp [hz]
        have hdy_sc : qfDy t.x t.y t.z = t.z ^ 3 * qfDy a0 b0 1 := by
          unfold qfDy; simp only [a0, b0]; field_simp [hz]
        have hdz_sc : qfDz t.x t.y t.z = t.z ^ 3 * qfDz a0 b0 1 := by
          unfold qfDz; simp only [a0, b0]; field_simp [hz]
        rcases hgrad with h | h | h
        · rw [hdx_sc, h0.1, mul_zero] at h; exact h rfl
        · rw [hdy_sc, h0.2, mul_zero] at h; exact h rfl
        · rw [hdz_sc, hdz0, mul_zero] at h; exact h rfl
      by_cases hdx : qfDx a0 b0 1 ≠ 0
      · let badB : Finset Qbar := T.image fun P => (Quotient.out P).z⁻¹ * (Quotient.out P).y
        obtain ⟨bO, hbO, hb_av⟩ := hex_lift_avoid b0 badB
        let f : Polynomial O13 := qfPoly Polynomial.X (Polynomial.C bO) 1
        have hf_map : f.map ψ13 = qfPoly Polynomial.X (Polynomial.C b0) 1 := by simp [f, qfPoly, hbO]
        have hf_monic : f.Monic := by
          have h1 : f = Polynomial.X ^ 3 + Polynomial.C (-bO ^ 2 - 3) * Polynomial.X ^ 2 +
              Polynomial.C (bO ^ 3 + 2 * bO + 1) * Polynomial.X + Polynomial.C (bO ^ 2 - 3 * bO + 1) := by
            unfold f qfPoly; simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]; ring
          rw [h1]
          have hdeg_tail : (Polynomial.C (-bO ^ 2 - 3) * Polynomial.X ^ 2 +
              Polynomial.C (bO ^ 3 + 2 * bO + 1) * Polynomial.X +
              Polynomial.C (bO ^ 2 - 3 * bO + 1) : Polynomial O13).degree < (Polynomial.X ^ 3 : Polynomial O13).degree := by
            rw [Polynomial.degree_X_pow]
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · calc _ ≤ (Polynomial.C (-bO ^ 2 - 3) : Polynomial O13).degree + (Polynomial.X ^ 2 : Polynomial O13).degree :=
                      Polynomial.degree_mul_le _ _
                _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
                _ < 3 := by decide
            · calc _ ≤ (Polynomial.C (bO ^ 3 + 2 * bO + 1) : Polynomial O13).degree + (Polynomial.X : Polynomial O13).degree :=
                      Polynomial.degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
                _ < 3 := by decide
          rw [add_assoc, add_assoc]
          exact (Polynomial.monic_X_pow 3).add_of_left (by simpa [add_assoc] using hdeg_tail)
        have hdeg_eq : (f.map ψ13).natDegree = f.natDegree :=
          le_antisymm Polynomial.natDegree_map_le
            (Polynomial.le_natDegree_of_ne_zero (by
              rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hf_monic.leadingCoeff, map_one]
              exact one_ne_zero))
        have hfr0 : (f.map ψ13).eval a0 = 0 := by rw [hf_map]; simpa [qfPoly] using hQ0
        have hfder0 : (f.map ψ13).derivative.eval a0 ≠ 0 := by
          rw [hf_map]
          have h1 : (qfPoly Polynomial.X (Polynomial.C b0) 1 : Polynomial k13).derivative.eval a0 = qfDx a0 b0 1 := by
            simp only [qfPoly, Polynomial.derivative_add, Polynomial.derivative_sub,
              Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
              Polynomial.derivative_C, Polynomial.derivative_one, Polynomial.derivative_ofNat,
              Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
              Polynomial.eval_ofNat]
            unfold qfDx; ring
          rw [h1]; exact hdx
        obtain ⟨aO, haO, hfaO⟩ := hroot_lift f a0 hfr0 hfder0 hdeg_eq
        have hQaObO : qfPoly aO bO 1 = 0 := by simpa [f, qfPoly] using hfaO
        have hQaObOK : qfPoly (aO : Qbar) (bO : Qbar) 1 = 0 := by
          simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg O13.subtype hQaObO
        refine ⟨mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK, ?_, ?_⟩
        · change redPt13 (mkPt (aO : Qbar) (bO : Qbar) ((1 : O13) : Qbar) _ _) = mkPt t.x t.y t.z t.hne t.hQ
          rw [redPt13_mkPt_primitive hQaObO (Or.inr (Or.inr (by simp))), hpt_eq]
          simp [mkAffPt, haO, hbO]
        · intro hmem; apply hb_av; rw [Finset.mem_image]
          refine ⟨mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK, hmem, ?_⟩
          have hrep : mkPt (Quotient.out (mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK)).x
              (Quotient.out (mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK)).y
              (Quotient.out (mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK)).z
              (Quotient.out (mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK)).hne
              (Quotient.out (mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK)).hQ =
              mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK := Quotient.out_eq _
          rcases mkPt_eq_iff.mp hrep with ⟨u, hu, _, hy, hz'⟩
          rw [hz', hy, mul_one]; field_simp [hu]
      · push Not at hdx
        have hdy : qfDy a0 b0 1 ≠ 0 := hgrad0.resolve_left (not_not.mpr hdx)
        have ha0_ne : a0 ≠ 0 := by
          intro ha0
          rw [ha0] at hQ0 hdx
          have h1 : b0 ^ 2 - 3 * b0 + 1 = 0 := by unfold qfPoly at hQ0; linear_combination hQ0
          have h2 : b0 ^ 3 + 2 * b0 + 1 = 0 := by unfold qfDx at hdx; linear_combination hdx
          have h3 : (b0 + 3) * (b0 ^ 2 - 3 * b0 + 1) - (b0 ^ 3 + 2 * b0 + 1) = -10 * b0 + 2 := by ring
          rw [h1, h2, mul_zero, sub_zero] at h3
          have h13 : (13 : k13) = 0 := CharP.cast_eq_zero k13 13
          have hb0 : b0 = 8 := by
            have : 3 * (b0 - 8) = (-10 * b0 + 2) + 13 * (b0 - 2) := by ring
            rw [← h3, h13, zero_mul, add_zero] at this
            have h3ne : (3 : k13) ≠ 0 := by
              intro h; have hd := (CharP.cast_eq_zero_iff k13 13 3).mp h; omega
            have : b0 - 8 = 0 := (mul_eq_zero.mp this).resolve_left h3ne
            linear_combination this
          rw [hb0] at h1
          have h2eq : (2 : k13) = 0 := by linear_combination h1 - 3 * h13
          have hd := (CharP.cast_eq_zero_iff k13 13 2).mp h2eq
          omega
        let badA : Finset Qbar := T.image fun P => (Quotient.out P).z⁻¹ * (Quotient.out P).x
        obtain ⟨aO, haO, ha_av⟩ := hex_lift_avoid a0 badA
        let f : Polynomial O13 := qfPoly (Polynomial.C aO) Polynomial.X 1
        have hf_map : f.map ψ13 = qfPoly (Polynomial.C a0) Polynomial.X 1 := by simp [f, qfPoly, haO]
        have hf_eq : f = Polynomial.C aO * Polynomial.X ^ 3 + (Polynomial.C (-aO ^ 2 + 1) * Polynomial.X ^ 2 +
            (Polynomial.C (2 * aO - 3) * Polynomial.X + Polynomial.C (aO ^ 3 - 3 * aO ^ 2 + aO + 1))) := by
          unfold f qfPoly; simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]; ring
        have haO_ne : aO ≠ 0 := fun h0 => ha0_ne (by rw [← haO, h0, map_zero])
        have hf_deg : f.natDegree = 3 := by
          rw [hf_eq]
          have hdeg_tail : (Polynomial.C (-aO ^ 2 + 1) * Polynomial.X ^ 2 +
              (Polynomial.C (2 * aO - 3) * Polynomial.X +
              Polynomial.C (aO ^ 3 - 3 * aO ^ 2 + aO + 1)) : Polynomial O13).degree <
              (Polynomial.C aO * Polynomial.X ^ 3 : Polynomial O13).degree := by
            rw [Polynomial.degree_C_mul_X_pow 3 haO_ne]
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · calc _ ≤ (Polynomial.C (-aO ^ 2 + 1) : Polynomial O13).degree + (Polynomial.X ^ 2 : Polynomial O13).degree :=
                      Polynomial.degree_mul_le _ _
                _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
                _ < 3 := by decide
            · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
              calc _ ≤ (Polynomial.C (2 * aO - 3) : Polynomial O13).degree + (Polynomial.X : Polynomial O13).degree :=
                    Polynomial.degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
                _ < 3 := by decide
          have hlt := Polynomial.degree_add_eq_left_of_degree_lt hdeg_tail
          rw [Polynomial.degree_C_mul_X_pow 3 haO_ne] at hlt
          exact Polynomial.natDegree_eq_of_degree_eq_some hlt
        have hf_lc : f.leadingCoeff = aO := by
          rw [Polynomial.leadingCoeff, hf_deg, hf_eq]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
        have hdeg_eq : (f.map ψ13).natDegree = f.natDegree :=
          le_antisymm Polynomial.natDegree_map_le
            (Polynomial.le_natDegree_of_ne_zero (by
              rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hf_lc, haO]; exact ha0_ne))
        have hfr0 : (f.map ψ13).eval b0 = 0 := by rw [hf_map]; simpa [qfPoly] using hQ0
        have hfder0 : (f.map ψ13).derivative.eval b0 ≠ 0 := by
          rw [hf_map]
          have h1 : (qfPoly (Polynomial.C a0) Polynomial.X 1 : Polynomial k13).derivative.eval b0 = qfDy a0 b0 1 := by
            simp only [qfPoly, Polynomial.derivative_add, Polynomial.derivative_sub,
              Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
              Polynomial.derivative_C, Polynomial.derivative_one, Polynomial.derivative_ofNat,
              Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
              Polynomial.eval_ofNat]
            unfold qfDy; ring
          rw [h1]; exact hdy
        obtain ⟨bO, hbO, hfbO⟩ := hroot_lift f b0 hfr0 hfder0 hdeg_eq
        have hQaObO : qfPoly aO bO 1 = 0 := by simpa [f, qfPoly] using hfbO
        have hQaObOK : qfPoly (aO : Qbar) (bO : Qbar) 1 = 0 := by
          simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg O13.subtype hQaObO
        refine ⟨mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK, ?_, ?_⟩
        · change redPt13 (mkPt (aO : Qbar) (bO : Qbar) ((1 : O13) : Qbar) _ _) = mkPt t.x t.y t.z t.hne t.hQ
          rw [redPt13_mkPt_primitive hQaObO (Or.inr (Or.inr (by simp))), hpt_eq]
          simp [mkAffPt, haO, hbO]
        · intro hmem; apply ha_av; rw [Finset.mem_image]
          refine ⟨mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK, hmem, ?_⟩
          have hrep : mkPt (Quotient.out (mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK)).x
              (Quotient.out (mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK)).y
              (Quotient.out (mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK)).z
              (Quotient.out (mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK)).hne
              (Quotient.out (mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK)).hQ =
              mkAffPt (aO : Qbar) (bO : Qbar) hQaObOK := Quotient.out_eq _
          rcases mkPt_eq_iff.mp hrep with ⟨u, hu, hx, _, hz'⟩
          rw [hz', hx, mul_one]; field_simp [hu]
    · -- `t.z = 0`: `Qbar_13 ∈ {P0_pt k13, P1_pt k13, P2_pt k13}`.
      push Not at hz
      have hxy : t.x ≠ 0 ∨ t.y ≠ 0 := by
        rcases t.hne with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd hz h
      have hP12 : ∀ (c0 : k13) (hc0 : c0 = 0 ∨ c0 = 1),
          mkPt t.x t.y t.z t.hne t.hQ = mkPt c0 1 0 (Or.inr (Or.inl one_ne_zero))
            (by rcases hc0 with rfl | rfl <;> (unfold qfPoly; ring)) →
          ∃ P0 : QfPoint Qbar, redPt13 P0 = mkPt t.x t.y t.z t.hne t.hQ ∧ P0 ∉ T := by
        intro c0 hc0 hpt_eq
        let badU : Finset Qbar := T.image fun P =>
          (Quotient.out P).y⁻¹ * ((Quotient.out P).x + (Quotient.out P).z)
        obtain ⟨uO, huO, hu_av⟩ := hex_lift_avoid c0 badU
        let pX : Polynomial O13 := Polynomial.C uO - Polynomial.X
        let f : Polynomial O13 := qfPoly pX 1 Polynomial.X
        have hf_eq : f = Polynomial.C (-4 : O13) * Polynomial.X ^ 4 +
            (Polynomial.C (10 * uO - 5) * Polynomial.X ^ 3 +
            (Polynomial.C (-6 * uO ^ 2 + 2 * uO) * Polynomial.X ^ 2 +
            (Polynomial.C (uO ^ 3 + 2 * uO - 1) * Polynomial.X +
            Polynomial.C (-uO ^ 2 + uO)))) := by
          unfold f pX qfPoly
          simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]; ring
        have hlc_ne : (-4 : k13) ≠ 0 := by
          intro h0; have hd := (CharP.cast_eq_zero_iff k13 13 4).mp (neg_eq_zero.mp h0); omega
        have hm4_ne : (-4 : O13) ≠ 0 := fun h0 => hlc_ne (by
          have := congrArg ψ13 h0
          simp only [map_neg, map_ofNat, map_zero] at this
          exact this)
        have hf_deg : f.natDegree = 4 := by
          rw [hf_eq]
          have hdeg_tail : (Polynomial.C (10 * uO - 5) * Polynomial.X ^ 3 +
              (Polynomial.C (-6 * uO ^ 2 + 2 * uO) * Polynomial.X ^ 2 +
              (Polynomial.C (uO ^ 3 + 2 * uO - 1) * Polynomial.X +
              Polynomial.C (-uO ^ 2 + uO))) : Polynomial O13).degree <
              (Polynomial.C (-4 : O13) * Polynomial.X ^ 4 : Polynomial O13).degree := by
            rw [Polynomial.degree_C_mul_X_pow 4 hm4_ne]
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · calc _ ≤ (Polynomial.C _ : Polynomial O13).degree + (Polynomial.X ^ 3 : Polynomial O13).degree :=
                      Polynomial.degree_mul_le _ _
                _ ≤ 0 + 3 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
                _ < 4 := by decide
            · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
              · calc _ ≤ (Polynomial.C _ : Polynomial O13).degree + (Polynomial.X ^ 2 : Polynomial O13).degree :=
                        Polynomial.degree_mul_le _ _
                  _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
                  _ < 4 := by decide
              · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
                calc _ ≤ (Polynomial.C _ : Polynomial O13).degree + (Polynomial.X : Polynomial O13).degree :=
                      Polynomial.degree_mul_le _ _
                  _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
                  _ < 4 := by decide
          have hlt := Polynomial.degree_add_eq_left_of_degree_lt hdeg_tail
          rw [Polynomial.degree_C_mul_X_pow 4 hm4_ne] at hlt
          exact Polynomial.natDegree_eq_of_degree_eq_some hlt
        have hf_lc : f.leadingCoeff = -4 := by
          rw [Polynomial.leadingCoeff, hf_deg, hf_eq]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
        have hdeg_eq : (f.map ψ13).natDegree = f.natDegree :=
          le_antisymm Polynomial.natDegree_map_le
            (Polynomial.le_natDegree_of_ne_zero (by
              rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hf_lc, map_neg, map_ofNat]
              exact hlc_ne))
        have hf_map : f.map ψ13 = qfPoly (Polynomial.C c0 - Polynomial.X) 1 Polynomial.X := by
          simp [f, pX, qfPoly, huO]
        have hfr0 : (f.map ψ13).eval 0 = 0 := by
          rw [hf_map]; rcases hc0 with rfl | rfl <;> (simp [qfPoly])
        have hfder0 : (f.map ψ13).derivative.eval 0 ≠ 0 := by
          rw [hf_map]
          have hder : (qfPoly (Polynomial.C c0 - Polynomial.X) 1 Polynomial.X : Polynomial k13).derivative.eval 0 =
              c0 ^ 3 + 2 * c0 - 1 := by
            simp only [qfPoly, Polynomial.derivative_add, Polynomial.derivative_sub,
              Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_C,
              Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_ofNat,
              Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
              Polynomial.eval_ofNat]
            ring
          rw [hder]
          rcases hc0 with rfl | rfl
          · norm_num
          · have : ((1 : k13) ^ 3 + 2 * 1 - 1) = 2 := by ring
            rw [this]; intro h2; have hd := (CharP.cast_eq_zero_iff k13 13 2).mp h2; omega
        obtain ⟨zO, hzO, hfzO⟩ := hroot_lift f 0 hfr0 hfder0 hdeg_eq
        let xO : O13 := uO - zO
        have hQ1 : qfPoly xO 1 zO = 0 := by
          have hpX : pX.eval zO = xO := by simp [pX, xO]
          have h1 : f.eval zO = qfPoly xO 1 zO := by
            simp only [f, qfPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hpX]
          exact h1.symm.trans hfzO
        have hQ1K : qfPoly (xO : Qbar) (1 : Qbar) (zO : Qbar) = 0 := by
          simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg O13.subtype hQ1
        refine ⟨mkPt (xO : Qbar) (1 : Qbar) (zO : Qbar) (Or.inr (Or.inl one_ne_zero)) hQ1K, ?_, ?_⟩
        · change redPt13 (mkPt (xO : Qbar) ((1 : O13) : Qbar) (zO : Qbar) _ _) = _
          rw [redPt13_mkPt_primitive hQ1 (Or.inr (Or.inl (by simp))), hpt_eq]
          simp [xO, huO, hzO]
        · intro hmem; apply hu_av; rw [Finset.mem_image]
          refine ⟨mkPt (xO : Qbar) (1 : Qbar) (zO : Qbar) (Or.inr (Or.inl one_ne_zero)) hQ1K, hmem, ?_⟩
          have hrep : mkPt (Quotient.out (mkPt (xO : Qbar) (1 : Qbar) (zO : Qbar) (Or.inr (Or.inl one_ne_zero)) hQ1K)).x
              (Quotient.out (mkPt (xO : Qbar) (1 : Qbar) (zO : Qbar) (Or.inr (Or.inl one_ne_zero)) hQ1K)).y
              (Quotient.out (mkPt (xO : Qbar) (1 : Qbar) (zO : Qbar) (Or.inr (Or.inl one_ne_zero)) hQ1K)).z
              (Quotient.out (mkPt (xO : Qbar) (1 : Qbar) (zO : Qbar) (Or.inr (Or.inl one_ne_zero)) hQ1K)).hne
              (Quotient.out (mkPt (xO : Qbar) (1 : Qbar) (zO : Qbar) (Or.inr (Or.inl one_ne_zero)) hQ1K)).hQ =
              mkPt (xO : Qbar) (1 : Qbar) (zO : Qbar) (Or.inr (Or.inl one_ne_zero)) hQ1K := Quotient.out_eq _
          rcases mkPt_eq_iff.mp hrep with ⟨u, hu, hx', hy', hz'⟩
          rw [hx', hy', hz', mul_one]
          have hxz : (xO : Qbar) + (zO : Qbar) = (uO : Qbar) := by
            change ((uO : Qbar) - (zO : Qbar)) + (zO : Qbar) = (uO : Qbar); ring
          field_simp [hu]; linear_combination hxz
      rcases (qfPoly_z_eq_zero_iff hxy).mp (hz ▸ t.hQ) with
          ⟨c, hc, hx, hy, _⟩ | ⟨c, hc, hx, hy, _⟩ | ⟨c, hc, hx, hy, _⟩
      · have hpt_eq : mkPt t.x t.y t.z t.hne t.hQ = P0_pt k13 :=
          mkPt_eq_iff.mpr ⟨c, hc, hx, hy, by simp [hz]⟩
        let badY : Finset Qbar := T.image fun P => (Quotient.out P).x⁻¹ * (Quotient.out P).y
        obtain ⟨yO, hyO, hy_av⟩ := hex_lift_avoid 0 badY
        let f : Polynomial O13 := qfPoly 1 (Polynomial.C yO) Polynomial.X
        have hf_eq : f = Polynomial.X ^ 4 + Polynomial.C (-3 * yO + 1) * Polynomial.X ^ 3 +
            Polynomial.C (yO ^ 2 + 2 * yO - 3) * Polynomial.X ^ 2 + Polynomial.X +
            Polynomial.C (yO ^ 3 - yO ^ 2) := by
          unfold f qfPoly; simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]; ring
        have hf_monic : f.Monic := by
          rw [hf_eq]
          have hdeg_tail : (Polynomial.C (-3 * yO + 1) * Polynomial.X ^ 3 +
              Polynomial.C (yO ^ 2 + 2 * yO - 3) * Polynomial.X ^ 2 + Polynomial.X +
              Polynomial.C (yO ^ 3 - yO ^ 2) : Polynomial O13).degree < (Polynomial.X ^ 4 : Polynomial O13).degree := by
            rw [Polynomial.degree_X_pow]
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by rw [Polynomial.degree_X]; decide))
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · calc _ ≤ (Polynomial.C (-3 * yO + 1) : Polynomial O13).degree + (Polynomial.X ^ 3 : Polynomial O13).degree :=
                      Polynomial.degree_mul_le _ _
                _ ≤ 0 + 3 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
                _ < 4 := by decide
            · calc _ ≤ (Polynomial.C (yO ^ 2 + 2 * yO - 3) : Polynomial O13).degree + (Polynomial.X ^ 2 : Polynomial O13).degree :=
                      Polynomial.degree_mul_le _ _
                _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact le_rfl)
                _ < 4 := by decide
          rw [add_assoc, add_assoc, add_assoc]
          exact (Polynomial.monic_X_pow 4).add_of_left (by simpa [add_assoc] using hdeg_tail)
        have hdeg_eq : (f.map ψ13).natDegree = f.natDegree :=
          le_antisymm Polynomial.natDegree_map_le
            (Polynomial.le_natDegree_of_ne_zero (by
              rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hf_monic.leadingCoeff, map_one]
              exact one_ne_zero))
        have hf_map : f.map ψ13 = qfPoly 1 0 Polynomial.X := by simp [f, qfPoly, hyO]
        have hfr0 : (f.map ψ13).eval 0 = 0 := by rw [hf_map]; simp [qfPoly]
        have hfder0 : (f.map ψ13).derivative.eval 0 ≠ 0 := by
          rw [hf_map]
          have : (qfPoly 1 0 Polynomial.X : Polynomial k13).derivative.eval 0 = 1 := by
            simp only [qfPoly, Polynomial.derivative_add, Polynomial.derivative_sub,
              Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
              Polynomial.derivative_one, Polynomial.derivative_zero, Polynomial.derivative_ofNat,
              Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_ofNat]
            ring
          rw [this]; exact one_ne_zero
        obtain ⟨zO, hzO, hfzO⟩ := hroot_lift f 0 hfr0 hfder0 hdeg_eq
        have hQ1 : qfPoly 1 yO zO = 0 := by simpa [f, qfPoly] using hfzO
        have hQ1K : qfPoly (1 : Qbar) (yO : Qbar) (zO : Qbar) = 0 := by
          simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg O13.subtype hQ1
        refine ⟨mkPt (1 : Qbar) (yO : Qbar) (zO : Qbar) (Or.inl one_ne_zero) hQ1K, ?_, ?_⟩
        · change redPt13 (mkPt ((1 : O13) : Qbar) (yO : Qbar) (zO : Qbar) _ _) = mkPt t.x t.y t.z t.hne t.hQ
          rw [redPt13_mkPt_primitive hQ1 (Or.inl (by simp)), hpt_eq]
          simp [P0_pt, hyO, hzO]
        · intro hmem; apply hy_av; rw [Finset.mem_image]
          refine ⟨mkPt (1 : Qbar) (yO : Qbar) (zO : Qbar) (Or.inl one_ne_zero) hQ1K, hmem, ?_⟩
          have hrep : mkPt (Quotient.out (mkPt (1 : Qbar) (yO : Qbar) (zO : Qbar) (Or.inl one_ne_zero) hQ1K)).x
              (Quotient.out (mkPt (1 : Qbar) (yO : Qbar) (zO : Qbar) (Or.inl one_ne_zero) hQ1K)).y
              (Quotient.out (mkPt (1 : Qbar) (yO : Qbar) (zO : Qbar) (Or.inl one_ne_zero) hQ1K)).z
              (Quotient.out (mkPt (1 : Qbar) (yO : Qbar) (zO : Qbar) (Or.inl one_ne_zero) hQ1K)).hne
              (Quotient.out (mkPt (1 : Qbar) (yO : Qbar) (zO : Qbar) (Or.inl one_ne_zero) hQ1K)).hQ =
              mkPt (1 : Qbar) (yO : Qbar) (zO : Qbar) (Or.inl one_ne_zero) hQ1K := Quotient.out_eq _
          rcases mkPt_eq_iff.mp hrep with ⟨u, hu, hx', hy', _⟩
          rw [hx', hy', mul_one]; field_simp [hu]
      · exact hP12 0 (Or.inl rfl) (mkPt_eq_iff.mpr ⟨c, hc, hx, hy, by simp [hz]⟩)
      · exact hP12 1 (Or.inr rfl) (mkPt_eq_iff.mpr ⟨c, hc, hx, hy, by simp [hz]⟩)

end BdmtvSplitCartan13.Stage4
