import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.DivisorsRR
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.CuspsPoly

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Bezout Bound, Non-Collinear Degree-3 Rigidity & Abel-Jacobi Injectivity on `Q_f`

This module builds on `Stage2.DivisorsRR` over any field `F` with `(13 : F) ≠ 0`:
1. `w2Z_coeff_one : PowerSeries.coeff 1 w2Z = 1` (tangent line at `P2 = (1, 1, 0)`).
2. `deg_inf_divHom_V1_le_one`: Bezout bound `deg(divHom 1 L1 ⊓ divHom 1 L2) ≤ 1` for any two
   linearly independent linear forms `L1, L2 ∈ V 1 F`.
3. `exists_nonzero_homSpace_one_of_nonconst_rrSpace`: any effective divisor `E ≥ 0` of degree
   `≤ 3` carrying a nonconstant function in `L(E)` must have degree `3` and be collinear.
4. **`noncollinear_deg3_ne_zero`**: if `E₁, E₂ ≥ 0` have degree `3`, `homSpace 1 E₁ = ⊥`, and
   `E₁ ≠ E₂`, then `[E₁ - E₂] ≠ 0` in `Pic0 F`.
5. **`jEmb_injective`**: the Abel-Jacobi map `Q_f(F) ↪ Pic0 F` is injective.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-- First-order coefficient of `w2Z`: `PowerSeries.coeff 1 w2Z = 1`. -/
theorem w2Z_coeff_one : PowerSeries.coeff 1 w2Z = 1 := by
  have hc := congrArg (PowerSeries.coeff (R := ℤ) 1) w2Z_eq
  have hanti1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have hXmul : ∀ s : PowerSeries ℤ, PowerSeries.coeff 1 (PowerSeries.X * s) = PowerSeries.coeff 0 s := by
    intro s
    rw [PowerSeries.coeff_mul, hanti1, Finset.sum_pair (by decide : ((0 : ℕ), (1 : ℕ)) ≠ (1, 0))]
    simp [PowerSeries.coeff_X]
  have hX2mul : ∀ s : PowerSeries ℤ, PowerSeries.coeff 1 (PowerSeries.X ^ 2 * s) = 0 := by
    intro s
    rw [sq, mul_assoc, hXmul, PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  have h0 : PowerSeries.constantCoeff w2Z = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact w2Z_coeff_zero
  have h1w0 : PowerSeries.constantCoeff (1 + w2Z) = 1 := by simp [h0]
  have h1w1 : PowerSeries.coeff 1 (1 + w2Z) = PowerSeries.coeff 1 w2Z := by
    rw [map_add, PowerSeries.coeff_one]; simp
  have hsq1 : PowerSeries.coeff 1 ((1 + w2Z) ^ 2) = 2 * PowerSeries.coeff 1 w2Z := by
    rw [sq, PowerSeries.coeff_mul, hanti1, Finset.sum_pair (by decide : ((0 : ℕ), (1 : ℕ)) ≠ (1, 0)),
      PowerSeries.coeff_zero_eq_constantCoeff, h1w0, h1w1]
    ring
  have hcub0 : PowerSeries.constantCoeff ((1 + w2Z) ^ 3) = 1 := by simp [h1w0]
  have ht1 : PowerSeries.coeff 1 (PowerSeries.X * (1 + w2Z) ^ 3) = 1 := by
    rw [hXmul, PowerSeries.coeff_zero_eq_constantCoeff, hcub0]
  have ht2 : PowerSeries.coeff 1 ((1 + 3 * PowerSeries.X ^ 2) * (1 + w2Z) ^ 2) =
      2 * PowerSeries.coeff 1 w2Z := by
    have hsplit : (1 + 3 * PowerSeries.X ^ 2) * (1 + w2Z) ^ 2 =
        (1 + w2Z) ^ 2 + PowerSeries.X ^ 2 * (3 * (1 + w2Z) ^ 2) := by ring
    rw [hsplit, map_add, hsq1, hX2mul, add_zero]
  have ht3 : PowerSeries.coeff 1 ((1 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 + w2Z)) =
      PowerSeries.coeff 1 w2Z := by
    have hsplit : (1 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 + w2Z) =
        (1 + w2Z) + PowerSeries.X ^ 2 * ((2 + PowerSeries.X) * (1 + w2Z)) := by ring
    rw [hsplit, map_add, h1w1, hX2mul, add_zero]
  have ht4 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 : PowerSeries ℤ) = 0 := by
    have hsplit : (PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 : PowerSeries ℤ) =
        PowerSeries.X ^ 2 * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) := by ring
    rw [hsplit, hX2mul]
  rw [map_add, map_add, map_sub, ht1, ht2, ht3, ht4, map_zero] at hc
  omega

/-- Extract the `(a, b, c)` coefficients of a linear form `L : V 1 F` (`a X + b Y + c Z`). -/
private def linCoeffs {F : Type*} [Field F] (L : V 1 F) : F × F × F :=
  (L ⟨(1, 0, 0), ⟨rfl, by dsimp only; omega⟩⟩,
   L ⟨(0, 1, 0), ⟨rfl, by dsimp only; omega⟩⟩,
   L ⟨(0, 0, 1), ⟨rfl, by dsimp only; omega⟩⟩)

private lemma evalV_lin {F : Type*} [Field F] (L : V 1 F) (x y z : F) :
    evalV 1 L x y z = (linCoeffs L).1 * x + (linCoeffs L).2.1 * y + (linCoeffs L).2.2 * z := by
  let mX : ReducedMon 1 := ⟨(1, 0, 0), ⟨rfl, by dsimp only; omega⟩⟩
  let mY : ReducedMon 1 := ⟨(0, 1, 0), ⟨rfl, by dsimp only; omega⟩⟩
  let mZ : ReducedMon 1 := ⟨(0, 0, 1), ⟨rfl, by dsimp only; omega⟩⟩
  have huniv : (Finset.univ : Finset (ReducedMon 1)) = {mX, mY, mZ} := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h := m.2.1
    rcases m with ⟨⟨a, b, c⟩, hm⟩
    dsimp only at h
    have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by
      omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  rw [evalV, huniv]
  have hXY : mX ≠ mY := by intro h; have := congrArg (fun t : ReducedMon 1 => t.1.1) h; norm_num [mX, mY] at this
  have hXZ : mX ≠ mZ := by intro h; have := congrArg (fun t : ReducedMon 1 => t.1.1) h; norm_num [mX, mZ] at this
  have hYZ : mY ≠ mZ := by intro h; have := congrArg (fun t : ReducedMon 1 => t.1.2.1) h; norm_num [mY, mZ] at this
  rw [Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_insert (by simp [hYZ]), Finset.sum_singleton]
  simp only [linCoeffs, mX, mY, mZ, pow_one, pow_zero, mul_one]
  ring

private lemma toAffFunc_lin {F : Type*} [Field F] (L : V 1 F) :
    toAffFunc 1 L = algebraMap F (QfAffRing F) (linCoeffs L).1 * affX F +
      algebraMap F (QfAffRing F) (linCoeffs L).2.1 * affY F +
      algebraMap F (QfAffRing F) (linCoeffs L).2.2 := by
  let mX : ReducedMon 1 := ⟨(1, 0, 0), ⟨rfl, by dsimp only; omega⟩⟩
  let mY : ReducedMon 1 := ⟨(0, 1, 0), ⟨rfl, by dsimp only; omega⟩⟩
  let mZ : ReducedMon 1 := ⟨(0, 0, 1), ⟨rfl, by dsimp only; omega⟩⟩
  have huniv : (Finset.univ : Finset (ReducedMon 1)) = {mX, mY, mZ} := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h := m.2.1
    rcases m with ⟨⟨a, b, c⟩, hm⟩
    dsimp only at h
    have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by
      omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  rw [toAffFunc_apply, huniv]
  have hXY : mX ≠ mY := by intro h; have := congrArg (fun t : ReducedMon 1 => t.1.1) h; norm_num [mX, mY] at this
  have hXZ : mX ≠ mZ := by intro h; have := congrArg (fun t : ReducedMon 1 => t.1.1) h; norm_num [mX, mZ] at this
  have hYZ : mY ≠ mZ := by intro h; have := congrArg (fun t : ReducedMon 1 => t.1.2.1) h; norm_num [mY, mZ] at this
  rw [Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_insert (by simp [hYZ]), Finset.sum_singleton]
  simp only [linCoeffs, mX, mY, mZ, pow_one, pow_zero, mul_one, one_mul, Algebra.smul_def]
  ring

private lemma linCoeffs_eq_iff {F : Type*} [Field F] {L1 L2 : V 1 F} :
    L1 = L2 ↔ linCoeffs L1 = linCoeffs L2 := by
  constructor
  · rintro rfl; rfl
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun t => t.2.1) h
    have h3 := congrArg (fun t => t.2.2) h
    ext ⟨⟨a, b, c⟩, hm⟩
    have hsum := hm.1; dsimp only at hsum
    have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h1
    · exact h2
    · exact h3

/-- At any affine point `(a, b, 1)`, `ker(evAffPt a b) = Ideal.span {affX - a, affY - b}`. -/
private lemma affPtSpectrum_asIdeal_eq_span {F : Type*} [Field F] (a b : F) (hQ : qfPoly a b 1 = 0) :
    (affPtSpectrum a b hQ).asIdeal =
      Ideal.span ({affX F - algebraMap F (QfAffRing F) a,
        affY F - algebraMap F (QfAffRing F) b} : Set (QfAffRing F)) := by
  let J := Ideal.span ({affX F - algebraMap F (QfAffRing F) a,
    affY F - algebraMap F (QfAffRing F) b} : Set (QfAffRing F))
  apply le_antisymm
  · intro r hr
    let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
    have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
    let p0 : Polynomial F := pbA.basis.repr r ⟨0, by omega⟩
    let p1 : Polynomial F := pbA.basis.repr r ⟨1, by omega⟩
    let p2 : Polynomial F := pbA.basis.repr r ⟨2, by omega⟩
    have hr_eq : r = AdjoinRoot.of (qfPolyY F) p0 + AdjoinRoot.of (qfPolyY F) p1 * affX F +
        AdjoinRoot.of (qfPolyY F) p2 * (affX F) ^ 2 := by
      have hsum := (pbA.basis.sum_repr r).symm
      have h3 : (∑ i : Fin pbA.dim, pbA.basis.repr r i • pbA.basis i) =
          ∑ i : Fin 3, pbA.basis.repr r ⟨i.1, by omega⟩ • pbA.basis ⟨i.1, by omega⟩ :=
        Finset.sum_equiv (finCongr hdimA) (fun _ => by simp) (fun _ _ => rfl)
      rw [h3, Fin.sum_univ_three] at hsum
      have hgen : pbA.gen = affX F := AdjoinRoot.powerBasis'_gen (qfPolyY_monic F)
      simpa [p0, p1, p2, pbA.basis_eq_pow, Algebra.smul_def, hgen] using hsum
    have hY_mod : ∀ p : Polynomial F,
        AdjoinRoot.of (qfPolyY F) p - algebraMap F (QfAffRing F) (p.eval b) ∈ J := by
      intro p
      have hdvd : Polynomial.X - Polynomial.C b ∣ p - Polynomial.C (p.eval b) :=
        Polynomial.dvd_iff_isRoot.mpr (by simp)
      rcases hdvd with ⟨q, hq⟩
      have h1 : AdjoinRoot.of (qfPolyY F) p - algebraMap F (QfAffRing F) (p.eval b) =
          (affY F - algebraMap F (QfAffRing F) b) * AdjoinRoot.of (qfPolyY F) q := by
        have hc : algebraMap F (QfAffRing F) (p.eval b) = AdjoinRoot.of (qfPolyY F) (Polynomial.C (p.eval b)) := rfl
        have hcb : algebraMap F (QfAffRing F) b = AdjoinRoot.of (qfPolyY F) (Polynomial.C b) := rfl
        rw [hc, hcb, ← map_sub, hq, map_mul, map_sub]; rfl
      rw [h1]
      exact Ideal.mul_mem_right _ J (Ideal.subset_span (by simp))
    have hX_mod : affX F - algebraMap F (QfAffRing F) a ∈ J := Ideal.subset_span (by simp)
    have hmod_r : Ideal.Quotient.mk J r =
        Ideal.Quotient.mk J (algebraMap F (QfAffRing F) (evAffPt a b hQ r)) := by
      have hY_eq : ∀ p : Polynomial F, Ideal.Quotient.mk J (AdjoinRoot.of (qfPolyY F) p) =
          Ideal.Quotient.mk J (algebraMap F (QfAffRing F) (p.eval b)) := fun p =>
        sub_eq_zero.mp (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hY_mod p)
      have hX_eq : Ideal.Quotient.mk J (affX F) =
          Ideal.Quotient.mk J (algebraMap F (QfAffRing F) a) :=
        sub_eq_zero.mp (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hX_mod)
      have hev_of : ∀ p : Polynomial F, evAffPt a b hQ (AdjoinRoot.of (qfPolyY F) p) = p.eval b := by
        intro p; simp [evAffPt]
      rw [hr_eq]
      simp only [map_add, map_mul, map_pow, hev_of, evAffPt_affX, hY_eq, hX_eq]
    have hr0 : evAffPt a b hQ r = 0 := hr
    rw [hr0, map_zero, map_zero] at hmod_r
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmod_r
  · rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · change evAffPt a b hQ (affX F - algebraMap F (QfAffRing F) a) = 0
      rw [map_sub, evAffPt_affX, AlgHom.commutes]; simp
    · change evAffPt a b hQ (affY F - algebraMap F (QfAffRing F) b) = 0
      rw [map_sub, evAffPt_affY, AlgHom.commutes]; simp

/-- **Bezout Bound for Two Linearly Independent Lines on `Q_f`**:
If `L1, L2 ∈ V 1 F` are nonzero and not scalar multiples of one another, then
`degDiv (divHom 1 L1 ⊓ divHom 1 L2) ≤ 1`! -/
theorem deg_inf_divHom_V1_le_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {L1 L2 : V 1 F} (hL1 : L1 ≠ 0) (hL2 : L2 ≠ 0)
    (hind : ∀ c : F, L1 ≠ c • L2) :
    degDiv (divHom 1 L1 hL1 ⊓ divHom 1 L2 hL2) ≤ 1 := by
  let a1 := (linCoeffs L1).1; let b1 := (linCoeffs L1).2.1; let c1 := (linCoeffs L1).2.2
  let a2 := (linCoeffs L2).1; let b2 := (linCoeffs L2).2.1; let c2 := (linCoeffs L2).2.2
  let x0 : F := b1 * c2 - c1 * b2
  let y0 : F := c1 * a2 - a1 * c2
  let z0 : F := a1 * b2 - b1 * a2
  have hQ_ne : x0 ≠ 0 ∨ y0 ≠ 0 ∨ z0 ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hx0, hy0, hz0⟩
    have hL2_nz : a2 ≠ 0 ∨ b2 ≠ 0 ∨ c2 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hL2
      rw [linCoeffs_eq_iff]
      exact Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2)
    rcases hL2_nz with ha2 | hb2 | hc2
    · apply hind (a1 * a2⁻¹)
      rw [linCoeffs_eq_iff]
      refine Prod.ext (by change a1 = a1 * a2⁻¹ * a2; field_simp [ha2])
        (Prod.ext (by change b1 = a1 * a2⁻¹ * b2; field_simp [ha2]; linear_combination -hz0)
                  (by change c1 = a1 * a2⁻¹ * c2; field_simp [ha2]; linear_combination hy0))
    · apply hind (b1 * b2⁻¹)
      rw [linCoeffs_eq_iff]
      refine Prod.ext (by change a1 = b1 * b2⁻¹ * a2; field_simp [hb2]; linear_combination hz0)
        (Prod.ext (by change b1 = b1 * b2⁻¹ * b2; field_simp [hb2])
                  (by change c1 = b1 * b2⁻¹ * c2; field_simp [hb2]; linear_combination -hx0))
    · apply hind (c1 * c2⁻¹)
      rw [linCoeffs_eq_iff]
      refine Prod.ext (by change a1 = c1 * c2⁻¹ * a2; field_simp [hc2]; linear_combination -hy0)
        (Prod.ext (by change b1 = c1 * c2⁻¹ * b2; field_simp [hc2]; linear_combination hx0)
                  (by change c1 = c1 * c2⁻¹ * c2; field_simp [hc2]))
  let D : Div F := divHom 1 L1 hL1 ⊓ divHom 1 L2 hL2
  have hD_nn : 0 ≤ D := le_inf (divHom_nonneg 1 L1 hL1) (divHom_nonneg 1 L2 hL2)
  have hD_le1 : D ≤ divHom 1 L1 hL1 := inf_le_left
  have hD_le2 : D ≤ divHom 1 L2 hL2 := inf_le_right
  -- Step 1: Every place `v` in `supp(D)` forces `qfPoly x0 y0 z0 = 0` AND `v = ptPlace (mkPt x0 y0 z0)`!
  have hsupp_pt : ∀ v : Place F, 0 < D v →
      ∃ hQ0 : qfPoly x0 y0 z0 = 0, v = ptPlace (mkPt x0 y0 z0 hQ_ne hQ0) := by
    intro v hv
    have hv1 : 0 < divHom 1 L1 hL1 v := lt_of_lt_of_le hv (hD_le1 v)
    have hv2 : 0 < divHom 1 L2 hL2 v := lt_of_lt_of_le hv (hD_le2 v)
    cases v with
    | inl w =>
      have hmem1 : toAffFunc 1 L1 ∈ w.asIdeal := by
        have ha1 : toAffFunc 1 L1 ≠ 0 := fun h => hL1 (toAffFunc_injective 1 (by rwa [map_zero]))
        have heq : toFuncFieldUnit 1 L1 hL1 = Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc 1 L1))
            (fun h => ha1 (affToFuncField_injective F (by rwa [map_zero]))) := by ext; rfl
        simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, H_Z_apply_fin,
          smul_zero, add_zero, heq, ordAt_fin_algebraMap w ha1] at hv1
        have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({toAffFunc 1 L1} : Set (QfAffRing F))) :=
          FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp ha1)
        have h1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({toAffFunc 1 L1} : Set (QfAffRing F))) := by omega
        have hdvd := (hfin.pow_dvd_iff_le_multiplicity).mpr h1
        rwa [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
      have hmem2 : toAffFunc 1 L2 ∈ w.asIdeal := by
        have ha2 : toAffFunc 1 L2 ≠ 0 := fun h => hL2 (toAffFunc_injective 1 (by rwa [map_zero]))
        have heq : toFuncFieldUnit 1 L2 hL2 = Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc 1 L2))
            (fun h => ha2 (affToFuncField_injective F (by rwa [map_zero]))) := by ext; rfl
        simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, H_Z_apply_fin,
          smul_zero, add_zero, heq, ordAt_fin_algebraMap w ha2] at hv2
        have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({toAffFunc 1 L2} : Set (QfAffRing F))) :=
          FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp ha2)
        have h1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({toAffFunc 1 L2} : Set (QfAffRing F))) := by omega
        have hdvd := (hfin.pow_dvd_iff_le_multiplicity).mpr h1
        rwa [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
      let φ : QfAffRing F →+* (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.mk w.asIdeal
      have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
      let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      have hφ1 : algebraMap F (QfAffRing F ⧸ w.asIdeal) a1 * φ (affX F) +
          algebraMap F (QfAffRing F ⧸ w.asIdeal) b1 * φ (affY F) +
          algebraMap F (QfAffRing F ⧸ w.asIdeal) c1 = 0 := by
        have h := Ideal.Quotient.eq_zero_iff_mem.mpr hmem1
        rw [toAffFunc_lin, map_add, map_add, map_mul, map_mul] at h
        exact h
      have hφ2 : algebraMap F (QfAffRing F ⧸ w.asIdeal) a2 * φ (affX F) +
          algebraMap F (QfAffRing F ⧸ w.asIdeal) b2 * φ (affY F) +
          algebraMap F (QfAffRing F ⧸ w.asIdeal) c2 = 0 := by
        have h := Ideal.Quotient.eq_zero_iff_mem.mpr hmem2
        rw [toAffFunc_lin, map_add, map_add, map_mul, map_mul] at h
        exact h
      have hcx : algebraMap F (QfAffRing F ⧸ w.asIdeal) z0 * φ (affX F) =
          algebraMap F (QfAffRing F ⧸ w.asIdeal) x0 := by
        simp only [z0, x0, map_sub, map_mul]
        linear_combination algebraMap F (QfAffRing F ⧸ w.asIdeal) b2 * hφ1 -
          algebraMap F (QfAffRing F ⧸ w.asIdeal) b1 * hφ2
      have hcy : algebraMap F (QfAffRing F ⧸ w.asIdeal) z0 * φ (affY F) =
          algebraMap F (QfAffRing F ⧸ w.asIdeal) y0 := by
        simp only [z0, y0, map_sub, map_mul]
        linear_combination -algebraMap F (QfAffRing F ⧸ w.asIdeal) a2 * hφ1 +
          algebraMap F (QfAffRing F ⧸ w.asIdeal) a1 * hφ2
      have hz0_ne : z0 ≠ 0 := by
        intro hz0
        rw [hz0, map_zero, zero_mul] at hcx hcy
        have hx0 : x0 = 0 := (algebraMap F (QfAffRing F ⧸ w.asIdeal)).injective (by rw [← hcx, map_zero])
        have hy0 : y0 = 0 := (algebraMap F (QfAffRing F ⧸ w.asIdeal)).injective (by rw [← hcy, map_zero])
        rcases hQ_ne with h | h | h <;> contradiction
      have hz0_img : algebraMap F (QfAffRing F ⧸ w.asIdeal) z0 ≠ 0 :=
        fun h => hz0_ne ((algebraMap F (QfAffRing F ⧸ w.asIdeal)).injective (by rwa [map_zero]))
      have hφX : φ (affX F) = algebraMap F (QfAffRing F ⧸ w.asIdeal) (z0⁻¹ * x0) := by
        rw [map_mul, map_inv₀]; apply mul_left_cancel₀ hz0_img
        rw [hcx, ← mul_assoc, mul_inv_cancel₀ hz0_img, one_mul]
      have hφY : φ (affY F) = algebraMap F (QfAffRing F ⧸ w.asIdeal) (z0⁻¹ * y0) := by
        rw [map_mul, map_inv₀]; apply mul_left_cancel₀ hz0_img
        rw [hcy, ← mul_assoc, mul_inv_cancel₀ hz0_img, one_mul]
      have hQ1 : qfPoly (z0⁻¹ * x0) (z0⁻¹ * y0) 1 = 0 := by
        apply (algebraMap F (QfAffRing F ⧸ w.asIdeal)).injective
        rw [map_qfPoly, map_one, map_zero, ← hφX, ← hφY, ← map_one φ, ← map_qfPoly,
          qfPoly_affX_affY, map_zero]
      have hQ0 : qfPoly x0 y0 z0 = 0 := by
        have h := qfPoly_homog (z0⁻¹) x0 y0 z0
        rw [inv_mul_cancel₀ hz0_ne, hQ1] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (inv_ne_zero hz0_ne))
      refine ⟨hQ0, ?_⟩
      have hpt : mkPt x0 y0 z0 hQ_ne hQ0 = mkAffPt (z0⁻¹ * x0) (z0⁻¹ * y0) hQ1 :=
        mkPt_eq_iff.mpr ⟨z0, hz0_ne, (mul_inv_cancel_left₀ hz0_ne x0).symm,
          (mul_inv_cancel_left₀ hz0_ne y0).symm, by ring⟩
      rw [hpt, ptPlace_mkAffPt]
      congr 1
      apply IsDedekindDomain.HeightOneSpectrum.ext
      rw [affPtSpectrum_asIdeal_eq_span]
      have hle : Ideal.span ({affX F - algebraMap F (QfAffRing F) (z0⁻¹ * x0),
          affY F - algebraMap F (QfAffRing F) (z0⁻¹ * y0)} : Set (QfAffRing F)) ≤ w.asIdeal := by
        rw [Ideal.span_le]
        intro u hu
        rcases hu with rfl | rfl
        · change affX F - algebraMap F (QfAffRing F) (z0⁻¹ * x0) ∈ w.asIdeal
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]; exact sub_eq_zero.mpr hφX
        · change affY F - algebraMap F (QfAffRing F) (z0⁻¹ * y0) ∈ w.asIdeal
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]; exact sub_eq_zero.mpr hφY
      have hmax_pt : (affPtSpectrum (z0⁻¹ * x0) (z0⁻¹ * y0) hQ1).asIdeal.IsMaximal :=
        Ring.DimensionLEOne.maximalOfPrime (affPtSpectrum (z0⁻¹ * x0) (z0⁻¹ * y0) hQ1).ne_bot
          (affPtSpectrum _ _ _).isPrime
      rw [affPtSpectrum_asIdeal_eq_span] at hmax_pt
      exact (hmax_pt.eq_of_le w.isPrime.ne_top hle).symm
    | inr p =>
      have hev_inf : ∀ (a b : F) (hne : a ≠ 0 ∨ b ≠ 0 ∨ (0 : F) ≠ 0) (hQ : qfPoly a b 0 = 0),
          ptPlace (mkPt a b 0 hne hQ) = Place.inf p →
          ∃ hQ0 : qfPoly x0 y0 z0 = 0, Place.inf p = ptPlace (mkPt x0 y0 z0 hQ_ne hQ0) := by
        intro a b hne hQ hpt
        have hev1 : a1 * a + b1 * b = 0 := by
          have := (divHom_ptPlace_pos_iff 1 L1 hL1 a b 0 hne hQ).mp (by rwa [hpt])
          rw [evalV_lin] at this; simpa using this
        have hev2 : a2 * a + b2 * b = 0 := by
          have := (divHom_ptPlace_pos_iff 1 L2 hL2 a b 0 hne hQ).mp (by rwa [hpt])
          rw [evalV_lin] at this; simpa using this
        have hz0_eq : z0 = 0 := by
          have hba : z0 * a = 0 := by change (a1 * b2 - b1 * a2) * a = 0; linear_combination b2 * hev1 - b1 * hev2
          have hbb : z0 * b = 0 := by change (a1 * b2 - b1 * a2) * b = 0; linear_combination -a2 * hev1 + a1 * hev2
          rcases hne with ha | hb | h0
          · exact (mul_eq_zero.mp hba).resolve_right ha
          · exact (mul_eq_zero.mp hbb).resolve_right hb
          · exact absurd rfl h0
        have hprop : a * y0 = b * x0 := by
          change a * (c1 * a2 - a1 * c2) = b * (b1 * c2 - c1 * b2)
          linear_combination c1 * hev2 - c2 * hev1
        have hproj : ProjEq x0 y0 z0 a b 0 := by
          rcases hne with ha | hb | h0
          · have hx0_ne : x0 ≠ 0 := by
              intro hx0
              rw [hx0, mul_zero] at hprop
              have hy0 : y0 = 0 := (mul_eq_zero.mp hprop).resolve_left ha
              rcases hQ_ne with h | h | h <;> contradiction
            refine ⟨x0 * a⁻¹, mul_ne_zero hx0_ne (inv_ne_zero ha), by field_simp [ha], ?_, by simp [hz0_eq]⟩
            field_simp [ha]; linear_combination hprop
          · have hy0_ne : y0 ≠ 0 := by
              intro hy0
              rw [hy0, mul_zero] at hprop
              have hx0 : x0 = 0 := (mul_eq_zero.mp hprop.symm).resolve_left hb
              rcases hQ_ne with h | h | h <;> contradiction
            refine ⟨y0 * b⁻¹, mul_ne_zero hy0_ne (inv_ne_zero hb), ?_, by field_simp [hb], by simp [hz0_eq]⟩
            field_simp [hb]; linear_combination -hprop
          · exact absurd rfl h0
        rcases hproj with ⟨u, hu, hx, hy, hz⟩
        have hQ0 : qfPoly x0 y0 z0 = 0 := by
          rw [hx, hy, hz, qfPoly_homog, hQ, mul_zero]
        refine ⟨hQ0, ?_⟩
        rw [← hpt]
        congr 1
        exact (mkPt_eq_iff.mpr ⟨u, hu, hx, hy, hz⟩).symm
      cases p with
      | P0 => exact hev_inf 1 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) (ptPlace_P0 F)
      | P1 => exact hev_inf 0 1 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring) (ptPlace_P1 F)
      | P2 => exact hev_inf 1 1 (Or.inl one_ne_zero) (by unfold qfPoly; ring) (ptPlace_P2 F)
  -- Step 2: Check whether `qfPoly x0 y0 z0 = 0`; if not, `D = 0`, else `D ≤ single v0 1`!
  by_cases hQ0 : qfPoly x0 y0 z0 = 0
  · let v0 : Place F := ptPlace (mkPt x0 y0 z0 hQ_ne hQ0)
    have hD_le : D ≤ Finsupp.single v0 1 := by
      intro v
      by_cases hv : v = v0
      · subst hv
        simp only [Finsupp.single_eq_same]
        by_contra hge2
        push Not at hge2
        have h1 : 2 ≤ divHom 1 L1 hL1 v0 := le_trans (by omega : 2 ≤ D v0) (hD_le1 v0)
        have h2 : 2 ≤ divHom 1 L2 hL2 v0 := le_trans (by omega : 2 ≤ D v0) (hD_le2 v0)
        by_cases hz0 : z0 = 0
        · have hxy : x0 ≠ 0 ∨ y0 ≠ 0 := by
            rcases hQ_ne with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd hz0 h
          have hQ0' : qfPoly x0 y0 0 = 0 := by
            calc qfPoly x0 y0 0 = qfPoly x0 y0 z0 := by rw [hz0]
              _ = 0 := hQ0
          have hord_lin : ∀ (L : V 1 F) (hL : L ≠ 0) (p : InfPlace),
              2 ≤ divHom 1 L hL (Place.inf p) →
              2 - H_Z F (Place.inf p) ≤ (infEmb F p (toFuncField 1 L)).order := by
            intro L hL p hp
            simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply,
              nsmul_eq_mul, Nat.cast_one, one_mul] at hp
            change 2 - H_Z F (Place.inf p) ≤ ordAt (Place.inf p) (toFuncFieldUnit 1 L hL)
            omega
          have hinf_exp : ∀ (L : V 1 F) (p : InfPlace),
              infEmb F p (toFuncField 1 L) =
                HahnSeries.C (linCoeffs L).1 * infAlpha F p +
                HahnSeries.C (linCoeffs L).2.1 * laurentTInv F +
                HahnSeries.C (linCoeffs L).2.2 := by
            intro L p
            change infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc 1 L)) = _
            simp only [toAffFunc_lin, map_add, map_mul, infEmb_affX, infEmb_affY,
              ← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F),
              infEmb_algebraMap_F]
          rcases (qfPoly_z_eq_zero_iff hxy).mp hQ0' with ⟨t, ht, hx, hy, _⟩ | ⟨t, ht, hx, hy, _⟩ | ⟨t, ht, hx, hy, _⟩
          · -- `v0 = P0`
            have hv0_eq : v0 = Place.inf .P0 := by
              have hpt : mkPt x0 y0 z0 hQ_ne hQ0 = P0_pt F :=
                mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by rw [hz0]; ring⟩
              rw [show v0 = ptPlace (mkPt x0 y0 z0 hQ_ne hQ0) from rfl, hpt, ptPlace_P0]
            rw [hv0_eq] at h1 h2
            have hcoeff : ∀ (L : V 1 F) (hL : L ≠ 0), 2 ≤ divHom 1 L hL (Place.inf .P0) →
                (linCoeffs L).1 = 0 ∧ (linCoeffs L).2.1 = 0 := by
              intro L hL hL2'
              have ho := hord_lin L hL .P0 hL2'
              rw [H_Z_apply_P0] at ho
              have hc_m2 : (infEmb F .P0 (toFuncField 1 L)).coeff (-2) = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_order (by omega)
              have hc_m1 : (infEmb F .P0 (toFuncField 1 L)).coeff (-1) = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_order (by omega)
              simp only [hinf_exp L .P0, HahnSeries.coeff_add, HahnSeries.C_apply,
                HahnSeries.coeff_single_mul, sub_zero] at hc_m2 hc_m1
              have hα0_m2 : (infAlpha F .P0).coeff (-2) = 1 := by
                have := (infEmb_mon_order_P0 F 1 0).2; simpa using this
              have ha0 : (linCoeffs L).1 = 0 := by
                simp only [hα0_m2, mul_one, laurentTInv, HahnSeries.coeff_single] at hc_m2
                simpa using hc_m2
              rw [ha0, zero_mul, zero_add] at hc_m1
              simp only [laurentTInv, HahnSeries.coeff_single] at hc_m1
              exact ⟨ha0, by simpa using hc_m1⟩
            obtain ⟨ha1, hb1⟩ := hcoeff L1 hL1 h1
            obtain ⟨ha2, hb2⟩ := hcoeff L2 hL2 h2
            have hc2_ne : c2 ≠ 0 := by
              intro hc2; apply hL2; rw [linCoeffs_eq_iff]
              exact Prod.ext ha2 (Prod.ext hb2 hc2)
            apply hind (c1 * c2⁻¹)
            rw [linCoeffs_eq_iff]
            refine Prod.ext (by change (linCoeffs L1).1 = c1 * c2⁻¹ * (linCoeffs L2).1; rw [ha1, ha2, mul_zero])
              (Prod.ext (by change (linCoeffs L1).2.1 = c1 * c2⁻¹ * (linCoeffs L2).2.1; rw [hb1, hb2, mul_zero])
                        (by change c1 = c1 * c2⁻¹ * c2; field_simp [hc2_ne]))
          · -- `v0 = P1`
            have hv0_eq : v0 = Place.inf .P1 := by
              have hpt : mkPt x0 y0 z0 hQ_ne hQ0 = P1_pt F :=
                mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by rw [hz0]; ring⟩
              rw [show v0 = ptPlace (mkPt x0 y0 z0 hQ_ne hQ0) from rfl, hpt, ptPlace_P1]
            rw [hv0_eq] at h1 h2
            have hcoeff : ∀ (L : V 1 F) (hL : L ≠ 0), 2 ≤ divHom 1 L hL (Place.inf .P1) →
                (linCoeffs L).2.1 = 0 ∧ (linCoeffs L).2.2 = 0 := by
              intro L hL hL2'
              have ho := hord_lin L hL .P1 hL2'
              rw [H_Z_apply_P1] at ho
              have hc_m1 : (infEmb F .P1 (toFuncField 1 L)).coeff (-1) = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_order (by omega)
              have hc_0 : (infEmb F .P1 (toFuncField 1 L)).coeff 0 = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_order (by omega)
              simp only [hinf_exp L .P1, HahnSeries.coeff_add, HahnSeries.C_apply,
                HahnSeries.coeff_single_mul, sub_zero] at hc_m1 hc_0
              have hα1_m1 : (infAlpha F .P1).coeff (-1) = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_order (by rw [infAlpha_order_P1]; omega)
              have hα1_0 : (infAlpha F .P1).coeff 0 = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_order (by rw [infAlpha_order_P1]; omega)
              simp only [hα1_m1, hα1_0, mul_zero, zero_add, laurentTInv, HahnSeries.coeff_single] at hc_m1 hc_0
              exact ⟨by simpa using hc_m1, by simpa using hc_0⟩
            obtain ⟨hb1, hc1⟩ := hcoeff L1 hL1 h1
            obtain ⟨hb2, hc2⟩ := hcoeff L2 hL2 h2
            have ha2_ne : a2 ≠ 0 := by
              intro ha2; apply hL2; rw [linCoeffs_eq_iff]
              exact Prod.ext ha2 (Prod.ext hb2 hc2)
            apply hind (a1 * a2⁻¹)
            rw [linCoeffs_eq_iff]
            refine Prod.ext (by change a1 = a1 * a2⁻¹ * a2; field_simp [ha2_ne])
              (Prod.ext (by change (linCoeffs L1).2.1 = a1 * a2⁻¹ * (linCoeffs L2).2.1; rw [hb1, hb2, mul_zero])
                        (by change (linCoeffs L1).2.2 = a1 * a2⁻¹ * (linCoeffs L2).2.2; rw [hc1, hc2, mul_zero]))
          · -- `v0 = P2`
            have hv0_eq : v0 = Place.inf .P2 := by
              have hpt : mkPt x0 y0 z0 hQ_ne hQ0 = P2_pt F :=
                mkPt_eq_iff.mpr ⟨t, ht, hx, hy, by rw [hz0]; ring⟩
              rw [show v0 = ptPlace (mkPt x0 y0 z0 hQ_ne hQ0) from rfl, hpt, ptPlace_P2]
            rw [hv0_eq] at h1 h2
            have hcoeff : ∀ (L : V 1 F) (hL : L ≠ 0), 2 ≤ divHom 1 L hL (Place.inf .P2) →
                (linCoeffs L).2.1 = -(linCoeffs L).1 ∧ (linCoeffs L).2.2 = -(linCoeffs L).1 := by
              intro L hL hL2'
              have ho := hord_lin L hL .P2 hL2'
              rw [H_Z_apply_P2] at ho
              have hc_m1 : (infEmb F .P2 (toFuncField 1 L)).coeff (-1) = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_order (by omega)
              have hc_0 : (infEmb F .P2 (toFuncField 1 L)).coeff 0 = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_order (by omega)
              simp only [hinf_exp L .P2, HahnSeries.coeff_add, HahnSeries.C_apply,
                HahnSeries.coeff_single_mul, sub_zero] at hc_m1 hc_0
              have hα2_m1 : (infAlpha F .P2).coeff (-1) = 1 := by
                rw [infAlpha, laurentTInv, HahnSeries.coeff_single_mul, sub_self, one_mul,
                  HahnSeries.coeff_add, HahnSeries.coeff_one]
                have h0 := psIntToLaurent_coeff_ofNat F w2Z 0
                rw [Nat.cast_zero, w2Z_coeff_zero, Int.cast_zero] at h0
                simp [h0]
              have hα2_0 : (infAlpha F .P2).coeff 0 = 1 := by
                rw [infAlpha, laurentTInv, HahnSeries.coeff_single_mul, zero_sub, neg_neg, one_mul,
                  HahnSeries.coeff_add, HahnSeries.coeff_one]
                have h1' := psIntToLaurent_coeff_ofNat F w2Z 1
                rw [Nat.cast_one, w2Z_coeff_one, Int.cast_one] at h1'
                simp [h1']
              simp only [hα2_m1, hα2_0, mul_one, laurentTInv, HahnSeries.coeff_single] at hc_m1 hc_0
              have hm1' : (linCoeffs L).1 + (linCoeffs L).2.1 = 0 := by simpa using hc_m1
              have h0' : (linCoeffs L).1 + (linCoeffs L).2.2 = 0 := by simpa using hc_0
              exact ⟨eq_neg_of_add_eq_zero_right hm1', eq_neg_of_add_eq_zero_right h0'⟩
            obtain ⟨hb1, hc1⟩ := hcoeff L1 hL1 h1
            obtain ⟨hb2, hc2⟩ := hcoeff L2 hL2 h2
            have ha2_ne : a2 ≠ 0 := by
              intro ha2; apply hL2; rw [linCoeffs_eq_iff]
              exact Prod.ext ha2 (Prod.ext (by rw [hb2]; change -a2 = 0; rw [ha2, neg_zero])
                (by rw [hc2]; change -a2 = 0; rw [ha2, neg_zero]))
            apply hind (a1 * a2⁻¹)
            rw [linCoeffs_eq_iff]
            refine Prod.ext (by change a1 = a1 * a2⁻¹ * a2; field_simp [ha2_ne])
              (Prod.ext (by change (linCoeffs L1).2.1 = a1 * a2⁻¹ * (linCoeffs L2).2.1; rw [hb1, hb2]; change -a1 = a1 * a2⁻¹ * -a2; field_simp [ha2_ne])
                        (by change (linCoeffs L1).2.2 = a1 * a2⁻¹ * (linCoeffs L2).2.2; rw [hc1, hc2]; change -a1 = a1 * a2⁻¹ * -a2; field_simp [ha2_ne]))
        · -- Affine place `v0 = Place.fin w` (`z0 ≠ 0`): `w.asIdeal ≤ w.asIdeal ^ 2`, contradiction!
          let ax := z0⁻¹ * x0; let ay := z0⁻¹ * y0
          have hQ1 : qfPoly ax ay 1 = 0 := by
            have h1' : z0⁻¹ * z0 = 1 := inv_mul_cancel₀ hz0
            rw [← h1', qfPoly_homog, hQ0, mul_zero]
          let w := affPtSpectrum ax ay hQ1
          have hv0_eq : v0 = Place.fin w := by
            have hpt : mkPt x0 y0 z0 hQ_ne hQ0 = mkAffPt ax ay hQ1 :=
              mkPt_eq_iff.mpr ⟨z0, hz0, (mul_inv_cancel_left₀ hz0 x0).symm,
                (mul_inv_cancel_left₀ hz0 y0).symm, by ring⟩
            rw [show v0 = ptPlace (mkPt x0 y0 z0 hQ_ne hQ0) from rfl, hpt, ptPlace_mkAffPt]
          rw [hv0_eq] at h1 h2
          have hmem2 : ∀ (L : V 1 F) (hL : L ≠ 0), 2 ≤ divHom 1 L hL (Place.fin w) →
              toAffFunc 1 L ∈ w.asIdeal ^ 2 := by
            intro L hL hL2'
            have haL : toAffFunc 1 L ≠ 0 := fun h => hL (toAffFunc_injective 1 (by rwa [map_zero]))
            have heq : toFuncFieldUnit 1 L hL = Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc 1 L))
                (fun h => haL (affToFuncField_injective F (by rwa [map_zero]))) := by ext; rfl
            simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply,
              H_Z_apply_fin, smul_zero, add_zero, heq, ordAt_fin_algebraMap w haL] at hL2'
            have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({toAffFunc 1 L} : Set (QfAffRing F))) :=
              FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp haL)
            have hdvd := (hfin.pow_dvd_iff_le_multiplicity).mpr (by omega : 2 ≤ multiplicity _ _)
            rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
          have hL1_sq : toAffFunc 1 L1 ∈ w.asIdeal ^ 2 := hmem2 L1 hL1 h1
          have hL2_sq : toAffFunc 1 L2 ∈ w.asIdeal ^ 2 := hmem2 L2 hL2 h2
          have hc1_eq : a1 * ax + b1 * ay + c1 = 0 := by
            change a1 * (z0⁻¹ * (b1 * c2 - c1 * b2)) + b1 * (z0⁻¹ * (c1 * a2 - a1 * c2)) + c1 = 0
            field_simp [hz0]; simp only [z0]; ring
          have hc2_eq : a2 * ax + b2 * ay + c2 = 0 := by
            change a2 * (z0⁻¹ * (b1 * c2 - c1 * b2)) + b2 * (z0⁻¹ * (c1 * a2 - a1 * c2)) + c2 = 0
            field_simp [hz0]; simp only [z0]; ring
          have hlin1 : toAffFunc 1 L1 =
              algebraMap F (QfAffRing F) a1 * (affX F - algebraMap F (QfAffRing F) ax) +
              algebraMap F (QfAffRing F) b1 * (affY F - algebraMap F (QfAffRing F) ay) := by
            rw [toAffFunc_lin]
            have h := congrArg (algebraMap F (QfAffRing F)) hc1_eq
            simp only [map_add, map_mul, map_zero] at h
            dsimp only [a1, b1, c1] at h ⊢
            linear_combination h
          have hlin2 : toAffFunc 1 L2 =
              algebraMap F (QfAffRing F) a2 * (affX F - algebraMap F (QfAffRing F) ax) +
              algebraMap F (QfAffRing F) b2 * (affY F - algebraMap F (QfAffRing F) ay) := by
            rw [toAffFunc_lin]
            have h := congrArg (algebraMap F (QfAffRing F)) hc2_eq
            simp only [map_add, map_mul, map_zero] at h
            dsimp only [a2, b2, c2] at h ⊢
            linear_combination h
          have hX_sq : affX F - algebraMap F (QfAffRing F) ax ∈ w.asIdeal ^ 2 := by
            have hcomb : algebraMap F (QfAffRing F) (z0⁻¹ * b2) * toAffFunc 1 L1 -
                algebraMap F (QfAffRing F) (z0⁻¹ * b1) * toAffFunc 1 L2 =
                affX F - algebraMap F (QfAffRing F) ax := by
              rw [hlin1, hlin2]
              have hdet : algebraMap F (QfAffRing F) (z0⁻¹ * b2) * algebraMap F (QfAffRing F) a1 -
                  algebraMap F (QfAffRing F) (z0⁻¹ * b1) * algebraMap F (QfAffRing F) a2 = 1 := by
                rw [← map_mul, ← map_mul, ← map_sub]
                have h1' : z0⁻¹ * b2 * a1 - z0⁻¹ * b1 * a2 = 1 := by
                  have : z0⁻¹ * b2 * a1 - z0⁻¹ * b1 * a2 = z0⁻¹ * z0 := by simp only [z0]; ring
                  rw [this, inv_mul_cancel₀ hz0]
                rw [h1', map_one]
              have hkill : algebraMap F (QfAffRing F) (z0⁻¹ * b2) * algebraMap F (QfAffRing F) b1 -
                  algebraMap F (QfAffRing F) (z0⁻¹ * b1) * algebraMap F (QfAffRing F) b2 = 0 := by
                rw [← map_mul, ← map_mul, ← map_sub]
                have : z0⁻¹ * b2 * b1 - z0⁻¹ * b1 * b2 = 0 := by ring
                rw [this, map_zero]
              linear_combination (affX F - algebraMap F (QfAffRing F) ax) * hdet +
                (affY F - algebraMap F (QfAffRing F) ay) * hkill
            rw [← hcomb]
            exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hL1_sq) (Ideal.mul_mem_left _ _ hL2_sq)
          have hY_sq : affY F - algebraMap F (QfAffRing F) ay ∈ w.asIdeal ^ 2 := by
            have hcomb : algebraMap F (QfAffRing F) (z0⁻¹ * a1) * toAffFunc 1 L2 -
                algebraMap F (QfAffRing F) (z0⁻¹ * a2) * toAffFunc 1 L1 =
                affY F - algebraMap F (QfAffRing F) ay := by
              rw [hlin1, hlin2]
              have hdet : algebraMap F (QfAffRing F) (z0⁻¹ * a1) * algebraMap F (QfAffRing F) b2 -
                  algebraMap F (QfAffRing F) (z0⁻¹ * a2) * algebraMap F (QfAffRing F) b1 = 1 := by
                rw [← map_mul, ← map_mul, ← map_sub]
                have h1' : z0⁻¹ * a1 * b2 - z0⁻¹ * a2 * b1 = 1 := by
                  have : z0⁻¹ * a1 * b2 - z0⁻¹ * a2 * b1 = z0⁻¹ * z0 := by simp only [z0]; ring
                  rw [this, inv_mul_cancel₀ hz0]
                rw [h1', map_one]
              have hkill : algebraMap F (QfAffRing F) (z0⁻¹ * a1) * algebraMap F (QfAffRing F) a2 -
                  algebraMap F (QfAffRing F) (z0⁻¹ * a2) * algebraMap F (QfAffRing F) a1 = 0 := by
                rw [← map_mul, ← map_mul, ← map_sub]
                have : z0⁻¹ * a1 * a2 - z0⁻¹ * a2 * a1 = 0 := by ring
                rw [this, map_zero]
              linear_combination (affY F - algebraMap F (QfAffRing F) ay) * hdet +
                (affX F - algebraMap F (QfAffRing F) ax) * hkill
            rw [← hcomb]
            exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hL2_sq) (Ideal.mul_mem_left _ _ hL1_sq)
          have hw_le_sq : w.asIdeal ≤ w.asIdeal ^ 2 := by
            conv_lhs => rw [affPtSpectrum_asIdeal_eq_span]
            rw [Ideal.span_le]
            rintro u (rfl | rfl)
            · exact hX_sq
            · exact hY_sq
          have hw_eq_sq : w.asIdeal * w.asIdeal = w.asIdeal * ⊤ := by
            rw [← sq, le_antisymm (Ideal.pow_le_self (by norm_num)) hw_le_sq, Ideal.mul_top]
          exact w.isPrime.ne_top (mul_left_cancel₀ w.ne_bot hw_eq_sq)
      · rw [Finsupp.single_apply, ite_eq_right (fun h => absurd h.symm hv)]
        by_contra hpos
        push Not at hpos
        obtain ⟨_, hv_eq⟩ := hsupp_pt v hpos
        exact hv hv_eq
    have hdeg_le : degDiv D ≤ degDiv (Finsupp.single v0 1) := by
      have hnn : 0 ≤ Finsupp.single v0 1 - D := sub_nonneg.mpr hD_le
      have h0 := degDiv_nonneg_of_nonneg hnn
      rw [map_sub] at h0; omega
    rw [degDiv_single, placeDeg_ptPlace] at hdeg_le
    change degDiv D ≤ 1
    omega
  · have hD0 : D = 0 := by
      ext v
      by_contra hne
      have hpos : 0 < D v := lt_of_le_of_ne (hD_nn v) (Ne.symm hne)
      obtain ⟨hQ0', _⟩ := hsupp_pt v hpos
      exact hQ0 hQ0'
    change degDiv D ≤ 1
    rw [hD0, map_zero]; norm_num

/-- Core trichotomy lemma for effective divisors of degree `≤ 3`:
if `f ∈ rrSpace E` is nonconstant (`0 ≤ E`, `degDiv E ≤ 3`), then `degDiv E = 3` AND there exists
a nonzero linear form `L ∈ homSpace 1 E`! -/
theorem exists_nonzero_homSpace_one_of_nonconst_rrSpace {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Div F} (hE : 0 ≤ E) (hdeg : degDiv E ≤ 3)
    {f : QfFuncField F} (hf_mem : f ∈ rrSpace E)
    (hf_nc : ¬ ∃ c : F, algebraMap F (QfFuncField F) c = f) :
    degDiv E = 3 ∧ ∃ L : V 1 F, L ≠ 0 ∧ L ∈ homSpace 1 E := by
  have hf0 : f ≠ 0 := fun h0 => hf_nc ⟨0, by rw [map_zero, h0]⟩
  have hE_ne : E ≠ 0 := by
    rintro rfl
    exact hf_nc ((mem_rrSpace_zero_iff f).mp hf_mem)
  let S : Submodule F (QfFuncField F) := rrSpace (H_Z F)
  let mulF : QfFuncField F →ₗ[F] QfFuncField F := Algebra.lmul F (QfFuncField F) f
  let fS : Submodule F (QfFuncField F) := S.map mulF
  have hS_le : S ≤ rrSpace (H_Z F + E) :=
    rrSpace_mono (by intro v; have hEv : (0 : ℤ) ≤ E v := hE v; simp only [Finsupp.add_apply]; omega)
  have hfS_le : fS ≤ rrSpace (H_Z F + E) := by
    rintro _ ⟨g, hg, rfl⟩ hfg0 v
    have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg0
    have hu : Units.mk0 (f * g) hfg0 = Units.mk0 f hf0 * Units.mk0 g hg0 := by ext; rfl
    change -(H_Z F + E) v ≤ ordAt v (Units.mk0 (f * g) hfg0)
    rw [hu, ordAt_mul]
    have h1 := hf_mem hf0 v
    have h2 := hg hg0 v
    simp only [Finsupp.add_apply]
    omega
  have hS_dim : Module.finrank F S = 3 := by
    change Module.finrank F (rrSpace (H_Z F)) = 3
    rw [show H_Z F = 1 • H_Z F by simp, ← (toFuncFieldEquivRRSpace 1).finrank_eq,
      Module.finrank_pi, card_reducedMon 1, length_reducedMonList_1]
  have hmulF_inj : Function.Injective mulF := fun x y h => mul_left_cancel₀ hf0 h
  have hfS_dim : Module.finrank F fS = 3 := by
    have hrange : fS = (mulF.comp S.subtype).range := by
      ext x; simp [fS, LinearMap.mem_range]
    rw [hrange, ← hS_dim]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofInjective (mulF.comp S.subtype)
      (hmulF_inj.comp Subtype.val_injective)).symm
  have hsup_le : S ⊔ fS ≤ rrSpace (H_Z F + E) := sup_le hS_le hfS_le
  have hsup_dim : Module.finrank F ↥(S ⊔ fS) ≤ 5 := by
    have h1 : Module.finrank F ↥(S ⊔ fS) ≤ Module.finrank F (rrSpace (H_Z F + E)) :=
      Submodule.finrank_mono hsup_le
    have h2 := finrank_rrSpace_H_Z_add_le hE hE_ne
    have hnn := degDiv_nonneg_of_nonneg hE
    omega
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S fS
  have hinf_pos : 0 < Module.finrank F ↥(S ⊓ fS) := by omega
  have hex_u : ∃ u : QfFuncField F, u ∈ S ⊓ fS ∧ u ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : S ⊓ fS = ⊥ := eq_bot_iff.mpr fun x hx => hall x hx
    rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨u, ⟨huS, hufS⟩, hu_ne⟩ := hex_u
  rcases hufS with ⟨g, hgS, hfg⟩
  have hg_ne : g ≠ 0 := by rintro rfl; exact hu_ne (by simpa [mulF] using hfg.symm)
  obtain ⟨L1, hL1_eq⟩ := toFuncField_surj_rrSpace 1 (by simpa using huS)
  obtain ⟨L2, hL2_eq⟩ := toFuncField_surj_rrSpace 1 (by simpa using hgS)
  have hL1_ne : L1 ≠ 0 := by rintro rfl; exact hu_ne (by rw [← hL1_eq, map_zero])
  have hL2_ne : L2 ≠ 0 := by rintro rfl; exact hg_ne (by rw [← hL2_eq, map_zero])
  have hind : ∀ c : F, L1 ≠ c • L2 := by
    intro c hc
    apply hf_nc
    refine ⟨c, ?_⟩
    have h1 : f * g = algebraMap F (QfFuncField F) c * g := by
      calc f * g = u := hfg
        _ = toFuncField 1 L1 := hL1_eq.symm
        _ = toFuncField 1 (c • L2) := by rw [hc]
        _ = c • toFuncField 1 L2 := map_smul _ _ _
        _ = algebraMap F (QfFuncField F) c * g := by rw [hL2_eq, Algebra.smul_def]
    exact (mul_right_cancel₀ hg_ne h1).symm
  let M : Div F := divHom 1 L1 hL1_ne ⊓ divHom 1 L2 hL2_ne
  have hM_deg : degDiv M ≤ 1 := deg_inf_divHom_V1_le_one hL1_ne hL2_ne hind
  have hf_div : divFuncRaw (Units.mk0 f hf0) = divHom 1 L1 hL1_ne - divHom 1 L2 hL2_ne := by
    have hunit : Units.mk0 f hf0 * toFuncFieldUnit 1 L2 hL2_ne = toFuncFieldUnit 1 L1 hL1_ne := by
      ext; change f * toFuncField 1 L2 = toFuncField 1 L1
      rw [hL2_eq, hL1_eq]; exact hfg
    have h1 := congrArg divFuncRaw hunit
    rw [divFuncRaw_mul] at h1
    rw [divHom, divHom, add_sub_add_right_eq_sub, ← h1, add_sub_cancel_right]
  have hle_E : divHom 1 L2 hL2_ne - M ≤ E := by
    intro v
    have hfv := hf_mem hf0 v
    have hfv' : divHom 1 L1 hL1_ne v - divHom 1 L2 hL2_ne v = ordAt v (Units.mk0 f hf0) := by
      have := congrFun (congrArg DFunLike.coe hf_div) v
      simpa [divFuncRaw_apply, Finsupp.sub_apply] using this.symm
    have hEv : (0 : ℤ) ≤ E v := hE v
    simp only [M, Finsupp.sub_apply, Finsupp.inf_apply]
    omega
  have hdeg_lb : 3 ≤ degDiv (divHom 1 L2 hL2_ne - M) := by
    rw [map_sub, degDiv_divHom]
    omega
  have hdeg_le : degDiv (divHom 1 L2 hL2_ne - M) ≤ degDiv E := by
    have h0 := degDiv_nonneg_of_nonneg (sub_nonneg.mpr hle_E)
    rw [map_sub] at h0; omega
  have hdegE3 : degDiv E = 3 := by omega
  have hEq_E : divHom 1 L2 hL2_ne - M = E :=
    eq_of_le_of_degDiv_eq hle_E (by omega)
  refine ⟨hdegE3, L2, hL2_ne, ?_⟩
  intro hL2'
  rw [← hEq_E]
  intro v
  have hMv : (0 : ℤ) ≤ M v := le_inf (divHom_nonneg 1 L1 hL1_ne) (divHom_nonneg 1 L2 hL2_ne) v
  simp only [Finsupp.sub_apply]
  omega

/-- **Non-Collinear Degree-3 Rigidity on `Q_f`**:
If `E₁, E₂ ≥ 0` are effective degree-`3` divisors on `Q_f / F`, `E₁` is non-collinear
(`homSpace 1 E₁ = ⊥`), and `E₁ ≠ E₂`, then `[E₁ - E₂] ≠ 0` in `Pic0 F`! -/
theorem noncollinear_deg3_ne_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E1 E2 : Div F} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hdeg1 : degDiv E1 = 3) (hdeg2 : degDiv E2 = 3)
    (hnc : homSpace 1 E1 = ⊥) (hne : E1 ≠ E2) :
    mkPic0 (E1 - E2) (by rw [map_sub, hdeg1, hdeg2, sub_self]) ≠ 0 := by
  intro h0
  rw [mkPic0_eq_zero_iff] at h0
  rcases h0 with ⟨f, hf⟩
  have hinv_mem : (f⁻¹ : (QfFuncField F)ˣ).val ∈ rrSpace E1 := by
    intro hne0 v
    have h1 : Units.mk0 (f⁻¹ : (QfFuncField F)ˣ).val hne0 = f⁻¹ := by ext; rfl
    rw [h1, ordAt_inv]
    have hfv := congrFun (congrArg DFunLike.coe hf) v
    simp only [divFuncRaw_apply, Finsupp.sub_apply] at hfv
    have h2 : (0 : ℤ) ≤ E2 v := hE2 v
    omega
  by_cases hconst : ∃ c : F, algebraMap F (QfFuncField F) c = (f⁻¹ : (QfFuncField F)ˣ).val
  · rcases hconst with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact (f⁻¹).ne_zero hc.symm
    have hfu : f⁻¹ = Units.mk0 (algebraMap F (QfFuncField F) c)
        (fun h => hc0 ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))) := by
      ext; exact hc.symm
    have hdiv0 : divFuncRaw f⁻¹ = 0 := by rw [hfu]; exact divFuncRaw_const hc0
    rw [divFuncRaw_inv, hf, neg_eq_zero, sub_eq_zero] at hdiv0
    exact hne hdiv0
  · obtain ⟨_, L, hL_ne, hL_mem⟩ :=
      exists_nonzero_homSpace_one_of_nonconst_rrSpace hE1 (le_of_eq hdeg1) hinv_mem hconst
    rw [hnc] at hL_mem
    exact hL_ne hL_mem

/-- **Injectivity of the Abel-Jacobi Map `jEmb : Q_f(F) ↪ Pic0 F`**:
Since `Q_f` has genus `3 > 0`, distinct rational points define distinct classes in `Pic0 F`! -/
theorem jEmb_injective (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] :
    Function.Injective (jEmb (F := F)) := by
  intro P Q hPQ
  apply ptPlace_injective F
  by_contra hne
  have hsub : mkPic0 (Finsupp.single (ptPlace P) 1 - Finsupp.single (ptPlace Q) 1) (by
      rw [map_sub, degDiv_single, degDiv_single, placeDeg_ptPlace, placeDeg_ptPlace, sub_self]) = 0 := by
    have h1 : jEmb P - jEmb Q = 0 := sub_eq_zero.mpr hPQ
    rw [jEmb, jEmb, ← mkPic0_sub] at h1
    have heq : (Finsupp.single (ptPlace P) (1 : ℤ) - Finsupp.single (Place.inf .P0) 1) -
        (Finsupp.single (ptPlace Q) 1 - Finsupp.single (Place.inf .P0) 1) =
        Finsupp.single (ptPlace P) 1 - Finsupp.single (ptPlace Q) 1 := by abel
    simpa only [heq] using h1
  rw [mkPic0_eq_zero_iff] at hsub
  rcases hsub with ⟨f, hf⟩
  have hQ_nn : 0 ≤ Finsupp.single (ptPlace Q) (1 : ℤ) := fun v => by
    simp only [Finsupp.zero_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hQ_deg : degDiv (Finsupp.single (ptPlace Q) 1) = 1 := by
    rw [degDiv_single, placeDeg_ptPlace]; norm_num
  have hf_mem : f.val ∈ rrSpace (Finsupp.single (ptPlace Q) 1) := by
    intro hne0 v
    have h1 : Units.mk0 f.val hne0 = f := by ext; rfl
    rw [h1]
    have hfv := congrFun (congrArg DFunLike.coe hf) v
    simp only [divFuncRaw_apply, Finsupp.sub_apply] at hfv
    have hP_nn : (0 : ℤ) ≤ Finsupp.single (ptPlace P) 1 v := by
      simp only [Finsupp.single_apply]; split_ifs <;> omega
    omega
  by_cases hconst : ∃ c : F, algebraMap F (QfFuncField F) c = f.val
  · rcases hconst with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact f.ne_zero hc.symm
    have hfu : f = Units.mk0 (algebraMap F (QfFuncField F) c)
        (fun h => hc0 ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))) := by
      ext; exact hc.symm
    have hdiv0 : divFuncRaw f = 0 := by rw [hfu]; exact divFuncRaw_const hc0
    rw [hf, sub_eq_zero] at hdiv0
    have h1 := congrFun (congrArg DFunLike.coe hdiv0) (ptPlace P)
    simp [Ne.symm hne] at h1
  · obtain ⟨hdeg3, _⟩ :=
      exists_nonzero_homSpace_one_of_nonconst_rrSpace hQ_nn (by omega) hf_mem hconst
    omega

end Stage2
end BdmtvSplitCartan13

end MergedPart0

section MergedPart1

/-!
# Stage 3 (Unramified Descent Obstruction for `K13 = ℚ(√13)`)

Pure algebraic number theory proving that no Galois degree-7 extension `L / K13`
can be unramified at all finite primes away from `13`:
1. `NumberField K13`, `Module.finrank ℚ K13 = 2`, `IsIntegralClosure OK13 ℤ K13`,
   `NumberField.RingOfIntegers K13 ≃+* OK13`, and `NumberField.discr K13 = 13`.
2. Elementary tame-inertia obstruction at the unique prime `𝔭₁₃ = (√13)` above `13`:
   no Galois degree-7 extension `L / K13` can ramify at `𝔭₁₃`.
3. Tower discriminant formula (`differentIdeal (𝓞 K13) (𝓞 L) = ⊤`, hence
   `|NumberField.discr L| = 13 ^ 7`) contradicting the Minkowski degree-14 lower bound
   `(13 : ℤ) ^ 7 < |NumberField.discr L|` from `QuadraticFieldK.lean`.
-/

namespace BdmtvSplitCartan13.Stage3

open scoped NumberField Pointwise

/-! ## 1. `NumberField K13`, Ring of Integers `𝓞 K13 ≃+* OK13`, and `discr K13 = 13` -/

instance : CharZero K13 where
  cast_injective m n h := by
    have ha : (m : ℚ) = (n : ℚ) := congrArg K13.a h
    exact_mod_cast ha

theorem K13.rat_smul_a (q : ℚ) (x : K13) : (q • x).a = q * x.a := by
  rw [Algebra.smul_def, eq_ratCast]
  simp

theorem K13.rat_smul_b (q : ℚ) (x : K13) : (q • x).b = q * x.b := by
  rw [Algebra.smul_def, eq_ratCast]
  simp

/-- `ℚ`-linear equivalence `K13 ≃ₗ[ℚ] (Fin 2 → ℚ)` given by `a + b · w ↦ ![a, b]`. -/
def K13.equivRatProd : K13 ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![x.a, x.b]
  invFun v := ⟨v 0, v 1⟩
  left_inv x := by apply K13.ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' q x := by
    ext i
    fin_cases i <;> simp [K13.rat_smul_a, K13.rat_smul_b]

instance : FiniteDimensional ℚ K13 :=
  Module.Finite.equiv K13.equivRatProd.symm

instance : NumberField K13 where

theorem finrank_K13 : Module.finrank ℚ K13 = 2 := by
  rw [K13.equivRatProd.finrank_eq, Module.finrank_fin_fun]

/-- Every element of `OK13` is integral over `ℤ` via `X² - (2a + b) X + N(x) = 0`. -/
theorem OK13.isIntegral_int (x : OK13) : IsIntegral ℤ (K13.ofOK x) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * x.a + x.b) * Polynomial.X +
      Polynomial.C (OK13.norm x), ?_, ?_⟩
  · have hdeg1 : (Polynomial.C (2 * x.a + x.b) * Polynomial.X : Polynomial ℤ).degree <
        (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
      calc (Polynomial.C (2 * x.a + x.b) * Polynomial.X : Polynomial ℤ).degree
          ≤ Polynomial.degree (Polynomial.C (2 * x.a + x.b)) + Polynomial.degree Polynomial.X :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ < 2 := by decide
        _ = (Polynomial.X ^ 2 : Polynomial ℤ).degree := by simp
    have hsub : (Polynomial.X ^ 2 - Polynomial.C (2 * x.a + x.b) * Polynomial.X :
        Polynomial ℤ).Monic :=
      (Polynomial.monic_X_pow 2).sub_of_left hdeg1
    have hdeg2 : (Polynomial.C (OK13.norm x) : Polynomial ℤ).degree <
        (Polynomial.X ^ 2 - Polynomial.C (2 * x.a + x.b) * Polynomial.X : Polynomial ℤ).degree := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
      calc (Polynomial.C (OK13.norm x) : Polynomial ℤ).degree
          ≤ 0 := Polynomial.degree_C_le
        _ < 2 := by decide
        _ = (Polynomial.X ^ 2 : Polynomial ℤ).degree := by simp
    exact hsub.add_of_left hdeg2
  · have hok : x ^ 2 - ((2 * x.a + x.b : ℤ) : OK13) * x + (OK13.norm x : OK13) = 0 := by
      apply OK13.ext <;> simp only [sq, OK13.norm, OK13.mk_add_a, OK13.mk_add_b, OK13.sub_a, OK13.sub_b,
        OK13.mul_a, OK13.mul_b, OK13.intCast_a, OK13.intCast_b, OK13.zero_a, OK13.zero_b] <;> ring
    have hmap : K13.ofOK (x ^ 2 - ((2 * x.a + x.b : ℤ) : OK13) * x + (OK13.norm x : OK13)) = 0 := by
      rw [hok, map_zero]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [map_add, map_sub, map_pow, map_mul, map_intCast] at hmap
    simpa only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hmap

instance : IsIntegralClosure OK13 ℤ K13 where
  algebraMap_injective := K13.ofOK_injective
  isIntegral_iff {x} := by
    constructor
    · intro hx
      have hx_ok : IsIntegral OK13 x := by
        rcases hx with ⟨p, hp_monic, hp_eval⟩
        refine ⟨p.map (algebraMap ℤ OK13), hp_monic.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap OK13 K13).comp (algebraMap ℤ OK13) = algebraMap ℤ K13 :=
          Subsingleton.elim _ _
        rw [hcomp]
        exact hp_eval
      exact IsIntegrallyClosed.isIntegral_iff.mp hx_ok
    · rintro ⟨y, rfl⟩
      exact OK13.isIntegral_int y

/-- Canonical `ℤ`-algebra isomorphism `𝓞 K13 ≃ₐ[ℤ] OK13`. -/
noncomputable def ringOfIntegersAlgEquivOK13 : NumberField.RingOfIntegers K13 ≃ₐ[ℤ] OK13 :=
  IsIntegralClosure.equiv ℤ (NumberField.RingOfIntegers K13) K13 OK13

/-- Canonical ring isomorphism `𝓞 K13 ≃+* OK13`. -/
noncomputable def ringOfIntegersEquivOK13 : NumberField.RingOfIntegers K13 ≃+* OK13 :=
  ringOfIntegersAlgEquivOK13.toRingEquiv

theorem OK13.int_smul_a (n : ℤ) (x : OK13) : (n • x).a = n * x.a := by
  rw [zsmul_eq_mul]
  simp

theorem OK13.int_smul_b (n : ℤ) (x : OK13) : (n • x).b = n * x.b := by
  rw [zsmul_eq_mul]
  simp

/-- `ℤ`-linear equivalence `OK13 ≃ₗ[ℤ] (Fin 2 → ℤ)` given by `a + b · w ↦ ![a, b]`. -/
def OK13.equivIntProd : OK13 ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.a, x.b]
  invFun v := ⟨v 0, v 1⟩
  left_inv x := by apply OK13.ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' n x := by
    ext i
    fin_cases i <;> simp

/-- Standard `ℤ`-basis `{1, w}` of `OK13`. -/
noncomputable def OK13.basisInt : Module.Basis (Fin 2) ℤ OK13 :=
  (Pi.basisFun ℤ (Fin 2)).map OK13.equivIntProd.symm

@[simp] theorem OK13.basisInt_zero : OK13.basisInt 0 = 1 := by
  apply OK13.ext <;> simp [OK13.basisInt, OK13.equivIntProd]

@[simp] theorem OK13.basisInt_one : OK13.basisInt 1 = OK13.w := by
  apply OK13.ext <;> simp [OK13.basisInt, OK13.equivIntProd, OK13.w]

@[simp] theorem OK13.basisInt_repr_zero (x : OK13) : OK13.basisInt.repr x 0 = x.a := by
  simp [OK13.basisInt, OK13.equivIntProd]

@[simp] theorem OK13.basisInt_repr_one (x : OK13) : OK13.basisInt.repr x 1 = x.b := by
  simp [OK13.basisInt, OK13.equivIntProd]

theorem OK13.trace_eq (x : OK13) : Algebra.trace ℤ OK13 x = 2 * x.a + x.b := by
  rw [Algebra.trace_eq_matrix_trace OK13.basisInt]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Algebra.leftMulMatrix_apply,
    LinearMap.toMatrix_apply]
  change OK13.basisInt.repr (x * OK13.basisInt 0) 0 +
    OK13.basisInt.repr (x * OK13.basisInt 1) 1 = 2 * x.a + x.b
  simp only [OK13.basisInt_zero, OK13.basisInt_one, OK13.basisInt_repr_zero,
    OK13.basisInt_repr_one, mul_one, OK13.mul_b, OK13.w]
  ring

theorem OK13.discr_basisInt : Algebra.discr ℤ OK13.basisInt = 13 := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, OK13.basisInt_zero,
    OK13.basisInt_one, mul_one, one_mul, OK13.trace_eq]
  simp [OK13.w]

/-- The absolute discriminant of `K13 = ℚ(√13)` equals `13`. -/
theorem discr_K13 : NumberField.discr K13 = 13 := by
  let b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers K13) :=
    OK13.basisInt.map ringOfIntegersAlgEquivOK13.symm.toLinearEquiv
  rw [← NumberField.discr_eq_discr K13 b]
  have heq : Algebra.discr ℤ b = Algebra.discr ℤ OK13.basisInt := by
    have h := Algebra.discr_eq_discr_of_algEquiv OK13.basisInt ringOfIntegersAlgEquivOK13.symm
    exact h.symm
  rw [heq, OK13.discr_basisInt]

/-! ## 2. Residue Field of the Unique Prime Above `13` in `𝓞 K13` -/

/-- Ring homomorphism `OK13 →+* ZMod 13` sending `a + b · w ↦ a + 7 b (mod 13)`. -/
def OK13.modSqrt13 : OK13 →+* ZMod 13 where
  toFun x := (x.a : ZMod 13) + 7 * (x.b : ZMod 13)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [OK13.mk_add_a, OK13.mk_add_b, Int.cast_add]; ring
  map_mul' x y := by
    simp only [OK13.mul_a, OK13.mul_b, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have h49 : (49 : ZMod 13) = 10 := by decide
    linear_combination -((x.b : ZMod 13) * (y.b : ZMod 13)) * h49

theorem OK13.modSqrt13_surjective : Function.Surjective OK13.modSqrt13 := by
  intro z
  refine ⟨⟨(z.val : ℤ), 0⟩, ?_⟩
  simp [OK13.modSqrt13]

theorem OK13.ker_modSqrt13 : RingHom.ker OK13.modSqrt13 = Ideal.span {OK13.sqrt13} := by
  have hsqrt_ne : OK13.sqrt13 ≠ 0 := OK13.prime_sqrt13.ne_zero
  have hprime : (Ideal.span {OK13.sqrt13} : Ideal OK13).IsPrime :=
    (Ideal.span_singleton_prime hsqrt_ne).mpr OK13.prime_sqrt13
  have hne_bot : (Ideal.span {OK13.sqrt13} : Ideal OK13) ≠ ⊥ := by
    simpa using hsqrt_ne
  have hmax : (Ideal.span {OK13.sqrt13} : Ideal OK13).IsMaximal :=
    hprime.isMaximal hne_bot
  have hle : Ideal.span {OK13.sqrt13} ≤ RingHom.ker OK13.modSqrt13 := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change ((-1 : ℤ) : ZMod 13) + 7 * ((2 : ℤ) : ZMod 13) = 0
    decide
  have hne_top : RingHom.ker OK13.modSqrt13 ≠ ⊤ := by
    intro htop
    have h1 : (1 : OK13) ∈ RingHom.ker OK13.modSqrt13 := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact (by decide : (1 : ZMod 13) ≠ 0) h1
  exact (hmax.eq_of_le hne_top hle).symm

/-- `OK13 ⧸ (√13) ≃+* ZMod 13`. -/
noncomputable def OK13.quotSpanSqrt13Equiv :
    (OK13 ⧸ Ideal.span {OK13.sqrt13}) ≃+* ZMod 13 :=
  (Ideal.quotEquivOfEq OK13.ker_modSqrt13.symm).trans
    (RingHom.quotientKerEquivOfSurjective OK13.modSqrt13_surjective)

/-- Any prime ideal of `𝓞 K13` containing `13` has residue field isomorphic to `ZMod 13`. -/
noncomputable def quotPrimeAbove13Equiv
    (q : Ideal (NumberField.RingOfIntegers K13)) [hq : q.IsPrime]
    (h13 : (13 : ℤ) ∈ q.comap (Int.castRingHom (NumberField.RingOfIntegers K13))) :
    ((NumberField.RingOfIntegers K13) ⧸ q) ≃+* ZMod 13 := by
  let e := ringOfIntegersEquivOK13
  let q' : Ideal OK13 := q.map e.toRingHom
  have hq'_prime : q'.IsPrime := Ideal.map_isPrime_of_equiv e
  have h13_q : (13 : NumberField.RingOfIntegers K13) ∈ q := by
    simpa [Ideal.mem_comap] using h13
  have h13_q' : (13 : OK13) ∈ q' := by
    have h := Ideal.mem_map_of_mem e.toRingHom h13_q
    simpa [q', map_ofNat] using h
  have hsqrt_mem : OK13.sqrt13 ∈ q' := by
    have hsq : OK13.sqrt13 * OK13.sqrt13 ∈ q' := by
      have : OK13.sqrt13 * OK13.sqrt13 = (13 : OK13) := by
        simpa [sq] using OK13.sqrt13_sq
      rwa [this]
    rcases hq'_prime.mem_or_mem hsq with h | h <;> exact h
  have hsqrt_ne : OK13.sqrt13 ≠ 0 := OK13.prime_sqrt13.ne_zero
  have hspan_prime : (Ideal.span {OK13.sqrt13} : Ideal OK13).IsPrime :=
    (Ideal.span_singleton_prime hsqrt_ne).mpr OK13.prime_sqrt13
  have hspan_max : (Ideal.span {OK13.sqrt13} : Ideal OK13).IsMaximal :=
    hspan_prime.isMaximal (by simpa using hsqrt_ne)
  have hq'_eq : q' = Ideal.span {OK13.sqrt13} :=
    (hspan_max.eq_of_le hq'_prime.ne_top ((Ideal.span_singleton_le_iff_mem q').mpr hsqrt_mem)).symm
  have hmap : Ideal.span {OK13.sqrt13} = q.map e.toRingHom := hq'_eq.symm
  exact (Ideal.quotientEquiv q (Ideal.span {OK13.sqrt13}) e hmap).trans OK13.quotSpanSqrt13Equiv

theorem card_quotient_prime_above_13
    (q : Ideal (NumberField.RingOfIntegers K13)) [q.IsPrime]
    (h13 : (13 : ℤ) ∈ q.comap (Int.castRingHom (NumberField.RingOfIntegers K13))) :
    Nat.card ((NumberField.RingOfIntegers K13) ⧸ q) = 13 := by
  rw [Nat.card_congr (quotPrimeAbove13Equiv q h13).toEquiv, Nat.card_zmod]

/-! ## 3. Elementary Tame-Inertia Obstruction at `𝔭₁₃` in Degree-7 Galois Extensions -/

private lemma smul_mem_ideal_pow {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]
    {Q : Ideal B} {σ : G} (hfix : σ • Q = Q) :
    ∀ k : ℕ, ∀ x ∈ Q ^ k, σ • x ∈ Q ^ k := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [smul_mul']
      have hb' : σ • b ∈ Q := by
        rw [← hfix]
        exact Ideal.smul_mem_pointwise_smul_iff.mpr hb
      exact Ideal.mul_mem_mul (ih a ha) hb'
    · intro a b ha hb
      rw [smul_add]
      exact Ideal.add_mem _ ha hb

/-- No prime above `13` in `𝓞 K13` can ramify in a Galois degree-7 extension `L / K13`. -/
theorem ramificationIdx_eq_one_above_13
    (L : Type*) [Field L] [Algebra K13 L] [IsGalois K13 L]
    (hdeg : Module.finrank K13 L = 7)
    (q : Ideal (NumberField.RingOfIntegers K13)) [hq : q.IsPrime]
    (Q : Ideal (NumberField.RingOfIntegers L)) [hQ : Q.IsPrime] [hQL : Q.LiesOver q]
    (h13 : (13 : ℤ) ∈ q.comap (Int.castRingHom (NumberField.RingOfIntegers K13))) :
    Q.ramificationIdx (NumberField.RingOfIntegers K13) = 1 := by
  classical
  have : FiniteDimensional K13 L := FiniteDimensional.of_finrank_pos (by omega)
  have : NumberField L := NumberField.of_module_finite K13 L
  let A := NumberField.RingOfIntegers K13
  let B := NumberField.RingOfIntegers L
  let G := L ≃ₐ[K13] L
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℤ A B
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_faithfulSMul.mpr
      (FaithfulSMul.of_field_isFractionRing A B K13 L)
  have : Module.Flat A B := inferInstance
  have : Finite G := IsGaloisGroup.finite G A B
  have : Ring.HasFiniteQuotients A := .of_module_finite ℤ A
  have : Algebra.HasSeparableResidueFieldsAt A B q := inferInstance
  -- Basic non-bot and maximality facts for q and Q
  have h13_q : (13 : A) ∈ q := by simpa [Ideal.mem_comap] using h13
  have hq_ne_bot : q ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at h13_q
    exact (by norm_num : (13 : A) ≠ 0) h13_q
  have : q.IsMaximal := hq.isMaximal hq_ne_bot
  have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hq_ne_bot Q
  have : Q.IsMaximal := hQ.isMaximal hQ_ne_bot
  have h13_Q : (13 : B) ∈ Q := by
    have hmem : (13 : A) ∈ Q.comap (algebraMap A B) := by
      rwa [← Ideal.under_def, ← Ideal.over_def Q q]
    simpa [Ideal.mem_comap, map_ofNat] using hmem
  -- Suppose for contradiction that e = Q.ramificationIdx A ≠ 1
  by_contra he_ne_one
  -- Fundamental identity g * (e * f) = |G| = 7
  have hcardG : Nat.card G = 7 := by
    rw [IsGaloisGroup.card_eq_finrank G K13 L, hdeg]
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q B G
  rw [hcardG, Ideal.ramificationIdxIn_eq_ramificationIdx q Q G,
    Ideal.inertiaDegIn_eq_inertiaDeg q Q G] at hfund
  have he_pos : 0 < Q.ramificationIdx A := Q.ramificationIdx_pos A
  have hf_pos : 0 < Q.inertiaDeg A := Q.inertiaDeg_pos A
  have h7_prime : Nat.Prime 7 := by decide
  have he_dvd : Q.ramificationIdx A ∣ 7 := by
    refine ⟨(q.primesOver B).ncard * Q.inertiaDeg A, ?_⟩
    linarith
  have he_eq : Q.ramificationIdx A = 7 :=
    (h7_prime.eq_one_or_self_of_dvd _ he_dvd).resolve_left he_ne_one
  have hf_eq : Q.inertiaDeg A = 1 := by
    rw [he_eq] at hfund
    have hgf : (q.primesOver B).ncard * Q.inertiaDeg A = 1 := by nlinarith
    exact (mul_eq_one.mp hgf).2
  -- Inertia subgroup has cardinality 7 = |G|, hence Q.inertia G = ⊤
  have hcard_inertia : Nat.card (Q.inertia G) = 7 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := G) q Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx q Q G, he_eq]
  have hinertia_top : Q.inertia G = ⊤ := by
    have hle_card : Nat.card (Q.inertia G) = Nat.card G := by rw [hcard_inertia, hcardG]
    exact Subgroup.eq_top_of_card_eq (Q.inertia G) hle_card
  have htriv_modQ : ∀ σ : G, ∀ x : B, σ • x - x ∈ Q := by
    intro σ x
    have hσ : σ ∈ Q.inertia G := hinertia_top ▸ Subgroup.mem_top σ
    exact hσ x
  have hfixQ : ∀ σ : G, σ • Q = Q := by
    intro σ
    have hσ : σ ∈ MulAction.stabilizer G Q :=
      Ideal.inertia_le_stabilizer Q (hinertia_top ▸ Subgroup.mem_top σ)
    exact hσ
  -- Residue field B ⧸ Q has cardinality 13
  have hcard_BQ : Nat.card (B ⧸ Q) = 13 := by
    have hq_card : q.cardQuot = 13 := by
      rw [Submodule.cardQuot_apply]
      exact card_quotient_prime_above_13 q h13
    have hpow := Ideal.cardQuot_pow_inertiaDeg q Q
    rw [hq_card, hf_eq, pow_one, Submodule.cardQuot_apply] at hpow
    exact hpow.symm
  -- Pick uniformizer π ∈ Q \ Q²
  have hlt_pow : Q ^ 2 < Q ^ 1 := Ideal.pow_succ_lt_pow hQ_ne_bot 1
  obtain ⟨π, hπ_mem1, hπ_not2⟩ := IsConcreteLE.exists_of_lt hlt_pow
  have hπ_mem : π ∈ Q := by simpa using hπ_mem1
  -- For every σ : G, find d_σ : B with σ • π - π * d_σ ∈ Q²
  have hex_d : ∀ σ : G, ∃ d : B, σ • π - π * d ∈ Q ^ 2 := by
    intro σ
    have hσπ : σ • π ∈ Q ^ 1 := by
      rw [pow_one, ← hfixQ σ]
      exact Ideal.smul_mem_pointwise_smul_iff.mpr hπ_mem
    obtain ⟨d, e, he2, hde⟩ :=
      Ideal.exists_mul_add_mem_pow_succ hQ_ne_bot (i := 1) π (σ • π) hπ_mem1 hπ_not2 hσπ
    refine ⟨d, ?_⟩
    have : σ • π - π * d = e := by rw [← hde]; ring
    rwa [this]
  have huniq_d : ∀ σ : G, ∀ d₁ d₂ : B,
      σ • π - π * d₁ ∈ Q ^ 2 → σ • π - π * d₂ ∈ Q ^ 2 → d₁ - d₂ ∈ Q := by
    intro σ d₁ d₂ h1 h2
    have hdiff : π * (d₁ - d₂) ∈ Q ^ 2 := by
      have : π * (d₁ - d₂) = (σ • π - π * d₂) - (σ • π - π * d₁) := by ring
      rw [this]
      exact Ideal.sub_mem _ h2 h1
    exact Ideal.mem_prime_of_mul_mem_pow hQ_ne_bot (i := 1) hπ_not2 hdiff
  -- Define multiplicative homomorphism c : G →* B ⧸ Q
  let dFun : G → B := fun σ => (hex_d σ).choose
  have hdFun : ∀ σ : G, σ • π - π * dFun σ ∈ Q ^ 2 := fun σ => (hex_d σ).choose_spec
  let c : G →* B ⧸ Q := {
    toFun := fun σ => Ideal.Quotient.mk Q (dFun σ)
    map_one' := by
      rw [← map_one (Ideal.Quotient.mk Q), Ideal.Quotient.eq]
      refine huniq_d 1 (dFun 1) 1 (hdFun 1) ?_
      simp
    map_mul' := fun σ τ => by
      rw [← map_mul, Ideal.Quotient.eq]
      refine huniq_d (σ * τ) (dFun (σ * τ)) (dFun σ * dFun τ) (hdFun (σ * τ)) ?_
      have h1 : σ • (τ • π - π * dFun τ) ∈ Q ^ 2 :=
        smul_mem_ideal_pow (hfixQ σ) 2 _ (hdFun τ)
      rw [smul_sub, smul_mul', ← mul_smul] at h1
      have hσπ_mem : σ • π ∈ Q := by
        rw [← hfixQ σ]
        exact Ideal.smul_mem_pointwise_smul_iff.mpr hπ_mem
      have h2 : (σ • π) * (σ • dFun τ - dFun τ) ∈ Q ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul hσπ_mem (htriv_modQ σ (dFun τ))
      have h3 : (σ • π - π * dFun σ) * dFun τ ∈ Q ^ 2 :=
        Ideal.mul_mem_right (dFun τ) _ (hdFun σ)
      have hsum : (σ * τ) • π - π * (dFun σ * dFun τ) =
          ((σ * τ) • π - (σ • π) * (σ • dFun τ)) +
          (σ • π) * (σ • dFun τ - dFun τ) +
          (σ • π - π * dFun σ) * dFun τ := by ring
      rw [hsum]
      exact Ideal.add_mem _ (Ideal.add_mem _ h1 h2) h3
  }
  -- Show c σ = 1 for all σ : G using |G| = 7 and |(B ⧸ Q)ˣ| = 12 (7 * 7 = 4 * 12 + 1)
  let : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (B ⧸ Q) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (B ⧸ Q) := Fintype.ofFinite (B ⧸ Q)
  let : Fintype G := Fintype.ofFinite G
  have hcardG_fin : Fintype.card G = 7 := by
    rw [← Nat.card_eq_fintype_card]; exact hcardG
  have hcard_units : Fintype.card (B ⧸ Q)ˣ = 12 := by
    have h1 : Fintype.card (B ⧸ Q) = 13 := by
      rw [← Nat.card_eq_fintype_card]; exact hcard_BQ
    rw [Fintype.card_units, h1]
  have hpow7 : ∀ σ : G, σ ^ 7 = 1 := fun σ => by
    rw [← hcardG_fin]; exact pow_card_eq_one
  have hc_one : ∀ σ : G, c σ = 1 := by
    intro σ
    let u : (B ⧸ Q)ˣ := c.toHomUnits σ
    have hu7 : u ^ 7 = 1 := by
      rw [← map_pow, hpow7 σ, map_one]
    have hu12 : u ^ 12 = 1 := by
      rw [← hcard_units]; exact pow_card_eq_one
    have hu_eq : u = 1 := by
      calc u = (1 : (B ⧸ Q)ˣ) ^ 4 * u := by simp
        _ = (u ^ 12) ^ 4 * u := by rw [hu12]
        _ = u ^ 49 := by group
        _ = (u ^ 7) ^ 7 := by group
        _ = 1 := by rw [hu7, one_pow]
    exact congrArg Units.val hu_eq
  -- Hence σ • π - π ∈ Q² for all σ : G
  have hstep2 : ∀ σ : G, σ • π - π ∈ Q ^ 2 := by
    intro σ
    have hd1 : dFun σ - 1 ∈ Q := by
      have h := hc_one σ
      change Ideal.Quotient.mk Q (dFun σ) = Ideal.Quotient.mk Q 1 at h
      exact Ideal.Quotient.eq.mp h
    have hmul : π * (dFun σ - 1) ∈ Q ^ 2 := by
      rw [sq]; exact Ideal.mul_mem_mul hπ_mem hd1
    have hsum : σ • π - π = (σ • π - π * dFun σ) + π * (dFun σ - 1) := by ring
    rw [hsum]
    exact Ideal.add_mem _ (hdFun σ) hmul
  -- Auxiliary lemma: for every k ≥ 1 and y ∈ Q^k, σ • y - y ∈ Q^(k+1)
  have hshift : ∀ σ : G, ∀ k : ℕ, 1 ≤ k → ∀ y ∈ Q ^ k, σ • y - y ∈ Q ^ (k + 1) := by
    intro σ k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro y hy
      obtain ⟨d, e, he2, hde⟩ :=
        Ideal.exists_mul_add_mem_pow_succ hQ_ne_bot (i := 1) π y hπ_mem1 hπ_not2 hy
      have he_shift : σ • e - e ∈ Q ^ 2 :=
        Ideal.sub_mem _ (smul_mem_ideal_pow (hfixQ σ) 2 e he2) he2
      have h1 : (σ • π - π) * (σ • d) ∈ Q ^ 2 := Ideal.mul_mem_right _ _ (hstep2 σ)
      have h2 : π * (σ • d - d) ∈ Q ^ 2 := by
        rw [sq]; exact Ideal.mul_mem_mul hπ_mem (htriv_modQ σ d)
      have hident : σ • y - y = (σ • π - π) * (σ • d) + π * (σ • d - d) + (σ • e - e) := by
        rw [← hde, smul_add, smul_mul']; ring
      rw [hident]
      exact Ideal.add_mem _ (Ideal.add_mem _ h1 h2) he_shift
    | succ m hm ih =>
      intro y hy
      rw [pow_succ] at hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha b hb
        have h1 : (σ • a - a) * (σ • b) ∈ Q ^ (m + 1 + 1) := by
          rw [pow_succ]
          have hb' : σ • b ∈ Q := by
            rw [← hfixQ σ]; exact Ideal.smul_mem_pointwise_smul_iff.mpr hb
          exact Ideal.mul_mem_mul (ih a ha) hb'
        have h2 : a * (σ • b - b) ∈ Q ^ (m + 1 + 1) := by
          have hpow : Q ^ (m + 1 + 1) = Q ^ m * Q ^ 2 := by rw [← pow_add]
          rw [hpow]
          have hb1 : b ∈ Q ^ 1 := by simpa using hb
          have hsb : σ • b - b ∈ Q ^ 2 := by
            obtain ⟨d, e, he2, hde⟩ :=
              Ideal.exists_mul_add_mem_pow_succ hQ_ne_bot (i := 1) π b hπ_mem1 hπ_not2 hb1
            have he_shift : σ • e - e ∈ Q ^ 2 :=
              Ideal.sub_mem _ (smul_mem_ideal_pow (hfixQ σ) 2 e he2) he2
            have ha1 : (σ • π - π) * (σ • d) ∈ Q ^ 2 := Ideal.mul_mem_right _ _ (hstep2 σ)
            have ha2 : π * (σ • d - d) ∈ Q ^ 2 := by
              rw [sq]; exact Ideal.mul_mem_mul hπ_mem (htriv_modQ σ d)
            have hident : σ • b - b =
                (σ • π - π) * (σ • d) + π * (σ • d - d) + (σ • e - e) := by
              rw [← hde, smul_add, smul_mul']; ring
            rw [hident]
            exact Ideal.add_mem _ (Ideal.add_mem _ ha1 ha2) he_shift
          exact Ideal.mul_mem_mul ha hsb
        have hident : σ • (a * b) - a * b = (σ • a - a) * (σ • b) + a * (σ • b - b) := by
          rw [smul_mul']; ring
        rw [hident]
        exact Ideal.add_mem _ h1 h2
      · intro x₁ x₂ hx₁ hx₂
        have hident : σ • (x₁ + x₂) - (x₁ + x₂) = (σ • x₁ - x₁) + (σ • x₂ - x₂) := by
          rw [smul_add]; ring
        rw [hident]
        exact Ideal.add_mem _ hx₁ hx₂
  -- Inductive lifting: ∀ k, σ • π - π ∈ Q^k
  have hsmul_nat : ∀ (σ : G) (n : ℕ), σ • (n : B) = (n : B) := fun σ n =>
    map_natCast (MulSemiringAction.toRingAut G B σ) n
  have hall_pow : ∀ σ : G, ∀ k : ℕ, σ • π - π ∈ Q ^ k := by
    intro σ k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases k with _ | k'
      · simpa using htriv_modQ σ π
      · rcases k' with _ | k''
        · exact hstep2 σ
        · let m := k'' + 2
          have hm1 : 1 ≤ m := by omega
          have hδ : σ • π - π ∈ Q ^ m := ih
          have hiter : ∀ n : ℕ, (σ ^ n) • π - π - (n : B) * (σ • π - π) ∈ Q ^ (m + 1) := by
            intro n
            induction n with
            | zero => simp
            | succ r ihr =>
              have h1 : σ • ((σ ^ r) • π - π - (r : B) * (σ • π - π)) ∈ Q ^ (m + 1) :=
                smul_mem_ideal_pow (hfixQ σ) (m + 1) _ ihr
              have h2 : (r : B) * (σ • (σ • π - π) - (σ • π - π)) ∈ Q ^ (m + 1) :=
                Ideal.mul_mem_left _ _ (hshift σ m hm1 _ hδ)
              have hident : (σ ^ (r + 1)) • π - π - ((r + 1 : ℕ) : B) * (σ • π - π) =
                  σ • ((σ ^ r) • π - π - (r : B) * (σ • π - π)) +
                  (r : B) * (σ • (σ • π - π) - (σ • π - π)) := by
                rw [pow_succ', mul_smul, smul_sub, smul_sub, smul_mul', hsmul_nat]
                push_cast
                ring
              rw [hident]
              exact Ideal.add_mem _ h1 h2
          have h7 := hiter 7
          rw [hpow7 σ, one_smul, sub_self, zero_sub, Ideal.neg_mem_iff] at h7
          have h13δ : (13 : B) * (σ • π - π) ∈ Q ^ (m + 1) := by
            rw [pow_succ']
            exact Ideal.mul_mem_mul h13_Q hδ
          have hbez : σ • π - π =
              2 * ((7 : B) * (σ • π - π)) - (13 : B) * (σ • π - π) := by ring
          rw [hbez]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h7) h13δ
  -- By Krull intersection theorem, σ • π = π for all σ : G
  have hfix_π : ∀ σ : G, σ • π = π := by
    intro σ
    have hmem_inf : σ • π - π ∈ ⨅ k : ℕ, Q ^ k :=
      (Submodule.mem_iInf _).mpr (hall_pow σ)
    rw [Ideal.iInf_pow_eq_bot_of_isDomain Q hQ.ne_top, Ideal.mem_bot] at hmem_inf
    exact sub_eq_zero.mp hmem_inf
  -- By Galois invariance, π comes from A = 𝓞 K13
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) π hfix_π
  have ha_mem_q : a ∈ q := by
    have : a ∈ Q.comap (algebraMap A B) := by
      rw [Ideal.mem_comap, ha]
      exact hπ_mem
    rwa [← Ideal.under_def, ← Ideal.over_def Q q] at this
  have hπ_map : π ∈ q.map (algebraMap A B) := by
    rw [← ha]
    exact Ideal.mem_map_of_mem (algebraMap A B) ha_mem_q
  -- But q.map (algebraMap A B) ≤ Q^7 ≤ Q^2, contradicting π ∉ Q^2
  have hram' : Ideal.ramificationIdx' q Q = 7 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx q Q hq_ne_bot, he_eq]
  have hle7 : q.map (algebraMap A B) ≤ Q ^ 7 := by
    rw [← hram']
    exact Ideal.le_pow_ramificationIdx'
  have hle2 : Q ^ 7 ≤ Q ^ 2 := Ideal.pow_le_pow_right (by omega)
  exact hπ_not2 (hle2 (hle7 hπ_map))

/-! ## 4. Tower Discriminant Formula and Main Unramified Descent Contradiction -/

section DifferentAndDiscr

noncomputable local instance {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K] :
    Algebra (FractionRing R) K := FractionRing.liftAlgebra R K

/-- If every nonzero prime of `𝓞 L` has ramification index `1` over `𝓞 K13`,
then `differentIdeal (𝓞 K13) (𝓞 L) = ⊤`. -/
theorem differentIdeal_eq_top_of_ramificationIdx_eq_one
    (L : Type*) [Field L] [NumberField L] [Algebra K13 L]
    (hunram : ∀ (Q : Ideal (NumberField.RingOfIntegers L)) [Q.IsPrime], Q ≠ ⊥ →
      Q.ramificationIdx (NumberField.RingOfIntegers K13) = 1) :
    differentIdeal (NumberField.RingOfIntegers K13) (NumberField.RingOfIntegers L) = ⊤ := by
  let A := NumberField.RingOfIntegers K13
  let B := NumberField.RingOfIntegers L
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℤ A B
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_faithfulSMul.mpr
      (FaithfulSMul.of_field_isFractionRing A B K13 L)
  have : Algebra.EssFiniteType A B := inferInstance
  have : Ring.HasFiniteQuotients A := .of_module_finite ℤ A
  by_contra hne
  obtain ⟨Q, hQmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have : Q.IsMaximal := hQmax
  have : Q.IsPrime := hQmax.isPrime
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    rw [hbot, le_bot_iff] at hle
    exact differentIdeal_ne_bot hle
  have : Algebra.HasSeparableResidueFieldsAt A B (Q.under A) := inferInstance
  have hram : Q.ramificationIdx A = 1 := hunram Q hQ_ne_bot
  have hunr : Algebra.IsUnramifiedAt A Q := (Ideal.ramificationIdx_eq_one_iff).mp hram
  have hnot_dvd : ¬ Q ∣ differentIdeal A B := not_dvd_differentIdeal_iff.mpr hunr
  exact hnot_dvd (Ideal.dvd_iff_le.mpr hle)

/-- If every nonzero prime of `𝓞 L` has ramification index `1` over `𝓞 K13`, then
`|NumberField.discr L| = 13 ^ [L : K13]`. -/
theorem abs_discr_eq_thirteen_pow_of_unramified
    (L : Type*) [Field L] [NumberField L] [Algebra K13 L]
    (hunram : ∀ (Q : Ideal (NumberField.RingOfIntegers L)) [Q.IsPrime], Q ≠ ⊥ →
      Q.ramificationIdx (NumberField.RingOfIntegers K13) = 1) :
    |NumberField.discr L| = (13 : ℤ) ^ Module.finrank K13 L := by
  let A := NumberField.RingOfIntegers K13
  let B := NumberField.RingOfIntegers L
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℤ A B
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_faithfulSMul.mpr
      (FaithfulSMul.of_field_isFractionRing A B K13 L)
  have hdiff : differentIdeal A B = ⊤ :=
    differentIdeal_eq_top_of_ramificationIdx_eq_one L hunram
  have hnat := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    K13 A L B
  rw [hdiff, Ideal.absNorm_top, one_mul, discr_K13] at hnat
  have h13 : (13 : ℤ).natAbs = 13 := rfl
  rw [h13] at hnat
  rw [Int.abs_eq_natAbs, hnat]
  push_cast
  rfl

end DifferentAndDiscr

/-- Core unramified-descent obstruction (minimal typeclass hypotheses):
no Galois degree-7 extension of `K13 = ℚ(√13)` can be unramified away from `13`. -/
theorem no_galois_deg7_ext_K13_unramified_away_13_core
    (L : Type*) [Field L] [Algebra K13 L] [IsGalois K13 L]
    (hdeg : Module.finrank K13 L = 7)
    (hunram : ∀ (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K13))
      (Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)),
      Ideal.LiesOver Q.asIdeal q.asIdeal →
      ¬ ((13 : ℤ) ∈ (q.asIdeal.comap (Int.castRingHom _))) →
      Ideal.ramificationIdx Q.asIdeal (NumberField.RingOfIntegers K13) = 1) :
    False := by
  have : FiniteDimensional K13 L := FiniteDimensional.of_finrank_pos (by omega)
  have : NumberField L := NumberField.of_module_finite K13 L
  have hall_unram : ∀ (Q : Ideal (NumberField.RingOfIntegers L)) [Q.IsPrime], Q ≠ ⊥ →
      Q.ramificationIdx (NumberField.RingOfIntegers K13) = 1 := by
    intro Q hQp hQ_ne_bot
    let q : Ideal (NumberField.RingOfIntegers K13) := Q.under (NumberField.RingOfIntegers K13)
    have : Q.LiesOver q := ⟨rfl⟩
    have : q.IsPrime := Ideal.isPrime_of_liesOver Q q
    have hq_ne_bot : q ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hQ_ne_bot
    by_cases h13 : (13 : ℤ) ∈ q.comap (Int.castRingHom (NumberField.RingOfIntegers K13))
    · exact ramificationIdx_eq_one_above_13 L hdeg q Q h13
    · exact hunram ⟨q, inferInstance, hq_ne_bot⟩ ⟨Q, hQp, hQ_ne_bot⟩ inferInstance h13
  have hdiscr : |NumberField.discr L| = (13 : ℤ) ^ 7 := by
    simpa [hdeg] using abs_discr_eq_thirteen_pow_of_unramified L hall_unram
  have hdeg14 : Module.finrank ℚ L = 14 := by
    rw [← Module.finrank_mul_finrank ℚ K13 L, finrank_K13, hdeg]
  have hmink : (13 : ℤ) ^ 7 < |NumberField.discr L| :=
    minkowski_discr_deg14_int_gt L hdeg14
  omega

/-- **Main Theorem (Ramification-index form)**: No Galois degree-7 extension of `K13 = ℚ(√13)`
is unramified at all finite primes away from `13`. -/
theorem no_galois_deg7_ext_K13_unramified_away_13
    (L : Type*) [Field L] [Algebra ℚ L] [Algebra K13 L] [IsScalarTower ℚ K13 L]
    [IsGalois K13 L] (hdeg : Module.finrank K13 L = 7)
    (hunram : ∀ (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K13))
      (Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)),
      Ideal.LiesOver Q.asIdeal q.asIdeal →
      ¬ ((13 : ℤ) ∈ (q.asIdeal.comap (Int.castRingHom _))) →
      Ideal.ramificationIdx Q.asIdeal (NumberField.RingOfIntegers K13) = 1) :
    False :=
  no_galois_deg7_ext_K13_unramified_away_13_core L hdeg hunram

/-- **Main Theorem (Trivial-inertia-subgroup form)**: No Galois degree-7 extension of
`K13 = ℚ(√13)` has trivial inertia subgroup `Q.asIdeal.inertia (L ≃ₐ[K13] L)` at all
finite primes `Q` not lying over `13`. -/
theorem no_galois_deg7_ext_K13_trivial_inertia_away_13
    (L : Type*) [Field L] [Algebra K13 L] [IsGalois K13 L]
    (hdeg : Module.finrank K13 L = 7)
    (htriv : ∀ (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K13))
      (Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)),
      Ideal.LiesOver Q.asIdeal q.asIdeal →
      ¬ ((13 : ℤ) ∈ (q.asIdeal.comap (Int.castRingHom _))) →
      ∀ σ ∈ Q.asIdeal.inertia (L ≃ₐ[K13] L), σ = 1) :
    False := by
  have : FiniteDimensional K13 L := FiniteDimensional.of_finrank_pos (by omega)
  have : NumberField L := NumberField.of_module_finite K13 L
  let A := NumberField.RingOfIntegers K13
  let B := NumberField.RingOfIntegers L
  let G := L ≃ₐ[K13] L
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℤ A B
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_faithfulSMul.mpr
      (FaithfulSMul.of_field_isFractionRing A B K13 L)
  have : Module.Flat A B := inferInstance
  have : Finite G := IsGaloisGroup.finite G A B
  have : Ring.HasFiniteQuotients A := .of_module_finite ℤ A
  refine no_galois_deg7_ext_K13_unramified_away_13_core L hdeg ?_
  intro q Q hlo h13
  have : q.asIdeal.IsPrime := q.isPrime
  have : Q.asIdeal.IsPrime := Q.isPrime
  have : Q.asIdeal.LiesOver q.asIdeal := hlo
  have : Algebra.HasSeparableResidueFieldsAt A B q.asIdeal := inferInstance
  have hbot : Q.asIdeal.inertia G = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).mpr (htriv q Q hlo h13)
  have hcard : Nat.card (Q.asIdeal.inertia G) = 1 := by
    rw [hbot, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ((Subgroup.mem_bot.mp hx).trans
      (Subgroup.mem_bot.mp hy).symm)⟩, ⟨⟨1, Subgroup.one_mem _⟩⟩⟩
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx q.asIdeal Q.asIdeal G,
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := G) q.asIdeal Q.asIdeal, hcard]

/-- **Main Theorem (`Algebra.IsUnramifiedAt` form)**: No Galois degree-7 extension of
`K13 = ℚ(√13)` is unramified (`Algebra.IsUnramifiedAt`) at all finite primes away from `13`. -/
theorem no_galois_deg7_ext_K13_isUnramifiedAt_away_13
    (L : Type*) [Field L] [Algebra K13 L] [IsGalois K13 L]
    (hdeg : Module.finrank K13 L = 7)
    (hunram : ∀ (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K13))
      (Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)),
      Ideal.LiesOver Q.asIdeal q.asIdeal →
      ¬ ((13 : ℤ) ∈ (q.asIdeal.comap (Int.castRingHom _))) →
      Algebra.IsUnramifiedAt (NumberField.RingOfIntegers K13) Q.asIdeal) :
    False := by
  have : FiniteDimensional K13 L := FiniteDimensional.of_finrank_pos (by omega)
  have : NumberField L := NumberField.of_module_finite K13 L
  have : Module.Finite (NumberField.RingOfIntegers K13) (NumberField.RingOfIntegers L) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Algebra.EssFiniteType (NumberField.RingOfIntegers K13)
      (NumberField.RingOfIntegers L) := inferInstance
  refine no_galois_deg7_ext_K13_unramified_away_13_core L hdeg ?_
  intro q Q hlo h13
  have : Q.asIdeal.IsPrime := Q.isPrime
  have : Algebra.IsUnramifiedAt (NumberField.RingOfIntegers K13) Q.asIdeal :=
    hunram q Q hlo h13
  exact Ideal.ramificationIdx_eq_one Q.asIdeal (NumberField.RingOfIntegers K13)

/-- **Main Theorem (`ValuationSubring.inertiaSubgroup` form)**: No Galois degree-7 extension of
`K13 = ℚ(√13)` has trivial valuation-subring inertia subgroup at all finite primes away from `13`. -/
theorem no_galois_deg7_ext_K13_trivial_valuation_inertia_away_13
    (L : Type*) [Field L] [NumberField L] [Algebra K13 L] [IsGalois K13 L]
    (hdeg : Module.finrank K13 L = 7)
    (htriv : ∀ (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K13))
      (Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)),
      Ideal.LiesOver Q.asIdeal q.asIdeal →
      ¬ ((13 : ℤ) ∈ (q.asIdeal.comap (Int.castRingHom _))) →
      ∀ σ ∈ (Q.valuation L).valuationSubring.inertiaSubgroup K13, (σ : L ≃ₐ[K13] L) = 1) :
    False := by
  refine no_galois_deg7_ext_K13_trivial_inertia_away_13 L hdeg ?_
  intro q Q hlo h13 σ hσ
  let V : ValuationSubring L := (Q.valuation L).valuationSubring
  have hmem_iff : ∀ x : L, x ∈ V ↔
      ∃ (a b : NumberField.RingOfIntegers L), b ∉ Q.asIdeal ∧ (a : L) / (b : L) = x := by
    intro x
    rw [show V = Q.valuationSubringAtPrime L from
      (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring (K := L) Q).symm]
    change x ∈ Localization.subalgebra.ofField L Q.asIdeal.primeCompl
      Q.asIdeal.primeCompl_le_nonZeroDivisors ↔ _
    constructor
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨a, b, hb, by rw [div_eq_mul_inv]⟩
    · rintro ⟨a, b, hb, rfl⟩
      exact ⟨a, b, hb, by rw [div_eq_mul_inv]⟩
  have hsmul_pres : ∀ (τ : L ≃ₐ[K13] L), τ ∈ Q.asIdeal.inertia (L ≃ₐ[K13] L) →
      ∀ x : L, x ∈ V → τ x ∈ V := by
    intro τ hτ x hx
    have hfix : τ • Q.asIdeal = Q.asIdeal := Ideal.inertia_le_stabilizer Q.asIdeal hτ
    obtain ⟨a, b, hb, rfl⟩ := (hmem_iff x).mp hx
    refine (hmem_iff _).mpr ⟨τ • a, τ • b, ?_, ?_⟩
    · intro hmem
      have hmem' : τ • b ∈ τ • Q.asIdeal := hfix.symm ▸ hmem
      exact hb (Ideal.smul_mem_pointwise_smul_iff.mp hmem')
    · rw [map_div₀]
      rfl
  have hdec : σ ∈ V.decompositionSubgroup K13 := by
    change σ • V = V
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hsmul_pres σ hσ y hy
    · intro hx
      refine ⟨σ⁻¹ x, hsmul_pres σ⁻¹ (Subgroup.inv_mem _ hσ) x hx, ?_⟩
      change σ (σ⁻¹ x) = x
      simp
  let σd : V.decompositionSubgroup K13 := ⟨σ, hdec⟩
  have hinert : σd ∈ V.inertiaSubgroup K13 := by
    change MulSemiringAction.toRingAut (V.decompositionSubgroup K13) (IsLocalRing.ResidueField V) σd = 1
    ext r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    change IsLocalRing.residue V (σd • x) = IsLocalRing.residue V x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    rw [Valuation.mem_maximalIdeal_iff]
    obtain ⟨a, b, hb, hx_eq⟩ := (hmem_iff (x : L)).mp x.2
    have hfix : σ • Q.asIdeal = Q.asIdeal := Ideal.inertia_le_stabilizer Q.asIdeal hσ
    have hσb_notMem : σ • b ∉ Q.asIdeal := by
      intro hm
      exact hb (Ideal.smul_mem_pointwise_smul_iff.mp (hfix.symm ▸ hm))
    have hb_ne : (b : L) ≠ 0 := by
      intro h0
      have : b = 0 := NumberField.RingOfIntegers.coe_injective (by simpa using h0)
      exact hb (this ▸ Q.asIdeal.zero_mem)
    have hσb_ne : ((σ • b : NumberField.RingOfIntegers L) : L) ≠ 0 := by
      intro h0
      have : σ • b = 0 := NumberField.RingOfIntegers.coe_injective (by simpa using h0)
      exact hσb_notMem (this ▸ Q.asIdeal.zero_mem)
    let c : NumberField.RingOfIntegers L := (σ • a - a) * b - a * (σ • b - b)
    let d : NumberField.RingOfIntegers L := (σ • b) * b
    have hc_mem : c ∈ Q.asIdeal :=
      Ideal.sub_mem _ (Ideal.mul_mem_right b _ (hσ a)) (Ideal.mul_mem_left _ a (hσ b))
    have hd_notMem : d ∉ Q.asIdeal := Q.asIdeal.primeCompl.mul_mem hσb_notMem hb
    have hsub_val : ((σd • x - x : V) : L) = (c : L) / (d : L) := by
      have h2 : ((σd • x - x : V) : L) = σ (x : L) - (x : L) := rfl
      rw [h2, ← hx_eq, map_div₀]
      have hca : (σ (a : L) : L) = ((σ • a : NumberField.RingOfIntegers L) : L) := rfl
      have hcb : (σ (b : L) : L) = ((σ • b : NumberField.RingOfIntegers L) : L) := rfl
      rw [hca, hcb]
      simp only [c, d, map_sub, map_mul]
      field_simp [hb_ne, hσb_ne]
      ring
    rw [hsub_val, map_div₀]
    have hvc : Q.valuation L (c : L) < 1 :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem Q c).mpr hc_mem
    have hvd : Q.valuation L (d : L) = 1 :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem Q).mpr hd_notMem
    rw [hvd, div_one]
    exact hvc
  exact htriv q Q hlo h13 σd hinert

end BdmtvSplitCartan13.Stage3

end MergedPart1
