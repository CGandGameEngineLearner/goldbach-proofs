import Mathlib
import Conjectures.Bsd.ClosureHwCoverCostRatioP
import Conjectures.Bsd.ClosureHwStripMomentMass

/- Ell main-term comparability for mass, moment and cover: since
`exp (-1/10) * ell <= 1 - exp (-ell) <= ell` for `ell <= 1/10`, the
exact pair factorizations show mass, `moment (-1/2)` and cover are
comparable to their ell-weighted main terms within `exp (1/10)`. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwMomentMassEllMainAux

lemma one_sub_exp_neg_bounds (q : Strip) :
    Real.exp (-1 / 10) * q.ℓ ≤ 1 - Real.exp (-q.ℓ) ∧
      1 - Real.exp (-q.ℓ) ≤ q.ℓ := by
  have hfac := (Conjectures.Bsd.ClosureHwStripMomentMass.1 q).2.2.2.2
  refine ⟨?_, hfac.2⟩
  have hu_pos : (0:ℝ) < Real.exp (-q.ℓ) := Real.exp_pos _
  have hv : 1 + q.ℓ ≤ Real.exp q.ℓ := by
    have h := Real.add_one_le_exp q.ℓ
    linarith only [h]
  have hmul : (1 + q.ℓ) * Real.exp (-q.ℓ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hv hu_pos.le
    have heq : Real.exp q.ℓ * Real.exp (-q.ℓ) = 1 := by
      rw [← Real.exp_add]
      simp
    linarith only [h, heq]
  have hge : q.ℓ * Real.exp (-q.ℓ) ≤ 1 - Real.exp (-q.ℓ) := by
    linarith only [hmul]
  have hexp : Real.exp (-1 / 10) ≤ Real.exp (-q.ℓ) :=
    Real.exp_le_exp.mpr (by linarith only [q.short])
  have h := mul_le_mul_of_nonneg_right hexp q.pos.le
  linarith only [h, hge]

lemma strip_mass_bounds (q : Strip) :
    q.mass = q.m * (1 - Real.exp (-q.ℓ)) ∧
      Real.exp (-1 / 10) * (q.ℓ * q.m) ≤ q.mass ∧
      q.mass ≤ q.ℓ * q.m ∧
      Real.exp (-1 / 10) * q.ℓ ≤ 1 - Real.exp (-q.ℓ) ∧
      1 - Real.exp (-q.ℓ) ≤ q.ℓ := by
  obtain ⟨hlo, hhi⟩ := one_sub_exp_neg_bounds q
  have hmass := (Conjectures.Bsd.ClosureHwStripMomentMass.1 q).1
  refine ⟨hmass, ?_, ?_, hlo, hhi⟩
  · rw [hmass]
    have h := mul_le_mul_of_nonneg_left hlo q.weight.le
    linarith only [h]
  · rw [hmass]
    have h := mul_le_mul_of_nonneg_left hhi q.weight.le
    linarith only [h]

end ClosureHwMomentMassEllMainAux

open ClosureHwMomentMassEllMainAux in
theorem Conjectures.Bsd.ClosureHwMomentMassEllMain : (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip), q.mass = q.m * (1 - Real.exp (-q.ℓ)) ∧ Real.exp (-1 / 10) * (q.ℓ * q.m) ≤ q.mass ∧ q.mass ≤ q.ℓ * q.m ∧ Real.exp (-1 / 10) * q.ℓ ≤ 1 - Real.exp (-q.ℓ) ∧ 1 - Real.exp (-q.ℓ) ≤ q.ℓ) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → L.mass = (1 + Real.exp (-L.ret.gap / 2)) * (∑ i, (L.slot (i, false)).m * (1 - Real.exp (-(L.slot (i, false)).ℓ))) ∧ Real.exp (-1 / 10) * ((1 + Real.exp (-L.ret.gap / 2)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m)) ≤ L.mass ∧ L.mass ≤ (1 + Real.exp (-L.ret.gap / 2)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m) ∧ Real.exp (-1 / 10) * (2 * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m * (L.slot (i, false)).b * Real.exp (-(L.slot (i, false)).x / 2))) ≤ L.moment (-1 / 2) ∧ L.moment (-1 / 2) ≤ 2 * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m * (L.slot (i, false)).b * Real.exp (-(L.slot (i, false)).x / 2)) ∧ Real.exp (-1 / 10) * (2 * (1 + Real.exp (-L.ret.gap)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m * (L.slot (i, false)).b * Real.exp ((L.slot (i, false)).x / 2)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m * (L.slot (i, false)).b * Real.exp (-(L.slot (i, false)).x / 2))) ≤ L.cover ∧ L.cover ≤ 2 * (1 + Real.exp (-L.ret.gap)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m * (L.slot (i, false)).b * Real.exp ((L.slot (i, false)).x / 2)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m * (L.slot (i, false)).b * Real.exp (-(L.slot (i, false)).x / 2)) := by
  refine ⟨fun q => strip_mass_bounds q, ?_⟩
  intro I E _ _ L S hL
  obtain ⟨-, -, hminus, hcover_eq, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverCostRatioP L S hL
  set X : ℝ := ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).m *
    (L.slot (i, false)).b * Real.exp ((L.slot (i, false)).x / 2)
    with hXdef
  set Y : ℝ := ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
    Real.exp (-(L.slot (i, false)).x / 2) *
    (1 - Real.exp (-(L.slot (i, false)).ℓ)) with hYdef
  set Yell : ℝ := ∑ i, (L.slot (i, false)).ℓ *
    (L.slot (i, false)).m * (L.slot (i, false)).b *
    Real.exp (-(L.slot (i, false)).x / 2) with hYelldef
  have hw_nonneg : ∀ i : I, (0:ℝ) ≤
      (L.slot (i, false)).m * (L.slot (i, false)).b *
        Real.exp (-(L.slot (i, false)).x / 2) := by
    intro i
    have hb : (0:ℝ) < (L.slot (i, false)).b :=
      lt_of_lt_of_le zero_lt_one (L.slot (i, false)).bank_one
    exact mul_nonneg (mul_nonneg (L.slot (i, false)).weight.le hb.le)
      (Real.exp_pos _).le
  have hY_lo : Real.exp (-1 / 10) * Yell ≤ Y := by
    rw [hYdef, hYelldef, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hlo, -⟩ := one_sub_exp_neg_bounds (L.slot (i, false))
    have h := mul_le_mul_of_nonneg_left hlo (hw_nonneg i)
    linarith only [h]
  have hY_hi : Y ≤ Yell := by
    rw [hYdef, hYelldef]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨-, hhi⟩ := one_sub_exp_neg_bounds (L.slot (i, false))
    have h := mul_le_mul_of_nonneg_left hhi (hw_nonneg i)
    linarith only [h]
  have hYell_nonneg : (0:ℝ) ≤ Yell := by
    rw [hYelldef]
    refine Finset.sum_nonneg fun i _ => ?_
    have h := mul_nonneg (L.slot (i, false)).pos.le (hw_nonneg i)
    linarith only [h]
  have hX_nonneg : (0:ℝ) ≤ X := by
    rw [hXdef]
    refine Finset.sum_nonneg fun i _ => ?_
    have hb : (0:ℝ) < (L.slot (i, false)).b :=
      lt_of_lt_of_le zero_lt_one (L.slot (i, false)).bank_one
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (L.slot (i, false)).pos.le (L.slot (i, false)).weight.le)
      hb.le) (Real.exp_pos _).le
  have hmass_eq : L.mass = (1 + Real.exp (-L.ret.gap / 2)) *
      (∑ i, (L.slot (i, false)).m *
        (1 - Real.exp (-(L.slot (i, false)).ℓ))) := by
    unfold Layout.mass
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    have hp := hL.pairs i
    have hlow := (Conjectures.Bsd.ClosureHwStripMomentMass.1
      (L.slot (i, false))).1
    have hhigh := (Conjectures.Bsd.ClosureHwStripMomentMass.1
      (L.slot (i, true))).1
    rw [hlow, hhigh, hp.m, hp.ℓ]
    ring
  set M : ℝ := ∑ i, (L.slot (i, false)).m *
    (1 - Real.exp (-(L.slot (i, false)).ℓ)) with hMdef
  set Mell : ℝ := ∑ i, (L.slot (i, false)).ℓ *
    (L.slot (i, false)).m with hMelldef
  have hM_lo : Real.exp (-1 / 10) * Mell ≤ M := by
    rw [hMdef, hMelldef, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hlo, -⟩ := one_sub_exp_neg_bounds (L.slot (i, false))
    have h := mul_le_mul_of_nonneg_left hlo
      (L.slot (i, false)).weight.le
    linarith only [h]
  have hM_hi : M ≤ Mell := by
    rw [hMdef, hMelldef]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨-, hhi⟩ := one_sub_exp_neg_bounds (L.slot (i, false))
    have h := mul_le_mul_of_nonneg_left hhi
      (L.slot (i, false)).weight.le
    linarith only [h]
  have hfac_nonneg : (0:ℝ) ≤ 1 + Real.exp (-L.ret.gap / 2) := by
    have h := Real.exp_pos (-L.ret.gap / 2)
    linarith only [h]
  have hfac2_nonneg : (0:ℝ) ≤ 2 * (1 + Real.exp (-L.ret.gap)) := by
    have h := Real.exp_pos (-L.ret.gap)
    linarith only [h]
  refine ⟨hmass_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmass_eq]
    have h := mul_le_mul_of_nonneg_left hM_lo hfac_nonneg
    linarith only [h]
  · rw [hmass_eq]
    exact mul_le_mul_of_nonneg_left hM_hi hfac_nonneg
  · rw [hminus]
    have h := mul_le_mul_of_nonneg_left hY_lo (by norm_num : (0:ℝ) ≤ 2)
    linarith only [h]
  · rw [hminus]
    exact mul_le_mul_of_nonneg_left hY_hi (by norm_num)
  · rw [hcover_eq]
    have h1 : Real.exp (-1 / 10) * Yell ≤ Y := hY_lo
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg hfac2_nonneg hX_nonneg)
    linarith only [h2]
  · rw [hcover_eq]
    have h2 := mul_le_mul_of_nonneg_left hY_hi
      (mul_nonneg hfac2_nonneg hX_nonneg)
    linarith only [h2]
