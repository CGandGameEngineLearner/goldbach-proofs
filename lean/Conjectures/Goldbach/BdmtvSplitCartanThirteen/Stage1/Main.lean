import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.S10Arithmetic
import Conjectures.PaperProblems.SerreTorsionUniform.S17Fricke
import Conjectures.PaperProblems.SerreTorsionUniform.S09LevelOne
import Conjectures.PaperProblems.SerreTorsionUniform.S08JInvariant
import Conjectures.PaperProblems.SerreTorsionUniform.S16Basic
import Conjectures.PaperProblems.SerreTorsionUniform.S32Isogeny
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.PaperProblems.SerreTorsionUniform.S28TorsionRepresentation
import Conjectures.PaperProblems.SerreTorsionUniform.CMValues
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage1.RationalCerts
import Conjectures.PaperProblems.SerreTorsionUniform.S03Uniformization
import Conjectures.PaperProblems.SerreTorsionUniform.S27Matrix

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 1 (Weight-2 Arithmetic Forms): `GLine w ∈ arithmeticForms 13 2`

For any vector `w : Fin 2 → ZMod 13`, defines the weight-2 arithmetic form
`GLine w Y := ∑ a : (ZMod 13)ˣ, torsionForm (a.1 • w) Y`
which depends only on the projective line `⟨Y *ᵥ w⟩`, is holomorphic at all cusps, and at
`w = ![1, 0], Y = 1` has exact `q`-expansion `13 * 78^2 * E₂^(13)(q)`.
-/

open UpperHalfPlane Matrix Modular Finset LaurentSeries
open ZMod (stdAddChar)
open scoped MatrixGroups Classical

namespace BdmtvSplitCartan13.Stage1

/-- Weight-2 arithmetic form associated to a vector `w : Fin 2 → ZMod 13`. -/
noncomputable def GLine (w : Fin 2 → ZMod 13) : MatMod 13 → QSeriesFunction 13 :=
  fun Y => ∑ a : (ZMod 13)ˣ, torsionForm (a.1 • w) Y

theorem GLine_mem_arithmeticForms (w : Fin 2 → ZMod 13) :
    GLine w ∈ arithmeticForms 13 2 := by
  have hsum : GLine w = ∑ a : (ZMod 13)ˣ, torsionForm (a.1 • w) := by
    ext Y; simp [GLine]
  rw [hsum]
  exact sum_mem fun a _ => torsionForm_mem_arithmeticForms (a.1 • w)

theorem GLine_smul_unit (w : Fin 2 → ZMod 13) (c : (ZMod 13)ˣ) :
    GLine (c.1 • w) = GLine w := by
  funext Y
  unfold GLine
  refine Fintype.sum_equiv (Equiv.mulRight c) _ _ fun a => ?_
  simp [smul_smul]

theorem GLine_apply_mat (w : Fin 2 → ZMod 13) (M : MatMod 13) :
    GLine w M = GLine (M *ᵥ w) 1 := by
  unfold GLine
  refine Finset.sum_congr rfl fun a _ => QSeriesFunction.ext fun τ => ?_
  simp only [torsionForm_apply, Matrix.mulVec_smul, one_mulVec]

theorem GLine_coeff_neg (w : Fin 2 → ZMod 13) (Y : MatMod 13) {n : ℤ} (hn : n < 0) :
    (GLine w Y).series.coeff n = 0 := by
  have hser : (GLine w Y).series = ∑ a : (ZMod 13)ˣ, (torsionForm (a.1 • w) Y).series := by
    simp [GLine, map_sum]
  rw [hser, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp [torsionForm, PowerSeries.coeff_coe, hn, -mulVec_fin_two]

theorem GLine_orderTop_nonneg (w : Fin 2 → ZMod 13) (Y : MatMod 13) :
    ((0 : ℤ) : WithTop ℤ) ≤ (GLine w Y).series.orderTop := by
  rw [le_orderTop_iff]
  intro n hn
  exact GLine_coeff_neg w Y hn

/-- Exact integer `q`-expansion coefficients of `E₂^(13)(q) = (13 E₂(13τ) - E₂(τ)) / 12`. -/
def e2_13Coeff (m : ℕ) : ℤ :=
  if m = 0 then 1 else 2 * ∑ d ∈ m.divisors.filter (fun d => ¬ 13 ∣ d), (d : ℤ)

private lemma card_units_zmod13 : Fintype.card (ZMod 13)ˣ = 12 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (by decide : Nat.Prime 13)]

private lemma sum_units_stdAddChar (c : ZMod 13) :
    ∑ a : (ZMod 13)ˣ, stdAddChar (a.1 * c) = if c = 0 then 12 else -1 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  by_cases hc : c = 0
  · subst hc
    simp only [mul_zero, AddChar.map_zero_eq_one, ite_true, Finset.sum_const, Finset.card_univ,
      card_units_zmod13, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  · rw [ite_eq_right hc]
    have hfull : ∑ x : ZMod 13, stdAddChar (x * c) = 0 := by
      have hbij : Function.Bijective (fun x : ZMod 13 => x * c) :=
        (Equiv.mulRight₀ c hc).bijective
      rw [Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)]
      have h0 := Modular.sum_stdAddChar (N := 13) (1 : ZMod 13)
      simpa using h0
    have hsplit : ∑ x : ZMod 13, stdAddChar (x * c) =
        stdAddChar (0 * c) + ∑ x ∈ Finset.univ.erase (0 : ZMod 13), stdAddChar (x * c) :=
      (Finset.add_sum_erase Finset.univ (fun x : ZMod 13 => stdAddChar (x * c))
        (Finset.mem_univ 0)).symm
    have hzero : stdAddChar ((0 : ZMod 13) * c) = 1 := by simp
    have hunits : ∑ a : (ZMod 13)ˣ, stdAddChar (a.1 * c) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod 13), stdAddChar (x * c) := by
      refine Finset.sum_nbij (fun a : (ZMod 13)ˣ => a.1) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩
      · intro a b _ _ hab; exact Units.ext hab
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hunits]
    linear_combination hfull - hsplit - hzero

private lemma sum_units_stdAddChar_sub_one (c : ZMod 13) :
    ∑ a : (ZMod 13)ˣ, (stdAddChar (a.1 * c) - 1) = if c = 0 then 0 else -13 := by
  rw [Finset.sum_sub_distrib, sum_units_stdAddChar]
  have hcard : (∑ _ : (ZMod 13)ˣ, (1 : ℂ)) = 12 := by
    rw [Finset.sum_const, Finset.card_univ, card_units_zmod13]
    norm_num
  rw [hcard]
  split_ifs <;> norm_num

private lemma sum_bernoulliFun_two_13 :
    ∑ k ∈ Finset.univ.erase (0 : ZMod 13), (bernoulliFun 2 ((k.val : ℝ) / 13) : ℂ) = (-2 : ℂ) / 13 := by
  have hZ : ∑ k ∈ Finset.univ.erase (0 : ZMod 13),
      (6 * (k.val : ℤ) ^ 2 - 6 * 13 * (k.val : ℤ) + 169) = -156 := by decide
  have hC : ∑ k ∈ Finset.univ.erase (0 : ZMod 13),
      ((6 * (k.val : ℂ) ^ 2 - 6 * 13 * (k.val : ℂ) + 169) / 1014) = (-2 : ℂ) / 13 := by
    rw [← Finset.sum_div]
    have hZ' : ∑ k ∈ Finset.univ.erase (0 : ZMod 13),
        (6 * (k.val : ℂ) ^ 2 - 6 * 13 * (k.val : ℂ) + 169) = (-156 : ℂ) := by
      exact_mod_cast hZ
    rw [hZ']; norm_num
  rw [← hC]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bernoulliFun_two]
  push_cast
  ring

theorem torsionForm_series_coeff_nat (v : Fin 2 → ZMod 13) (Y : MatMod 13) (n : ℕ) :
    (torsionForm v Y).series.coeff (n : ℤ) =
      (78 : ℂ) ^ 2 * (eisensteinCoeff (Y *ᵥ v) n - eisensteinCoeff (N := 13) 0 n) := by
  have h1 : (torsionForm v Y).series.coeff (n : ℤ) =
      (6 * (13 : ℕ) : ℂ) ^ 2 * (eisensteinCoeff (Y *ᵥ v) n - eisensteinCoeff (N := 13) 0 n) := by
    simp [torsionForm, PowerSeries.coeff_coe, -mulVec_fin_two]
  rw [h1]; norm_num

private lemma GLine_e1_coeff_zero :
    (GLine ![(1 : ZMod 13), 0] 1).series.coeff 0 = ((13 * 78 ^ 2 : ℤ) : ℂ) := by
  have hser : (GLine ![(1 : ZMod 13), 0] 1).series =
      ∑ a : (ZMod 13)ˣ, (torsionForm (a.1 • ![(1 : ZMod 13), 0]) 1).series := by
    simp [GLine, map_sum]
  rw [hser, HahnSeries.coeff_sum]
  have hterm : ∀ a : (ZMod 13)ˣ, (torsionForm (a.1 • ![(1 : ZMod 13), 0]) 1).series.coeff 0 =
      (78 : ℂ) ^ 2 * (rowSum ((a.1.val : ℂ) / 13) - rowSum ((0 : ZMod 13).val / 13)) := by
    intro a
    have hvec : (1 : MatMod 13) *ᵥ (a.1 • ![(1 : ZMod 13), 0]) = ![a.1, 0] := by
      ext i; fin_cases i <;> simp
    have hc := torsionForm_series_coeff_nat (a.1 • ![(1 : ZMod 13), 0]) 1 0
    rw [Nat.cast_zero, hvec] at hc
    rw [hc]
    simp only [eisensteinCoeff, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Pi.zero_apply]
    norm_num
  simp_rw [hterm, ← Finset.mul_sum]
  have hrow : ∀ a : (ZMod 13)ˣ,
      rowSum ((a.1.val : ℂ) / 13) - rowSum ((0 : ZMod 13).val / 13) =
      ∑ k : ZMod 13, (13 / 2 : ℂ) * (bernoulliFun 2 ((k.val : ℝ) / 13) : ℂ) *
        (stdAddChar (-(a.1 * k)) - 1) := by
    intro a
    have hr1 := rowSum_val_div a.1
    have hr0 := rowSum_val_div (0 : ZMod 13)
    simp only [Nat.cast_ofNat] at hr1 hr0
    rw [hr1, hr0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_sub]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have hinner : ∀ k : ZMod 13,
      ∑ a : (ZMod 13)ˣ, (13 / 2 : ℂ) * (bernoulliFun 2 ((k.val : ℝ) / 13) : ℂ) *
        (stdAddChar (-(a.1 * k)) - 1) =
      (13 / 2 : ℂ) * (bernoulliFun 2 ((k.val : ℝ) / 13) : ℂ) *
        (if k = 0 then 0 else -13) := by
    intro k
    rw [← Finset.mul_sum]
    congr 1
    have hneg : ∑ a : (ZMod 13)ˣ, (stdAddChar (-(a.1 * k)) - 1) =
        ∑ a : (ZMod 13)ˣ, (stdAddChar (a.1 * (-k)) - 1) := by
      refine Finset.sum_congr rfl fun a _ => by ring_nf
    rw [hneg, sum_units_stdAddChar_sub_one (-k)]
    simp [neg_eq_zero]
  simp_rw [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 13))]
  simp only [ite_true, mul_zero, zero_add]
  have hne : ∑ k ∈ Finset.univ.erase (0 : ZMod 13),
      (13 / 2 : ℂ) * (bernoulliFun 2 ((k.val : ℝ) / 13) : ℂ) * (if k = 0 then 0 else -13) =
      (13 / 2 : ℂ) * (-13) * ∑ k ∈ Finset.univ.erase (0 : ZMod 13),
        (bernoulliFun 2 ((k.val : ℝ) / 13) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    rw [if_neg hk0]; ring
  rw [hne, sum_bernoulliFun_two_13]
  push_cast
  ring

private lemma GLine_e1_coeff_pos (n : ℕ) (hn : 0 < n) :
    (GLine ![(1 : ZMod 13), 0] 1).series.coeff (n : ℤ) =
      if 13 ∣ n then ((13 * 78 ^ 2 : ℤ) * e2_13Coeff (n / 13) : ℂ) else 0 := by
  have hser : (GLine ![(1 : ZMod 13), 0] 1).series =
      ∑ a : (ZMod 13)ˣ, (torsionForm (a.1 • ![(1 : ZMod 13), 0]) 1).series := by
    simp [GLine, map_sum]
  rw [hser, HahnSeries.coeff_sum]
  have hn0 : n ≠ 0 := hn.ne'
  have hterm : ∀ a : (ZMod 13)ˣ, (torsionForm (a.1 • ![(1 : ZMod 13), 0]) 1).series.coeff (n : ℤ) =
      (78 : ℂ) ^ 2 * ∑ x ∈ n.divisorsAntidiagonal,
        if (x.1 : ZMod 13) = 0 then
          -(x.2 : ℂ) * ((stdAddChar (a.1 * (x.2 : ZMod 13)) - 1) +
            (stdAddChar ((-a.1) * (x.2 : ZMod 13)) - 1))
        else 0 := by
    intro a
    have hvec : (1 : MatMod 13) *ᵥ (a.1 • ![(1 : ZMod 13), 0]) = ![a.1, 0] := by
      ext i; fin_cases i <;> simp
    have hcoeff := torsionForm_series_coeff_nat (a.1 • ![(1 : ZMod 13), 0]) 1 n
    rw [hvec] at hcoeff
    rw [hcoeff]
    congr 1
    simp only [eisensteinCoeff, hn0, ite_false, twistedSigma, neg_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx1 : (x.1 : ZMod 13) = 0 <;> simp [hx1] <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ n.divisorsAntidiagonal,
      ∑ a : (ZMod 13)ˣ,
        (if (x.1 : ZMod 13) = 0 then
          -(x.2 : ℂ) * ((stdAddChar (a.1 * (x.2 : ZMod 13)) - 1) +
            (stdAddChar ((-a.1) * (x.2 : ZMod 13)) - 1))
        else 0) =
      if (x.1 : ZMod 13) = 0 then
        if (x.2 : ZMod 13) = 0 then 0 else (26 : ℂ) * (x.2 : ℂ)
      else 0 := by
    intro x _
    by_cases hx1 : (x.1 : ZMod 13) = 0
    · simp only [hx1, ite_true, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hpos_s := sum_units_stdAddChar_sub_one (x.2 : ZMod 13)
      have hneg_s : ∑ a : (ZMod 13)ˣ, (stdAddChar ((-a.1) * (x.2 : ZMod 13)) - 1) =
          if (x.2 : ZMod 13) = 0 then 0 else -13 := by
        have h1 : ∑ a : (ZMod 13)ˣ, (stdAddChar ((-a.1) * (x.2 : ZMod 13)) - 1) =
            ∑ a : (ZMod 13)ˣ, (stdAddChar (a.1 * (-(x.2 : ZMod 13))) - 1) :=
          Finset.sum_congr rfl fun a _ => by ring_nf
        rw [h1, sum_units_stdAddChar_sub_one (-(x.2 : ZMod 13))]
        simp [neg_eq_zero]
      rw [hpos_s, hneg_s]
      split_ifs <;> ring
    · simp [hx1]
  rw [Finset.sum_congr rfl hinner]
  by_cases hdvd : 13 ∣ n
  · rw [if_pos hdvd]
    obtain ⟨m, rfl⟩ := hdvd
    have hm : m ≠ 0 := by omega
    rw [Nat.mul_div_right m (by decide : 0 < 13)]
    unfold e2_13Coeff
    rw [if_neg hm]
    have hsum_eq : ∑ x ∈ (13 * m).divisorsAntidiagonal,
        (if (x.1 : ZMod 13) = 0 then
          if (x.2 : ZMod 13) = 0 then (0 : ℂ) else (26 : ℂ) * (x.2 : ℂ)
        else 0) =
        (26 : ℂ) * ∑ d ∈ m.divisors.filter (fun d => ¬ 13 ∣ d), (d : ℂ) := by
      rw [Finset.mul_sum]
      trans ∑ x ∈ (13 * m).divisorsAntidiagonal.filter
          (fun x : ℕ × ℕ => (x.1 : ZMod 13) = 0 ∧ (x.2 : ZMod 13) ≠ 0), (26 : ℂ) * (x.2 : ℂ)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : (x.1 : ZMod 13) = 0
        · by_cases h2 : (x.2 : ZMod 13) = 0 <;> simp [h1, h2]
        · simp [h1]
      · refine Finset.sum_nbij (fun x : ℕ × ℕ => x.2) ?_ ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxmem, hx1, hx2⟩
          rw [Nat.mem_divisorsAntidiagonal] at hxmem
          rw [ZMod.natCast_eq_zero_iff] at hx1
          have hx2' : ¬ 13 ∣ x.2 := fun h => hx2 ((ZMod.natCast_eq_zero_iff x.2 13).mpr h)
          obtain ⟨k, hk⟩ := hx1
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm⟩, hx2'⟩
          refine ⟨k, ?_⟩
          have hmul : 13 * (x.2 * k) = 13 * m := by nlinarith [hxmem.1, hk]
          omega
        · intro x hx y hy hxy
          change x.2 = y.2 at hxy
          rcases Finset.mem_filter.mp hx with ⟨hxmem, _, _⟩
          rcases Finset.mem_filter.mp hy with ⟨hymem, _, _⟩
          rw [Nat.mem_divisorsAntidiagonal] at hxmem hymem
          have hx2pos : 0 < x.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hxmem
          have h1 : x.1 * x.2 = y.1 * x.2 := by rw [hxmem.1, hxy, hymem.1]
          exact Prod.ext (Nat.eq_of_mul_eq_mul_right hx2pos h1) hxy
        · intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hdmem, hd13⟩
          rcases Nat.mem_divisors.mp hdmem with ⟨⟨k, hk⟩, _⟩
          refine ⟨(13 * k, d), ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, by omega⟩, ?_, ?_⟩
          · linarith
          · rw [ZMod.natCast_eq_zero_iff]; exact ⟨k, rfl⟩
          · exact fun h => hd13 ((ZMod.natCast_eq_zero_iff d 13).mp h)
        · intro _ _; rfl
    rw [hsum_eq]
    push_cast
    ring
  · rw [if_neg hdvd]
    have hzero : ∑ x ∈ n.divisorsAntidiagonal,
        (if (x.1 : ZMod 13) = 0 then
          if (x.2 : ZMod 13) = 0 then (0 : ℂ) else (26 : ℂ) * (x.2 : ℂ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx1 : (x.1 : ZMod 13) ≠ 0 := by
        intro h
        rw [ZMod.natCast_eq_zero_iff] at h
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
        exact hdvd (dvd_trans h ⟨x.2, hmul.symm⟩)
      simp [hx1]
    rw [hzero, mul_zero]

/-- Exact `q`-expansion of `GLine ![1, 0] 1` as `substXPow 13` of the integer power series
`13 * 78^2 * E₂^(13)(q)`. -/
theorem GLine_e1_series :
    (GLine ![(1 : ZMod 13), 0] 1).series =
      substXPow 13 (HahnSeries.ofPowerSeries ℤ ℂ
        (.mk fun m : ℕ => ((13 * 78 ^ 2 : ℤ) * e2_13Coeff m : ℂ))) := by
  ext n
  rw [coeff_substXPow_eq_ite]
  by_cases hn : n < 0
  · rw [GLine_coeff_neg ![(1 : ZMod 13), 0] 1 hn]
    split_ifs with h13
    · have hdiv : n / (13 : ℤ) < 0 := Int.ediv_neg_of_neg_of_pos hn (by decide)
      simp [PowerSeries.coeff_coe, hdiv]
    · rfl
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [Nat.cast_zero, GLine_e1_coeff_zero]
      have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
      simp only [dvd_zero, ite_true, Int.zero_ediv, h0, PowerSeries.coeff_coe,
        PowerSeries.coeff_mk, e2_13Coeff, mul_one]
      norm_num
    · rw [GLine_e1_coeff_pos k hk]
      simp only [Int.natCast_dvd_natCast, ← Int.natCast_ediv]
      split_ifs
      · rw [PowerSeries.coeff_coe, PowerSeries.coeff_mk]
        push_cast; rfl
      · rfl

end BdmtvSplitCartan13.Stage1

end MergedPart0

section MergedPart1

/-!
# Stage 1 (Sturm Identity): Weight-28 Algebraic Relation `pHom(E₄, E₆, gForm w) = 0`

Proves the weight-28 homogeneous polynomial identity `pHom (E₄ τ) (E₆ τ) (gForm w 1 τ) = 0`
for every nonzero vector `w : Fin 2 → ZMod 13` and every `τ : ℍ`, purely via the 14-coset
Sturm bound (33 `q`-expansion coefficients verified by `decide +kernel`) and `S08JInvariant`.
Also establishes pairwise distinctness of the 14 `q`-series `gForm (lineVec i) 1` and the
resulting degree-14 factorization of `pHom (E₄ τ) (E₆ τ) X` in `ℂ[X]`.
-/

open UpperHalfPlane Matrix Modular ModularForm Finset LaurentSeries Polynomial
open ZMod (stdAddChar)
open scoped MatrixGroups Classical ArithmeticFunction.sigma

namespace BdmtvSplitCartan13.Stage1

private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-! ## Scaled weight-2 form `gForm` and the 14 projective lines of `ℙ¹(𝔽₁₃)` -/

/-- Rescaled weight-2 form `gForm w Y = (13 * 78^2)⁻¹ • GLine w Y`, normalized so that
`(gForm ![1, 0] 1).series` has integer coefficients `e2_13Coeff m`. -/
noncomputable def gForm (w : Fin 2 → ZMod 13) : MatMod 13 → QSeriesFunction 13 :=
  fun Y => ((13 * 78 ^ 2 : ℂ)⁻¹) • GLine w Y

theorem gForm_mem_forms (w : Fin 2 → ZMod 13) : gForm w ∈ forms 13 (MatMod 13) 2 :=
  (forms 13 (MatMod 13) 2).smul_mem ((13 * 78 ^ 2 : ℂ)⁻¹) (GLine_mem_arithmeticForms w).mem_forms

theorem gForm_smul_unit (w : Fin 2 → ZMod 13) (c : (ZMod 13)ˣ) :
    gForm (c.1 • w) = gForm w := by
  funext Y; simp [gForm, GLine_smul_unit]

theorem gForm_apply_mat (w : Fin 2 → ZMod 13) (M : MatMod 13) :
    gForm w M = gForm (M *ᵥ w) 1 := by
  simp [gForm, GLine_apply_mat]

theorem gForm_orderTop_nonneg (w : Fin 2 → ZMod 13) (Y : MatMod 13) :
    ((0 : ℤ) : WithTop ℤ) ≤ (gForm w Y).series.orderTop := by
  rw [le_orderTop_iff]
  intro n hn
  have h1 : (gForm w Y).series = ((13 * 78 ^ 2 : ℂ)⁻¹) • (GLine w Y).series := by
    simp [gForm]
  rw [h1, HahnSeries.coeff_smul, GLine_coeff_neg w Y hn, smul_zero]

theorem gForm_e1_series :
    (gForm ![(1 : ZMod 13), 0] 1).series =
      substXPow 13 (HahnSeries.ofPowerSeries ℤ ℂ
        (.mk fun m : ℕ => (e2_13Coeff m : ℂ))) := by
  have h1 : (gForm ![(1 : ZMod 13), 0] 1).series =
      ((13 * 78 ^ 2 : ℂ)⁻¹) • (GLine ![(1 : ZMod 13), 0] 1).series := by
    simp [gForm]
  rw [h1, GLine_e1_series]
  ext n
  rw [HahnSeries.coeff_smul, coeff_substXPow_eq_ite, coeff_substXPow_eq_ite]
  split_ifs with h13
  · by_cases hn : n < 0
    · have hdiv : n / 13 < 0 := Int.ediv_neg_of_neg_of_pos hn (by decide)
      simp [PowerSeries.coeff_coe, hdiv]
    · have hnn : (0 : ℤ) ≤ n / ((13 : ℕ) : ℤ) :=
        Int.ediv_nonneg (not_lt.mp hn) (by decide : (0 : ℤ) ≤ ((13 : ℕ) : ℤ))
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
      rw [hk]
      have hk_nn : ¬ ((k : ℤ) < 0) := not_lt.mpr (Int.natCast_nonneg k)
      simp only [PowerSeries.coeff_coe, hk_nn, ↓reduceIte, Int.natAbs_natCast,
        PowerSeries.coeff_mk, smul_eq_mul]
      have hne : ((13 * 78 ^ 2 : ℤ) : ℂ) ≠ 0 := by norm_num
      push_cast
      field_simp [hne]
      norm_num
  · simp

/-- Explicit enumeration of the 14 projective lines of `ℙ¹(𝔽₁₃)`. -/
def lineVec (i : Fin 14) : Fin 2 → ZMod 13 :=
  if i.1 = 0 then ![1, 0] else ![((i.1 - 1 : ℕ) : ZMod 13), 1]

lemma lineVec_zero : lineVec 0 = ![(1 : ZMod 13), 0] := rfl

lemma lineVec_succ (k : Fin 13) : lineVec ⟨k.1 + 1, by omega⟩ = ![(k.1 : ZMod 13), 1] := by
  simp [lineVec]

lemma lineVec_ne_zero (i : Fin 14) : lineVec i ≠ 0 := by
  unfold lineVec
  split_ifs
  · intro h; have := congrFun h 0; simp at this
  · intro h; have := congrFun h 1; simp at this

lemma lineVec_not_smul_of_ne {i j : Fin 14} (hij : i ≠ j) (c : (ZMod 13)ˣ) :
    lineVec i ≠ c.1 • lineVec j := by
  intro heq
  unfold lineVec at heq
  split_ifs at heq with hi hj hj
  · exact hij (Fin.ext (hi.trans hj.symm))
  · have h1 := congrFun heq 1
    simp at h1
    exact c.ne_zero h1.symm
  · have h1 := congrFun heq 1
    simp at h1
  · have h1 := congrFun heq 1
    simp at h1
    have hc : c.1 = 1 := h1.symm
    have h0 := congrFun heq 0
    simp [hc] at h0
    have hlt1 : i.1 - 1 < 13 := by omega
    have hlt2 : j.1 - 1 < 13 := by omega
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact hij (Fin.ext (by omega))

lemma exists_lineVec_smul {w : Fin 2 → ZMod 13} (hw : w ≠ 0) :
    ∃ (i : Fin 14) (c : (ZMod 13)ˣ), w = c.1 • lineVec i := by
  by_cases h1 : w 1 = 0
  · have h0 : w 0 ≠ 0 := by
      intro hz; apply hw; ext k; fin_cases k <;> assumption
    refine ⟨0, Units.mk0 (w 0) h0, ?_⟩
    ext k; fin_cases k <;> simp [lineVec, h1]
  · let c : (ZMod 13)ˣ := Units.mk0 (w 1) h1
    let r : ZMod 13 := w 0 * (c⁻¹).1
    refine ⟨⟨r.val + 1, by have := r.val_lt; omega⟩, c, ?_⟩
    ext k
    fin_cases k
    · simp only [lineVec, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, ZMod.natCast_zmod_val, Pi.smul_apply, smul_eq_mul]
      dsimp [r]
      rw [mul_left_comm, Units.mul_inv, mul_one]
    · simp [lineVec, c]

/-- Explicit `SL(2, ℤ)` representative sending `![1, 0]` to `lineVec i`. -/
def cosetSL (i : Fin 14) : SL(2, ℤ) :=
  if i.1 = 0 then 1
  else ⟨!![(i.1 - 1 : ℤ), -1; 1, 0], by simp [Matrix.det_fin_two]⟩

lemma cosetSL_mulVec_e1 (i : Fin 14) :
    reduce 13 (cosetSL i).1 *ᵥ ![(1 : ZMod 13), 0] = lineVec i := by
  by_cases h0 : i.1 = 0
  · have hcos : (cosetSL i).1 = 1 := by simp [cosetSL, h0]
    have hlv : lineVec i = ![(1 : ZMod 13), 0] := by simp [lineVec, h0]
    rw [hcos, hlv, map_one, one_mulVec]
  · have hcos : (cosetSL i).1 = !![(i.1 - 1 : ℤ), -1; 1, 0] := by simp [cosetSL, h0]
    have hlv : lineVec i = ![((i.1 - 1 : ℕ) : ZMod 13), 1] := by simp [lineVec, h0]
    rw [hcos, hlv]
    have hge : 1 ≤ i.1 := Nat.pos_of_ne_zero h0
    ext k
    fin_cases k
    · simp [reduce, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Nat.cast_sub hge]
    · simp [reduce, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma reduce_mulVec_lineVec_ne_zero (γ : SL(2, ℤ)) (i : Fin 14) :
    reduce 13 γ.1 *ᵥ lineVec i ≠ 0 := by
  rw [← mulVec_zero (reduce 13 γ.1)]
  intro heq
  exact lineVec_ne_zero i (mulVec_injective_of_isUnit (isUnit_reduce 13 γ) heq)

private noncomputable def linePermFun (γ : SL(2, ℤ)) (i : Fin 14) : Fin 14 :=
  (exists_lineVec_smul (reduce_mulVec_lineVec_ne_zero γ i)).choose

private lemma linePermFun_spec (γ : SL(2, ℤ)) (i : Fin 14) :
    ∃ c : (ZMod 13)ˣ, reduce 13 γ.1 *ᵥ lineVec i = c.1 • lineVec (linePermFun γ i) :=
  (exists_lineVec_smul (reduce_mulVec_lineVec_ne_zero γ i)).choose_spec

/-- Every `γ : SL(2, ℤ)` induces a permutation of `Fin 14` on projective lines. -/
noncomputable def linePerm (γ : SL(2, ℤ)) : Equiv.Perm (Fin 14) := by
  have hf_inj : Function.Injective (linePermFun γ) := by
    intro i₁ i₂ hEq
    obtain ⟨c₁, hc₁⟩ := linePermFun_spec γ i₁
    obtain ⟨c₂, hc₂⟩ := linePermFun_spec γ i₂
    rw [hEq] at hc₁
    have hmul : reduce 13 γ.1 *ᵥ lineVec i₁ = reduce 13 γ.1 *ᵥ ((c₁ * c₂⁻¹).1 • lineVec i₂) := by
      rw [Matrix.mulVec_smul, hc₂, smul_smul, Units.val_mul, mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, hc₁]
    have hvec := mulVec_injective_of_isUnit (isUnit_reduce 13 γ) hmul
    by_contra hne
    exact lineVec_not_smul_of_ne hne (c₁ * c₂⁻¹) hvec
  exact Equiv.ofBijective (linePermFun γ) ((Finite.injective_iff_bijective).mp hf_inj)

lemma linePerm_spec (γ : SL(2, ℤ)) (i : Fin 14) :
    ∃ c : (ZMod 13)ˣ, reduce 13 γ.1 *ᵥ lineVec i = c.1 • lineVec (linePerm γ i) :=
  linePermFun_spec γ i

/-! ## Weight-28 polynomial `pHom` and its 33-term `q`-expansion vanishing -/

/-- Exact 22-term weight-28 homogeneous polynomial relating `E₄`, `E₆`, and `E₂^(13)`. -/
def pHom {R : Type*} [CommRing R] (e4 e6 g : R) : R :=
  41067 * e4 ^ 6 * g ^ 2 + 1944 * e4 ^ 5 * e6 * g - 35729811 * e4 ^ 5 * g ^ 4 +
  27 * e4 ^ 4 * e6 ^ 2 + 2689128 * e4 ^ 4 * e6 * g ^ 3 + 136767633015 * e4 ^ 4 * g ^ 6 +
  169676 * e4 ^ 3 * e6 ^ 2 * g ^ 2 + 10960569360 * e4 ^ 3 * e6 * g ^ 5 +
  6511162615022 * e4 ^ 3 * g ^ 8 +
  2592 * e4 ^ 2 * e6 ^ 3 * g + 570134682 * e4 ^ 2 * e6 ^ 2 * g ^ 4 +
  2683628575056 * e4 ^ 2 * e6 * g ^ 7 + 859823413662213 * e4 ^ 2 * g ^ 10 +
  13920192 * e4 * e6 ^ 3 * g ^ 3 + 73966021116 * e4 * e6 ^ 2 * g ^ 6 +
  176374033571736 * e4 * e6 * g ^ 9 + 4403338088148909 * e4 * g ^ 12 +
  140608 * e6 ^ 4 * g ^ 2 + 1390120992 * e6 ^ 3 * g ^ 5 +
  18927399919363 * e6 ^ 2 * g ^ 8 + 2709746515783944 * e6 * g ^ 11 -
  8177627877990831 * g ^ 14

lemma pHom_zero_g {R : Type*} [CommRing R] (e4 e6 : R) :
    pHom e4 e6 0 = 27 * e4 ^ 4 * e6 ^ 2 := by
  unfold pHom; ring

lemma pHom_scale {R : Type*} [CommRing R] (d e4 e6 g : R) :
    pHom (d ^ 4 * e4) (d ^ 6 * e6) (d ^ 2 * g) = d ^ 28 * pHom e4 e6 g := by
  unfold pHom; ring

/-- Integer `q`-expansion coefficients of `E₄` and `E₆`. -/
def e4Coeff (m : ℕ) : ℤ :=
  if m = 0 then 1 else 240 * ∑ d ∈ m.divisors, (d : ℤ) ^ 3

def e6Coeff (m : ℕ) : ℤ :=
  if m = 0 then 1 else -504 * ∑ d ∈ m.divisors, (d : ℤ) ^ 5

/-- Fast list-based truncated power series arithmetic of length 33 over `ℤ`. -/
private def lCoeff (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0

private def lAdd (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b
private def lScale (c : ℤ) (a : List ℤ) : List ℤ := a.map (c * ·)

private def lMul33 (a b : List ℤ) : List ℤ :=
  (List.range 33).map fun k =>
    ((List.range (k + 1)).map fun i => lCoeff a i * lCoeff b (k - i)).sum

private def e4List33 : List ℤ :=
  [1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400, 181680, 272160, 319680, 490560,
   527520, 743040, 846720, 1123440, 1179360, 1635120, 1646400, 2207520, 2311680, 2877120,
   2920320, 3931200, 3780240, 4747680, 4905600, 6026880, 5853600, 7620480, 7150080, 8987760]

private def e6List33 : List ℤ :=
  [1, -504, -16632, -122976, -532728, -1575504, -4058208, -8471232, -17047800, -29883672,
   -51991632, -81170208, -129985632, -187132176, -279550656, -384422976, -545530104, -715608432,
   -986161176, -1247954400, -1665307728, -2066980608, -2678616864, -3243917376, -4159663200,
   -4923450504, -6175361808, -7261732800, -8954092224, -10337619600, -12685958208,
   -14429092608, -17456963832]

private def gList33 : List ℤ :=
  [1, 2, 6, 8, 14, 12, 24, 16, 30, 26, 36, 24, 56, 2, 48, 48, 62, 36, 78, 40, 84, 64, 72, 48,
   120, 62, 6, 80, 112, 60, 144, 64, 126]

private def pHomList33 : List ℤ :=
  let e4_1 := e4List33
  let e4_2 := lMul33 e4_1 e4_1
  let e4_3 := lMul33 e4_2 e4_1
  let e4_4 := lMul33 e4_2 e4_2
  let e4_5 := lMul33 e4_4 e4_1
  let e4_6 := lMul33 e4_3 e4_3
  let e6_1 := e6List33
  let e6_2 := lMul33 e6_1 e6_1
  let e6_3 := lMul33 e6_2 e6_1
  let e6_4 := lMul33 e6_2 e6_2
  let g_1 := gList33
  let g_2 := lMul33 g_1 g_1
  let g_3 := lMul33 g_2 g_1
  let g_4 := lMul33 g_2 g_2
  let g_5 := lMul33 g_4 g_1
  let g_6 := lMul33 g_3 g_3
  let g_7 := lMul33 g_6 g_1
  let g_8 := lMul33 g_4 g_4
  let g_9 := lMul33 g_8 g_1
  let g_10 := lMul33 g_8 g_2
  let g_11 := lMul33 g_10 g_1
  let g_12 := lMul33 g_6 g_6
  let g_14 := lMul33 g_12 g_2
  let t1  := lScale 41067 (lMul33 e4_6 g_2)
  let t2  := lScale 1944 (lMul33 (lMul33 e4_5 e6_1) g_1)
  let t3  := lScale (-35729811) (lMul33 e4_5 g_4)
  let t4  := lScale 27 (lMul33 e4_4 e6_2)
  let t5  := lScale 2689128 (lMul33 (lMul33 e4_4 e6_1) g_3)
  let t6  := lScale 136767633015 (lMul33 e4_4 g_6)
  let t7  := lScale 169676 (lMul33 (lMul33 e4_3 e6_2) g_2)
  let t8  := lScale 10960569360 (lMul33 (lMul33 e4_3 e6_1) g_5)
  let t9  := lScale 6511162615022 (lMul33 e4_3 g_8)
  let t10 := lScale 2592 (lMul33 (lMul33 e4_2 e6_3) g_1)
  let t11 := lScale 570134682 (lMul33 (lMul33 e4_2 e6_2) g_4)
  let t12 := lScale 2683628575056 (lMul33 (lMul33 e4_2 e6_1) g_7)
  let t13 := lScale 859823413662213 (lMul33 e4_2 g_10)
  let t14 := lScale 13920192 (lMul33 (lMul33 e4_1 e6_3) g_3)
  let t15 := lScale 73966021116 (lMul33 (lMul33 e4_1 e6_2) g_6)
  let t16 := lScale 176374033571736 (lMul33 (lMul33 e4_1 e6_1) g_9)
  let t17 := lScale 4403338088148909 (lMul33 e4_1 g_12)
  let t18 := lScale 140608 (lMul33 e6_4 g_2)
  let t19 := lScale 1390120992 (lMul33 e6_3 g_5)
  let t20 := lScale 18927399919363 (lMul33 e6_2 g_8)
  let t21 := lScale 2709746515783944 (lMul33 e6_1 g_11)
  let t22 := lScale (-8177627877990831) g_14
  lAdd (lAdd (lAdd (lAdd (lAdd (lAdd (lAdd (lAdd (lAdd (lAdd
    (lAdd (lAdd (lAdd (lAdd (lAdd (lAdd (lAdd (lAdd (lAdd (lAdd
      (lAdd t1 t2) t3) t4) t5) t6) t7) t8) t9) t10) t11)
    t12) t13) t14) t15) t16) t17) t18) t19) t20) t21) t22

private lemma e4List33_eq : ∀ k : Fin 33, lCoeff e4List33 k.1 = e4Coeff k.1 := by decide +kernel
private lemma e6List33_eq : ∀ k : Fin 33, lCoeff e6List33 k.1 = e6Coeff k.1 := by decide +kernel
private lemma gList33_eq : ∀ k : Fin 33, lCoeff gList33 k.1 = e2_13Coeff k.1 := by decide +kernel

private lemma pHomList33_eq_zero : pHomList33 = List.replicate 33 0 := by decide +kernel

/-- Bridge predicate: a 33-element `List ℤ` matches the first 33 coefficients of a `PowerSeries ℤ`. -/
private def Matches33 (l : List ℤ) (P : PowerSeries ℤ) : Prop :=
  l.length = 33 ∧ ∀ k < 33, lCoeff l k = P.coeff k

private lemma matches33_add {a b : List ℤ} {P Q : PowerSeries ℤ}
    (ha : Matches33 a P) (hb : Matches33 b Q) : Matches33 (lAdd a b) (P + Q) := by
  refine ⟨by simp [lAdd, ha.1, hb.1], fun k hk => ?_⟩
  have hka : k < a.length := ha.1 ▸ hk
  have hkb : k < b.length := hb.1 ▸ hk
  have hkab : k < (List.zipWith (· + ·) a b).length := by simp [ha.1, hb.1, hk]
  simp only [lCoeff, lAdd, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hkab, List.getElem_zipWith, Option.getD_some, map_add]
  have ha' := ha.2 k hk
  have hb' := hb.2 k hk
  simp only [lCoeff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hka, List.getElem?_eq_getElem hkb, Option.getD_some] at ha' hb'
  rw [ha', hb']

private lemma matches33_scale (c : ℤ) {a : List ℤ} {P : PowerSeries ℤ}
    (ha : Matches33 a P) : Matches33 (lScale c a) (PowerSeries.C c * P) := by
  refine ⟨by simp [lScale, ha.1], fun k hk => ?_⟩
  have hka : k < a.length := ha.1 ▸ hk
  have hkc : k < (a.map (c * ·)).length := by simp [ha.1, hk]
  simp only [lCoeff, lScale, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hkc, List.getElem_map, Option.getD_some, PowerSeries.coeff_C_mul]
  have ha' := ha.2 k hk
  simp only [lCoeff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hka, Option.getD_some] at ha'
  rw [ha']

private lemma list_range_map_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma matches33_mul {a b : List ℤ} {P Q : PowerSeries ℤ}
    (ha : Matches33 a P) (hb : Matches33 b Q) : Matches33 (lMul33 a b) (P * Q) := by
  refine ⟨by simp [lMul33], fun k hk => ?_⟩
  have hkm : k < (lMul33 a b).length := by simp [lMul33, hk]
  rw [lCoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm, Option.getD_some]
  simp only [lMul33, List.getElem_map, List.getElem_range]
  rw [list_range_map_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi33 : i < 33 := by omega
  have hki33 : k - i < 33 := by omega
  rw [ha.2 i hi33, hb.2 (k - i) hki33]

private noncomputable def e4PS : PowerSeries ℤ := PowerSeries.mk e4Coeff
private noncomputable def e6PS : PowerSeries ℤ := PowerSeries.mk e6Coeff
private noncomputable def gPS : PowerSeries ℤ := PowerSeries.mk e2_13Coeff

private lemma pHom_ps_coeff_zero (k : ℕ) (hk : k < 33) :
    (pHom e4PS e6PS gPS).coeff k = 0 := by
  have he4_1 : Matches33 e4List33 e4PS :=
    ⟨rfl, fun j hj => by simpa [e4PS] using e4List33_eq ⟨j, hj⟩⟩
  have he6_1 : Matches33 e6List33 e6PS :=
    ⟨rfl, fun j hj => by simpa [e6PS] using e6List33_eq ⟨j, hj⟩⟩
  have hg_1 : Matches33 gList33 gPS :=
    ⟨rfl, fun j hj => by simpa [gPS] using gList33_eq ⟨j, hj⟩⟩
  have he4_2 := matches33_mul he4_1 he4_1
  have he4_3 := matches33_mul he4_2 he4_1
  have he4_4 := matches33_mul he4_2 he4_2
  have he4_5 := matches33_mul he4_4 he4_1
  have he4_6 := matches33_mul he4_3 he4_3
  have he6_2 := matches33_mul he6_1 he6_1
  have he6_3 := matches33_mul he6_2 he6_1
  have he6_4 := matches33_mul he6_2 he6_2
  have hg_2 := matches33_mul hg_1 hg_1
  have hg_3 := matches33_mul hg_2 hg_1
  have hg_4 := matches33_mul hg_2 hg_2
  have hg_5 := matches33_mul hg_4 hg_1
  have hg_6 := matches33_mul hg_3 hg_3
  have hg_7 := matches33_mul hg_6 hg_1
  have hg_8 := matches33_mul hg_4 hg_4
  have hg_9 := matches33_mul hg_8 hg_1
  have hg_10 := matches33_mul hg_8 hg_2
  have hg_11 := matches33_mul hg_10 hg_1
  have hg_12 := matches33_mul hg_6 hg_6
  have hg_14 := matches33_mul hg_12 hg_2
  have ht1  := matches33_scale 41067 (matches33_mul he4_6 hg_2)
  have ht2  := matches33_scale 1944 (matches33_mul (matches33_mul he4_5 he6_1) hg_1)
  have ht3  := matches33_scale (-35729811) (matches33_mul he4_5 hg_4)
  have ht4  := matches33_scale 27 (matches33_mul he4_4 he6_2)
  have ht5  := matches33_scale 2689128 (matches33_mul (matches33_mul he4_4 he6_1) hg_3)
  have ht6  := matches33_scale 136767633015 (matches33_mul he4_4 hg_6)
  have ht7  := matches33_scale 169676 (matches33_mul (matches33_mul he4_3 he6_2) hg_2)
  have ht8  := matches33_scale 10960569360 (matches33_mul (matches33_mul he4_3 he6_1) hg_5)
  have ht9  := matches33_scale 6511162615022 (matches33_mul he4_3 hg_8)
  have ht10 := matches33_scale 2592 (matches33_mul (matches33_mul he4_2 he6_3) hg_1)
  have ht11 := matches33_scale 570134682 (matches33_mul (matches33_mul he4_2 he6_2) hg_4)
  have ht12 := matches33_scale 2683628575056 (matches33_mul (matches33_mul he4_2 he6_1) hg_7)
  have ht13 := matches33_scale 859823413662213 (matches33_mul he4_2 hg_10)
  have ht14 := matches33_scale 13920192 (matches33_mul (matches33_mul he4_1 he6_3) hg_3)
  have ht15 := matches33_scale 73966021116 (matches33_mul (matches33_mul he4_1 he6_2) hg_6)
  have ht16 := matches33_scale 176374033571736 (matches33_mul (matches33_mul he4_1 he6_1) hg_9)
  have ht17 := matches33_scale 4403338088148909 (matches33_mul he4_1 hg_12)
  have ht18 := matches33_scale 140608 (matches33_mul he6_4 hg_2)
  have ht19 := matches33_scale 1390120992 (matches33_mul he6_3 hg_5)
  have ht20 := matches33_scale 18927399919363 (matches33_mul he6_2 hg_8)
  have ht21 := matches33_scale 2709746515783944 (matches33_mul he6_1 hg_11)
  have ht22 := matches33_scale (-8177627877990831) hg_14
  have hall := matches33_add (matches33_add (matches33_add (matches33_add (matches33_add
    (matches33_add (matches33_add (matches33_add (matches33_add (matches33_add
    (matches33_add (matches33_add (matches33_add (matches33_add (matches33_add
    (matches33_add (matches33_add (matches33_add (matches33_add (matches33_add
    (matches33_add ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9) ht10) ht11)
    ht12) ht13) ht14) ht15) ht16) ht17) ht18) ht19) ht20) ht21) ht22
  have hps : pHom e4PS e6PS gPS =
      (((((((((((((((((((((PowerSeries.C 41067 * ((e4PS * e4PS * e4PS) * (e4PS * e4PS * e4PS) * (gPS * gPS)) +
        PowerSeries.C 1944 * (((e4PS * e4PS) * (e4PS * e4PS) * e4PS * e6PS) * gPS)) +
        PowerSeries.C (-35729811) * ((e4PS * e4PS) * (e4PS * e4PS) * e4PS * ((gPS * gPS) * (gPS * gPS)))) +
        PowerSeries.C 27 * ((e4PS * e4PS) * (e4PS * e4PS) * (e6PS * e6PS))) +
        PowerSeries.C 2689128 * (((e4PS * e4PS) * (e4PS * e4PS) * e6PS) * ((gPS * gPS) * gPS))) +
        PowerSeries.C 136767633015 * ((e4PS * e4PS) * (e4PS * e4PS) * (((gPS * gPS) * gPS) * ((gPS * gPS) * gPS)))) +
        PowerSeries.C 169676 * (((e4PS * e4PS * e4PS) * (e6PS * e6PS)) * (gPS * gPS))) +
        PowerSeries.C 10960569360 * (((e4PS * e4PS * e4PS) * e6PS) * (((gPS * gPS) * (gPS * gPS)) * gPS))) +
        PowerSeries.C 6511162615022 * ((e4PS * e4PS * e4PS) * (((gPS * gPS) * (gPS * gPS)) * ((gPS * gPS) * (gPS * gPS))))) +
        PowerSeries.C 2592 * (((e4PS * e4PS) * (e6PS * e6PS * e6PS)) * gPS)) +
        PowerSeries.C 570134682 * (((e4PS * e4PS) * (e6PS * e6PS)) * ((gPS * gPS) * (gPS * gPS)))) +
        PowerSeries.C 2683628575056 * (((e4PS * e4PS) * e6PS) * ((((gPS * gPS) * gPS) * ((gPS * gPS) * gPS)) * gPS))) +
        PowerSeries.C 859823413662213 * ((e4PS * e4PS) * ((((gPS * gPS) * (gPS * gPS)) * ((gPS * gPS) * (gPS * gPS))) * (gPS * gPS)))) +
        PowerSeries.C 13920192 * ((e4PS * (e6PS * e6PS * e6PS)) * ((gPS * gPS) * gPS))) +
        PowerSeries.C 73966021116 * ((e4PS * (e6PS * e6PS)) * (((gPS * gPS) * gPS) * ((gPS * gPS) * gPS)))) +
        PowerSeries.C 176374033571736 * ((e4PS * e6PS) * ((((gPS * gPS) * (gPS * gPS)) * ((gPS * gPS) * (gPS * gPS))) * gPS))) +
        PowerSeries.C 4403338088148909 * (e4PS * ((((gPS * gPS) * gPS) * ((gPS * gPS) * gPS)) * (((gPS * gPS) * gPS) * ((gPS * gPS) * gPS))))) +
        PowerSeries.C 140608 * (((e6PS * e6PS) * (e6PS * e6PS)) * (gPS * gPS))) +
        PowerSeries.C 1390120992 * ((e6PS * e6PS * e6PS) * (((gPS * gPS) * (gPS * gPS)) * gPS))) +
        PowerSeries.C 18927399919363 * ((e6PS * e6PS) * (((gPS * gPS) * (gPS * gPS)) * ((gPS * gPS) * (gPS * gPS))))) +
        PowerSeries.C 2709746515783944 * (e6PS * (((((gPS * gPS) * (gPS * gPS)) * ((gPS * gPS) * (gPS * gPS))) * (gPS * gPS)) * gPS))) +
        PowerSeries.C (-8177627877990831) * (((((gPS * gPS) * gPS) * ((gPS * gPS) * gPS)) * (((gPS * gPS) * gPS) * ((gPS * gPS) * gPS))) * (gPS * gPS))) := by
    unfold pHom
    simp only [map_neg, map_ofNat]
    ring
  rw [hps, ← hall.2 k hk]
  change lCoeff pHomList33 k = 0
  rw [pHomList33_eq_zero, lCoeff, List.getD_eq_getElem?_getD]
  have hk' : k < (List.replicate 33 (0 : ℤ)).length := by simp [hk]
  rw [List.getElem?_eq_getElem hk', Option.getD_some, List.getElem_replicate]

/-! ## Connecting `e4Q`, `e6Q`, `gForm` to `e4PS`, `e6PS`, `gPS` and Sturm vanishing -/

private noncomputable def e4Q : QSeriesFunction 13 := levelOneMonomial 13 1 0 0
private noncomputable def e6Q : QSeriesFunction 13 := levelOneMonomial 13 0 1 0
private noncomputable def deltaInv7Q : QSeriesFunction 13 := levelOneMonomial 13 0 0 (-7)

private lemma e4Q_series :
    e4Q.series = substXPow 13 (HahnSeries.ofPowerSeries ℤ ℂ (e4PS.map (Int.castRingHom ℂ))) := by
  have h1 : e4Q.series = substXPow 13 (HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 E₄)) := by
    simp [e4Q, levelOneMonomial]
  rw [h1]
  congr 2
  ext m
  rw [qExpansion_E₄_coeff, PowerSeries.coeff_map, e4PS, PowerSeries.coeff_mk, e4Coeff]
  split_ifs with hm
  · simp
  · simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast, ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]

private lemma e6Q_series :
    e6Q.series = substXPow 13 (HahnSeries.ofPowerSeries ℤ ℂ (e6PS.map (Int.castRingHom ℂ))) := by
  have h1 : e6Q.series = substXPow 13 (HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 E₆)) := by
    simp [e6Q, levelOneMonomial]
  rw [h1]
  congr 2
  ext m
  rw [qExpansion_E₆_coeff, PowerSeries.coeff_map, e6PS, PowerSeries.coeff_mk, e6Coeff]
  split_ifs with hm
  · simp
  · simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_sum,
      Int.cast_pow, Int.cast_natCast, ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]

private lemma gForm_e1_series_map :
    (gForm ![(1 : ZMod 13), 0] 1).series =
      substXPow 13 (HahnSeries.ofPowerSeries ℤ ℂ (gPS.map (Int.castRingHom ℂ))) := by
  rw [gForm_e1_series]
  congr 2

private lemma pHom_e1_orderTop :
    ((429 : ℤ) : WithTop ℤ) ≤ (pHom e4Q e6Q (gForm (lineVec 0) 1)).series.orderTop := by
  let φ : PowerSeries ℤ →+* ℂ⸨X⸩ :=
    (substXPow 13).toRingHom.comp
      ((HahnSeries.ofPowerSeries ℤ ℂ).comp (PowerSeries.map (Int.castRingHom ℂ)))
  have hser : (pHom e4Q e6Q (gForm (lineVec 0) 1)).series = φ (pHom e4PS e6PS gPS) := by
    have he4 : e4Q.series = φ e4PS := e4Q_series
    have he6 : e6Q.series = φ e6PS := e6Q_series
    have hg : (gForm (lineVec 0) 1).series = φ gPS := gForm_e1_series_map
    unfold pHom
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, he4, he6, hg]
  rw [hser, le_orderTop_iff]
  intro n hn
  change (substXPow 13 (HahnSeries.ofPowerSeries ℤ ℂ
    ((pHom e4PS e6PS gPS).map (Int.castRingHom ℂ)))).coeff n = 0
  rw [coeff_substXPow_eq_ite]
  split_ifs with h13
  · by_cases hneg : n < 0
    · have hdiv : n / ((13 : ℕ) : ℤ) < 0 := Int.ediv_neg_of_neg_of_pos hneg (by decide)
      have hdiv_norm : n / 13 < 0 := hdiv
      simp [PowerSeries.coeff_coe, hdiv_norm]
    · have hnn : (0 : ℤ) ≤ n / ((13 : ℕ) : ℤ) :=
        Int.ediv_nonneg (not_lt.mp hneg) (by decide : (0 : ℤ) ≤ ((13 : ℕ) : ℤ))
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
      have hk33 : k < 33 := by omega
      rw [hk]
      simp [PowerSeries.coeff_coe, pHom_ps_coeff_zero k hk33]
  · rfl

private lemma orderTop_pow_eq (a : ℂ⸨X⸩) (k : ℕ) : (a ^ k).orderTop = k • a.orderTop := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

private lemma orderTop_nonneg_add {a b : ℂ⸨X⸩}
    (ha : ((0 : ℤ) : WithTop ℤ) ≤ a.orderTop) (hb : ((0 : ℤ) : WithTop ℤ) ≤ b.orderTop) :
    ((0 : ℤ) : WithTop ℤ) ≤ (a + b).orderTop :=
  le_trans (le_min ha hb) HahnSeries.min_orderTop_le_orderTop_add

private lemma orderTop_nonneg_sub {a b : ℂ⸨X⸩}
    (ha : ((0 : ℤ) : WithTop ℤ) ≤ a.orderTop) (hb : ((0 : ℤ) : WithTop ℤ) ≤ b.orderTop) :
    ((0 : ℤ) : WithTop ℤ) ≤ (a - b).orderTop := by
  rw [sub_eq_add_neg]
  exact orderTop_nonneg_add ha (by rwa [HahnSeries.orderTop_neg])

private lemma orderTop_nonneg_mul {a b : ℂ⸨X⸩}
    (ha : ((0 : ℤ) : WithTop ℤ) ≤ a.orderTop) (hb : ((0 : ℤ) : WithTop ℤ) ≤ b.orderTop) :
    ((0 : ℤ) : WithTop ℤ) ≤ (a * b).orderTop := by
  rw [HahnSeries.orderTop_mul]
  exact add_nonneg ha hb

private lemma orderTop_nonneg_pow {a : ℂ⸨X⸩} (ha : ((0 : ℤ) : WithTop ℤ) ≤ a.orderTop) (k : ℕ) :
    ((0 : ℤ) : WithTop ℤ) ≤ (a ^ k).orderTop := by
  rw [orderTop_pow_eq]
  exact nsmul_nonneg ha k

private lemma orderTop_nonneg_natCast (n : ℕ) :
    ((0 : ℤ) : WithTop ℤ) ≤ (n : ℂ⸨X⸩).orderTop := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact orderTop_nonneg_add ih (by simp)

private lemma pHom_orderTop_nonneg (w : Fin 2 → ZMod 13) :
    ((0 : ℤ) : WithTop ℤ) ≤ (pHom e4Q e6Q (gForm w 1)).series.orderTop := by
  have he4 : ((0 : ℤ) : WithTop ℤ) ≤ e4Q.series.orderTop := by
    have h := (startsWith_levelOneMonomial 13 1 0 0).le
    simpa [e4Q] using h
  have he6 : ((0 : ℤ) : WithTop ℤ) ≤ e6Q.series.orderTop := by
    have h := (startsWith_levelOneMonomial 13 0 1 0).le
    simpa [e6Q] using h
  have hg : ((0 : ℤ) : WithTop ℤ) ≤ (gForm w 1).series.orderTop := gForm_orderTop_nonneg w 1
  have hofNat : ∀ (n : ℕ) [n.AtLeastTwo],
      ((0 : ℤ) : WithTop ℤ) ≤ (OfNat.ofNat n : ℂ⸨X⸩).orderTop := fun n _ => by
    rw [← Nat.cast_ofNat (R := ℂ⸨X⸩) (n := n)]
    exact orderTop_nonneg_natCast n
  have hm : ∀ (n : ℕ) [n.AtLeastTwo] (s : ℂ⸨X⸩),
      ((0 : ℤ) : WithTop ℤ) ≤ s.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ (OfNat.ofNat n * s).orderTop := fun n _ s hs =>
    orderTop_nonneg_mul (hofNat n) hs
  unfold pHom
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  refine orderTop_nonneg_sub ?_ (hm _ _ (orderTop_nonneg_pow hg 14))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (hm _ _ he6) (orderTop_nonneg_pow hg 11))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he6 2)) (orderTop_nonneg_pow hg 8))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he6 3)) (orderTop_nonneg_pow hg 5))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he6 4)) (orderTop_nonneg_pow hg 2))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (hm _ _ he4) (orderTop_nonneg_pow hg 12))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (orderTop_nonneg_mul (hm _ _ he4) he6) (orderTop_nonneg_pow hg 9))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (orderTop_nonneg_mul (hm _ _ he4) (orderTop_nonneg_pow he6 2)) (orderTop_nonneg_pow hg 6))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (orderTop_nonneg_mul (hm _ _ he4) (orderTop_nonneg_pow he6 3)) (orderTop_nonneg_pow hg 3))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 2)) (orderTop_nonneg_pow hg 10))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 2)) he6) (orderTop_nonneg_pow hg 7))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 2)) (orderTop_nonneg_pow he6 2)) (orderTop_nonneg_pow hg 4))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 2)) (orderTop_nonneg_pow he6 3)) hg)
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 3)) (orderTop_nonneg_pow hg 8))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 3)) he6) (orderTop_nonneg_pow hg 5))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 3)) (orderTop_nonneg_pow he6 2)) (orderTop_nonneg_pow hg 2))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 4)) (orderTop_nonneg_pow hg 6))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 4)) he6) (orderTop_nonneg_pow hg 3))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 4)) (orderTop_nonneg_pow he6 2))
  refine orderTop_nonneg_sub ?_ (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 5)) (orderTop_nonneg_pow hg 4))
  refine orderTop_nonneg_add ?_ (orderTop_nonneg_mul (orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 5)) he6) hg)
  exact orderTop_nonneg_mul (hm _ _ (orderTop_nonneg_pow he4 6)) (orderTop_nonneg_pow hg 2)

/-- Ring homomorphism evaluating a `QSeriesFunction 13` at `τ : ℍ`. -/
private noncomputable def evalQ (τ : ℍ) : QSeriesFunction 13 →+* ℂ where
  toFun f := f τ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma evalQ_apply (τ : ℍ) (f : QSeriesFunction 13) : evalQ τ f = f τ := rfl

private lemma evalQ_pHom (a b c : QSeriesFunction 13) (τ : ℍ) :
    pHom a b c τ = pHom (a τ) (b τ) (c τ) := by
  change evalQ τ (pHom a b c) = pHom (evalQ τ a) (evalQ τ b) (evalQ τ c)
  unfold pHom
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma pHom_smul_law (w : Fin 2 → ZMod 13) (γ : SL(2, ℤ)) (τ : ℍ) :
    pHom e4Q e6Q (gForm (reduce 13 γ.1 *ᵥ w) 1) (γ • τ) =
      denom γ τ ^ (28 : ℤ) * pHom e4Q e6Q (gForm w 1) τ := by
  have he4 : e4Q (γ • τ) = denom γ τ ^ 4 * e4Q τ := by
    have h := levelOneMonomial_mem_forms (N := 13) (ι := MatMod 13) 1 0 0 γ 1 τ
    simpa [e4Q] using h
  have he6 : e6Q (γ • τ) = denom γ τ ^ 6 * e6Q τ := by
    have h := levelOneMonomial_mem_forms (N := 13) (ι := MatMod 13) 0 1 0 γ 1 τ
    simpa [e6Q] using h
  have hg : gForm (reduce 13 γ.1 *ᵥ w) 1 (γ • τ) = denom γ τ ^ 2 * gForm w 1 τ := by
    have h1 := apply_smul_of_mem_forms (gForm_mem_forms w) γ 1 τ
    rw [mul_one, gForm_apply_mat] at h1
    simpa using h1
  rw [evalQ_pHom, evalQ_pHom, he4, he6, hg, zpow_ofNat]
  exact pHom_scale (denom γ τ) (e4Q τ) (e6Q τ) (gForm w 1 τ)

/-- Weight-0 meromorphic cusp function `hForm i = (pHom(E₄, E₆, gForm (lineVec i) 1))^3 / Δ^7`. -/
private noncomputable def hForm (i : Fin 14) : QSeriesFunction 13 :=
  pHom e4Q e6Q (gForm (lineVec i) 1) ^ 3 * deltaInv7Q

private lemma hForm_eval (i : Fin 14) (τ : ℍ) :
    hForm i τ = pHom e4Q e6Q (gForm (lineVec i) 1) τ ^ 3 * deltaInv7Q τ := by
  have h1 := map_mul (evalQ τ) (pHom e4Q e6Q (gForm (lineVec i) 1) ^ 3) deltaInv7Q
  have h2 := map_pow (evalQ τ) (pHom e4Q e6Q (gForm (lineVec i) 1)) 3
  rw [h2] at h1
  exact h1

private lemma hForm_smul (γ : SL(2, ℤ)) (i : Fin 14) (τ : ℍ) :
    hForm (linePerm γ i) (γ • τ) = hForm i τ := by
  obtain ⟨c, hc⟩ := linePerm_spec γ i
  have hg_eq : gForm (lineVec (linePerm γ i)) 1 = gForm (reduce 13 γ.1 *ᵥ lineVec i) 1 := by
    rw [hc, gForm_smul_unit]
  have hΔ : deltaInv7Q (γ • τ) = denom γ τ ^ (-84 : ℤ) * deltaInv7Q τ := by
    have h := levelOneMonomial_mem_forms (N := 13) (ι := MatMod 13) 0 0 (-7) γ 1 τ
    simpa [deltaInv7Q] using h
  rw [hForm_eval, hForm_eval, hg_eq, pHom_smul_law, hΔ]
  have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hpow : (denom γ τ ^ (28 : ℤ)) ^ (3 : ℕ) = denom γ τ ^ (84 : ℤ) := by
    rw [show (28 : ℤ) = ((28 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul, ← zpow_natCast]; rfl
  rw [mul_pow, hpow]
  have hmul : denom γ τ ^ (84 : ℤ) * denom γ τ ^ (-84 : ℤ) = 1 := by
    rw [← zpow_add₀ hd]; norm_num
  calc (denom γ τ ^ (84 : ℤ) * pHom e4Q e6Q (gForm (lineVec i) 1) τ ^ 3) *
        (denom γ τ ^ (-84 : ℤ) * deltaInv7Q τ)
      = (denom γ τ ^ (84 : ℤ) * denom γ τ ^ (-84 : ℤ)) *
        (pHom e4Q e6Q (gForm (lineVec i) 1) τ ^ 3 * deltaInv7Q τ) := by ring
    _ = pHom e4Q e6Q (gForm (lineVec i) 1) τ ^ 3 * deltaInv7Q τ := by rw [hmul, one_mul]

private lemma hForm_zero_orderTop :
    ((1196 : ℤ) : WithTop ℤ) ≤ (hForm 0).series.orderTop := by
  have h1 : ((429 : ℤ) : WithTop ℤ) ≤ (pHom e4Q e6Q (gForm (lineVec 0) 1)).series.orderTop :=
    pHom_e1_orderTop
  have hΔ_ord : ((-91 : ℤ) : WithTop ℤ) ≤ deltaInv7Q.series.orderTop := by
    have h := (startsWith_levelOneMonomial 13 0 0 (-7)).le
    simpa [deltaInv7Q] using h
  generalize hp : pHom e4Q e6Q (gForm (lineVec 0) 1) = P at h1 ⊢
  have h0_eq : (hForm 0).series = P.series ^ 3 * deltaInv7Q.series := by
    rw [hForm, hp, map_mul, map_pow]
  rw [h0_eq, HahnSeries.orderTop_mul, orderTop_pow_eq]
  have h3 : ((1287 : ℤ) : WithTop ℤ) ≤ 3 • P.series.orderTop := by
    have hns := nsmul_le_nsmul_right h1 3
    have hle : ((1287 : ℤ) : WithTop ℤ) = 3 • ((429 : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_nsmul]
      exact congrArg WithTop.some (by norm_num)
    exact hle ▸ hns
  have hsum := add_le_add h3 hΔ_ord
  have hle2 : ((1196 : ℤ) : WithTop ℤ) = ((1287 : ℤ) : WithTop ℤ) + ((-91 : ℤ) : WithTop ℤ) := by
    rw [← WithTop.coe_add]
    exact congrArg WithTop.some (by norm_num)
  exact hle2 ▸ hsum

private lemma prod_hForm_eq_zero : (∏ i : Fin 14, hForm i) = 0 := by
  set Pprod : QSeriesFunction 13 := ∏ i : Fin 14, hForm i
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), Pprod (γ • τ) = Pprod τ := by
    intro γ τ
    have h1 := map_prod (evalQ (γ • τ)) hForm Finset.univ
    have h2 := map_prod (evalQ τ) hForm Finset.univ
    change evalQ (γ • τ) Pprod = evalQ τ Pprod
    rw [show Pprod = ∏ i : Fin 14, hForm i from rfl, h1, h2]
    rw [← Equiv.prod_comp (linePerm γ)]
    exact Finset.prod_congr rfl fun i _ => hForm_smul γ i τ
  have hΔ_ord : ((-91 : ℤ) : WithTop ℤ) ≤ deltaInv7Q.series.orderTop := by
    have h := (startsWith_levelOneMonomial 13 0 0 (-7)).le
    simpa [deltaInv7Q] using h
  have hi_ord : ∀ i : Fin 14, ((-91 : ℤ) : WithTop ℤ) ≤ (hForm i).series.orderTop := by
    intro i
    simp only [hForm, map_mul, map_pow, HahnSeries.orderTop_mul]
    have hpow : ((0 : ℤ) : WithTop ℤ) ≤
        ((pHom e4Q e6Q (gForm (lineVec i) 1)).series ^ 3).orderTop := by
      rw [orderTop_pow_eq]
      exact nsmul_nonneg (pHom_orderTop_nonneg (lineVec i)) 3
    have hsum : ((0 : ℤ) : WithTop ℤ) + ((-91 : ℤ) : WithTop ℤ) ≤
        ((pHom e4Q e6Q (gForm (lineVec i) 1)).series ^ 3).orderTop + deltaInv7Q.series.orderTop := by
      exact add_le_add hpow hΔ_ord
    simpa using hsum
  have h0_ord : ((1196 : ℤ) : WithTop ℤ) ≤ (hForm 0).series.orderTop := hForm_zero_orderTop
  have hP_ord : ((13 : ℤ) : WithTop ℤ) ≤ Pprod.series.orderTop := by
    have hsplit : Pprod = hForm 0 * ∏ i ∈ Finset.univ.erase (0 : Fin 14), hForm i :=
      (Finset.mul_prod_erase Finset.univ hForm (Finset.mem_univ 0)).symm
    rw [hsplit, map_mul, HahnSeries.orderTop_mul]
    have hrest : ((-1183 : ℤ) : WithTop ℤ) ≤
        (∏ i ∈ Finset.univ.erase (0 : Fin 14), hForm i).series.orderTop := by
      rw [map_prod]
      have hcard : (Finset.univ.erase (0 : Fin 14)).card = 13 := by decide
      have hsum_le : ∀ s : Finset (Fin 14),
          (((s.card : ℤ) * (-91) : ℤ) : WithTop ℤ) ≤ (∏ i ∈ s, (hForm i).series).orderTop := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, HahnSeries.orderTop_mul, Finset.card_insert_of_notMem ha]
          have hadd := add_le_add (hi_ord a) ih
          refine le_trans ?_ hadd
          norm_cast
          push_cast
          linarith
      simpa [hcard] using hsum_le (Finset.univ.erase (0 : Fin 14))
    have hadd := add_le_add h0_ord hrest
    have hle3 : ((13 : ℤ) : WithTop ℤ) = ((1196 : ℤ) : WithTop ℤ) + ((-1183 : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]
      exact congrArg WithTop.some (by norm_num)
    exact hle3 ▸ hadd
  have hP_nonneg : ((0 : ℤ) : WithTop ℤ) ≤ Pprod.series.orderTop :=
    le_trans (WithTop.coe_le_coe.mpr (by decide : (0 : ℤ) ≤ 13)) hP_ord
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_zero_le_orderTop hinv hP_nonneg
  have hc0 : c = 0 := by
    have hcoeff0 : Pprod.series.coeff 0 = 0 :=
      (le_orderTop_iff.mp hP_ord) 0 (by decide)
    rw [hc] at hcoeff0
    simpa using hcoeff0
  rw [hc, hc0, map_zero]

/-- Main Sturm theorem: `pHom e4Q e6Q (gForm w 1) = 0` as a `QSeriesFunction 13` for EVERY
nonzero `w : Fin 2 → ZMod 13`. -/
theorem pHom_gForm_eq_zero {w : Fin 2 → ZMod 13} (hw : w ≠ 0) :
    pHom e4Q e6Q (gForm w 1) = 0 := by
  have hprod0 : (∏ i : Fin 14, (hForm i).series) = 0 := by
    rw [← map_prod, prod_hForm_eq_zero, map_zero]
  obtain ⟨i₀, -, hi₀_ser⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hi₀ : hForm i₀ = 0 := QSeriesFunction.series_injective (by simpa using hi₀_ser)
  have hp_i₀ : pHom e4Q e6Q (gForm (lineVec i₀) 1) = 0 := by
    apply QSeriesFunction.ext
    intro τ
    have hτ := congrArg (fun f : QSeriesFunction 13 => f τ) hi₀
    rw [hForm_eval] at hτ
    have hzero : (0 : QSeriesFunction 13) τ = 0 := rfl
    rw [hzero] at hτ
    have hΔ : deltaInv7Q τ = discriminant τ ^ (-7 : ℤ) := by
      simp [deltaInv7Q]
    rw [hΔ] at hτ
    have hΔne : discriminant τ ^ (-7 : ℤ) ≠ 0 := zpow_ne_zero (-7) (discriminant_ne_zero τ)
    have hpow0 : pHom e4Q e6Q (gForm (lineVec i₀) 1) τ ^ 3 = 0 :=
      (mul_eq_zero.mp hτ).resolve_right hΔne
    exact eq_zero_of_pow_eq_zero hpow0
  obtain ⟨i, c, rfl⟩ := exists_lineVec_smul hw
  rw [gForm_smul_unit]
  let γ : SL(2, ℤ) := cosetSL i * (cosetSL i₀)⁻¹
  have hγ_mul : γ.1 * (cosetSL i₀).1 = (cosetSL i).1 := by
    change (γ * cosetSL i₀).1 = (cosetSL i).1
    simp [γ]
  have hvec : reduce 13 γ.1 *ᵥ lineVec i₀ = lineVec i := by
    rw [← cosetSL_mulVec_e1 i₀, mulVec_mulVec, ← map_mul, hγ_mul, cosetSL_mulVec_e1 i]
  apply QSeriesFunction.ext
  intro τ
  have hlaw := pHom_smul_law (lineVec i₀) γ (γ⁻¹ • τ)
  rw [hvec, smul_inv_smul] at hlaw
  rw [hlaw, hp_i₀]
  simp

/-- Pointwise evaluation of the Sturm identity at every `τ : ℍ`. -/
theorem pHom_eval_eq_zero {w : Fin 2 → ZMod 13} (hw : w ≠ 0) (τ : ℍ) :
    pHom (E₄ τ) (E₆ τ) (gForm w 1 τ) = 0 := by
  have h := congrArg (evalQ τ) (pHom_gForm_eq_zero hw)
  rw [evalQ_apply, evalQ_pHom, map_zero] at h
  simpa [e4Q, e6Q] using h

/-- For any non-CM `τ : ℍ` and nonzero `w`, `gForm w 1 τ ≠ 0`. -/
theorem gForm_ne_zero_of_nonCM {τ : ℍ} (hτ : NonCM τ) {w : Fin 2 → ZMod 13} (hw : w ≠ 0) :
    gForm w 1 τ ≠ 0 := by
  intro hz
  have h0 := pHom_eval_eq_zero hw τ
  rw [hz, pHom_zero_g] at h0
  have he4 : E₄ τ ≠ 0 := (mul_ne_zero_iff.mp hτ.E₄_mul_E₆_ne_zero).1
  have he6 : E₆ τ ≠ 0 := (mul_ne_zero_iff.mp hτ.E₄_mul_E₆_ne_zero).2
  have hne : (27 : ℂ) * E₄ τ ^ 4 * E₆ τ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 he4)) (pow_ne_zero 2 he6)
  exact hne h0

/-! ## Pairwise distinctness of the 14 `gForm (lineVec i) 1` and degree-14 factorization -/

private lemma divisorsAntidiagonal_one : (1 : ℕ).divisorsAntidiagonal = {(1, 1)} := by decide

private lemma twistedSigma_one (t b : ZMod 13) :
    twistedSigma t b 1 = if (1 : ZMod 13) = b then -stdAddChar t else 0 := by
  unfold twistedSigma
  rw [divisorsAntidiagonal_one, Finset.sum_singleton]
  simp

private lemma torsionForm_coeff_one (v : Fin 2 → ZMod 13) :
    (torsionForm v 1).series.coeff 1 =
      (78 : ℂ) ^ 2 * (eisensteinCoeff v 1 - eisensteinCoeff (N := 13) 0 1) := by
  have h := torsionForm_series_coeff_nat v 1 1
  rw [Nat.cast_one, one_mulVec] at h
  exact h

private lemma GLine_coeff_one_succ (k : ZMod 13) :
    (GLine ![k, 1] 1).series.coeff 1 = -2 * (78 : ℂ) ^ 2 * stdAddChar (-k) := by
  have hser : (GLine ![k, 1] 1).series =
      ∑ a : (ZMod 13)ˣ, (torsionForm (a.1 • ![k, 1]) 1).series := by
    simp [GLine, map_sum]
  rw [hser, HahnSeries.coeff_sum]
  have h01 : eisensteinCoeff (N := 13) 0 1 = 0 := by
    unfold eisensteinCoeff
    simp only [one_ne_zero, ↓reduceIte, Pi.zero_apply, neg_zero, twistedSigma_one]
    simp
  have hterm : ∀ a : (ZMod 13)ˣ, (torsionForm (a.1 • ![k, 1]) 1).series.coeff 1 =
      (78 : ℂ) ^ 2 * ((if (1 : ZMod 13) = -(a.1) then -stdAddChar (a.1 * k) else 0) +
                      (if (1 : ZMod 13) = a.1 then -stdAddChar (-(a.1 * k)) else 0)) := by
    intro a
    rw [torsionForm_coeff_one, h01, sub_zero]
    have hvec : a.1 • ![k, 1] = ![a.1 * k, a.1] := by
      ext i; fin_cases i <;> simp
    rw [hvec]
    unfold eisensteinCoeff
    simp only [one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      twistedSigma_one]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hneg1 : ∑ a : (ZMod 13)ˣ, (if (1 : ZMod 13) = -a.1 then -stdAddChar (a.1 * k) else 0) =
      -stdAddChar (-k) := by
    rw [Finset.sum_eq_single (-1 : (ZMod 13)ˣ)]
    · simp
    · intro a _ ha
      refine ite_eq_right fun h => ?_
      exfalso
      apply ha
      apply Units.ext
      simp only [Units.val_neg, Units.val_one]
      exact neg_inj.mp (by simpa using h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpos1 : ∑ a : (ZMod 13)ˣ, (if (1 : ZMod 13) = a.1 then -stdAddChar (-(a.1 * k)) else 0) =
      -stdAddChar (-k) := by
    rw [Finset.sum_eq_single (1 : (ZMod 13)ˣ)]
    · simp
    · intro a _ ha
      refine ite_eq_right fun h => ?_
      exfalso
      exact ha (Units.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hneg1, hpos1]
  ring

private lemma GLine_coeff_one_zero : (GLine ![(1 : ZMod 13), 0] 1).series.coeff 1 = 0 := by
  rw [GLine_e1_series, coeff_substXPow_eq_ite]
  simp [show ¬ ((13 : ℤ) ∣ 1) by decide]

private lemma stdAddChar_13_ne_zero (x : ZMod 13) : stdAddChar x ≠ 0 := by
  intro h
  have h1 : stdAddChar x * stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

private lemma stdAddChar_13_inj : Function.Injective (stdAddChar (N := 13)) := by
  intro x y hxy
  have hsub : stdAddChar (x - y) = 1 := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hxy,
      mul_inv_cancel₀ (stdAddChar_13_ne_zero y)]
  by_contra hne
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hsum : ∑ a : ZMod 13, stdAddChar (a * (x - y)) = 0 := by
    have hbij : Function.Bijective (fun a : ZMod 13 => a * (x - y)) :=
      (Equiv.mulRight₀ (x - y) hsub_ne).bijective
    rw [Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)]
    simpa using Modular.sum_stdAddChar (N := 13) (1 : ZMod 13)
  have hconst : ∀ a : ZMod 13, stdAddChar (a * (x - y)) = 1 := fun a => by
    have ha : a * (x - y) = (a.val : ℕ) • (x - y) := by simp
    rw [ha, AddChar.map_nsmul_eq_pow, hsub, one_pow]
  simp_rw [hconst] at hsum
  simp [Finset.sum_const, ZMod.card] at hsum

theorem gForm_lineVec_injective : Function.Injective (fun i : Fin 14 => gForm (lineVec i) 1) := by
  intro i j hij
  have hG : GLine (lineVec i) 1 = GLine (lineVec j) 1 := by
    have h1 := congrArg (fun f : QSeriesFunction 13 => ((13 * 78 ^ 2 : ℂ)) • f) hij
    simpa [gForm, smul_smul] using h1
  have hc1 := congrArg (fun f : QSeriesFunction 13 => f.series.coeff 1) hG
  unfold lineVec at hc1
  split_ifs at hc1 with hi hj hj
  · exact Fin.ext (hi.trans hj.symm)
  · rw [GLine_coeff_one_zero, GLine_coeff_one_succ] at hc1
    exact absurd hc1.symm (mul_ne_zero (by norm_num) (stdAddChar_13_ne_zero _))
  · rw [GLine_coeff_one_succ, GLine_coeff_one_zero] at hc1
    exact absurd hc1 (mul_ne_zero (by norm_num) (stdAddChar_13_ne_zero _))
  · rw [GLine_coeff_one_succ, GLine_coeff_one_succ] at hc1
    have hstd : stdAddChar (-((i.1 - 1 : ℕ) : ZMod 13)) = stdAddChar (-((j.1 - 1 : ℕ) : ZMod 13)) :=
      mul_left_cancel₀ (by norm_num : (-2 * (78 : ℂ) ^ 2) ≠ 0) hc1
    have hneg := stdAddChar_13_inj hstd
    have hmod : ((i.1 - 1 : ℕ) : ZMod 13) = ((j.1 - 1 : ℕ) : ZMod 13) := neg_inj.mp hneg
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext (by omega)

/-- `pHom e4 e6 X` viewed as a degree-14 polynomial in `X`. -/
noncomputable def pHomPoly {R : Type*} [CommRing R] (e4 e6 : R) : R[X] :=
  C (41067 * e4 ^ 6) * X ^ 2 + C (1944 * e4 ^ 5 * e6) * X - C (35729811 * e4 ^ 5) * X ^ 4 +
  C (27 * e4 ^ 4 * e6 ^ 2) + C (2689128 * e4 ^ 4 * e6) * X ^ 3 + C (136767633015 * e4 ^ 4) * X ^ 6 +
  C (169676 * e4 ^ 3 * e6 ^ 2) * X ^ 2 + C (10960569360 * e4 ^ 3 * e6) * X ^ 5 +
  C (6511162615022 * e4 ^ 3) * X ^ 8 +
  C (2592 * e4 ^ 2 * e6 ^ 3) * X + C (570134682 * e4 ^ 2 * e6 ^ 2) * X ^ 4 +
  C (2683628575056 * e4 ^ 2 * e6) * X ^ 7 + C (859823413662213 * e4 ^ 2) * X ^ 10 +
  C (13920192 * e4 * e6 ^ 3) * X ^ 3 + C (73966021116 * e4 * e6 ^ 2) * X ^ 6 +
  C (176374033571736 * e4 * e6) * X ^ 9 + C (4403338088148909 * e4) * X ^ 12 +
  C (140608 * e6 ^ 4) * X ^ 2 + C (1390120992 * e6 ^ 3) * X ^ 5 +
  C (18927399919363 * e6 ^ 2) * X ^ 8 + C (2709746515783944 * e6) * X ^ 11 -
  C (8177627877990831 : R) * X ^ 14

lemma pHomPoly_eval {R : Type*} [CommRing R] (e4 e6 g : R) :
    (pHomPoly e4 e6).eval g = pHom e4 e6 g := by
  unfold pHomPoly pHom
  simp

lemma pHomPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (e4 e6 : R) :
    (pHomPoly e4 e6).map φ = pHomPoly (φ e4) (φ e6) := by
  change Polynomial.mapRingHom φ (pHomPoly e4 e6) = pHomPoly (φ e4) (φ e6)
  unfold pHomPoly
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, Polynomial.coe_mapRingHom,
    Polynomial.map_C, Polynomial.map_X]

private lemma pHomPoly_coeff_14 {R : Type*} [CommRing R] (e4 e6 : R) :
    (pHomPoly e4 e6).coeff 14 = -8177627877990831 := by
  unfold pHomPoly
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma pHomPoly_natDegree_le {R : Type*} [CommRing R] (e4 e6 : R) :
    (pHomPoly e4 e6).natDegree ≤ 14 := by
  unfold pHomPoly
  compute_degree!

private lemma prod_X_sub_C_dvd_of_roots {R : Type*} [CommRing R] [IsDomain R]
    {P : R[X]} {ι : Type*} (s : Finset ι) (r : ι → R)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, r a = r b → a = b)
    (hroot : ∀ a ∈ s, P.eval (r a) = 0) :
    (∏ a ∈ s, (X - C (r a))) ∣ P := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hdvd_s : (∏ b ∈ s, (X - C (r b))) ∣ P :=
      ih (fun x hx y hy => hinj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
        (fun x hx => hroot x (Finset.mem_insert_of_mem hx))
    obtain ⟨Q, hQ⟩ := hdvd_s
    have hQa : Q.eval (r a) = 0 := by
      have hPa := hroot a (Finset.mem_insert_self a s)
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hPa
      have hprod_ne : (∏ b ∈ s, (X - C (r b)).eval (r a)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro b hb
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        intro heq
        exact ha (hinj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) heq ▸ hb)
      exact (mul_eq_zero.mp hPa).resolve_left hprod_ne
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
    refine ⟨Q', ?_⟩
    rw [hQ, hQ']; ring

private lemma pHomPoly_eq_prod_QSeries :
    pHomPoly e4Q e6Q =
      C (-8177627877990831 : QSeriesFunction 13) * ∏ i : Fin 14, (X - C (gForm (lineVec i) 1)) := by
  have : IsDomain (QSeriesFunction 13) :=
    Function.Injective.isDomain (QSeriesFunction.series (N := 13)) QSeriesFunction.series_injective
  have hdvd : (∏ i : Fin 14, (X - C (gForm (lineVec i) 1))) ∣ pHomPoly e4Q e6Q := by
    refine prod_X_sub_C_dvd_of_roots Finset.univ (fun i => gForm (lineVec i) 1) ?_ ?_
    · intro a _ b _ hab; exact gForm_lineVec_injective hab
    · intro i _; rw [pHomPoly_eval]; exact pHom_gForm_eq_zero (lineVec_ne_zero i)
  obtain ⟨Q, hQ⟩ := hdvd
  set prodP : (QSeriesFunction 13)[X] := ∏ i : Fin 14, (X - C (gForm (lineVec i) 1))
  have hmonic : prodP.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hdeg_prod : prodP.natDegree = 14 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  have hP_ne : pHomPoly e4Q e6Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : (QSeriesFunction 13)[X] => p.coeff 14) h0
    rw [pHomPoly_coeff_14, Polynomial.coeff_zero] at hc
    have hc0 := congrArg (evalQ ⟨Complex.I, by simp⟩) hc
    simp only [map_neg, map_ofNat, map_zero] at hc0
    norm_num at hc0
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ; exact hP_ne hQ
  have hdegQ : Q.natDegree = 0 := by
    have hmul_deg : (prodP * Q).natDegree = prodP.natDegree + Q.natDegree :=
      Polynomial.natDegree_mul hmonic.ne_zero hQ_ne
    have hle := pHomPoly_natDegree_le e4Q e6Q
    rw [hQ, hmul_deg, hdeg_prod] at hle
    omega
  have hQ_eq : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdegQ
  have hQ0 : Q.coeff 0 = -8177627877990831 := by
    have hc14 := congrArg (fun p : (QSeriesFunction 13)[X] => p.coeff 14) hQ
    rw [pHomPoly_coeff_14, hQ_eq, mul_comm, Polynomial.coeff_C_mul, ← hdeg_prod,
      hmonic.coeff_natDegree, mul_one] at hc14
    exact hc14.symm
  rw [hQ, hQ_eq, hQ0, mul_comm]

/-- Exact degree-14 factorization of `pHomPoly (E₄ τ) (E₆ τ)` over `ℂ[X]` at every `τ : ℍ`! -/
theorem pHomPoly_eq_prod_eval (τ : ℍ) :
    pHomPoly (E₄ τ) (E₆ τ) =
      C (-8177627877990831 : ℂ) * ∏ i : Fin 14, (X - C (gForm (lineVec i) 1 τ)) := by
  have hmap := congrArg (Polynomial.map (evalQ τ)) pHomPoly_eq_prod_QSeries
  rw [pHomPoly_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod] at hmap
  have he4 : evalQ τ e4Q = E₄ τ := by
    change levelOneMonomial 13 1 0 0 τ = E₄ τ; simp
  have he6 : evalQ τ e6Q = E₆ τ := by
    change levelOneMonomial 13 0 1 0 τ = E₆ τ; simp
  have hC : evalQ τ (-8177627877990831 : QSeriesFunction 13) = (-8177627877990831 : ℂ) := by
    rw [map_neg, map_ofNat]
  rw [he4, he6, hC] at hmap
  refine hmap.trans (congrArg (C (-8177627877990831 : ℂ) * ·) ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, evalQ_apply]

/-- If `gForm (lineVec i) 1 τ = gForm (lineVec j) 1 τ` for `i ≠ j`, then the derivative of
`pHomPoly (E₄ τ) (E₆ τ)` vanishes at `gForm (lineVec i) 1 τ`! -/
theorem pHomPoly_deriv_eq_zero_of_eq {τ : ℍ} {i j : Fin 14} (hij : i ≠ j)
    (heq : gForm (lineVec i) 1 τ = gForm (lineVec j) 1 τ) :
    (pHomPoly (E₄ τ) (E₆ τ)).derivative.eval (gForm (lineVec i) 1 τ) = 0 := by
  set g := gForm (lineVec i) 1 τ
  have hfac := pHomPoly_eq_prod_eval τ
  have hsplit : (∏ k : Fin 14, (X - C (gForm (lineVec k) 1 τ))) =
      (X - C g) ^ 2 * ∏ k ∈ (Finset.univ.erase i).erase j, (X - C (gForm (lineVec k) 1 τ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    change (X - C g) * ((X - C (gForm (lineVec j) 1 τ)) * _) = _
    rw [← heq]
    ring
  rw [hfac, hsplit]
  generalize (∏ k ∈ (Finset.univ.erase i).erase j, (X - C (gForm (lineVec k) 1 τ))) = R
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self]
  norm_num

end BdmtvSplitCartan13.Stage1

end MergedPart1

section MergedPart2

/-!
# Stage 1 (Torsion Basis Bridge): Split Cartan `E[13]` → `IsGaloisMatrix` Action on Two Lines

Translates the official `HasSplitCartan13 E` hypothesis (for a non-CM elliptic curve `E / ℚ`)
via `WeierstrassCurve.exists_torsionRep` into a pair of linearly independent vectors
`u, v : Fin 2 → ZMod 13` whose spanned lines `⟨u⟩, ⟨v⟩` are preserved or swapped by every
Galois matrix `M` associated to `σ ∈ Gal(ℂ/ℚ)` at a point `τ ∈ ℍ` with `jInvariant τ = E.j`.
-/

open UpperHalfPlane Matrix Modular WeierstrassCurve
open scoped Classical

namespace BdmtvSplitCartan13.Stage1

/-- Any `AddEquiv` between `ZMod 13`-modules is `ZMod 13`-linear. -/
private def addEquivToZModLinear {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (ZMod 13) M₁]
    [AddCommGroup M₂] [Module (ZMod 13) M₂] (f : M₁ ≃+ M₂) : M₁ ≃ₗ[ZMod 13] M₂ :=
  { f with
    map_smul' := fun r x => by
      have hr : r = (r.val : ZMod 13) := by simp
      rw [hr]
      simp only [RingHom.id_apply, Nat.cast_smul_eq_nsmul]
      exact map_nsmul f r.val x }

/-- In `Fin 2 → ZMod 13`, two complementary nonzero submodules each have dimension 1 and are
spanned by nonzero vectors `u, v` that are linearly independent. -/
private lemma exists_basis_of_isCompl (U V : Submodule (ZMod 13) (Fin 2 → ZMod 13))
    (hU : U ≠ ⊥) (hV : V ≠ ⊥) (hC : IsCompl U V) :
    ∃ u v : Fin 2 → ZMod 13, u ∈ U ∧ v ∈ V ∧ u ≠ 0 ∧ v ≠ 0 ∧
      (∀ x ∈ U, ∃ c : ZMod 13, x = c • u) ∧
      (∀ y ∈ V, ∃ c : ZMod 13, y = c • v) ∧
      ∀ a b : ZMod 13, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hfinU : 1 ≤ Module.finrank (ZMod 13) U := by
    by_contra h0
    have hfr0 : Module.finrank (ZMod 13) U = 0 := by omega
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hfr0
    exact hU hbot
  have hfinV : 1 ≤ Module.finrank (ZMod 13) V := by
    by_contra h0
    have hfr0 : Module.finrank (ZMod 13) V = 0 := by omega
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hfr0
    exact hV hbot
  have hsum : Module.finrank (ZMod 13) U + Module.finrank (ZMod 13) V = 2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    simpa [Module.finrank_fin_fun] using h1.symm
  have hfrU : Module.finrank (ZMod 13) U = 1 := by omega
  have hfrV : Module.finrank (ZMod 13) V = 1 := by omega
  have hspanU : Submodule.span (ZMod 13) {u} = U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huU)
    · rw [finrank_span_singleton hu0, hfrU]
  have hspanV : Submodule.span (ZMod 13) {v} = V := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvV)
    · rw [finrank_span_singleton hv0, hfrV]
  refine ⟨u, v, huU, hvV, hu0, hv0, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hspanU, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · intro y hy
    rw [← hspanV, Submodule.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · intro a b hab
    have haU : a • u ∈ U := U.smul_mem a huU
    have hbV : -(b • v) ∈ V := V.neg_mem (V.smul_mem b hvV)
    have heq : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hab
    have hmem : a • u ∈ U ⊓ V := ⟨haU, heq ▸ hbV⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    have ha0 : a = 0 := (smul_eq_zero.mp hmem).resolve_right hu0
    rw [ha0, zero_smul, zero_add] at hab
    have hb0 : b = 0 := (smul_eq_zero.mp hab).resolve_right hv0
    exact ⟨ha0, hb0⟩

/-- Main Stage 1 torsion-basis bridge: from a non-CM elliptic curve `E / ℚ` with split Cartan
13-torsion image, obtain `τ ∈ ℍ` with `jInvariant τ = E.j`, `NonCM τ`, and two linearly
independent vectors `u, v : Fin 2 → ZMod 13` such that every `σ ∈ Gal(ℂ/ℚ)` has a Galois matrix
`M : MatMod 13` that either scales `(u, v)` individually or swaps the two lines `⟨u⟩, ⟨v⟩`. -/
theorem exists_splitCartan_galois_lines (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hncm : ¬ E.HasComplexMultiplication) (hSplit : HasSplitCartan13 E) :
    ∃ (τ : ℍ) (u v : Fin 2 → ZMod 13),
      jInvariant τ = (E.j : ℂ) ∧ NonCM τ ∧
      (∀ a b : ZMod 13, a • u + b • v = 0 → a = 0 ∧ b = 0) ∧
      ∀ σ : Gal(ℂ/ℚ), ∃ M : MatMod 13, IsGaloisMatrix σ.toRingEquiv τ τ M ∧
        ((∃ α δ : (ZMod 13)ˣ, M *ᵥ u = α.1 • u ∧ M *ᵥ v = δ.1 • v) ∨
         (∃ β γ : (ZMod 13)ˣ, M *ᵥ u = γ.1 • v ∧ M *ᵥ v = β.1 • u)) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨τ, hj⟩ := jInvariant_surjective (E.j : ℂ)
  have hj' : jInvariant τ = algebraMap ℚ ℂ E.j := by simpa using hj
  obtain ⟨hτ, e, he, hgal⟩ := WeierstrassCurve.exists_torsionRep hncm hj' 13
  -- Unpack HasSplitCartan13 E
  let K := AlgebraicClosure ℚ
  let T : AddSubgroup (E.toAffine.baseChange K).Point :=
    ((13 : ℤ) • AddMonoidHom.id (E.toAffine.baseChange K).Point).ker
  let act (g : K ≃ₐ[ℚ] K) (P : T) : T :=
    let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
    ⟨h P.val, by
      change (13 : ℤ) • h P.val = 0
      rw [← map_zsmul, show (13 : ℤ) • P.val = 0 from P.property, map_zero]⟩
  obtain ⟨e₀, U, V, hU, hV, hC, hact⟩ := hSplit
  -- Build AddEquiv from (Fin 2 → ZMod 13) to T via e (since IsTorsionBasis e)
  have he_mem : ∀ w : Fin 2 → ZMod 13, e w ∈ T := fun w => by
    change (13 : ℤ) • e w = 0
    have h13 : (13 : ℕ) • w = 0 := by
      ext i; simp [nsmul_eq_mul]; left; exact ZMod.natCast_self 13
    rw [show (13 : ℤ) • e w = (13 : ℕ) • e w from rfl, ← map_nsmul, h13, map_zero]
  have he_surj : Function.Surjective (e.codRestrict T he_mem) := by
    intro ⟨P, hP⟩
    have hP' : (13 : ℕ) • P = 0 := by
      change (13 : ℤ) • P = 0 at hP
      exact (natCast_zsmul P 13).symm.trans hP
    obtain ⟨w, hw⟩ := he.2 P hP'
    exact ⟨w, Subtype.ext hw⟩
  have he_inj : Function.Injective (e.codRestrict T he_mem) := fun x y hxy =>
    he.1 (congrArg Subtype.val hxy)
  let eT : (Fin 2 → ZMod 13) ≃+ T := AddEquiv.ofBijective (e.codRestrict T he_mem) ⟨he_inj, he_surj⟩
  let φ : (Fin 2 → ZMod 13) ≃ₗ[ZMod 13] (Fin 2 → ZMod 13) := addEquivToZModLinear (eT.trans e₀)
  -- Pull back U, V through φ
  let U' : Submodule (ZMod 13) (Fin 2 → ZMod 13) := U.comap φ.toLinearMap
  let V' : Submodule (ZMod 13) (Fin 2 → ZMod 13) := V.comap φ.toLinearMap
  have hU' : U' ≠ ⊥ := by
    intro hbot; apply hU
    ext x; simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have : φ.symm x ∈ U' := by simpa [U'] using hx
      rw [hbot, Submodule.mem_bot] at this
      exact (φ.symm.map_eq_zero_iff).mp this
    · rintro rfl; exact U.zero_mem
  have hV' : V' ≠ ⊥ := by
    intro hbot; apply hV
    ext x; simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have : φ.symm x ∈ V' := by simpa [V'] using hx
      rw [hbot, Submodule.mem_bot] at this
      exact (φ.symm.map_eq_zero_iff).mp this
    · rintro rfl; exact V.zero_mem
  have hC' : IsCompl U' V' := by
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hxU, hxV⟩
      have hmem : φ x ∈ U ⊓ V := ⟨hxU, hxV⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
      exact φ.map_eq_zero_iff.mp hmem
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      have htop : φ x ∈ U ⊔ V := by rw [hC.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at htop
      rcases htop with ⟨a, ha, b, hb, hab⟩
      have hx : x = φ.symm a + φ.symm b := by
        apply φ.injective; simp [hab]
      rw [hx]
      exact Submodule.add_mem_sup (by simpa [U'] using ha) (by simpa [V'] using hb)
  obtain ⟨u, v, huU', hvV', hu0, hv0, hspanU', hspanV', hindep⟩ :=
    exists_basis_of_isCompl U' V' hU' hV' hC'
  refine ⟨τ, u, v, hj, hτ, hindep, fun σ => ?_⟩
  obtain ⟨A, ⟨g, hg⟩, hM⟩ := hgal σ
  refine ⟨A.1, hM, ?_⟩
  -- For any w, e (A • w) = galoisAction g (e w) = (act g (eT w)).val, so φ (A • w) = e₀ (act g (e₀.symm (φ w)))
  have hφ_act : ∀ w : Fin 2 → ZMod 13, φ (A.1 *ᵥ w) = e₀ (act g (e₀.symm (φ w))) := by
    intro w
    change e₀ (eT (A.1 *ᵥ w)) = e₀ (act g (e₀.symm (e₀ (eT w))))
    rw [e₀.symm_apply_apply]
    congr 1
    apply Subtype.ext
    change e (A • w) = WeierstrassCurve.galoisAction E g (e w)
    exact (hg w).symm
  have hA_unit : ∀ w : Fin 2 → ZMod 13, A.1 *ᵥ w = 0 → w = 0 := fun w hw => by
    have h1 : A • w = 0 := hw
    have h2 : A⁻¹ • (A • w) = A⁻¹ • (0 : Fin 2 → ZMod 13) := congrArg (A⁻¹ • ·) h1
    rwa [inv_smul_smul, smul_zero] at h2
  rcases hact g with ⟨hUU, hVV⟩ | ⟨hUV, hVU⟩
  · left
    have hAu : A.1 *ᵥ u ∈ U' := by
      change φ (A.1 *ᵥ u) ∈ U
      rw [hφ_act]; exact hUU (φ u) huU'
    have hAv : A.1 *ᵥ v ∈ V' := by
      change φ (A.1 *ᵥ v) ∈ V
      rw [hφ_act]; exact hVV (φ v) hvV'
    obtain ⟨α, hα⟩ := hspanU' _ hAu
    obtain ⟨δ, hδ⟩ := hspanV' _ hAv
    have hα0 : α ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hα; exact hu0 (hA_unit u hα)
    have hδ0 : δ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hδ; exact hv0 (hA_unit v hδ)
    exact ⟨Units.mk0 α hα0, Units.mk0 δ hδ0, hα, hδ⟩
  · right
    have hAu : A.1 *ᵥ u ∈ V' := by
      change φ (A.1 *ᵥ u) ∈ V
      rw [hφ_act]; exact hUV (φ u) huU'
    have hAv : A.1 *ᵥ v ∈ U' := by
      change φ (A.1 *ᵥ v) ∈ U
      rw [hφ_act]; exact hVU (φ v) hvV'
    obtain ⟨γ, hγ⟩ := hspanV' _ hAu
    obtain ⟨β, hβ⟩ := hspanU' _ hAv
    have hγ0 : γ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hγ; exact hu0 (hA_unit u hγ)
    have hβ0 : β ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hβ; exact hv0 (hA_unit v hβ)
    exact ⟨Units.mk0 β hβ0, Units.mk0 γ hγ0, hγ, hβ⟩

end BdmtvSplitCartan13.Stage1

end MergedPart2

section MergedPart3

/-!
# Stage 1 (CM Case): Rational CM Elliptic Curves Have Integral `j`-Invariant

Uses the verified `CMJ.analyticCM` and `CMJ.classify` theorems from `SerreTorsionUniform.CMValues`.
-/

namespace BdmtvSplitCartan13.Stage1

theorem j_is_int_of_hasCM (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hcm : E.HasComplexMultiplication) : ∃ n : ℤ, E.j = (n : ℚ) := by
  obtain ⟨τ, hτ, hnc⟩ := CMJ.analyticCM E hcm
  have hmem : E.j ∈ CMJ.values := CMJ.classify hτ hnc
  simp only [CMJ.values, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, by norm_num [h]⟩
  · exact ⟨1728, by norm_num [h]⟩
  · exact ⟨-3375, by norm_num [h]⟩
  · exact ⟨8000, by norm_num [h]⟩
  · exact ⟨-32768, by norm_num [h]⟩
  · exact ⟨54000, by norm_num [h]⟩
  · exact ⟨287496, by norm_num [h]⟩
  · exact ⟨-884736, by norm_num [h]⟩
  · exact ⟨-12288000, by norm_num [h]⟩
  · exact ⟨16581375, by norm_num [h]⟩
  · exact ⟨-884736000, by norm_num [h]⟩
  · exact ⟨-147197952000, by norm_num [h]⟩
  · exact ⟨-262537412640768000, by norm_num [h]⟩

end BdmtvSplitCartan13.Stage1

end MergedPart3

section MergedPart4

/-!
# Stage 1 (Rational Model Bridge): Split Cartan Non-CM Curve → Rational Symmetric Coordinates `(s, p)`

Combines `TorsionBasis.exists_splitCartan_galois_lines`, `SturmIdentity.pHom_eval_eq_zero`,
`SturmIdentity.pHomPoly_deriv_eq_zero_of_eq`, and `RationalCerts` to produce distinct complex
Hauptmodul values `t₁ ≠ t₂` whose elementary symmetric functions `s = t₁ + t₂` and `p = t₁ * t₂`
are fixed by all `σ ∈ Gal(ℂ/ℚ)` (hence rational!), and finishes via `ModuliMap.j_is_int_of_sym_rat`.
-/

open UpperHalfPlane Matrix Modular ModularForm Polynomial
open scoped Classical

namespace BdmtvSplitCartan13.Stage1

/-! ## Galois-fixed algebraic complex numbers are rational -/

private lemma exists_rat_of_gal_fixed {x : ℂ} (halg : IsAlgebraic ℚ x)
    (hfix : ∀ σ : Gal(ℂ/ℚ), σ x = x) : ∃ r : ℚ, (r : ℂ) = x := by
  let P : ℚ[X] := minpoly ℚ x
  have hmon : P.Monic := minpoly.monic halg.isIntegral
  have hirr : Irreducible P := minpoly.irreducible halg.isIntegral
  have hsep : (P.map (algebraMap ℚ ℂ)).Separable := hirr.separable.map
  have hnodup : (P.map (algebraMap ℚ ℂ)).roots.Nodup := Polynomial.nodup_roots hsep
  have hsplit : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hall_eq : ∀ y ∈ (P.map (algebraMap ℚ ℂ)).roots, y = x := by
    intro y hy
    have hmap0 : P.map (algebraMap ℚ ℂ) ≠ 0 :=
      (Polynomial.Monic.map (algebraMap ℚ ℂ) hmon).ne_zero
    have hy_ev : (P.map (algebraMap ℚ ℂ)).eval y = 0 :=
      (Polynomial.mem_roots hmap0).mp hy
    have hy_aeval : Polynomial.aeval y P = 0 := by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hy_min : minpoly ℚ y = P :=
      (minpoly.eq_of_irreducible_of_monic hirr hy_aeval hmon).symm
    have hconj : IsConjRoot ℚ x y := hy_min.symm
    obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv_apply_eq
    exact hσ.symm.trans (hfix σ)
  have hcard_le : (P.map (algebraMap ℚ ℂ)).roots.card ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ (P.map (algebraMap ℚ ℂ)).roots.card := by omega
    rw [← Multiset.toFinset_card_of_nodup hnodup] at h2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.map (algebraMap ℚ ℂ)).roots.toFinset.card)
    have ha' := hall_eq a (Multiset.mem_toFinset.mp ha)
    have hb' := hall_eq b (Multiset.mem_toFinset.mp hb)
    exact hab (ha'.trans hb'.symm)
  have hdeg_le : P.natDegree ≤ 1 := by
    have h1 : (P.map (algebraMap ℚ ℂ)).natDegree = (P.map (algebraMap ℚ ℂ)).roots.card :=
      Polynomial.Splits.natDegree_eq_card_roots hsplit
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at h1
    omega
  have hdeg_pos : 0 < P.natDegree := minpoly.natDegree_pos halg.isIntegral
  have hdeg_eq : P.natDegree = 1 := by omega
  have hP_eq : P = X + C (P.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · have h1 : P.coeff 1 = 1 := by rw [← hdeg_eq]; exact hmon.coeff_natDegree
      simp [h1]
    · have hgt : P.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X]
  have haev : Polynomial.aeval x P = 0 := minpoly.aeval ℚ x
  rw [hP_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
  refine ⟨-(P.coeff 0), ?_⟩
  have hC : ((P.coeff 0 : ℚ) : ℂ) = algebraMap ℚ ℂ (P.coeff 0) := rfl
  push_cast
  rw [hC]
  linear_combination -haev

/-! ## Common root extraction from polynomial Bezout relations in `ℂ[X]` -/

private lemma exists_common_root_of_bezout {f g a b : ℂ[X]}
    (hab : a * f + b * g = 0) (hne : a ≠ 0 ∨ b ≠ 0)
    (hf : f ≠ 0) (_hg : g ≠ 0) (hdeg : b.natDegree < f.natDegree) :
    ∃ t : ℂ, f.eval t = 0 ∧ g.eval t = 0 := by
  let d := EuclideanDomain.gcd f g
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hdg : d ∣ g := EuclideanDomain.gcd_dvd_right f g
  by_cases hd_deg : 0 < d.natDegree
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root d (Polynomial.natDegree_pos_iff_degree_pos.mp hd_deg).ne'
    refine ⟨t, ?_, ?_⟩
    · rcases hdf with ⟨q, hq⟩; rw [hq, Polynomial.eval_mul, ht, zero_mul]
    · rcases hdg with ⟨q, hq⟩; rw [hq, Polynomial.eval_mul, ht, zero_mul]
  · exfalso
    have hd0 : d.natDegree = 0 := by omega
    have hd_ne : d ≠ 0 := by
      intro hz; rw [hz, zero_dvd_iff] at hdf; exact hf hdf
    have hd_unit : IsUnit d := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      have hc0 : d.coeff 0 ≠ 0 := by
        intro hc; apply hd_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    have hcop : IsCoprime f g := by
      rw [← EuclideanDomain.gcd_isUnit_iff]
      exact hd_unit
    have hfb_g : f ∣ (-b) * g := ⟨a, by linear_combination -hab⟩
    have hfb : f ∣ (-b) := hcop.dvd_of_dvd_mul_right hfb_g
    have hfb' : f ∣ b := dvd_neg.mp hfb
    have hb0 : b = 0 := by
      by_contra hbn
      have hle := Polynomial.natDegree_le_of_dvd hfb' hbn
      omega
    rw [hb0, zero_mul, add_zero] at hab
    have ha0 : a = 0 := (mul_eq_zero.mp hab).resolve_right hf
    exact hne.elim (fun h => h ha0) (fun h => h hb0)

/-- Construct `p1UT u` and `p2VT v` as explicit polynomials in `ℂ[X]`. -/
private noncomputable def p1Poly (u : ℂ) : ℂ[X] :=
  C (u - 169) * X ^ 4 + C (11 * u - 1183) * X ^ 3 + C (56 * u - 3380) * X ^ 2 +
  C (143 * u - 3211) * X + C (169 * u - 169)

private noncomputable def p2Poly (v : ℂ) : ℂ[X] :=
  C (v + 2197) * X ^ 6 + C (16 * v + 21970) * X ^ 5 + C (124 * v + 101062) * X ^ 4 +
  C (566 * v + 237276) * X ^ 3 + C (1612 * v + 268034) * X ^ 2 + C (2704 * v + 83486) * X +
  C (2197 * v - 2197)

private lemma p1Poly_eval (u t : ℂ) : (p1Poly u).eval t = p1UT u t := by
  unfold p1Poly p1UT; simp; ring

private lemma p2Poly_eval (v t : ℂ) : (p2Poly v).eval t = p2VT v t := by
  unfold p2Poly p2VT; simp; ring

private lemma p2Poly_ne_zero (v : ℂ) : p2Poly v ≠ 0 := by
  intro h0
  have hc0 := congrArg (fun p : ℂ[X] => p.coeff 0) h0
  have hc6 := congrArg (fun p : ℂ[X] => p.coeff 6) h0
  simp only [p2Poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc0 hc6
  norm_num at hc0 hc6
  have hv1 : v = 1 := by linear_combination hc0 / 2197
  rw [hv1] at hc6
  norm_num at hc6

/-- Given `(u, v) : ℂ × ℂ` on `pUV(u, v) = 0` with `u³ ≠ v²` and rational `j` satisfying
`1728 * u³ = j * (u³ - v²)`, extract the unique Hauptmodul value `t ∈ ℂˣ` with all its
algebraic relations. -/
theorem exists_t_of_pUV {j : ℚ} {u v : ℂ} (hp : pUV u v = 0)
    (huv : u ^ 3 ≠ v ^ 2) (hj : 1728 * u ^ 3 = (j : ℂ) * (u ^ 3 - v ^ 2)) :
    ∃ t : ℂ, t ≠ 0 ∧ u = nuT t / duT t ∧ v = nvT t / dvT t ∧
      j13Num t = (j : ℂ) * t ∧
      d0UV u v * t = n0UV u v ∧ d1UV u v * t = n1UV u v ∧
      (d0UV u v ≠ 0 ∨ d1UV u v ≠ 0) := by
  have hex_root : ∃ t : ℂ, p1UT u t = 0 ∧ p2VT v t = 0 := by
    by_cases hu : u = 169
    · subst hu
      have hfac := pUV_169 v
      rw [hp] at hfac
      have hv_ne : v + 2197 ≠ 0 := by
        intro h0
        apply huv
        have hv : v = -2197 := by linear_combination h0
        rw [hv]; norm_num
      have hv3 : v ^ 3 + 24947 * v ^ 2 + 290493931 * v + 531919178609 = 0 := by
        have hne : (140608 : ℂ) * (v + 2197) ≠ 0 := mul_ne_zero (by norm_num) hv_ne
        exact (mul_eq_zero.mp hfac.symm).resolve_left hne
      let f3 : ℂ[X] := X ^ 3 + C 9 * X ^ 2 + C 31 * X + C 42
      let a169 : ℂ[X] :=
        C (33 * v ^ 3 + 182351 * v ^ 2 + 72402135 * v - 371157478055) * X ^ 5 +
        C (506 * v ^ 3 + 3800810 * v ^ 2 + 6767186218 * v + 5196204692770) * X ^ 4 +
        C (3473 * v ^ 3 + 29059719 * v ^ 2 + 44633502823 * v + 25164477012129) * X ^ 3 +
        C (13377 * v ^ 3 + 127283195 * v ^ 2 + 181174275815 * v + 62280224817629) * X ^ 2 +
        C (28730 * v ^ 3 + 304157074 * v ^ 2 + 392294074666 * v + 1039240938554) * X +
        C (29237 * v ^ 3 + 368012879 * v ^ 2 + 533280338747 * v + 25164477012129)
      let b169 : ℂ[X] :=
        C (-33 * v ^ 2 - 109850 * v + 168938315) * X ^ 2 +
        C (-275 * v ^ 2 - 2355184 * v - 2534074725) * X +
        C (-558 * v ^ 2 - 7012824 * v - 9933572922)
      have hab : a169 * f3 + b169 * p2Poly v = 0 := by
        apply Polynomial.funext
        intro t
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_zero, p2Poly_eval]
        have hf3 : f3.eval t = t ^ 3 + 9 * t ^ 2 + 31 * t + 42 := by simp [f3]
        have ha169 : a169.eval t =
            (33 * v ^ 3 + 182351 * v ^ 2 + 72402135 * v - 371157478055) * t ^ 5 +
            (506 * v ^ 3 + 3800810 * v ^ 2 + 6767186218 * v + 5196204692770) * t ^ 4 +
            (3473 * v ^ 3 + 29059719 * v ^ 2 + 44633502823 * v + 25164477012129) * t ^ 3 +
            (13377 * v ^ 3 + 127283195 * v ^ 2 + 181174275815 * v + 62280224817629) * t ^ 2 +
            (28730 * v ^ 3 + 304157074 * v ^ 2 + 392294074666 * v + 1039240938554) * t +
            (29237 * v ^ 3 + 368012879 * v ^ 2 + 533280338747 * v + 25164477012129) := by
          simp [a169]
        have hb169 : b169.eval t =
            (-33 * v ^ 2 - 109850 * v + 168938315) * t ^ 2 +
            (-275 * v ^ 2 - 2355184 * v - 2534074725) * t +
            (-558 * v ^ 2 - 7012824 * v - 9933572922) := by
          simp [b169]
        rw [hf3, ha169, hb169, prs_169_identity v t, hv3, mul_zero]
      have hf3_deg : f3.natDegree = 3 := by dsimp [f3]; compute_degree!
      have hf3_ne : f3 ≠ 0 := by
        intro h0; have := congrArg Polynomial.natDegree h0; rw [hf3_deg] at this; simp at this
      have hb169_ne : b169 ≠ 0 := by
        intro h0
        have hc2 := congrArg (fun p : ℂ[X] => p.coeff 2) h0
        simp only [b169, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc2
        norm_num at hc2
        exact b169_lead_ne_zero hv3 (by linear_combination hc2)
      have hb169_deg : b169.natDegree < f3.natDegree := by
        have hle : b169.natDegree ≤ 2 := by dsimp [b169]; compute_degree!
        omega
      obtain ⟨t, ht1, ht2⟩ := exists_common_root_of_bezout hab (Or.inr hb169_ne) hf3_ne
        (p2Poly_ne_zero v) hb169_deg
      refine ⟨t, ?_, by rwa [← p2Poly_eval]⟩
      rw [p1UT_169]
      have hf3 : f3.eval t = t ^ 3 + 9 * t ^ 2 + 31 * t + 42 := by simp [f3]
      rw [← hf3, ht1, mul_zero]
    · obtain ⟨a0, ha0⟩ : ∃ x : ℂ, x = aFinC 0 u v := ⟨_, rfl⟩
      obtain ⟨a1, ha1⟩ : ∃ x : ℂ, x = aFinC 1 u v := ⟨_, rfl⟩
      obtain ⟨a2, ha2⟩ : ∃ x : ℂ, x = aFinC 2 u v := ⟨_, rfl⟩
      obtain ⟨a3, ha3⟩ : ∃ x : ℂ, x = aFinC 3 u v := ⟨_, rfl⟩
      obtain ⟨a4, ha4⟩ : ∃ x : ℂ, x = aFinC 4 u v := ⟨_, rfl⟩
      obtain ⟨a5, ha5⟩ : ∃ x : ℂ, x = aFinC 5 u v := ⟨_, rfl⟩
      obtain ⟨b0, hb0⟩ : ∃ x : ℂ, x = bFinC 0 u v := ⟨_, rfl⟩
      obtain ⟨b1, hb1⟩ : ∃ x : ℂ, x = bFinC 1 u v := ⟨_, rfl⟩
      obtain ⟨b2, hb2⟩ : ∃ x : ℂ, x = bFinC 2 u v := ⟨_, rfl⟩
      obtain ⟨b3, hb3⟩ : ∃ x : ℂ, x = bFinC 3 u v := ⟨_, rfl⟩
      let aP : ℂ[X] :=
        C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5
      let bP : ℂ[X] :=
        C b0 + C b1 * X + C b2 * X ^ 2 + C b3 * X ^ 3
      have hab : aP * p1Poly u + bP * p2Poly v = 0 := by
        apply Polynomial.funext
        intro t
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_zero,
          p1Poly_eval, p2Poly_eval]
        have haP : aP.eval t = aFinC 0 u v + aFinC 1 u v * t + aFinC 2 u v * t ^ 2 +
            aFinC 3 u v * t ^ 3 + aFinC 4 u v * t ^ 4 + aFinC 5 u v * t ^ 5 := by
          simp [aP, ha0, ha1, ha2, ha3, ha4, ha5]
        have hbP : bP.eval t = bFinC 0 u v + bFinC 1 u v * t + bFinC 2 u v * t ^ 2 +
            bFinC 3 u v * t ^ 3 := by
          simp [bP, hb0, hb1, hb2, hb3]
        rw [haP, hbP, prs_bezout_identity u v t, hp, mul_zero]
      have hbP_ne : bP ≠ 0 := by
        intro h0
        have hc0 : bFinC 0 u v = 0 := by
          have hk := congrArg (fun p : ℂ[X] => p.coeff 0) h0
          simp only [bP, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hk
          rw [← hb0]; simpa using hk
        have hc1 : bFinC 1 u v = 0 := by
          have hk := congrArg (fun p : ℂ[X] => p.coeff 1) h0
          simp only [bP, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hk
          rw [← hb1]; simpa using hk
        have hc2 : bFinC 2 u v = 0 := by
          have hk := congrArg (fun p : ℂ[X] => p.coeff 2) h0
          simp only [bP, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hk
          rw [← hb2]; simpa using hk
        have hc3 : bFinC 3 u v = 0 := by
          have hk := congrArg (fun p : ℂ[X] => p.coeff 3) h0
          simp only [bP, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hk
          rw [← hb3]; simpa using hk
        obtain ⟨hU8, hLin⟩ := bFin_all_zero_implies_u8_lin hu hc0 hc1 hc2 hc3
        exact u8_and_lin_impossible huv hj hU8 hLin
      have hp1_deg : (p1Poly u).natDegree = 4 := by
        have hle : (p1Poly u).natDegree ≤ 4 := by unfold p1Poly; compute_degree!
        have hc4 : (p1Poly u).coeff 4 = u - 169 := by
          unfold p1Poly
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
        have hge : 4 ≤ (p1Poly u).natDegree :=
          Polynomial.le_natDegree_of_ne_zero (hc4 ▸ sub_ne_zero.mpr hu)
        omega
      have hp1_ne : p1Poly u ≠ 0 := by
        intro h0; have := congrArg Polynomial.natDegree h0; rw [hp1_deg] at this; simp at this
      have hbP_deg : bP.natDegree < (p1Poly u).natDegree := by
        have hle : bP.natDegree ≤ 3 := by dsimp [bP]; compute_degree!
        omega
      obtain ⟨t, ht1, ht2⟩ := exists_common_root_of_bezout hab (Or.inr hbP_ne) hp1_ne
        (p2Poly_ne_zero v) hbP_deg
      rw [p1Poly_eval] at ht1
      rw [p2Poly_eval] at ht2
      exact ⟨t, ht1, ht2⟩
  obtain ⟨t, hp1, hp2⟩ := hex_root
  have hdu := duT_ne_zero_of_p1UT hp1
  obtain ⟨hu_eq, hv_eq⟩ := uv_eq_of_p1_p2 hp1 hp2
  have ht_ne : t ≠ 0 := by
    intro ht0
    apply huv
    rw [hu_eq, hv_eq, ht0]
    have hdu0 : duT (0 : ℂ) ≠ 0 := ht0 ▸ hdu
    have hsub := uv_cube_sub_sq_eq (0 : ℂ) hdu0
    simp only [mul_zero, zero_div] at hsub
    exact sub_eq_zero.mp hsub
  have hj_t : j13Num t = (j : ℂ) * t := by
    rw [hu_eq, hv_eq] at hj
    exact j13Num_eq_of_uv_j hdu hj
  have hd0 := d0_mul_t_eq_n0 t hdu
  have hd1 := d1_mul_t_eq_n1 t hdu
  rw [← hu_eq, ← hv_eq] at hd0 hd1
  have hdnz : d0UV u v ≠ 0 ∨ d1UV u v ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hcomb := neg3_d0_sub_5_d1_eq_g16 t hdu
    rw [← hu_eq, ← hv_eq, hboth.1, hboth.2] at hcomb
    simp only [mul_zero, sub_zero] at hcomb
    have h1 : t ^ 2 + 5 * t + 13 ≠ 0 := left_ne_zero_of_mul hdu
    have h2 : t ^ 2 + 6 * t + 13 ≠ 0 := right_ne_zero_of_mul hdu
    have hden : (t ^ 2 + 5 * t + 13) ^ 5 * (t ^ 2 + 6 * t + 13) ^ 4 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 5 h1) (pow_ne_zero 4 h2)
    have hnum : (70583547826688 : ℂ) * g16T t = 0 := (div_eq_zero_iff.mp hcomb.symm).resolve_right hden
    have hg0 : g16T t = 0 := (mul_eq_zero.mp hnum).resolve_left (by norm_num)
    exact g16T_ne_zero_of_j13Num ht_ne hj_t hg0
  exact ⟨t, ht_ne, hu_eq, hv_eq, hj_t, hd0, hd1, hdnz⟩

/-! ## Connecting `pHom` / `pHomPoly.derivative` to `pUV` / `dWtUV` -/

private lemma pHom_eq_g14_mul_pUV {e4 e6 g : ℂ} (hg : g ≠ 0) :
    pHom e4 e6 g = g ^ 14 * pUV (e4 / g ^ 2) (e6 / g ^ 3) := by
  unfold pHom pUV
  field_simp [hg]

private lemma pHomPoly_deriv_eq_dWtUV {e4 e6 g : ℂ} (hg : g ≠ 0) (hp : pHom e4 e6 g = 0) :
    g * (pHomPoly e4 e6).derivative.eval g = -g ^ 14 * dWtUV (e4 / g ^ 2) (e6 / g ^ 3) := by
  have hd : (pHomPoly e4 e6).derivative.eval g =
      82134 * e4 ^ 6 * g + 1944 * e4 ^ 5 * e6 - 142919244 * e4 ^ 5 * g ^ 3 +
      8067384 * e4 ^ 4 * e6 * g ^ 2 + 820605798090 * e4 ^ 4 * g ^ 5 +
      339352 * e4 ^ 3 * e6 ^ 2 * g + 54802846800 * e4 ^ 3 * e6 * g ^ 4 +
      52089300920176 * e4 ^ 3 * g ^ 7 +
      2592 * e4 ^ 2 * e6 ^ 3 + 2280538728 * e4 ^ 2 * e6 ^ 2 * g ^ 3 +
      18785400025392 * e4 ^ 2 * e6 * g ^ 6 + 8598234136622130 * e4 ^ 2 * g ^ 9 +
      41760576 * e4 * e6 ^ 3 * g ^ 2 + 443796126696 * e4 * e6 ^ 2 * g ^ 5 +
      1587366302145624 * e4 * e6 * g ^ 8 + 52840057057786908 * e4 * g ^ 11 +
      281216 * e6 ^ 4 * g + 6950604960 * e6 ^ 3 * g ^ 4 +
      151419199354904 * e6 ^ 2 * g ^ 7 + 29807211673623384 * e6 * g ^ 10 -
      114486790291871634 * g ^ 13 := by
    unfold pHomPoly
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero, Polynomial.eval_one]
    ring
  rw [hd]
  have hid : g * (82134 * e4 ^ 6 * g + 1944 * e4 ^ 5 * e6 - 142919244 * e4 ^ 5 * g ^ 3 +
      8067384 * e4 ^ 4 * e6 * g ^ 2 + 820605798090 * e4 ^ 4 * g ^ 5 +
      339352 * e4 ^ 3 * e6 ^ 2 * g + 54802846800 * e4 ^ 3 * e6 * g ^ 4 +
      52089300920176 * e4 ^ 3 * g ^ 7 +
      2592 * e4 ^ 2 * e6 ^ 3 + 2280538728 * e4 ^ 2 * e6 ^ 2 * g ^ 3 +
      18785400025392 * e4 ^ 2 * e6 * g ^ 6 + 8598234136622130 * e4 ^ 2 * g ^ 9 +
      41760576 * e4 * e6 ^ 3 * g ^ 2 + 443796126696 * e4 * e6 ^ 2 * g ^ 5 +
      1587366302145624 * e4 * e6 * g ^ 8 + 52840057057786908 * e4 * g ^ 11 +
      281216 * e6 ^ 4 * g + 6950604960 * e6 ^ 3 * g ^ 4 +
      151419199354904 * e6 ^ 2 * g ^ 7 + 29807211673623384 * e6 * g ^ 10 -
      114486790291871634 * g ^ 13) =
      14 * pHom e4 e6 g - g ^ 14 * dWtUV (e4 / g ^ 2) (e6 / g ^ 3) := by
    unfold pHom dWtUV
    field_simp [hg]
    ring
  rw [hid, hp]
  ring

/-! ## Main Stage 1 non-CM theorem -/

set_option maxHeartbeats 800000 in
theorem stage1_nonCM_reduction
    (hQf : ∀ (x y z : ℚ), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → qfPoly x y z = 0 → IsSevenPt x y z)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hncm : ¬ E.HasComplexMultiplication)
    (hSplit : HasSplitCartan13 E) : ∃ n : ℤ, E.j = (n : ℚ) := by
  obtain ⟨τ, u₀, v₀, hj, hτ, hindep, hgal⟩ :=
    exists_splitCartan_galois_lines E hncm hSplit
  have he4_ne : E₄ τ ≠ 0 := (mul_ne_zero_iff.mp hτ.E₄_mul_E₆_ne_zero).1
  have he6_ne : E₆ τ ≠ 0 := (mul_ne_zero_iff.mp hτ.E₄_mul_E₆_ne_zero).2
  have hΔ_ne : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hrelΔ : 1728 * discriminant τ = E₄ τ ^ 3 - E₆ τ ^ 2 := by
    have h1 := discriminant_eq_E₄_cube_sub_E₆_sq τ
    linear_combination 1728 * h1
  have hj_eq_ratio : E₄ τ ^ 3 = (E.j : ℂ) * discriminant τ := by
    have h1 := jInvariant_mul_discriminant τ
    rw [hj] at h1
    exact h1.symm
  have hj_sub_eq : E₆ τ ^ 2 = ((E.j : ℂ) - 1728) * discriminant τ := by
    linear_combination hrelΔ + hj_eq_ratio
  -- Associated (u, v) for any nonzero w : Fin 2 → ZMod 13
  let uOf (w : Fin 2 → ZMod 13) : ℂ := E₄ τ / (gForm w 1 τ) ^ 2
  let vOf (w : Fin 2 → ZMod 13) : ℂ := E₆ τ / (gForm w 1 τ) ^ 3
  have huv_props : ∀ {w : Fin 2 → ZMod 13}, w ≠ 0 →
      pUV (uOf w) (vOf w) = 0 ∧ (uOf w) ^ 3 ≠ (vOf w) ^ 2 ∧
      1728 * (uOf w) ^ 3 = (E.j : ℂ) * ((uOf w) ^ 3 - (vOf w) ^ 2) := by
    intro w hw
    have hg_ne : gForm w 1 τ ≠ 0 := gForm_ne_zero_of_nonCM hτ hw
    have hp0 := pHom_eval_eq_zero hw τ
    rw [pHom_eq_g14_mul_pUV hg_ne] at hp0
    have hpuv : pUV (uOf w) (vOf w) = 0 :=
      (mul_eq_zero.mp hp0).resolve_left (pow_ne_zero 14 hg_ne)
    have hdiff : (uOf w) ^ 3 - (vOf w) ^ 2 = 1728 * discriminant τ / (gForm w 1 τ) ^ 6 := by
      dsimp [uOf, vOf]
      field_simp [hg_ne]
      linear_combination -hrelΔ
    have hdiff_ne : (uOf w) ^ 3 ≠ (vOf w) ^ 2 := by
      intro h0
      have hz := sub_eq_zero.mpr h0
      rw [hdiff] at hz
      have hnum : (1728 : ℂ) * discriminant τ = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 6 hg_ne)
      exact mul_ne_zero (by norm_num) hΔ_ne hnum
    have hj_uv : 1728 * (uOf w) ^ 3 = (E.j : ℂ) * ((uOf w) ^ 3 - (vOf w) ^ 2) := by
      rw [hdiff]
      dsimp [uOf]
      field_simp [hg_ne]
      linear_combination hj_eq_ratio
    exact ⟨hpuv, hdiff_ne, hj_uv⟩
  -- Galois equivariance of uOf and vOf via weight-0 arithmetic form F₀(w) = E₄ E₆ g / Δ
  have huv_gal : ∀ (σ : Gal(ℂ/ℚ)) (M : MatMod 13), IsGaloisMatrix σ.toRingEquiv τ τ M →
      ∀ {w : Fin 2 → ZMod 13}, w ≠ 0 →
        σ (uOf w) = uOf (M *ᵥ w) ∧ σ (vOf w) = vOf (M *ᵥ w) := by
    intro σ M hM w hw
    have hMw : M *ᵥ w ≠ 0 := by
      rw [← mulVec_zero M]
      intro h0; exact hw (mulVec_injective_of_isUnit hM.isUnit h0)
    have hg_ne : gForm w 1 τ ≠ 0 := gForm_ne_zero_of_nonCM hτ hw
    have hgM_ne : gForm (M *ᵥ w) 1 τ ≠ 0 := gForm_ne_zero_of_nonCM hτ hMw
    obtain ⟨F, hF, hF_eq⟩ := (GLine_mem_arithmeticForms w).exists_apply_eq_mul_div 1 1 1 rfl
    have hmapF : σ (F 1 τ) = F M τ := by
      simpa using hM.map_apply hF 1
    let c13 : ℂ := 13 * 78 ^ 2
    have hc13_ne : c13 ≠ 0 := by dsimp [c13]; norm_num
    have hF1 : F 1 τ = c13 * (E₄ τ * E₆ τ * gForm w 1 τ / discriminant τ) := by
      rw [hF_eq 1 τ]
      have hG : GLine w 1 τ = c13 * gForm w 1 τ := by
        change GLine w 1 τ = c13 * (c13⁻¹ * GLine w 1 τ); field_simp [hc13_ne]
      rw [hG]; ring
    have hFM : F M τ = c13 * (E₄ τ * E₆ τ * gForm (M *ᵥ w) 1 τ / discriminant τ) := by
      rw [hF_eq M τ]
      have hG : GLine w M τ = c13 * gForm (M *ᵥ w) 1 τ := by
        rw [GLine_apply_mat]
        change GLine (M *ᵥ w) 1 τ = c13 * (c13⁻¹ * GLine (M *ᵥ w) 1 τ); field_simp [hc13_ne]
      rw [hG]; ring
    let f0 (v : Fin 2 → ZMod 13) : ℂ := E₄ τ * E₆ τ * gForm v 1 τ / discriminant τ
    have hf0_map : σ (f0 w) = f0 (M *ᵥ w) := by
      rw [hF1, hFM, map_mul] at hmapF
      have hσc : σ c13 = c13 := by dsimp [c13]; simp only [map_mul, map_pow, map_ofNat]
      rw [hσc] at hmapF
      exact mul_left_cancel₀ hc13_ne hmapF
    have hf0_ne : f0 w ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero he4_ne he6_ne) hg_ne) hΔ_ne
    have hf0M_ne : f0 (M *ᵥ w) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero he4_ne he6_ne) hgM_ne) hΔ_ne
    have hu_f0 : ∀ (v : Fin 2 → ZMod 13), gForm v 1 τ ≠ 0 →
        uOf v = (E.j : ℂ) * ((E.j : ℂ) - 1728) / (f0 v) ^ 2 := by
      intro v hgv
      have hfv : f0 v ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero he4_ne he6_ne) hgv) hΔ_ne
      dsimp [uOf, f0]
      field_simp [hgv, he4_ne, he6_ne, hΔ_ne]
      have hmul : E₄ τ ^ 3 * E₆ τ ^ 2 = (E.j : ℂ) * ((E.j : ℂ) - 1728) * discriminant τ ^ 2 := by
        rw [hj_eq_ratio, hj_sub_eq]; ring
      linear_combination hmul
    have hv_f0 : ∀ (v : Fin 2 → ZMod 13), gForm v 1 τ ≠ 0 →
        vOf v = (E.j : ℂ) * ((E.j : ℂ) - 1728) ^ 2 / (f0 v) ^ 3 := by
      intro v hgv
      have hfv : f0 v ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero he4_ne he6_ne) hgv) hΔ_ne
      dsimp [vOf, f0]
      field_simp [hgv, he4_ne, he6_ne, hΔ_ne]
      have hmul : E₄ τ ^ 3 * (E₆ τ ^ 2) ^ 2 =
          (E.j : ℂ) * ((E.j : ℂ) - 1728) ^ 2 * discriminant τ ^ 3 := by
        rw [hj_eq_ratio, hj_sub_eq]; ring
      linear_combination hmul
    have hσj : σ (E.j : ℂ) = (E.j : ℂ) := σ.commutes E.j
    constructor
    · rw [hu_f0 w hg_ne, hu_f0 (M *ᵥ w) hgM_ne, map_div₀, map_mul, map_sub, map_pow,
        hσj, map_ofNat, hf0_map]
    · rw [hv_f0 w hg_ne, hv_f0 (M *ᵥ w) hgM_ne, map_div₀, map_mul, map_pow, map_sub, map_pow,
        hσj, map_ofNat, hf0_map]
  -- Extract t₁ = t(u₀) and t₂ = t(v₀)
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; have := hindep 1 0 (by simp [h0]); exact (by decide : (1 : ZMod 13) ≠ 0) this.1
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; have := hindep 0 1 (by simp [h0]); exact (by decide : (1 : ZMod 13) ≠ 0) this.2
  obtain ⟨hp1, huv1, hj1⟩ := huv_props hu₀_ne
  obtain ⟨hp2, huv2, hj2⟩ := huv_props hv₀_ne
  obtain ⟨t1, ht1_ne, hu1_eq, hv1_eq, hj1_t, hd0_1, hd1_1, hdnz1⟩ := exists_t_of_pUV hp1 huv1 hj1
  obtain ⟨t2, ht2_ne, hu2_eq, hv2_eq, hj2_t, hd0_2, hd1_2, hdnz2⟩ := exists_t_of_pUV hp2 huv2 hj2
  -- Show t₁ ≠ t₂ using SturmIdentity.pHomPoly_deriv_eq_zero_of_eq + g16T_ne_zero_of_j13Num
  have ht_ne : t1 ≠ t2 := by
    intro hteq
    subst hteq
    have hu_eq : uOf u₀ = uOf v₀ := hu1_eq.trans hu2_eq.symm
    have hv_eq : vOf u₀ = vOf v₀ := hv1_eq.trans hv2_eq.symm
    have hg1 : gForm u₀ 1 τ ≠ 0 := gForm_ne_zero_of_nonCM hτ hu₀_ne
    have hg2 : gForm v₀ 1 τ ≠ 0 := gForm_ne_zero_of_nonCM hτ hv₀_ne
    have hg_sq : (gForm u₀ 1 τ) ^ 2 = (gForm v₀ 1 τ) ^ 2 := by
      change E₄ τ / (gForm u₀ 1 τ) ^ 2 = E₄ τ / (gForm v₀ 1 τ) ^ 2 at hu_eq
      generalize hx : gForm u₀ 1 τ = x at hg1 hu_eq
      generalize hy : gForm v₀ 1 τ = y at hg2 hu_eq
      have h1 : E₄ τ * y ^ 2 = E₄ τ * x ^ 2 := by
        have := (div_eq_div_iff (pow_ne_zero 2 hg1) (pow_ne_zero 2 hg2)).mp hu_eq
        exact this
      exact (mul_left_cancel₀ he4_ne h1).symm
    have hg_cu : (gForm u₀ 1 τ) ^ 3 = (gForm v₀ 1 τ) ^ 3 := by
      change E₆ τ / (gForm u₀ 1 τ) ^ 3 = E₆ τ / (gForm v₀ 1 τ) ^ 3 at hv_eq
      generalize hx : gForm u₀ 1 τ = x at hg1 hv_eq
      generalize hy : gForm v₀ 1 τ = y at hg2 hv_eq
      have h1 : E₆ τ * y ^ 3 = E₆ τ * x ^ 3 := by
        have := (div_eq_div_iff (pow_ne_zero 3 hg1) (pow_ne_zero 3 hg2)).mp hv_eq
        exact this
      exact (mul_left_cancel₀ he6_ne h1).symm
    have hg_eq : gForm u₀ 1 τ = gForm v₀ 1 τ := by
      have hmul : (gForm u₀ 1 τ) ^ 2 * gForm u₀ 1 τ = (gForm u₀ 1 τ) ^ 2 * gForm v₀ 1 τ := by
        calc (gForm u₀ 1 τ) ^ 2 * gForm u₀ 1 τ = (gForm u₀ 1 τ) ^ 3 := by ring
          _ = (gForm v₀ 1 τ) ^ 3 := hg_cu
          _ = (gForm v₀ 1 τ) ^ 2 * gForm v₀ 1 τ := by ring
          _ = (gForm u₀ 1 τ) ^ 2 * gForm v₀ 1 τ := by rw [hg_sq]
      exact mul_left_cancel₀ (pow_ne_zero 2 hg1) hmul
    obtain ⟨i1, c1, hu0_lv⟩ := exists_lineVec_smul hu₀_ne
    obtain ⟨i2, c2, hv0_lv⟩ := exists_lineVec_smul hv₀_ne
    have hij : i1 ≠ i2 := by
      intro hEq; subst hEq
      have hdep := hindep (c2.1) (-(c1.1)) (by
        rw [hu0_lv, hv0_lv, smul_smul, smul_smul, ← add_smul]
        have : c2.1 * c1.1 + -(c1.1) * c2.1 = 0 := by ring
        rw [this, zero_smul])
      have hc2_nz : c2.1 ≠ 0 := by
        intro hz
        have h1 := c2.val_inv
        rw [hz, zero_mul] at h1
        exact (by decide : (0 : ZMod 13) ≠ 1) h1
      exact hc2_nz hdep.1
    have hglv_eq : gForm (lineVec i1) 1 τ = gForm (lineVec i2) 1 τ := by
      have h1 : gForm u₀ 1 τ = gForm (lineVec i1) 1 τ := by rw [hu0_lv, gForm_smul_unit]
      have h2 : gForm v₀ 1 τ = gForm (lineVec i2) 1 τ := by rw [hv0_lv, gForm_smul_unit]
      rw [← h1, ← h2, hg_eq]
    have hderiv := pHomPoly_deriv_eq_zero_of_eq hij hglv_eq
    have hglv_eq' : gForm (lineVec i1) 1 τ = gForm u₀ 1 τ := by rw [hu0_lv, gForm_smul_unit]
    rw [hglv_eq'] at hderiv
    have hdwt_eq := pHomPoly_deriv_eq_dWtUV hg1 (pHom_eval_eq_zero hu₀_ne τ)
    rw [hderiv, mul_zero] at hdwt_eq
    have hdwt0 : dWtUV (uOf u₀) (vOf u₀) = 0 :=
      (mul_eq_zero.mp hdwt_eq.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero 14 hg1))
    have hdu1 : duT t1 ≠ 0 := by
      intro hz
      have hnum_eq : uOf u₀ = nuT t1 / duT t1 := hu1_eq
      -- Wait: obtain duT t1 ≠ 0 directly from hu1_eq and huv1!
      rw [hz, div_zero] at hnum_eq
      -- Actually from uv_eq: better just use duT t1 ≠ 0 from uOf u₀ ≠ 0 (since E₄ τ ≠ 0)!
      have hu_nz : uOf u₀ ≠ 0 := div_ne_zero he4_ne (pow_ne_zero 2 hg1)
      exact hu_nz hnum_eq
    rw [hu1_eq, hv1_eq, dWtUV_eq_g16 t1 hdu1] at hdwt0
    have h1 : t1 ^ 2 + 5 * t1 + 13 ≠ 0 := left_ne_zero_of_mul hdu1
    have h2 : t1 ^ 2 + 6 * t1 + 13 ≠ 0 := right_ne_zero_of_mul hdu1
    have hden : (t1 ^ 2 + 5 * t1 + 13) ^ 8 * (t1 ^ 2 + 6 * t1 + 13) ^ 6 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 8 h1) (pow_ne_zero 6 h2)
    have hg16_0 : g16T t1 = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hdwt0).resolve_right hden)).resolve_left (by norm_num)
    exact g16T_ne_zero_of_j13Num ht1_ne hj1_t hg16_0
  -- Galois action on (t1, t2): every σ ∈ Gal(ℂ/ℚ) either fixes both or swaps them!
  have hgal_t : ∀ σ : Gal(ℂ/ℚ), (σ t1 = t1 ∧ σ t2 = t2) ∨ (σ t1 = t2 ∧ σ t2 = t1) := by
    intro σ
    obtain ⟨M, hM, hcase⟩ := hgal σ
    have hmap_pair : ∀ {a b : Fin 2 → ZMod 13} {ta tb : ℂ},
        a ≠ 0 → (∃ c : (ZMod 13)ˣ, M *ᵥ a = c.1 • b) →
        d0UV (uOf a) (vOf a) * ta = n0UV (uOf a) (vOf a) →
        d1UV (uOf a) (vOf a) * ta = n1UV (uOf a) (vOf a) →
        (d0UV (uOf a) (vOf a) ≠ 0 ∨ d1UV (uOf a) (vOf a) ≠ 0) →
        d0UV (uOf b) (vOf b) * tb = n0UV (uOf b) (vOf b) →
        d1UV (uOf b) (vOf b) * tb = n1UV (uOf b) (vOf b) →
        σ ta = tb := by
      intro a b ta tb ha ⟨c, hc⟩ hd0a hd1a hdnza hd0b hd1b
      obtain ⟨hσu, hσv⟩ := huv_gal σ M hM ha
      have hu_eq : uOf (M *ᵥ a) = uOf b := by dsimp [uOf]; rw [hc, gForm_smul_unit]
      have hv_eq : vOf (M *ᵥ a) = vOf b := by dsimp [vOf]; rw [hc, gForm_smul_unit]
      rw [hu_eq] at hσu; rw [hv_eq] at hσv
      have hmap_d0 : σ (d0UV (uOf a) (vOf a)) = d0UV (uOf b) (vOf b) := by
        unfold d0UV; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hσu, hσv]
      have hmap_n0 : σ (n0UV (uOf a) (vOf a)) = n0UV (uOf b) (vOf b) := by
        unfold n0UV; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hσu, hσv]
      have hmap_d1 : σ (d1UV (uOf a) (vOf a)) = d1UV (uOf b) (vOf b) := by
        unfold d1UV; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hσu, hσv]
      have hmap_n1 : σ (n1UV (uOf a) (vOf a)) = n1UV (uOf b) (vOf b) := by
        unfold n1UV; simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hσu, hσv]
      rcases hdnza with hd0_ne | hd1_ne
      · have hd0b_ne : d0UV (uOf b) (vOf b) ≠ 0 := by
          rw [← hmap_d0]; exact (map_ne_zero_iff σ σ.injective).mpr hd0_ne
        have h1 := congrArg σ hd0a
        rw [map_mul, hmap_d0, hmap_n0, ← hd0b] at h1
        exact mul_left_cancel₀ hd0b_ne h1
      · have hd1b_ne : d1UV (uOf b) (vOf b) ≠ 0 := by
          rw [← hmap_d1]; exact (map_ne_zero_iff σ σ.injective).mpr hd1_ne
        have h1 := congrArg σ hd1a
        rw [map_mul, hmap_d1, hmap_n1, ← hd1b] at h1
        exact mul_left_cancel₀ hd1b_ne h1
    rcases hcase with ⟨α, δ, hMu, hMv⟩ | ⟨β, γ, hMu, hMv⟩
    · left
      exact ⟨hmap_pair hu₀_ne ⟨α, hMu⟩ hd0_1 hd1_1 hdnz1 hd0_1 hd1_1,
             hmap_pair hv₀_ne ⟨δ, hMv⟩ hd0_2 hd1_2 hdnz2 hd0_2 hd1_2⟩
    · right
      exact ⟨hmap_pair hu₀_ne ⟨γ, hMu⟩ hd0_1 hd1_1 hdnz1 hd0_2 hd1_2,
             hmap_pair hv₀_ne ⟨β, hMv⟩ hd0_2 hd1_2 hdnz2 hd0_1 hd1_1⟩
  -- Both t₁, t₂ are algebraic over ℚ (roots of j13Num X - E.j * X)
  let Qj : ℚ[X] :=
    (X ^ 2 + C 5 * X + C 13) * (X ^ 4 + C 7 * X ^ 3 + C 20 * X ^ 2 + C 19 * X + C 1) ^ 3 -
      C E.j * X
  have hQj_ne : Qj ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp [Qj] at hev
  have halg_of_hj : ∀ t : ℂ, j13Num t = (E.j : ℂ) * t → IsAlgebraic ℚ t := fun t ht => by
    refine ⟨Qj, hQj_ne, ?_⟩
    simp only [Qj, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      map_ofNat, map_one]
    unfold j13Num at ht
    have hEj : algebraMap ℚ ℂ E.j = (E.j : ℂ) := rfl
    rw [hEj]
    linear_combination ht
  have halg1 : IsAlgebraic ℚ t1 := halg_of_hj t1 hj1_t
  have halg2 : IsAlgebraic ℚ t2 := halg_of_hj t2 hj2_t
  have hs_fix : ∀ σ : Gal(ℂ/ℚ), σ (t1 + t2) = t1 + t2 := fun σ => by
    rw [map_add]
    rcases hgal_t σ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    ring
  have hp_fix : ∀ σ : Gal(ℂ/ℚ), σ (t1 * t2) = t1 * t2 := fun σ => by
    rw [map_mul]
    rcases hgal_t σ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    ring
  obtain ⟨s, hs⟩ := exists_rat_of_gal_fixed (halg1.add halg2) hs_fix
  obtain ⟨p, hp⟩ := exists_rat_of_gal_fixed (halg1.mul halg2) hp_fix
  exact j_is_int_of_sym_rat hQf ht1_ne ht_ne hj1_t hj2_t hs.symm hp.symm

end BdmtvSplitCartan13.Stage1

end MergedPart4

section MergedPart5

/-!
# Stage 1 Facade: Split Cartan 13-Torsion → Integral `j`-Invariant (Conditional on `Q_f(ℚ)`)

Combines `CMCase.j_is_int_of_hasCM` and `RationalModel.stage1_nonCM_reduction` into the
zero-coupling Stage 1 contract `stage1_moduli_reduction`.
-/

namespace BdmtvSplitCartan13.Stage1

/-- Stage 1 main contract: assuming `Q_f(ℚ)` consists solely of the 7 known rational points
`P₀, ..., P₆`, every elliptic curve `E / ℚ` whose mod-13 Galois representation lies in the
normalizer of a split Cartan subgroup has integral `j`-invariant. -/
theorem stage1_moduli_reduction
    (hQf : ∀ (x y z : ℚ), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → qfPoly x y z = 0 → IsSevenPt x y z)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hSplit : HasSplitCartan13 E) :
    ∃ n : ℤ, E.j = (n : ℚ) := by
  by_cases hcm : E.HasComplexMultiplication
  · exact j_is_int_of_hasCM E hcm
  · exact stage1_nonCM_reduction hQf E hcm hSplit

end BdmtvSplitCartan13.Stage1

end MergedPart5
