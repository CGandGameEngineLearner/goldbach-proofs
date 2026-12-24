import Mathlib
import Conjectures.QuantumProblems.BmvWordLower.Defs

/-!
Raney moment realization via Beta products (Lemma 2) and Courant--Fischer
eigenvalue monotonicity for Hermitian matrices.
-/

open scoped ComplexOrder BigOperators Matrix
open MeasureTheory

noncomputable section
namespace Conjectures.QuantumProblems.BmvWordLower

/-! ## Section 1: Pochhammer products and Beta probability measures -/

private def poch (x : ℝ) (k : ℕ) : ℝ :=
  ∏ r ∈ Finset.range k, (x + (r : ℝ))

private lemma poch_zero (x : ℝ) : poch x 0 = 1 := by
  simp [poch]

private lemma poch_succ (x : ℝ) (k : ℕ) : poch x (k + 1) = poch x k * (x + (k : ℝ)) := by
  simp [poch, Finset.prod_range_succ]

private lemma poch_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < poch x k := by
  unfold poch
  refine Finset.prod_pos fun r _ => ?_
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith

private lemma Gamma_add_nat_eq_poch {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + (k : ℝ)) = poch x k * Real.Gamma x := by
  induction k with
  | zero => simp [poch_zero]
  | succ k ih =>
    have hxk : x + (k : ℝ) ≠ 0 := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxk, ih, poch_succ]
    ring

private lemma prod_nat_shift_factorial (a L : ℕ) :
    ((a.factorial : ℝ) * ∏ j : Fin L, ((a + j.1 + 1 : ℕ) : ℝ)) = ((a + L).factorial : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    simp only [Fin.val_castSucc]
    rw [ih]
    simp only [Fin.val_last, show a + L + 1 = (a + L).succ by omega, Nat.factorial_succ,
      Nat.cast_mul, show a + (L + 1) = (a + L).succ by omega]
    ring

private lemma prod_poch_div_eq (L : ℕ) (hL : 0 < L) (k : ℕ) :
    ∏ j : Fin L, poch (((j.1 + 1 : ℕ) : ℝ) / (L : ℝ)) k =
      ((L * k).factorial : ℝ) / (L : ℝ) ^ (L * k) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  induction k with
  | zero => simp [poch_zero]
  | succ k ih =>
    have hstep : ∏ j : Fin L, poch (((j.1 + 1 : ℕ) : ℝ) / (L : ℝ)) (k + 1) =
        (∏ j : Fin L, poch (((j.1 + 1 : ℕ) : ℝ) / (L : ℝ)) k) *
        ∏ j : Fin L, ((((j.1 + 1 : ℕ) : ℝ) / (L : ℝ)) + (k : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => poch_succ _ k
    rw [hstep, ih]
    have hfac : ∏ j : Fin L, ((((j.1 + 1 : ℕ) : ℝ) / (L : ℝ)) + (k : ℝ)) =
        (∏ j : Fin L, ((L * k + j.1 + 1 : ℕ) : ℝ)) / (L : ℝ) ^ L := by
      have hterm : ∀ j : Fin L,
          (((j.1 + 1 : ℕ) : ℝ) / (L : ℝ)) + (k : ℝ) =
            ((L * k + j.1 + 1 : ℕ) : ℝ) / (L : ℝ) := by
        intro j
        field_simp [hL0]
        push_cast
        ring
      simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hfac, div_mul_div_comm, prod_nat_shift_factorial (L * k) L,
      show L * k + L = L * (k + 1) by ring, ← pow_add, show L * k + L = L * (k + 1) by ring]

private lemma prod_poch_shift_div_eq (m : ℕ) (hm : 0 < m) (k : ℕ) :
    ∏ j : Fin m, poch (((j.1 + 2 : ℕ) : ℝ) / (m : ℝ)) k =
      ((m * k + 1).factorial : ℝ) / (m : ℝ) ^ (m * k) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  induction k with
  | zero => simp [poch_zero]
  | succ k ih =>
    have hstep : ∏ j : Fin m, poch (((j.1 + 2 : ℕ) : ℝ) / (m : ℝ)) (k + 1) =
        (∏ j : Fin m, poch (((j.1 + 2 : ℕ) : ℝ) / (m : ℝ)) k) *
        ∏ j : Fin m, ((((j.1 + 2 : ℕ) : ℝ) / (m : ℝ)) + (k : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => poch_succ _ k
    rw [hstep, ih]
    have hfac : ∏ j : Fin m, ((((j.1 + 2 : ℕ) : ℝ) / (m : ℝ)) + (k : ℝ)) =
        (∏ j : Fin m, (((m * k + 1) + j.1 + 1 : ℕ) : ℝ)) / (m : ℝ) ^ m := by
      have hterm : ∀ j : Fin m,
          (((j.1 + 2 : ℕ) : ℝ) / (m : ℝ)) + (k : ℝ) =
            (((m * k + 1) + j.1 + 1 : ℕ) : ℝ) / (m : ℝ) := by
        intro j
        field_simp [hm0]
        push_cast
        ring
      simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hfac, div_mul_div_comm, prod_nat_shift_factorial (m * k + 1) m,
      show m * k + 1 + m = m * (k + 1) + 1 by ring, ← pow_add,
      show m * k + m = m * (k + 1) by ring]

private lemma real_beta_integrableOn {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ => x ^ (α - 1) * (1 - x) ^ (β - 1)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hconv := Complex.betaIntegral_convergent (u := (α : ℂ)) (v := (β : ℂ))
    (by simpa using hα) (by simpa using hβ)
  have hIoo : IntegrableOn
      (fun x : ℝ => (((x : ℂ) ^ ((α : ℂ) - 1) * (1 - (x : ℂ)) ^ ((β : ℂ) - 1)).re))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (hconv.1.mono_set Set.Ioo_subset_Ioc_self).re
  refine hIoo.congr_fun (fun x hx => ?_) measurableSet_Ioo
  dsimp only
  have hx0 : 0 ≤ x := le_of_lt hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr (le_of_lt hx.2)
  have h1 : (x : ℂ) ^ ((α : ℂ) - 1) = ((x ^ (α - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx0]
  have h2 : (1 - (x : ℂ)) ^ ((β : ℂ) - 1) = (((1 - x) ^ (β - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.ofReal_cpow hx1]
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma real_beta_integral_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (α : ℂ) (β : ℂ)
    (by simpa using hα) (by simpa using hβ)
  have hre_rhs : (Complex.Gamma (α : ℂ) * Complex.Gamma (β : ℂ) /
      Complex.Gamma ((α : ℂ) + (β : ℂ))).re =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [← hre_rhs, ← hbeta, Complex.betaIntegral]
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hEq : Set.EqOn
      (fun x : ℝ => (x : ℂ) ^ ((α : ℂ) - 1) * (1 - (x : ℂ)) ^ ((β : ℂ) - 1))
      (fun x : ℝ => ((x ^ (α - 1) * (1 - x) ^ (β - 1) : ℝ) : ℂ))
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    dsimp only
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr (le_of_lt hx.2)
    have h1 : (x : ℂ) ^ ((α : ℂ) - 1) = ((x ^ (α - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx0]
    have h2 : (1 - (x : ℂ)) ^ ((β : ℂ) - 1) = (((1 - x) ^ (β - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.ofReal_cpow hx1]
    rw [h1, h2, ← Complex.ofReal_mul]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hEq]
  have hof : (∫ x in Set.Ioo (0 : ℝ) 1, ((x ^ (α - 1) * (1 - x) ^ (β - 1) : ℝ) : ℂ)) =
      ((∫ x in Set.Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hof, Complex.ofReal_re]

private def betaDensity (α β : ℝ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (0 : ℝ) 1)
    (fun t => (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
      (t ^ (α - 1) * (1 - t) ^ (β - 1))) x

private lemma betaDensity_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ betaDensity α β x := by
  unfold betaDensity
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    have hG1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hG2 : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hG3 : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (add_pos hα hβ)
    have h1 : 0 ≤ x ^ (α - 1) := Real.rpow_nonneg (le_of_lt hx.1) _
    have h2 : 0 ≤ (1 - x) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt hx.2)) _
    positivity
  · rw [Set.indicator_of_notMem hx]

private lemma betaDensity_measurable (α β : ℝ) : Measurable (betaDensity α β) := by
  unfold betaDensity
  refine Measurable.indicator ?_ measurableSet_Ioo
  fun_prop

private lemma betaDensity_integrable {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (betaDensity α β) volume := by
  unfold betaDensity
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact (real_beta_integrableOn hα hβ).const_mul _

private def betaMeasure (α β : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (betaDensity α β x))

private lemma betaMeasure_isProbability {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaMeasure α β) := by
  constructor
  unfold betaMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (betaDensity_integrable hα hβ)
    (Filter.Eventually.of_forall (betaDensity_nonneg hα hβ))]
  unfold betaDensity
  rw [integral_indicator measurableSet_Ioo, integral_const_mul, real_beta_integral_eq hα hβ]
  have hG1 : Real.Gamma α ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  have hG2 : Real.Gamma β ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hβ)
  have hG3 : Real.Gamma (α + β) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (add_pos hα hβ))
  have h1 : Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β) *
      (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) = 1 := by
    field_simp [hG1, hG2, hG3]
  rw [h1, ENNReal.ofReal_one]

private lemma betaMeasure_compl_Icc_eq_zero {α β : ℝ} :
    betaMeasure α β (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold betaMeasure
  rw [withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx => ?_
  have hnot : x ∉ Set.Ioo (0 : ℝ) 1 := fun h => hx (Set.Ioo_subset_Icc_self h)
  simp [betaDensity, Set.indicator_of_notMem hnot]

private lemma betaMeasure_moment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(betaMeasure α β) = poch α k / poch (α + β) k := by
  unfold betaMeasure
  have hmeas : Measurable (fun x => ENNReal.ofReal (betaDensity α β x)) :=
    (betaDensity_measurable α β).ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume, ENNReal.ofReal (betaDensity α β x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  have hcongr : (fun x : ℝ => (ENNReal.ofReal (betaDensity α β x)).toReal • x ^ k) =
      Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun x : ℝ => (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
          (x ^ (α + (k : ℝ) - 1) * (1 - x) ^ (β - 1))) := by
    funext x
    rw [ENNReal.toReal_ofReal (betaDensity_nonneg hα hβ x), smul_eq_mul]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [betaDensity, Set.indicator_of_mem hx]
      have hx_pos : 0 < x := hx.1
      have hpow : x ^ (α - 1) * x ^ k = x ^ (α + (k : ℝ) - 1) := by
        rw [← Real.rpow_natCast x k, ← Real.rpow_add hx_pos]
        congr 1
        ring
      calc (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
              (x ^ (α - 1) * (1 - x) ^ (β - 1)) * x ^ k
          = (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
              ((x ^ (α - 1) * x ^ k) * (1 - x) ^ (β - 1)) := by ring
        _ = (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) *
              (x ^ (α + (k : ℝ) - 1) * (1 - x) ^ (β - 1)) := by rw [hpow]
    · simp [betaDensity, Set.indicator_of_notMem hx]
  rw [hcongr, integral_indicator measurableSet_Ioo, integral_const_mul]
  have hαk : 0 < α + (k : ℝ) := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  rw [real_beta_integral_eq hαk hβ]
  have hsum : α + (k : ℝ) + β = (α + β) + (k : ℝ) := by ring
  rw [hsum, Gamma_add_nat_eq_poch hα k, Gamma_add_nat_eq_poch (add_pos hα hβ) k]
  have hG1 : Real.Gamma α ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  have hG2 : Real.Gamma β ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hβ)
  have hG3 : Real.Gamma (α + β) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (add_pos hα hβ))
  have hP2 : poch (α + β) k ≠ 0 := ne_of_gt (poch_pos (add_pos hα hβ) k)
  field_simp [hG1, hG2, hG3, hP2]

private def factorMeasure (c e : ℝ) : Measure ℝ :=
  if c < e then betaMeasure c (e - c) else Measure.dirac (1 : ℝ)

private lemma factorMeasure_isProbability {c e : ℝ} (hc : 0 < c) :
    IsProbabilityMeasure (factorMeasure c e) := by
  unfold factorMeasure
  split_ifs with h
  · exact betaMeasure_isProbability hc (sub_pos.mpr h)
  · infer_instance

private lemma factorMeasure_compl_Icc_eq_zero {c e : ℝ} :
    factorMeasure c e (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold factorMeasure
  split_ifs with h
  · exact betaMeasure_compl_Icc_eq_zero
  · rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp

private lemma factorMeasure_moment {c e : ℝ} (hc : 0 < c) (hce : c ≤ e) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(factorMeasure c e) = poch c k / poch e k := by
  unfold factorMeasure
  split_ifs with h
  · have hm := betaMeasure_moment hc (sub_pos.mpr h) k
    rwa [add_sub_cancel] at hm
  · have heq : e = c := le_antisymm (le_of_not_gt h) hce
    subst heq
    rw [integral_dirac' _ _ (by fun_prop), one_pow, div_self (ne_of_gt (poch_pos hc k))]

/-! ## Section 2: Lemma 2 — Raney moment measure -/

theorem exists_raney_measure (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    let N := n + m
    let M_Y : ℝ := ((N : ℝ) ^ N) / ((n : ℝ) ^ n * (m : ℝ) ^ m)
    ∃ μ : MeasureTheory.Measure ℝ,
      MeasureTheory.IsProbabilityMeasure μ ∧
      μ (Set.Icc 0 M_Y)ᶜ = 0 ∧
      ∀ k : ℕ, ∫ y : ℝ, y ^ k ∂μ =
        ((Nat.choose (N * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ) := by
  intro N M_Y
  have hN : 0 < N := Nat.add_pos_left hn m
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMY_pos : 0 < M_Y := by
    dsimp only [M_Y]
    positivity
  let c : Fin N → ℝ := fun j => ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)
  let rawE : Fin N → ℝ := fun idx =>
    if idx.1 < n then ((idx.1 + 1 : ℕ) : ℝ) / (n : ℝ)
    else ((idx.1 - n + 2 : ℕ) : ℝ) / (m : ℝ)
  let e : Fin N → ℝ := rawE ∘ Tuple.sort rawE
  have hc_pos : ∀ j : Fin N, 0 < c j := fun j => by
    dsimp only [c]
    positivity
  have hce : ∀ j : Fin N, c j ≤ e j := by
    intro j
    by_contra hlt
    push Not at hlt
    set u : ℝ := e j
    have hu_nonneg : 0 ≤ u := by
      dsimp only [u, e, Function.comp_apply, rawE]
      split_ifs <;> positivity
    let S : Finset (Fin N) := Finset.univ.filter (fun idx => rawE idx ≤ u)
    have hcard_ge : j.1 + 1 ≤ S.card := by
      let T : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => r ≤ j)
      have hT_card : T.card = j.1 + 1 := by
        have h1 : T = Finset.Iic j := by ext r; simp [T]
        rw [h1, Fin.card_Iic]
      have hsub : T.image (Tuple.sort rawE) ⊆ S := by
        intro idx hidx
        rw [Finset.mem_image] at hidx
        rcases hidx with ⟨r, hr, rfl⟩
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        exact Tuple.monotone_sort rawE hr.2
      calc j.1 + 1 = T.card := hT_card.symm
        _ = (T.image (Tuple.sort rawE)).card :=
            (Finset.card_image_of_injective T (Tuple.sort rawE).injective).symm
        _ ≤ S.card := Finset.card_le_card hsub
    let S1 : Finset (Fin N) := S.filter (fun idx => idx.1 < n)
    let S2 : Finset (Fin N) := S.filter (fun idx => ¬ idx.1 < n)
    have hS_split : S.card = S1.card + S2.card := by
      exact (Finset.card_filter_add_card_filter_not (s := S) (p := fun idx : Fin N => idx.1 < n)).symm
    have hS1_le : S1.card ≤ Nat.floor ((n : ℝ) * u) := by
      have hsub : S1.image (fun idx : Fin N => idx.1) ⊆ Finset.range (Nat.floor ((n : ℝ) * u)) := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨idx, hidx, rfl⟩
        rw [Finset.mem_filter] at hidx
        have hmemS := (Finset.mem_filter.mp hidx.1).2
        have hlt_n : idx.1 < n := hidx.2
        simp only [rawE, hlt_n, ↓reduceIte] at hmemS
        have hle1 : ((idx.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) * u := by
          have := (div_le_iff₀ hnR).mp hmemS
          linarith
        have hle2 : idx.1 + 1 ≤ Nat.floor ((n : ℝ) * u) :=
          Nat.le_floor hle1
        rw [Finset.mem_range]
        omega
      calc S1.card = (S1.image (fun idx : Fin N => idx.1)).card :=
            (Finset.card_image_of_injective S1 Fin.val_injective).symm
        _ ≤ (Finset.range (Nat.floor ((n : ℝ) * u))).card := Finset.card_le_card hsub
        _ = Nat.floor ((n : ℝ) * u) := Finset.card_range _
    have hS2_le : S2.card ≤ Nat.floor ((m : ℝ) * u) := by
      have hsub : S2.image (fun idx : Fin N => idx.1 - n) ⊆ Finset.range (Nat.floor ((m : ℝ) * u)) := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨idx, hidx, rfl⟩
        rw [Finset.mem_filter] at hidx
        have hmemS := (Finset.mem_filter.mp hidx.1).2
        have hge_n : ¬ idx.1 < n := hidx.2
        simp only [rawE, hge_n, ↓reduceIte] at hmemS
        have hle1 : ((idx.1 - n + 2 : ℕ) : ℝ) ≤ (m : ℝ) * u := by
          have := (div_le_iff₀ hmR).mp hmemS
          linarith
        have hle2 : idx.1 - n + 2 ≤ Nat.floor ((m : ℝ) * u) :=
          Nat.le_floor hle1
        rw [Finset.mem_range]
        omega
      have hinj : Set.InjOn (fun idx : Fin N => idx.1 - n) (S2 : Set (Fin N)) := by
        intro a ha b hb hab
        have ha' : n ≤ a.1 := Nat.le_of_not_lt (Finset.mem_filter.mp ha).2
        have hb' : n ≤ b.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hb).2
        apply Fin.ext
        dsimp only at hab
        omega
      calc S2.card = (S2.image (fun idx : Fin N => idx.1 - n)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (Nat.floor ((m : ℝ) * u))).card := Finset.card_le_card hsub
        _ = Nat.floor ((m : ℝ) * u) := Finset.card_range _
    have hcard_le : (j.1 + 1 : ℝ) ≤ (N : ℝ) * u := by
      have hnat : j.1 + 1 ≤ Nat.floor ((n : ℝ) * u) + Nat.floor ((m : ℝ) * u) := by omega
      have hcast : ((j.1 + 1 : ℕ) : ℝ) ≤
          (Nat.floor ((n : ℝ) * u) : ℝ) + (Nat.floor ((m : ℝ) * u) : ℝ) := by
        exact_mod_cast hnat
      have hf1 : (Nat.floor ((n : ℝ) * u) : ℝ) ≤ (n : ℝ) * u :=
        Nat.floor_le (mul_nonneg (le_of_lt hnR) hu_nonneg)
      have hf2 : (Nat.floor ((m : ℝ) * u) : ℝ) ≤ (m : ℝ) * u :=
        Nat.floor_le (mul_nonneg (le_of_lt hmR) hu_nonneg)
      have hsumN : (N : ℝ) = (n : ℝ) + (m : ℝ) := by dsimp [N]; push_cast; ring
      have hjl : (j.1 + 1 : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hjl, hsumN]
      linarith
    have hlt' : (N : ℝ) * u < (j.1 + 1 : ℝ) := by
      have h1 := (lt_div_iff₀ hNR).mp hlt
      have hjl : (j.1 + 1 : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hjl]
      linarith
    linarith
  have : ∀ j : Fin N, IsProbabilityMeasure (factorMeasure (c j) (e j)) :=
    fun j => factorMeasure_isProbability (hc_pos j)
  let π : Measure (Fin N → ℝ) := Measure.pi (fun j : Fin N => factorMeasure (c j) (e j))
  let Y : (Fin N → ℝ) → ℝ := fun ω => M_Y * ∏ j : Fin N, ω j
  have hY_cont : Continuous Y := by
    dsimp only [Y]
    fun_prop
  have hprob : IsProbabilityMeasure (π.map Y) :=
    ⟨by rw [Measure.map_apply hY_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨π.map Y, hprob, ?_, ?_⟩
  · -- Support in [0, M_Y]
    rw [Measure.map_apply hY_cont.measurable measurableSet_Icc.compl]
    let box : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1)
    have hsub : Y ⁻¹' (Set.Icc 0 M_Y)ᶜ ⊆ boxᶜ := by
      intro ω hω hbox
      apply hω
      have hmem : ∀ j : Fin N, 0 ≤ ω j ∧ ω j ≤ 1 := fun j => hbox j (Set.mem_univ j)
      have hprod0 : 0 ≤ ∏ j : Fin N, ω j := Finset.prod_nonneg fun j _ => (hmem j).1
      have hprod1 : ∏ j : Fin N, ω j ≤ 1 := by
        have gen : ∀ s : Finset (Fin N), ∏ j ∈ s, ω j ≤ 1 := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih =>
            rw [Finset.prod_cons]
            have h0 : 0 ≤ ∏ j ∈ s, ω j := Finset.prod_nonneg fun j _ => (hmem j).1
            nlinarith [(hmem a).1, (hmem a).2]
        exact gen Finset.univ
      refine ⟨mul_nonneg (le_of_lt hMY_pos) hprod0, ?_⟩
      calc Y ω = M_Y * ∏ j : Fin N, ω j := rfl
        _ ≤ M_Y * 1 := mul_le_mul_of_nonneg_left hprod1 (le_of_lt hMY_pos)
        _ = M_Y := mul_one M_Y
    have hbox_meas : MeasurableSet box :=
      MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
    have hbox_one : π box = 1 := by
      dsimp only [π, box]
      rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun j _ => ?_
      exact (prob_compl_eq_zero_iff measurableSet_Icc).mp factorMeasure_compl_Icc_eq_zero
    have hcompl_zero : π boxᶜ = 0 :=
      (prob_compl_eq_zero_iff hbox_meas).mpr hbox_one
    exact measure_mono_null hsub hcompl_zero
  · -- Moments
    intro k
    have hpow_cont : Continuous (fun y : ℝ => y ^ k) := continuous_pow k
    rw [integral_map hY_cont.measurable.aemeasurable hpow_cont.aestronglyMeasurable]
    have hYk : (fun ω : Fin N → ℝ => (Y ω) ^ k) =
        (fun ω : Fin N → ℝ => M_Y ^ k * ∏ j : Fin N, (ω j) ^ k) := by
      funext ω
      dsimp only [Y]
      rw [mul_pow, Finset.prod_pow]
    rw [hYk, integral_const_mul]
    have hprod_int :
        (∫ ω : Fin N → ℝ, ∏ j : Fin N, (ω j) ^ k ∂π) =
          ∏ j : Fin N, ∫ x : ℝ, x ^ k ∂(factorMeasure (c j) (e j)) :=
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin N) (x : ℝ) => x ^ k)
    rw [hprod_int]
    simp_rw [fun j => factorMeasure_moment (hc_pos j) (hce j) k]
    rw [Finset.prod_div_distrib]
    have hnum : ∏ j : Fin N, poch (c j) k = ((N * k).factorial : ℝ) / (N : ℝ) ^ (N * k) :=
      prod_poch_div_eq N hN k
    have hden_perm : ∏ j : Fin N, poch (e j) k = ∏ idx : Fin N, poch (rawE idx) k :=
      Equiv.prod_comp (Tuple.sort rawE) (fun idx => poch (rawE idx) k)
    have hden_split : ∏ idx : Fin N, poch (rawE idx) k =
        (∏ i : Fin n, poch (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) k) *
        (∏ i : Fin m, poch (((i.1 + 2 : ℕ) : ℝ) / (m : ℝ)) k) := by
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [rawE]
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [rawE]
    rw [hnum, hden_perm, hden_split, prod_poch_div_eq n hn k, prod_poch_shift_div_eq m hm k]
    have hMYk : M_Y ^ k = (N : ℝ) ^ (N * k) / ((n : ℝ) ^ (n * k) * (m : ℝ) ^ (m * k)) := by
      dsimp only [M_Y]
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [hMYk]
    have hchoose : ((Nat.choose (N * k) (n * k) : ℕ) : ℝ) *
        ((n * k).factorial : ℝ) * ((m * k).factorial : ℝ) = ((N * k).factorial : ℝ) := by
      have h1 : Nat.choose (N * k) (n * k) * (n * k).factorial * (m * k).factorial =
          (N * k).factorial := by
        have hsub : N * k - n * k = m * k := by dsimp [N]; rw [Nat.add_mul]; omega
        rw [← hsub]
        exact Nat.choose_mul_factorial_mul_factorial (by dsimp [N]; rw [Nat.add_mul]; omega)
      exact_mod_cast h1
    have hmk1 : ((m * k + 1).factorial : ℝ) = ((m * k + 1 : ℕ) : ℝ) * ((m * k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (m * k)
    have hNpow : (N : ℝ) ^ (N * k) ≠ 0 := pow_ne_zero _ (ne_of_gt hNR)
    have hnpow : (n : ℝ) ^ (n * k) ≠ 0 := pow_ne_zero _ (ne_of_gt hnR)
    have hmpow : (m : ℝ) ^ (m * k) ≠ 0 := pow_ne_zero _ (ne_of_gt hmR)
    have hnf : ((n * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmf : ((m * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmk1_ne : ((m * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [hmk1, ← hchoose]
    field_simp [hNpow, hnpow, hmpow, hnf, hmf, hmk1_ne]

/-! ## Section 3: Courant--Fischer eigenvalue monotonicity -/

private lemma rayleigh_eq_sum_eigenvalues {d : ℕ} {M : Mat d} (hM : M.IsHermitian)
    (v : EuclideanSpace ℂ (Fin d)) :
    (star (⇑v) ⬝ᵥ (M *ᵥ ⇑v)).re =
      ∑ i : Fin d, hM.eigenvalues i * ‖hM.eigenvectorBasis.repr v i‖ ^ 2 := by
  let b := hM.eigenvectorBasis
  have hMb : ∀ i : Fin d, M *ᵥ ⇑(b i) = (hM.eigenvalues i : ℂ) • ⇑(b i) := by
    intro i
    dsimp only [b]
    rw [hM.mulVec_eigenvectorBasis i]
    funext x
    simp [Complex.real_smul]
  have hv_sum : v = ∑ i : Fin d, b.repr v i • b i := (b.sum_repr v).symm
  have hv_fun : (⇑v : Fin d → ℂ) = ∑ i : Fin d, b.repr v i • ⇑(b i) := by
    conv_lhs => rw [hv_sum]
    funext x
    simp [Finset.sum_apply]
  have hMv : M *ᵥ ⇑v = ∑ i : Fin d, (b.repr v i * (hM.eigenvalues i : ℂ)) • ⇑(b i) := by
    rw [hv_fun, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hMb i, smul_smul]
  have hdot_orth : ∀ i k : Fin d,
      star (⇑(b i)) ⬝ᵥ ⇑(b k) = if i = k then (1 : ℂ) else 0 := by
    intro i k
    have hinner : @inner ℂ _ _ (b i) (b k) = if i = k then (1 : ℂ) else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    rw [dotProduct_comm]
    exact hinner
  have hstar_v : star (⇑v) = ∑ i : Fin d, star (b.repr v i) • star (⇑(b i)) := by
    rw [hv_fun]
    funext x
    simp [Finset.sum_apply, star_sum, star_mul, mul_comm]
  rw [hstar_v, hMv, sum_dotProduct]
  have hinner_sum : ∑ i : Fin d,
      (star (b.repr v i) • star (⇑(b i))) ⬝ᵥ
        ∑ k : Fin d, (b.repr v k * (hM.eigenvalues k : ℂ)) • ⇑(b k) =
      ∑ i : Fin d, (star (b.repr v i) * b.repr v i) * (hM.eigenvalues i : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum]
    rw [Finset.sum_eq_single i]
    · rw [smul_dotProduct, dotProduct_smul, hdot_orth i i]
      simp [smul_eq_mul, mul_assoc]
    · intro k _ hki
      rw [smul_dotProduct, dotProduct_smul, hdot_orth i k]
      simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hinner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnorm : star (b.repr v i) * b.repr v i = ((‖b.repr v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

theorem sortedEigenvalues_mono_of_le {d : ℕ} {M₁ M₂ : Mat d}
    (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (hle : (M₂ - M₁).PosSemidef) :
    ∀ j : Fin d, sortedEigenvalues h₁ j ≤ sortedEigenvalues h₂ j := by
  intro j
  let e₁ := Tuple.sort h₁.eigenvalues
  let e₂ := Tuple.sort h₂.eigenvalues
  let v₁ : Fin d → EuclideanSpace ℂ (Fin d) := fun i => h₁.eigenvectorBasis (e₁ i)
  let v₂ : Fin d → EuclideanSpace ℂ (Fin d) := fun i => h₂.eigenvectorBasis (e₂ i)
  let S₁ : Set (Fin d) := {i : Fin d | j ≤ i}
  let S₂ : Set (Fin d) := {i : Fin d | i ≤ j}
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ (v₁ '' S₁)
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ (v₂ '' S₂)
  have hv₁_li : LinearIndependent ℂ v₁ :=
    h₁.eigenvectorBasis.orthonormal.linearIndependent.comp e₁ e₁.injective
  have hv₂_li : LinearIndependent ℂ v₂ :=
    h₂.eigenvectorBasis.orthonormal.linearIndependent.comp e₂ e₂.injective
  have hU_dim : Module.finrank ℂ U = d - j.1 := by
    have hli : LinearIndependent ℂ (fun i : S₁ => v₁ i.1) :=
      hv₁_li.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun i : S₁ => v₁ i.1) = v₁ '' S₁ := by
      ext x; simp
    rw [show U = Submodule.span ℂ (Set.range (fun i : S₁ => v₁ i.1)) by rw [hrange]]
    rw [finrank_span_eq_card hli]
    have hcard : Fintype.card S₁ = (Finset.Ici j).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x => ⟨x.1, Finset.mem_Ici.mpr x.2⟩
          invFun := fun x => ⟨x.1, Finset.mem_Ici.mp x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard, Fin.card_Ici]
  have hV_dim : Module.finrank ℂ V = j.1 + 1 := by
    have hli : LinearIndependent ℂ (fun i : S₂ => v₂ i.1) :=
      hv₂_li.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun i : S₂ => v₂ i.1) = v₂ '' S₂ := by
      ext x; simp
    rw [show V = Submodule.span ℂ (Set.range (fun i : S₂ => v₂ i.1)) by rw [hrange]]
    rw [finrank_span_eq_card hli]
    have hcard : Fintype.card S₂ = (Finset.Iic j).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x => ⟨x.1, Finset.mem_Iic.mpr x.2⟩
          invFun := fun x => ⟨x.1, Finset.mem_Iic.mp x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard, Fin.card_Iic]
  have hinf_pos : 0 < Module.finrank ℂ ↥(U ⊓ V) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U V
    have hsup : Module.finrank ℂ ↥(U ⊔ V) ≤ d := by
      calc Module.finrank ℂ ↥(U ⊔ V)
          ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.finrank_le _
        _ = d := by simp
    have hjlt : j.1 < d := j.2
    omega
  have hinf_ne : (U ⊓ V : Submodule ℂ (EuclideanSpace ℂ (Fin d))) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  have hvU : v ∈ U := hv_mem.1
  have hvV : v ∈ V := hv_mem.2
  have hrepr1_zero : ∀ i : Fin d, i < j → h₁.eigenvectorBasis.repr v (e₁ i) = 0 := by
    intro i hi
    rw [OrthonormalBasis.repr_apply_apply]
    refine Submodule.span_induction
      (p := fun w _ => @inner ℂ _ _ (h₁.eigenvectorBasis (e₁ i)) w = 0) ?_ ?_ ?_ ?_ hvU
    · rintro _ ⟨k, hk, rfl⟩
      have hne : e₁ i ≠ e₁ k := fun h => ne_of_lt (lt_of_lt_of_le hi hk) (e₁.injective h)
      rw [orthonormal_iff_ite.mp h₁.eigenvectorBasis.orthonormal (e₁ i) (e₁ k)]
      simp [hne]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
  have hrepr2_zero : ∀ i : Fin d, j < i → h₂.eigenvectorBasis.repr v (e₂ i) = 0 := by
    intro i hi
    rw [OrthonormalBasis.repr_apply_apply]
    refine Submodule.span_induction
      (p := fun w _ => @inner ℂ _ _ (h₂.eigenvectorBasis (e₂ i)) w = 0) ?_ ?_ ?_ ?_ hvV
    · rintro _ ⟨k, hk, rfl⟩
      have hne : e₂ i ≠ e₂ k := fun h => ne_of_gt (lt_of_le_of_lt hk hi) (e₂.injective h)
      rw [orthonormal_iff_ite.mp h₂.eigenvectorBasis.orthonormal (e₂ i) (e₂ k)]
      simp [hne]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
  have hnorm_sum1 : ∑ i : Fin d, ‖h₁.eigenvectorBasis.repr v (e₁ i)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Equiv.sum_comp e₁ (fun k => ‖h₁.eigenvectorBasis.repr v k‖ ^ 2)]
    have h1 := h₁.eigenvectorBasis.repr.norm_map v
    rw [← h1, EuclideanSpace.norm_sq_eq]
  have hnorm_sum2 : ∑ i : Fin d, ‖h₂.eigenvectorBasis.repr v (e₂ i)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Equiv.sum_comp e₂ (fun k => ‖h₂.eigenvectorBasis.repr v k‖ ^ 2)]
    have h2 := h₂.eigenvectorBasis.repr.norm_map v
    rw [← h2, EuclideanSpace.norm_sq_eq]
  have hray1 : (star (⇑v) ⬝ᵥ (M₁ *ᵥ ⇑v)).re =
      ∑ i : Fin d, sortedEigenvalues h₁ i * ‖h₁.eigenvectorBasis.repr v (e₁ i)‖ ^ 2 := by
    rw [rayleigh_eq_sum_eigenvalues h₁ v]
    symm
    exact Equiv.sum_comp e₁ (fun k => h₁.eigenvalues k * ‖h₁.eigenvectorBasis.repr v k‖ ^ 2)
  have hray2 : (star (⇑v) ⬝ᵥ (M₂ *ᵥ ⇑v)).re =
      ∑ i : Fin d, sortedEigenvalues h₂ i * ‖h₂.eigenvectorBasis.repr v (e₂ i)‖ ^ 2 := by
    rw [rayleigh_eq_sum_eigenvalues h₂ v]
    symm
    exact Equiv.sum_comp e₂ (fun k => h₂.eigenvalues k * ‖h₂.eigenvectorBasis.repr v k‖ ^ 2)
  have hlow : sortedEigenvalues h₁ j * ‖v‖ ^ 2 ≤ (star (⇑v) ⬝ᵥ (M₁ *ᵥ ⇑v)).re := by
    rw [hray1, ← hnorm_sum1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hij : j ≤ i
    · exact mul_le_mul_of_nonneg_right (sortedEigenvalues_monotone h₁ hij) (sq_nonneg _)
    · have h0 := hrepr1_zero i (lt_of_not_ge hij)
      rw [h0]
      simp
  have hhigh : (star (⇑v) ⬝ᵥ (M₂ *ᵥ ⇑v)).re ≤ sortedEigenvalues h₂ j * ‖v‖ ^ 2 := by
    rw [hray2, ← hnorm_sum2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hij : i ≤ j
    · exact mul_le_mul_of_nonneg_right (sortedEigenvalues_monotone h₂ hij) (sq_nonneg _)
    · have h0 := hrepr2_zero i (lt_of_not_ge hij)
      rw [h0]
      simp
  have hdiff : 0 ≤ (star (⇑v) ⬝ᵥ ((M₂ - M₁) *ᵥ ⇑v)).re := by
    have h0 : (0 : ℂ) ≤ star (⇑v) ⬝ᵥ ((M₂ - M₁) *ᵥ ⇑v) := hle.dotProduct_mulVec_nonneg (⇑v)
    exact (Complex.le_def.mp h0).1
  have hsub_eq : (star (⇑v) ⬝ᵥ ((M₂ - M₁) *ᵥ ⇑v)).re =
      (star (⇑v) ⬝ᵥ (M₂ *ᵥ ⇑v)).re - (star (⇑v) ⬝ᵥ (M₁ *ᵥ ⇑v)).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hmul_le : sortedEigenvalues h₁ j * ‖v‖ ^ 2 ≤ sortedEigenvalues h₂ j * ‖v‖ ^ 2 := by
    linarith
  exact le_of_mul_le_mul_right hmul_le hv_sq_pos

end Conjectures.QuantumProblems.BmvWordLower
end
