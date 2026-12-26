import Mathlib
import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CorrelationEstimates
import Conjectures.TwinPrimes.Bgp212HarmanReduction.Core

-- SPDX-License-Identifier: Apache-2.0

namespace Bgp212HarmanAux

open Finset

def HarmanHypProp : Prop :=
  ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ)
    (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ)
    (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ)
    (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ)
    (_hslo : 0 < scaleLo) (_hslt : scaleLo < scaleHi)
    (_halo : 0 < asympLo) (_halt : asympLo < asympHi),
    ∀ ε₀ > (0 : ℝ), ∀ A > (0 : ℝ), ∃ C : ℝ,
    ∀ x ≥ (3 : ℝ), ∀ f : ℕ → ℂ, ∀ a : ℕ,
    let TypeI (x ξ₁ : ℝ) (f : ℕ → ℂ) : Prop :=
      ∃ α β : ℕ → ℂ, ∃ M ≥ (1 : ℝ), ∃ N ≥ (1 : ℝ),
        f = DConv' α β ∧
        IsCoeff' coeffConst coeffFstPow coeffSndPow α ∧
        IsCoeff' coeffConst coeffFstPow coeffSndPow β ∧
        LocScale' scaleLo scaleHi α M ∧ LocScale' scaleLo scaleHi β N ∧
        AsympEq' asympLo asympHi (M * N) x ∧
        IsSmooth' scaleLo scaleHi smoothConst smoothPow β N ∧
        x ^ (ξ₁ - slack') ≤ N
    let TypeII (x ξ₂ : ℝ) (f : ℕ → ℂ) : Prop :=
      ∃ α β : ℕ → ℂ, ∃ M ≥ (1 : ℝ), ∃ N ≥ (1 : ℝ),
        f = DConv' α β ∧
        IsCoeff' coeffConst coeffFstPow coeffSndPow α ∧
        IsCoeff' coeffConst coeffFstPow coeffSndPow β ∧
        LocScale' scaleLo scaleHi α M ∧ LocScale' scaleLo scaleHi β N ∧
        AsympEq' asympLo asympHi (M * N) x ∧
        HasSW' siegelWalfiszConst siegelWalfiszPow α M ∧
        HasSW' siegelWalfiszConst siegelWalfiszPow β N ∧
        x ^ (ξ₂ - slack') ≤ N ∧ N ≤ x ^ (1 - ξ₂ + slack')
    let TypeIII (x ξ₃ : ℝ) (f : ℕ → ℂ) : Prop :=
      ∃ α ψ₁ ψ₂ ψ₃ : ℕ → ℂ,
        ∃ M ≥ (1 : ℝ), ∃ N₁ ≥ (1 : ℝ), ∃ N₂ ≥ (1 : ℝ), ∃ N₃ ≥ (1 : ℝ),
        f = DConv' (DConv' (DConv' α ψ₁) ψ₂) ψ₃ ∧
        IsCoeff' coeffConst coeffFstPow coeffSndPow α ∧
        IsCoeff' coeffConst coeffFstPow coeffSndPow ψ₁ ∧
        IsCoeff' coeffConst coeffFstPow coeffSndPow ψ₂ ∧
        IsCoeff' coeffConst coeffFstPow coeffSndPow ψ₃ ∧
        LocScale' scaleLo scaleHi α M ∧
        IsSmooth' scaleLo scaleHi smoothConst smoothPow ψ₁ N₁ ∧
        IsSmooth' scaleLo scaleHi smoothConst smoothPow ψ₂ N₂ ∧
        IsSmooth' scaleLo scaleHi smoothConst smoothPow ψ₃ N₃ ∧
        AsympEq' asympLo asympHi (M * N₁ * N₂ * N₃) x ∧
        x ^ (1 - 2 * ξ₃ - slack') ≤ N₁ ∧ N₁ ≤ x ^ (ξ₃ + slack') ∧
        x ^ (1 - 2 * ξ₃ - slack') ≤ N₂ ∧ N₂ ≤ x ^ (ξ₃ + slack') ∧
        x ^ (1 - 2 * ξ₃ - slack') ≤ N₃ ∧ N₃ ≤ x ^ (ξ₃ + slack') ∧
        x ^ (1 - ξ₃ - slack') ≤ N₁ * N₂ ∧
        x ^ (1 - ξ₃ - slack') ≤ N₁ * N₃ ∧
        x ^ (1 - ξ₃ - slack') ≤ N₂ * N₃
    (TypeI x (19 / 50) f ∨ TypeII x (2 / 5) f ∨ TypeIII x (2 / 5) f) →
      CopBelow' a x →
      ∑ d ∈ qstarSqf x ε₀, ‖SumErr' f d a‖ ≤ C * x / (Real.log x) ^ A

lemma hb_box_in_harman_class (j D : ℕ) (hj1 : 1 ≤ j) (hj5 : j ≤ 5) (_hD : 1 ≤ D)
    (Cder : ℕ → ℝ) (hCder : ∀ r, 0 < Cder r)
    (hprof : ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 → ∀ N : ℝ, 1 ≤ N → ∀ C : ℝ, 2 ≤ C → ∀ b : Bool,
      let η : ℝ → ℝ := fun u =>
        if 0 < u then
          Real.smoothTransition (Real.log u / Real.log Θ + 1) -
            Real.smoothTransition (Real.log u / Real.log Θ)
        else 0
      let ψ : ℝ → ℂ := fun u =>
        ((η u * (if b then Real.log (N * u) else 1) : ℝ) : ℂ)
      ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
        Function.support ψ ⊆ Set.Icc (1 / C) C ∧
        (∑ n ∈ Finset.Icc 1 ⌊Θ * N⌋₊,
          MonoidAlgebra.single n
            (((η ((n : ℝ) / N) *
              (if b then ArithmeticFunction.log n
                else (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n)) : ℝ) : ℂ)).coeff =
          PrimeGap186.positiveCompactProfileSequence ψ C N 0 ∧
        ∀ (r : ℕ) (u : ℝ),
          ‖iteratedDeriv r ψ u‖ ≤
            Cder r * (1 + Real.log N) / (Θ - 1) ^ r)
    (swConst : ℝ → ℝ)
    (hswConst : ∀ {x U : ℝ}, Real.exp (2 * 10 ^ 13 : ℝ) ≤ x →
      let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
      let η : ℝ → ℝ := fun u =>
        if 0 < u then
          Real.smoothTransition (Real.log u / Real.log Θ + 1) -
            Real.smoothTransition (Real.log u / Real.log Θ)
        else 0
      let μU : ArithmeticFunction ℝ :=
        PrimeGap186.arithmeticFunctionLowCutoff U
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
      let f : Fin (2 * j) → ArithmeticFunction ℝ := fun i =>
        if i.val < j then μU
        else if i.val + 1 = 2 * j then ArithmeticFunction.log
        else (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
      ∀ ν : Fin (2 * j) → ℕ,
        let Ni : Fin (2 * j) → ℝ := fun i => Θ ^ ν i
        let β : Fin (2 * j) → MonoidAlgebra ℂ ℕ := fun i =>
          ∑ n ∈ Finset.Icc 1 ⌊Θ * Ni i⌋₊,
            MonoidAlgebra.single n
              (((η ((n : ℝ) / Ni i) * Real.rpow (n : ℝ) (-(0 : ℝ)) * f i n) : ℝ) : ℂ)
        ∀ S : Finset (Fin (2 * j)), S.Nonempty →
          let P : ℝ := ∏ i ∈ S, Ni i
          x ^ (1 / 3 : ℝ) ≤ P → P ≤ 2 ^ 11 * x →
          HasSW' swConst (fun _ => 2) (fun n => (∏ i ∈ S, β i).coeff n) P)
    {x : ℝ} (hxBig : Real.exp (2 * 10 ^ 13 : ℝ) ≤ x)
    (ν : Fin (2 * j) → ℕ)
    (hPlo : x / 2 ^ 10 ≤ ∏ i : Fin (2 * j), (1 + (Real.log x) ^ (-(D : ℝ))) ^ ν i)
    (hPhi : ∏ i : Fin (2 * j), (1 + (Real.log x) ^ (-(D : ℝ))) ^ ν i ≤ 2 ^ 11 * x)
    (hmu_le : ∀ i : Fin (2 * j), i.val < j →
      (1 + (Real.log x) ^ (-(D : ℝ))) ^ ν i ≤
        (1 + (Real.log x) ^ (-(D : ℝ))) * (2 * x) ^ (1 / 5 : ℝ)) :
    let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
    let U : ℝ := (2 * x) ^ (1 / 5 : ℝ)
    let η : ℝ → ℝ := fun u =>
      if 0 < u then
        Real.smoothTransition (Real.log u / Real.log Θ + 1) -
          Real.smoothTransition (Real.log u / Real.log Θ)
      else 0
    let μU : ArithmeticFunction ℝ :=
      PrimeGap186.arithmeticFunctionLowCutoff U
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let f_arr : Fin (2 * j) → ArithmeticFunction ℝ := fun i =>
      if i.val < j then μU
      else if i.val + 1 = 2 * j then ArithmeticFunction.log
      else (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let β : Fin (2 * j) → MonoidAlgebra ℂ ℕ := fun i =>
      ∑ n ∈ Finset.Icc 1 ⌊Θ * Θ ^ ν i⌋₊,
        MonoidAlgebra.single n
          (((η ((n : ℝ) / Θ ^ ν i) * Real.rpow (n : ℝ) (-(0 : ℝ)) * f_arr i n) : ℝ) : ℂ)
    let g : ℕ → ℂ := fun n => (∏ i : Fin (2 * j), β i).coeff n
    (∃ α bseq : ℕ → ℂ, ∃ M ≥ (1 : ℝ), ∃ N ≥ (1 : ℝ),
      g = DConv' α bseq ∧
      IsCoeff' 1 10 1 α ∧ IsCoeff' 1 10 1 bseq ∧
      LocScale' (1 / 2 ^ 10) (2 ^ 10) α M ∧ LocScale' (1 / 2 ^ 10) (2 ^ 10) bseq N ∧
      AsympEq' (1 / 2 ^ 10) (2 ^ 11) (M * N) x ∧
      IsSmooth' (1 / 2 ^ 10) (2 ^ 10) (fun r => Cder r * 2 * 6 ^ (r * D)) (fun r => r * D + 1) bseq N ∧
      x ^ ((19 / 50 : ℝ) - slack') ≤ N) ∨
    (∃ α bseq : ℕ → ℂ, ∃ M ≥ (1 : ℝ), ∃ N ≥ (1 : ℝ),
      g = DConv' α bseq ∧
      IsCoeff' 1 10 1 α ∧ IsCoeff' 1 10 1 bseq ∧
      LocScale' (1 / 2 ^ 10) (2 ^ 10) α M ∧ LocScale' (1 / 2 ^ 10) (2 ^ 10) bseq N ∧
      AsympEq' (1 / 2 ^ 10) (2 ^ 11) (M * N) x ∧
      HasSW' swConst (fun _ => 2) α M ∧ HasSW' swConst (fun _ => 2) bseq N ∧
      x ^ ((2 / 5 : ℝ) - slack') ≤ N ∧ N ≤ x ^ (1 - (2 / 5 : ℝ) + slack')) ∨
    (∃ α ψ₁ ψ₂ ψ₃ : ℕ → ℂ,
      ∃ M ≥ (1 : ℝ), ∃ N₁ ≥ (1 : ℝ), ∃ N₂ ≥ (1 : ℝ), ∃ N₃ ≥ (1 : ℝ),
      g = DConv' (DConv' (DConv' α ψ₁) ψ₂) ψ₃ ∧
      IsCoeff' 1 10 1 α ∧ IsCoeff' 1 10 1 ψ₁ ∧ IsCoeff' 1 10 1 ψ₂ ∧ IsCoeff' 1 10 1 ψ₃ ∧
      LocScale' (1 / 2 ^ 10) (2 ^ 10) α M ∧
      IsSmooth' (1 / 2 ^ 10) (2 ^ 10) (fun r => Cder r * 2 * 6 ^ (r * D)) (fun r => r * D + 1) ψ₁ N₁ ∧
      IsSmooth' (1 / 2 ^ 10) (2 ^ 10) (fun r => Cder r * 2 * 6 ^ (r * D)) (fun r => r * D + 1) ψ₂ N₂ ∧
      IsSmooth' (1 / 2 ^ 10) (2 ^ 10) (fun r => Cder r * 2 * 6 ^ (r * D)) (fun r => r * D + 1) ψ₃ N₃ ∧
      AsympEq' (1 / 2 ^ 10) (2 ^ 11) (M * N₁ * N₂ * N₃) x ∧
      x ^ (1 - 2 * (2 / 5 : ℝ) - slack') ≤ N₁ ∧ N₁ ≤ x ^ ((2 / 5 : ℝ) + slack') ∧
      x ^ (1 - 2 * (2 / 5 : ℝ) - slack') ≤ N₂ ∧ N₂ ≤ x ^ ((2 / 5 : ℝ) + slack') ∧
      x ^ (1 - 2 * (2 / 5 : ℝ) - slack') ≤ N₃ ∧ N₃ ≤ x ^ ((2 / 5 : ℝ) + slack') ∧
      x ^ (1 - (2 / 5 : ℝ) - slack') ≤ N₁ * N₂ ∧
      x ^ (1 - (2 / 5 : ℝ) - slack') ≤ N₁ * N₃ ∧
      x ^ (1 - (2 / 5 : ℝ) - slack') ≤ N₂ * N₃) := by
  classical
  intro Θ U η μU f_arr β g
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hxBig
  have hlogx : (2 * 10 ^ 13 : ℝ) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hxBig
  have hlogx1 : (1 : ℝ) ≤ Real.log x := by linarith
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num)).trans hxBig
  have hxexp6 : Real.exp 6 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hxBig
  have hΘ1 : 1 < Θ := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos (by linarith) _)
  have hΘ2 : Θ ≤ 2 := by
    have : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogx1 (neg_nonpos.mpr (Nat.cast_nonneg D))
    dsimp only [Θ]; linarith
  let Ni : Fin (2 * j) → ℝ := fun i => Θ ^ ν i
  have hNi1 : ∀ i, 1 ≤ Ni i := fun i => one_le_pow₀ hΘ1.le
  have hNipos : ∀ i, 0 < Ni i := fun i => zero_lt_one.trans_le (hNi1 i)
  let P : ℝ := ∏ i : Fin (2 * j), Ni i
  have hPlo' : x / 2 ^ 10 ≤ P := hPlo
  have hPhi' : P ≤ 2 ^ 11 * x := hPhi
  have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hPlo'
  have hlog2 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h2e
  have hlogP_lo : Real.log x - 10 ≤ Real.log P := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < x / 2 ^ 10) hPlo'
    rw [Real.log_div hxpos.ne' (by positivity), Real.log_pow] at h1
    push_cast at h1; linarith
  have hlogP_pos : 0 < Real.log P := by linarith
  let t : Fin (2 * j) → ℝ := fun i => Real.log (Ni i) / Real.log P
  have ht0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (Real.log_nonneg (hNi1 i)) hlogP_pos.le
  have htsum : ∑ i, t i = 1 := by
    dsimp only [t]
    rw [← Finset.sum_div, ← Real.log_prod (fun i _ => (hNipos i).ne')]
    exact div_self hlogP_pos.ne'
  have htmu : ∀ i : Fin (2 * j), i.val < j → t i ≤ 1 / 5 + (1 : ℝ) / 10 ^ 12 := by
    intro i hi
    have hle : Ni i ≤ 2 * (2 * x) ^ (1 / 5 : ℝ) :=
      (hmu_le i hi).trans (mul_le_mul_of_nonneg_right hΘ2 (Real.rpow_nonneg (by positivity) _))
    have hlog_i : Real.log (Ni i) ≤ (1 / 5 : ℝ) * Real.log x + 2 := by
      have h1 := Real.log_le_log (hNipos i) hle
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by positivity) _).ne',
          Real.log_rpow (by positivity), Real.log_mul (by norm_num) hxpos.ne'] at h1
      linarith
    dsimp only [t]
    rw [div_le_iff₀ hlogP_pos]
    nlinarith
  have h2j_le10 : 2 * j ≤ 10 := by omega
  obtain ⟨hslot_supp, hslot_norm⟩ := hb_slot_supp_and_norm j hj1 Θ U hΘ1 hΘ2 Ni hNi1
  have hprod_props := fun S : Finset (Fin (2 * j)) =>
    hb_prod_support_and_coeff h2j_le10 β Ni ⟨2 * j - 1, by omega⟩
      hNi1 hslot_supp hslot_norm S
  have hLoc : ∀ S : Finset (Fin (2 * j)),
      LocScale' (1 / 2 ^ 10) (2 ^ 10) (fun n => (∏ r ∈ S, β r).coeff n) (∏ r ∈ S, Ni r) := by
    intro S n _ hn
    have h := (hprod_props S).1 n (Finsupp.mem_support_iff.mpr hn)
    exact ⟨by linarith [h.1], h.2⟩
  have hSmooth_slot : ∀ i : Fin (2 * j), j ≤ i.val → x ^ (1 / 6 : ℝ) ≤ Ni i →
      IsSmooth' (1 / 2 ^ 10) (2 ^ 10)
        (fun r => Cder r * 2 * 6 ^ (r * D)) (fun r => r * D + 1)
        (fun n => (β i).coeff n) (Ni i) := by
    intro i hi hge
    have hnotlt : ¬ (i.val < j) := by omega
    by_cases hlast : i.val + 1 = 2 * j
    · have hsm := hb_slot_isSmooth D Cder hprof hCder hxexp6 hge true
      have heq_f : (fun n => (β i).coeff n) =
          fun n => (∑ k ∈ Finset.Icc 1 ⌊Θ * Ni i⌋₊,
            MonoidAlgebra.single k
              (((η ((k : ℝ) / Ni i) * Real.rpow (k : ℝ) (-(0 : ℝ)) *
                (if true = true then ArithmeticFunction.log k
                 else (ArithmeticFunction.zeta : ArithmeticFunction ℝ) k)) : ℝ) : ℂ)).coeff n := by
        ext n; dsimp only [β, f_arr, Ni]
        simp only [hnotlt, hlast, ite_false, ite_true]
      rw [heq_f]
      exact hsm
    · have hsm := hb_slot_isSmooth D Cder hprof hCder hxexp6 hge false
      have heq_f : (fun n => (β i).coeff n) =
          fun n => (∑ k ∈ Finset.Icc 1 ⌊Θ * Ni i⌋₊,
            MonoidAlgebra.single k
              (((η ((k : ℝ) / Ni i) * Real.rpow (k : ℝ) (-(0 : ℝ)) *
                (if false = true then ArithmeticFunction.log k
                 else (ArithmeticFunction.zeta : ArithmeticFunction ℝ) k)) : ℝ) : ℂ)).coeff n := by
        ext n; dsimp only [β, f_arr, Ni]
        simp only [hnotlt, hlast, ite_false, Bool.false_eq_true]
      rw [heq_f]
      exact hsm
  have hsub_rpow : ∀ S : Finset (Fin (2 * j)),
      x ^ ((∑ i ∈ S, t i) - (1 : ℝ) / 10 ^ 12) ≤ (∏ i ∈ S, Ni i) ∧
      (∏ i ∈ S, Ni i) ≤ x ^ ((∑ i ∈ S, t i) + (1 : ℝ) / 10 ^ 12) := by
    intro S
    have hQpos : 0 < ∏ i ∈ S, Ni i := Finset.prod_pos fun i _ => hNipos i
    have hs0 : 0 ≤ ∑ i ∈ S, t i := Finset.sum_nonneg fun i _ => ht0 i
    have hs1 : ∑ i ∈ S, t i ≤ 1 := by
      rw [← htsum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => ht0 i)
    have hQlog : Real.log (∏ i ∈ S, Ni i) = (∑ i ∈ S, t i) * Real.log P := by
      rw [Real.log_prod (fun i _ => (hNipos i).ne')]
      dsimp only [t]
      rw [← Finset.sum_div, div_mul_cancel₀ _ hlogP_pos.ne']
    exact rpow_of_log_ratio hxBig hPlo' hPhi' hQpos hs0 hs1 hQlog
  rcases heathBrown_k5_trichotomy j t ht0 htsum htmu with hI | hII | hIII
  · left
    obtain ⟨i₀, hi₀j, hi₀t⟩ := hI
    let S_rest : Finset (Fin (2 * j)) := ({i₀} : Finset (Fin (2 * j)))ᶜ
    refine ⟨fun n => (∏ r ∈ S_rest, β r).coeff n,
      fun n => (β i₀).coeff n,
      ∏ r ∈ S_rest, Ni r, prod_ge_one S_rest Ni (fun r _ => hNi1 r),
      Ni i₀, hNi1 i₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext n
      have hsplit : (∏ i : Fin (2 * j), β i) = (∏ r ∈ S_rest, β r) * (β i₀) := by
        have h := Finset.prod_mul_prod_compl S_rest β
        have hc : S_restᶜ = ({i₀} : Finset (Fin (2 * j))) := by simp [S_rest]
        rw [hc, Finset.prod_singleton] at h
        exact h.symm
      dsimp only [g]
      rw [hsplit]
      have h0_i0 : (β i₀).coeff 0 = 0 := by simpa using (hprod_props {i₀}).2.1
      exact coeff_mul_eq_dconv _ _ (hprod_props S_rest).2.1 h0_i0 n
    · exact (hprod_props S_rest).2.2
    · simpa using (hprod_props {i₀}).2.2
    · exact hLoc S_rest
    · simpa using hLoc {i₀}
    · have hMN : (∏ r ∈ S_rest, Ni r) * Ni i₀ = P := by
        have h := Finset.prod_mul_prod_compl S_rest Ni
        have hc : S_restᶜ = ({i₀} : Finset (Fin (2 * j))) := by simp [S_rest]
        rw [hc, Finset.prod_singleton] at h
        exact h
      rw [hMN]
      exact ⟨by linarith, hPhi'⟩
    · have hge16 : x ^ (1 / 6 : ℝ) ≤ Ni i₀ := by
        have h1 := (hsub_rpow {i₀}).1
        simp only [Finset.sum_singleton, Finset.prod_singleton] at h1
        exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans h1
      exact hSmooth_slot i₀ hi₀j hge16
    · have h1 := (hsub_rpow {i₀}).1
      simp only [Finset.sum_singleton, Finset.prod_singleton] at h1
      exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)).trans h1
  · right; left
    obtain ⟨S, hSne, hScne, hSlo, hShi⟩ := hII
    let M := ∏ r ∈ S, Ni r
    let N := ∏ r ∈ Sᶜ, Ni r
    have hS_bounds := hsub_rpow S
    have hSc_sum : ∑ i ∈ Sᶜ, t i = 1 - ∑ i ∈ S, t i := by
      have := Finset.sum_add_sum_compl S t; rw [htsum] at this; linarith
    have hSc_bounds := hsub_rpow Sᶜ
    rw [hSc_sum] at hSc_bounds
    have hM1 : 1 ≤ M := prod_ge_one S Ni (fun r _ => hNi1 r)
    have hN1 : 1 ≤ N := prod_ge_one Sᶜ Ni (fun r _ => hNi1 r)
    have hMN : M * N = P := Finset.prod_mul_prod_compl S Ni
    have hM_le_P : M ≤ 2 ^ 11 * x := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * N := mul_le_mul_of_nonneg_left hN1 (zero_lt_one.trans_le hM1).le
        _ = P := hMN
        _ ≤ 2 ^ 11 * x := hPhi'
    have hN_le_P : N ≤ 2 ^ 11 * x := by
      calc N = 1 * N := (one_mul N).symm
        _ ≤ M * N := mul_le_mul_of_nonneg_right hM1 (zero_lt_one.trans_le hN1).le
        _ = P := hMN
        _ ≤ 2 ^ 11 * x := hPhi'
    have hM_ge13 : x ^ (1 / 3 : ℝ) ≤ M :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hS_bounds.1
    have hN_ge13 : x ^ (1 / 3 : ℝ) ≤ N :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hSc_bounds.1
    refine ⟨fun n => (∏ r ∈ S, β r).coeff n,
      fun n => (∏ r ∈ Sᶜ, β r).coeff n,
      M, hM1, N, hN1, ?_, (hprod_props S).2.2, (hprod_props Sᶜ).2.2,
      hLoc S, hLoc Sᶜ, ⟨by rw [hMN]; linarith, by rw [hMN]; exact hPhi'⟩,
      hswConst hxBig ν S hSne hM_ge13 hM_le_P,
      hswConst hxBig ν Sᶜ hScne hN_ge13 hN_le_P, ?_, ?_⟩
    · ext n
      dsimp only [g]
      rw [(Finset.prod_mul_prod_compl S β).symm]
      exact coeff_mul_eq_dconv _ _ (hprod_props S).2.1 (hprod_props Sᶜ).2.1 n
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)).trans hSc_bounds.1
    · exact hSc_bounds.2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith))
  · right; right
    obtain ⟨i₁, i₂, i₃, h12, h13, h23, hi1j, hi2j, hi3j,
      ht1lo, ht1hi, ht2lo, ht2hi, ht3lo, ht3hi, h12s, h13s, h23s⟩ := hIII
    let T3 : Finset (Fin (2 * j)) := {i₁, i₂, i₃}
    let S_rest : Finset (Fin (2 * j)) := T3ᶜ
    have hsplit3 : (∏ i : Fin (2 * j), β i) =
        (((∏ r ∈ S_rest, β r) * β i₁) * β i₂) * β i₃ := by
      have h := (Finset.prod_mul_prod_compl S_rest β).symm
      have hc : S_restᶜ = T3 := by simp [S_rest]
      rw [hc] at h
      have hT3 : ∏ r ∈ T3, β r = β i₁ * (β i₂ * β i₃) := by
        dsimp only [T3]
        rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
      rw [hT3] at h
      simpa [mul_assoc] using h
    have hP3 : (∏ r ∈ S_rest, Ni r) * Ni i₁ * Ni i₂ * Ni i₃ = P := by
      have h := Finset.prod_mul_prod_compl S_rest Ni
      have hc : S_restᶜ = T3 := by simp [S_rest]
      rw [hc] at h
      have hT3 : ∏ r ∈ T3, Ni r = Ni i₁ * (Ni i₂ * Ni i₃) := by
        dsimp only [T3]
        rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
      rw [hT3] at h
      linarith [h]
    have h0_1 : (β i₁).coeff 0 = 0 := by simpa using (hprod_props {i₁}).2.1
    have h0_2 : (β i₂).coeff 0 = 0 := by simpa using (hprod_props {i₂}).2.1
    have h0_3 : (β i₃).coeff 0 = 0 := by simpa using (hprod_props {i₃}).2.1
    have h0_r1 : ((∏ r ∈ S_rest, β r) * β i₁).coeff 0 = 0 := by
      rw [coeff_mul_eq_dconv _ _ (hprod_props S_rest).2.1 h0_1]; simp [DConv']
    have h0_r12 : (((∏ r ∈ S_rest, β r) * β i₁) * β i₂).coeff 0 = 0 := by
      rw [coeff_mul_eq_dconv _ _ h0_r1 h0_2]; simp [DConv']
    have hr1 := hsub_rpow {i₁}
    have hr2 := hsub_rpow {i₂}
    have hr3 := hsub_rpow {i₃}
    simp only [Finset.sum_singleton, Finset.prod_singleton] at hr1 hr2 hr3
    have hr12 := (hsub_rpow {i₁, i₂}).1
    have hr13 := (hsub_rpow {i₁, i₃}).1
    have hr23 := (hsub_rpow {i₂, i₃}).1
    rw [Finset.sum_pair h12, Finset.prod_pair h12] at hr12
    rw [Finset.sum_pair h13, Finset.prod_pair h13] at hr13
    rw [Finset.sum_pair h23, Finset.prod_pair h23] at hr23
    refine ⟨fun n => (∏ r ∈ S_rest, β r).coeff n,
      fun n => (β i₁).coeff n, fun n => (β i₂).coeff n, fun n => (β i₃).coeff n,
      ∏ r ∈ S_rest, Ni r, prod_ge_one S_rest Ni (fun r _ => hNi1 r),
      Ni i₁, hNi1 i₁, Ni i₂, hNi1 i₂, Ni i₃, hNi1 i₃,
      ?_, (hprod_props S_rest).2.2,
      by simpa using (hprod_props {i₁}).2.2,
      by simpa using (hprod_props {i₂}).2.2,
      by simpa using (hprod_props {i₃}).2.2,
      hLoc S_rest,
      hSmooth_slot i₁ hi1j ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hr1.1),
      hSmooth_slot i₂ hi2j ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hr2.1),
      hSmooth_slot i₃ hi3j ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hr3.1),
      ⟨by rw [hP3]; linarith, by rw [hP3]; exact hPhi'⟩,
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)).trans hr1.1,
      hr1.2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)),
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)).trans hr2.1,
      hr2.2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)),
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)).trans hr3.1,
      hr3.2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)),
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)).trans hr12,
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)).trans hr13,
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [slack']; linarith)).trans hr23⟩
    · ext n
      dsimp only [g]
      rw [hsplit3, coeff_mul_eq_dconv _ _ h0_r12 h0_3 n]
      unfold DConv'
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only
      rw [coeff_mul_eq_dconv _ _ h0_r1 h0_2 d]
      unfold DConv'
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only
      rw [coeff_mul_eq_dconv _ _ (hprod_props S_rest).2.1 h0_1 e]
      rfl

lemma hb_zero_box_sum_eq_zero (j : ℕ) (Θ U : ℝ) (hΘ1 : 1 < Θ) (hΘ2 : Θ ≤ 2)
    (ν : Fin (2 * j) → ℕ) (S : Finset ℕ) (a : ℕ)
    (hzero : ∃ i : Fin (2 * j), i.val < j ∧ Θ * U < Θ ^ (ν i)) :
    let η : ℝ → ℝ := fun u =>
      if 0 < u then
        Real.smoothTransition (Real.log u / Real.log Θ + 1) -
          Real.smoothTransition (Real.log u / Real.log Θ)
      else 0
    let μU : ArithmeticFunction ℝ :=
      PrimeGap186.arithmeticFunctionLowCutoff U
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let f_arr : Fin (2 * j) → ArithmeticFunction ℝ := fun i =>
      if i.val < j then μU
      else if i.val + 1 = 2 * j then ArithmeticFunction.log
      else (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let β : Fin (2 * j) → MonoidAlgebra ℂ ℕ := fun i =>
      ∑ n ∈ Finset.Icc 1 ⌊Θ * Θ ^ (ν i)⌋₊,
        MonoidAlgebra.single n
          (((η ((n : ℝ) / Θ ^ (ν i)) * Real.rpow (n : ℝ) (-(0 : ℝ)) * f_arr i n) : ℝ) : ℂ)
    ∑ q ∈ S, ‖PrimeGap186.fullDiscrepancy (∏ i : Fin (2 * j), β i).coeff q a‖ = 0 := by
  intro η μU f_arr β
  obtain ⟨_, _, hgeom⟩ := PrimeGap186.heathBrown_geometric_profiles_uniform
  obtain ⟨_, hηsupp, _, _, _⟩ := hgeom Θ hΘ1 hΘ2
  change Function.support η = Set.Ioo Θ⁻¹ Θ at hηsupp
  obtain ⟨i₀, hi₀lt, hi₀gt⟩ := hzero
  have hβ0 : β i₀ = 0 := by
    dsimp only [β]
    refine Finset.sum_eq_zero fun n _ => ?_
    have hval0 : η ((n : ℝ) / Θ ^ (ν i₀)) * Real.rpow (n : ℝ) (-(0 : ℝ)) * f_arr i₀ n = 0 := by
      by_cases hnU : (n : ℝ) ≤ U
      · have hlt : (n : ℝ) / Θ ^ (ν i₀) < Θ⁻¹ := by
          have hSpos : 0 < Θ ^ (ν i₀) := pow_pos (by linarith) _
          rw [div_lt_iff₀ hSpos, inv_mul_eq_div, lt_div_iff₀ (by linarith : (0 : ℝ) < Θ)]
          calc (n : ℝ) * Θ ≤ U * Θ := mul_le_mul_of_nonneg_right hnU (by linarith)
            _ = Θ * U := mul_comm _ _
            _ < Θ ^ (ν i₀) := hi₀gt
        have hnotmem : (n : ℝ) / Θ ^ (ν i₀) ∉ Function.support η := by
          rw [hηsupp]; intro h; exact not_lt_of_ge h.1.le hlt
        have hη0 : η ((n : ℝ) / Θ ^ (ν i₀)) = 0 := Function.notMem_support.mp hnotmem
        rw [hη0, zero_mul, zero_mul]
      · have hf0 : f_arr i₀ n = 0 := by
          dsimp only [f_arr]
          rw [ite_eq_left_iff.mpr (fun h => absurd hi₀lt h)]
          dsimp only [μU, PrimeGap186.arithmeticFunctionLowCutoff]
          change (if (n : ℝ) ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0) = 0
          exact ite_eq_right_iff.mpr (fun h => absurd h hnU)
        rw [hf0, mul_zero]
    rw [hval0, Complex.ofReal_zero, MonoidAlgebra.single_zero]
  have hprod0 : (∏ i : Fin (2 * j), β i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) hβ0
  rw [hprod0]
  refine Finset.sum_eq_zero fun q _ => ?_
  simp [PrimeGap186.fullDiscrepancy, PrimeGap186.progressionMass, PrimeGap186.reducedMass]

lemma hb_E_scale_bounds (j D : ℕ) (hj5 : j ≤ 5) (hD : 1 ≤ D)
    (x A_cut B_cut P : ℝ) (hxBig : Real.exp (2 * 10 ^ 13 : ℝ) ≤ x)
    (hAlo : x / 2 ≤ A_cut) (hBhi : B_cut ≤ 2 * x) :
    let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
    A_cut / Θ ^ (2 * j) ≤ P → P ≤ B_cut * Θ ^ (2 * j) →
    x / 2 ^ 10 ≤ P ∧ P ≤ 2 ^ 11 * x := by
  intro Θ hlo hhi
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hxBig
  have hlogx : (2 * 10 ^ 13 : ℝ) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hxBig
    rwa [Real.log_exp] at h1
  have hlogx1 : (1 : ℝ) ≤ Real.log x := le_trans (by norm_num) hlogx
  have hΘ1 : 1 < Θ := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos (by linarith) _)
  have hΘ2 : Θ ≤ 2 := by
    have h1 : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogx1 (neg_nonpos.mpr (Nat.cast_nonneg D))
    dsimp only [Θ]; linarith
  have h2j_le10 : 2 * j ≤ 10 := by omega
  have hΘpow : Θ ^ (2 * j) ≤ 2 ^ 10 := by
    calc Θ ^ (2 * j) ≤ 2 ^ (2 * j) := pow_le_pow_left₀ (by linarith) hΘ2 _
      _ ≤ 2 ^ 10 := pow_le_pow_right₀ one_le_two h2j_le10
  have hΘtiny : Θ ^ (2 * j) ≤ 2 := by
    have hstep : (Real.log x) ^ (-(D : ℝ)) ≤ (1 : ℝ) / 100 := by
      calc (Real.log x) ^ (-(D : ℝ))
          ≤ (Real.log x) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hlogx1 (by norm_cast; omega)
        _ = (Real.log x)⁻¹ := Real.rpow_neg_one _
        _ ≤ (1 : ℝ) / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have hΘ101 : Θ ≤ 101 / 100 := by dsimp only [Θ]; linarith
    calc Θ ^ (2 * j) ≤ (101 / 100 : ℝ) ^ (2 * j) := pow_le_pow_left₀ (by linarith) hΘ101 _
      _ ≤ (101 / 100 : ℝ) ^ 10 := pow_le_pow_right₀ (by norm_num) h2j_le10
      _ ≤ 2 := by norm_num
  constructor
  · calc x / 2 ^ 10 ≤ (x / 2) / 2 := by linarith
      _ ≤ A_cut / 2 := by linarith
      _ ≤ A_cut / Θ ^ (2 * j) := div_le_div_of_nonneg_left (by linarith) (by positivity) hΘtiny
      _ ≤ P := hlo
  · calc P ≤ B_cut * Θ ^ (2 * j) := hhi
      _ ≤ (2 * x) * 2 ^ 10 := mul_le_mul hBhi hΘpow (by positivity) (by positivity)
      _ = 2 ^ 11 * x := by ring

lemma hb_combine_box_discrepancy {ι : Type*} (S : Finset ℕ) (E : Finset ι)
    (T : ℕ → ℂ) (B : ι → ℕ → ℂ) (Kb CHp c8 x A : ℝ) (m : ℕ)
    (hxpos : 0 < x) (hlogx1 : 1 ≤ Real.log x) (hCHp : 0 ≤ CHp)
    (hbd : ∑ q ∈ S, ‖T q - ∑ ν ∈ E, B ν q‖ ≤ Kb * x / (Real.log x) ^ (A + 2))
    (hbox : ∀ ν ∈ E, ∑ q ∈ S, ‖B ν q‖ ≤ CHp * x / (Real.log x) ^ (A + 2 + (m : ℝ)))
    (hcard : (E.card : ℝ) ≤ c8 * (Real.log x) ^ m) :
    ∑ q ∈ S, ‖T q‖ ≤ (Kb + c8 * CHp) * x / (Real.log x) ^ (A + 2) := by
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans_le hlogx1
  calc ∑ q ∈ S, ‖T q‖
      ≤ ∑ q ∈ S, (‖T q - ∑ ν ∈ E, B ν q‖ + ‖∑ ν ∈ E, B ν q‖) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have h := norm_add_le (T q - ∑ ν ∈ E, B ν q) (∑ ν ∈ E, B ν q)
        rwa [sub_add_cancel] at h
    _ = (∑ q ∈ S, ‖T q - ∑ ν ∈ E, B ν q‖) + (∑ q ∈ S, ‖∑ ν ∈ E, B ν q‖) :=
        Finset.sum_add_distrib
    _ ≤ Kb * x / (Real.log x) ^ (A + 2) + ∑ ν ∈ E, ∑ q ∈ S, ‖B ν q‖ := by
        refine add_le_add hbd ?_
        calc ∑ q ∈ S, ‖∑ ν ∈ E, B ν q‖
            ≤ ∑ q ∈ S, ∑ ν ∈ E, ‖B ν q‖ := Finset.sum_le_sum fun q _ => norm_sum_le _ _
          _ = ∑ ν ∈ E, ∑ q ∈ S, ‖B ν q‖ := Finset.sum_comm
    _ ≤ Kb * x / (Real.log x) ^ (A + 2) +
        ∑ _ν ∈ E, CHp * x / (Real.log x) ^ (A + 2 + (m : ℝ)) := add_le_add_right (Finset.sum_le_sum hbox) _
    _ = Kb * x / (Real.log x) ^ (A + 2) +
        (E.card : ℝ) * (CHp * x / (Real.log x) ^ (A + 2 + (m : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Kb * x / (Real.log x) ^ (A + 2) +
        (c8 * (Real.log x) ^ m) * (CHp * x / (Real.log x) ^ (A + 2 + (m : ℝ))) := add_le_add_right (mul_le_mul_of_nonneg_right hcard (by positivity)) _
    _ = (Kb + c8 * CHp) * x / (Real.log x) ^ (A + 2) := by
        have hpow_add : (Real.log x) ^ (A + 2 + (m : ℝ)) =
            (Real.log x) ^ (A + 2) * (Real.log x) ^ m := by
          rw [Real.rpow_add hlogx_pos, Real.rpow_natCast]
        rw [hpow_add]
        have hne1 : (Real.log x) ^ m ≠ 0 := by positivity
        have hne2 : (Real.log x) ^ (A + 2) ≠ 0 := by positivity
        field_simp [hne1, hne2]

lemma hb_single_j_bound (hHyp : HarmanHypProp)
    (j : ℕ) (hj1 : 1 ≤ j) (hj5 : j ≤ 5) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (A : ℝ) (hA : 0 < A) :
    ∃ K X : ℝ, 0 < K ∧ Real.exp (2 * 10 ^ 13 : ℝ) ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ A_cut B_cut : ℝ, x / 2 ≤ A_cut → A_cut ≤ B_cut → B_cut ≤ 2 * x →
      ∀ a : ℕ, CopBelow' a x →
        let U : ℝ := (2 * x) ^ ((1 : ℝ) / 5)
        let H : ArithmeticFunction ℝ :=
          (PrimeGap186.arithmeticFunctionLowCutoff U
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) ^ j *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
            ArithmeticFunction.log
        let target : ℕ →₀ ℂ :=
          ∑ n ∈ Finset.Icc ⌈A_cut⌉₊ ⌊B_cut⌋₊, Finsupp.single n ((H n : ℝ) : ℂ)
        ∑ q ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy target q a‖ ≤
          K * x / (Real.log x) ^ (A + 2) := by
  classical
  obtain ⟨D, hD, Kb, Xb, hKb, hXb, hclosed⟩ :=
    PrimeGap186.heathBrown_finite_smooth_box_closedCutoff_discrepancy
      j (by omega) 0 (3 / 5) 2 (by norm_num) (by norm_num) (by norm_num)
      (A + 2) (by positivity)
  obtain ⟨Cder, hCder, hprof⟩ := PrimeGap186.heathBrown_smooth_geometric_factor_profiles
  obtain ⟨swConst, hswConst⟩ := hb_subprod_hasSW j D hj1 hj5 hD
  let m : ℕ := 2 * j * (D + 1)
  let A' : ℝ := A + 2 + (m : ℝ)
  have hA' : 0 < A' := by dsimp only [A']; positivity
  obtain ⟨CH, hCH⟩ := hHyp 1 10 1 (1 / 2 ^ 10) (2 ^ 10) (1 / 2 ^ 10) (2 ^ 11)
    (fun r => Cder r * 2 * 6 ^ (r * D)) (fun r => r * D + 1)
    swConst (fun _ => 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ε₀ hε₀ A' hA'
  let CHp : ℝ := max 1 CH
  have hCHp : 0 < CHp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ := Kb + (8 : ℝ) ^ (2 * j) * CHp
  let X : ℝ := max Xb (Real.exp (2 * 10 ^ 13 : ℝ))
  refine ⟨K, X, by dsimp only [K]; positivity, le_max_right _ _, ?_⟩
  intro x hx A_cut B_cut hAlo hAB hBhi a ha U H target
  have hxXb : Xb ≤ x := (le_max_left _ _).trans hx
  have hxBig : Real.exp (2 * 10 ^ 13 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hxBig
  have hlogx : (2 * 10 ^ 13 : ℝ) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hxBig
    rwa [Real.log_exp] at h1
  have hlogx1 : (1 : ℝ) ≤ Real.log x := le_trans (by norm_num) hlogx
  have hx3 : (3 : ℝ) ≤ x := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      calc (3 : ℝ) ≤ 2.7 * 2.7 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    exact h1.trans ((Real.exp_le_exp.mpr (by norm_num)).trans hxBig)
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx3
  let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
  have hΘ1 : 1 < Θ := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlogx1) _)
  have hΘ2 : Θ ≤ 2 := by
    have h1 : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogx1 (neg_nonpos.mpr (Nat.cast_nonneg D))
    exact (add_le_add le_rfl h1).trans (by norm_num)
  have hSsub : qstarSqf x ε₀ ⊆ Finset.Icc 1 ⌊x ^ (3 / 5 : ℝ)⌋₊ :=
    qstarSqf_subset_rpow hx1 hε₀
  have hScop : ∀ q ∈ qstarSqf x ε₀, Nat.Coprime a q := qstarSqf_coprime hxpos.le ha
  have hbd := hclosed x hxXb A_cut B_cut U 0 hAlo hAB hBhi le_rfl (by norm_num)
    (qstarSqf x ε₀) hSsub (fun _ => a) hScop
  dsimp only at hbd
  let η : ℝ → ℝ := fun u =>
    if 0 < u then
      Real.smoothTransition (Real.log u / Real.log Θ + 1) -
        Real.smoothTransition (Real.log u / Real.log Θ)
    else 0
  let M_grid : ℕ := ⌈Real.log B_cut / Real.log Θ⌉₊
  let grid : Finset (Fin (2 * j) → ℕ) :=
    Fintype.piFinset (fun _ : Fin (2 * j) => Finset.range (M_grid + 1))
  let scale : (Fin (2 * j) → ℕ) → Fin (2 * j) → ℝ := fun ν i => Θ ^ (ν i)
  let E : Finset (Fin (2 * j) → ℕ) := grid.filter (fun ν =>
    A_cut / Θ ^ (2 * j) ≤ (∏ i : Fin (2 * j), scale ν i) ∧
      (∏ i : Fin (2 * j), scale ν i) ≤ B_cut * Θ ^ (2 * j))
  let μU : ArithmeticFunction ℝ :=
    PrimeGap186.arithmeticFunctionLowCutoff U
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let f_arr : Fin (2 * j) → ArithmeticFunction ℝ := fun i =>
    if i.val < j then μU
    else if i.val + 1 = 2 * j then ArithmeticFunction.log
    else (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let β_arr : (Fin (2 * j) → ℕ) → Fin (2 * j) → MonoidAlgebra ℂ ℕ := fun ν i =>
    ∑ n ∈ Finset.Icc 1 ⌊Θ * scale ν i⌋₊,
      MonoidAlgebra.single n
        (((η ((n : ℝ) / scale ν i) * Real.rpow (n : ℝ) (-(0 : ℝ)) * f_arr i n) : ℝ) : ℂ)
  have htarget_eq : (∑ n ∈ Finset.Icc ⌈A_cut⌉₊ ⌊B_cut⌋₊,
      Finsupp.single n ((Real.rpow (n : ℝ) (-(0 : ℝ)) * H n : ℝ) : ℂ)) = target := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [rpow_neg_zero_eq_one, one_mul]
  have hbd' : ∑ q ∈ qstarSqf x ε₀,
      ‖PrimeGap186.fullDiscrepancy target q a -
        ∑ ν ∈ E, PrimeGap186.fullDiscrepancy (∏ i : Fin (2 * j), β_arr ν i).coeff q a‖ ≤
      Kb * x / (Real.log x) ^ (A + 2) := by
    have h0 := hbd
    simp only [pow_zero, one_mul] at h0
    rwa [htarget_eq] at h0
  have hbox_bound : ∀ ν ∈ E,
      ∑ q ∈ qstarSqf x ε₀,
        ‖PrimeGap186.fullDiscrepancy (∏ i : Fin (2 * j), β_arr ν i).coeff q a‖ ≤
      CHp * x / (Real.log x) ^ A' := by
    intro ν hν
    by_cases hzero : ∃ i : Fin (2 * j), i.val < j ∧ Θ * U < scale ν i
    · rw [hb_zero_box_sum_eq_zero j Θ U hΘ1 hΘ2 ν (qstarSqf x ε₀) a hzero]
      exact div_nonneg (mul_nonneg hCHp.le hxpos.le)
        (Real.rpow_nonneg (zero_lt_one.trans_le hlogx1).le _)
    · have hmu_le : ∀ i : Fin (2 * j), i.val < j → scale ν i ≤ Θ * U := fun i hi =>
        not_lt.mp (fun hlt => hzero ⟨i, hi, hlt⟩)
      have hEcond := (Finset.mem_filter.mp hν).2
      obtain ⟨hPlo, hPhi⟩ := hb_E_scale_bounds j D hj5 hD x A_cut B_cut
        (∏ i : Fin (2 * j), scale ν i) hxBig hAlo hBhi hEcond.1 hEcond.2
      have hcls := hb_box_in_harman_class j D hj1 hj5 hD Cder hCder hprof swConst
        hswConst hxBig ν hPlo hPhi hmu_le
      have hle := hCH x hx3 (fun n => (∏ i : Fin (2 * j), β_arr ν i).coeff n) a hcls ha
      have hconv : ∑ q ∈ qstarSqf x ε₀,
          ‖PrimeGap186.fullDiscrepancy (∏ i : Fin (2 * j), β_arr ν i).coeff q a‖ =
          ∑ q ∈ qstarSqf x ε₀,
          ‖SumErr' (fun n => (∏ i : Fin (2 * j), β_arr ν i).coeff n) q a‖ := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [sumErr_eq_fullDiscrepancy]
      rw [hconv]
      exact hle.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hxpos.le)
        (Real.rpow_nonneg (zero_lt_one.trans_le hlogx1).le _))
  have hE_card : (E.card : ℝ) ≤ (8 : ℝ) ^ (2 * j) * (Real.log x) ^ m := by
    have hBpos : 0 < B_cut := lt_of_lt_of_le (div_pos hxpos two_pos) (hAlo.trans hAB)
    have hMle : M_grid ≤ ⌈Real.log (2 * x) / Real.log Θ⌉₊ := by
      apply Nat.ceil_mono
      exact div_le_div_of_nonneg_right (Real.log_le_log hBpos hBhi) (Real.log_pos hΘ1).le
    let grid2 : Finset (Fin (2 * j) → ℕ) :=
      Fintype.piFinset (fun _ : Fin (2 * j) => Finset.range (⌈Real.log (2 * x) / Real.log Θ⌉₊ + 1))
    have hEsub : E ⊆ grid2 := by
      intro ν hν
      have hg := (Finset.mem_filter.mp hν).1
      rw [Fintype.mem_piFinset] at hg ⊢
      intro i
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hg i)) (Nat.add_le_add_right hMle 1))
    have hc1 : (E.card : ℝ) ≤ (grid2.card : ℝ) := by exact_mod_cast Finset.card_le_card hEsub
    exact hc1.trans (PrimeGap186.heathBrown_geometric_grid_card_bound (2 * j) D x
      ((Real.exp_le_exp.mpr (by norm_num)).trans hxBig))
  exact hb_combine_box_discrepancy (qstarSqf x ε₀) E
    (fun q => PrimeGap186.fullDiscrepancy target q a)
    (fun ν q => PrimeGap186.fullDiscrepancy (∏ i : Fin (2 * j), β_arr ν i).coeff q a)
    Kb CHp ((8 : ℝ) ^ (2 * j)) x A m hxpos hlogx1 hCHp.le hbd' hbox_bound hE_card

lemma sum_norm_subinterval_heathBrown_le
    (K : ℕ) (hK : 0 < K) (U : ℝ) (hU : 0 ≤ U) (L R : ℕ) (hcut : (R : ℝ) ≤ U ^ K)
    (S : Finset ℕ) (a : ℕ) :
    (∑ q ∈ S, ‖PrimeGap186.fullDiscrepancy
      (∑ n ∈ Finset.Icc L R, Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) q a‖) ≤
    ∑ j ∈ Finset.range K, (K.choose (j + 1) : ℝ) *
      ∑ q ∈ S, ‖PrimeGap186.fullDiscrepancy
        (∑ n ∈ Finset.Icc L R,
          Finsupp.single n
            (((PrimeGap186.arithmeticFunctionLowCutoff U
                (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) ^ (j + 1) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ j *
                ArithmeticFunction.log) n : ℂ)) q a‖ := by
  let I : Finset ℕ := Finset.Icc L R
  let H : ℕ → ArithmeticFunction ℝ := fun j =>
    (PrimeGap186.arithmeticFunctionLowCutoff U
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) ^ (j + 1) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ j * ArithmeticFunction.log
  let T : ℕ → ℕ →₀ ℂ := fun j => ∑ n ∈ I, Finsupp.single n ((H j n : ℝ) : ℂ)
  let c : ℕ → ℂ := fun j => (-1 : ℂ) ^ j * (K.choose (j + 1) : ℂ)
  let Lfs : ℕ →₀ ℂ := ∑ n ∈ I, Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  let Dlin (q : ℕ) : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ :=
    Finsupp.linearCombination ℂ (fun n : ℕ =>
      (if n % q = a % q then (1 : ℂ) else 0) -
        (if Nat.Coprime n q then (1 : ℂ) else 0) / (q.totient : ℂ))
  have hD (g : ℕ →₀ ℂ) (q : ℕ) : Dlin q g = PrimeGap186.fullDiscrepancy g q a := by
    simp only [Dlin, Finsupp.linearCombination_apply,
      PrimeGap186.fullDiscrepancy_eq_finsupp_sum, smul_eq_mul,
      mul_sub, ← mul_div_assoc, mul_ite, mul_one, mul_zero]
  have hpoint (n : ℕ) (hn : n ∈ I) :
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
        ∑ j ∈ Finset.range K, c j * ((H j n : ℝ) : ℂ) := by
    have hncut : (n : ℝ) ≤ U ^ K := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hcut
    have hid := PrimeGap186.heathBrown_identity hK hU hncut
    let ev : ArithmeticFunction ℝ →+ ℝ :=
      { toFun := fun f => f n, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hsum : PrimeGap186.heathBrownSum K U n =
        ∑ j ∈ Finset.range K, ((-1 : ℝ) ^ j * (K.choose (j + 1) : ℝ)) * H j n :=
      map_sum ev _ _
    have hreal := hid.trans hsum
    dsimp only [c]
    exact_mod_cast hreal
  have hL : Lfs = ∑ j ∈ Finset.range K, c j • T j := by
    calc Lfs = ∑ n ∈ I, Finsupp.single n (∑ j ∈ Finset.range K, c j * ((H j n : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun n hn => by rw [hpoint n hn]
      _ = ∑ n ∈ I, ∑ j ∈ Finset.range K, c j • Finsupp.single n ((H j n : ℝ) : ℂ) := by
          simp only [Finsupp.single_finsetSum, Finsupp.smul_single, smul_eq_mul]
      _ = ∑ j ∈ Finset.range K, c j • T j := by
          rw [Finset.sum_comm]; simp only [T, Finset.smul_sum]
  have hc (j : ℕ) : ‖c j‖ = (K.choose (j + 1) : ℝ) := by
    simp only [c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  calc ∑ q ∈ S, ‖PrimeGap186.fullDiscrepancy Lfs q a‖
      = ∑ q ∈ S, ‖∑ j ∈ Finset.range K, c j * PrimeGap186.fullDiscrepancy (T j) q a‖ := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← hD Lfs q, hL, map_sum]
        simp_rw [map_smul, smul_eq_mul, hD]
    _ ≤ ∑ q ∈ S, ∑ j ∈ Finset.range K,
          (K.choose (j + 1) : ℝ) * ‖PrimeGap186.fullDiscrepancy (T j) q a‖ := by
        refine Finset.sum_le_sum fun q _ => ?_
        exact norm_sum_le_of_le _ (fun j _ => by rw [norm_mul, hc])
    _ = ∑ j ∈ Finset.range K, (K.choose (j + 1) : ℝ) *
          ∑ q ∈ S, ‖PrimeGap186.fullDiscrepancy (T j) q a‖ := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]

lemma main_reduction (hHyp : HarmanHypProp)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x ≥ (3 : ℝ), ∀ a : ℕ, CopBelow' a x →
      ∑ d ∈ qstarSqf x ε₀,
        ‖SumErr' (fun n => if n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ then (if n.Prime then (1 : ℂ) else 0) else 0) d a‖ ≤
        C * x / (Real.log x) ^ A := by
  classical
  obtain ⟨K1, X1, hK1, _, hb1⟩ := hb_single_j_bound hHyp 1 (by omega) (by omega) ε₀ hε₀ A hA
  obtain ⟨K2, X2, hK2, _, hb2⟩ := hb_single_j_bound hHyp 2 (by omega) (by omega) ε₀ hε₀ A hA
  obtain ⟨K3, X3, hK3, _, hb3⟩ := hb_single_j_bound hHyp 3 (by omega) (by omega) ε₀ hε₀ A hA
  obtain ⟨K4, X4, hK4, _, hb4⟩ := hb_single_j_bound hHyp 4 (by omega) (by omega) ε₀ hε₀ A hA
  obtain ⟨K5, X5, hK5, _, hb5⟩ := hb_single_j_bound hHyp 5 (by omega) (by omega) ε₀ hε₀ A hA
  obtain ⟨Xpp, hXpp⟩ := Filter.eventually_atTop.mp
    (PrimeGap186.squarefree_vonMangoldt_sub_prime_log_uniform_log_saving
      (3 / 5) (by norm_num) 0 (A + 1) 1 zero_lt_one)
  let KΛ : ℝ := 5 * K1 + 10 * K2 + 10 * K3 + 5 * K4 + 1 * K5
  let X0 : ℝ := max (max (max X1 X2) (max X3 X4)) (max X5 (max Xpp (Real.exp (2 * 10 ^ 13 : ℝ))))
  have hX0_big : Real.exp (2 * 10 ^ 13 : ℝ) ≤ X0 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hX0_3 : (3 : ℝ) ≤ X0 := by
    have : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      calc (3 : ℝ) ≤ 2.7 * 2.7 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    exact this.trans ((Real.exp_le_exp.mpr (by norm_num)).trans hX0_big)
  let C : ℝ := max (KΛ + 1) (4 * X0 ^ 2 * (Real.log X0) ^ A / 3)
  refine ⟨C, ?_⟩
  intro x hx3 a ha
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let pfs : ℕ →₀ ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
    Finsupp.single n (if n.Prime then (1 : ℂ) else 0)
  have hpfs_apply : ∀ n, pfs n =
      if n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ then (if n.Prime then (1 : ℂ) else 0) else 0 := by
    intro n
    dsimp only [pfs]
    rw [← Finsupp.indicator_eq_sum_single, Finsupp.indicator_apply]
    rfl
  have hsum_eq : ∑ d ∈ qstarSqf x ε₀,
      ‖SumErr' (fun n => if n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ then (if n.Prime then (1 : ℂ) else 0) else 0) d a‖ =
      ∑ d ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy pfs d a‖ := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← sumErr_eq_fullDiscrepancy]
    congr 1; congr 1; ext n; exact (hpfs_apply n).symm
  rw [hsum_eq]
  by_cases hxX0 : X0 ≤ x
  · have hx1 : X1 ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hxX0
    have hx2 : X2 ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hxX0
    have hx3' : X3 ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hxX0
    have hx4 : X4 ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hxX0
    have hx5 : X5 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hxX0
    have hxpp : Xpp ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hxX0
    have hxBig : Real.exp (2 * 10 ^ 13 : ℝ) ≤ x := hX0_big.trans hxX0
    have hlogx1 : (1 : ℝ) ≤ Real.log x := by
      have : (2 * 10 ^ 13 : ℝ) ≤ Real.log x := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hxBig
      linarith
    let L : ℕ := ⌈x⌉₊
    let R : ℕ := ⌊2 * x⌋₊
    have hL2 : 2 ≤ L := by
      have : (2 : ℝ) < x := by linarith
      have : 2 < ⌈x⌉₊ := Nat.lt_ceil.mpr this
      omega
    have hLR : L ≤ R := by
      have h1 : (L : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos.le
      have hLR' : (L : ℝ) ≤ 2 * x := by linarith
      exact Nat.le_floor hLR'
    let Nlen : ℕ := R + 1 - L
    have hseg_bound : ∀ k : ℕ, k ≤ Nlen →
        ∑ q ∈ qstarSqf x ε₀,
          ‖PrimeGap186.fullDiscrepancy
            (∑ n ∈ Finset.range k,
              Finsupp.single (L + n)
                (if (L + n).Prime then (Real.log (L + n : ℕ) : ℂ) else 0)) q a‖ ≤
          (KΛ + 1) * x / (Real.log x) ^ (A + 1) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have h0 : ∑ q ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy (0 : ℕ →₀ ℂ) q a‖ = 0 := by
          refine Finset.sum_eq_zero fun q _ => ?_
          simp [PrimeGap186.fullDiscrepancy, PrimeGap186.progressionMass, PrimeGap186.reducedMass]
        simpa using h0.le.trans (by dsimp only [KΛ]; positivity)
      · let Rk : ℕ := L + k - 1
        have hLRk : L ≤ Rk := by omega
        have hRkR : Rk ≤ R := by omega
        have himg : (Finset.range k).image (fun n => L + n) = Finset.Icc L Rk := by
          ext m
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro ⟨n, hn, rfl⟩; omega
          · intro ⟨h1, h2⟩; exact ⟨m - L, by omega, by omega⟩
        have hsum_img : ∀ g : ℕ → ℂ,
            (∑ n ∈ Finset.range k, Finsupp.single (L + n) (g (L + n))) =
            ∑ m ∈ Finset.Icc L Rk, Finsupp.single m (g m) := by
          intro g
          rw [← himg, Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
        rw [hsum_img (fun m => if m.Prime then (Real.log (m : ℕ) : ℂ) else 0)]
        let fΛ : ℕ →₀ ℂ := ∑ m ∈ Finset.Icc L Rk, Finsupp.single m ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)
        let fp : ℕ →₀ ℂ := ∑ m ∈ Finset.Icc L Rk, Finsupp.single m (if m.Prime then (Real.log (m : ℕ) : ℂ) else 0)
        let fdiff : ℕ →₀ ℂ := ∑ m ∈ Finset.Icc L Rk,
          Finsupp.single m (((ArithmeticFunction.vonMangoldt m - (if m.Prime then Real.log (m : ℝ) else 0)) : ℝ) : ℂ)
        have hf_sub : fp = fΛ - fdiff := by
          ext m
          dsimp only [fp, fΛ, fdiff]
          rw [Finsupp.sub_apply,
              ← Finsupp.indicator_eq_sum_single, ← Finsupp.indicator_eq_sum_single,
              ← Finsupp.indicator_eq_sum_single,
              Finsupp.indicator_apply, Finsupp.indicator_apply, Finsupp.indicator_apply]
          split_ifs <;> simp [Complex.ofReal_sub]
        have hlin_sub : ∀ q, PrimeGap186.fullDiscrepancy fp q a =
            PrimeGap186.fullDiscrepancy fΛ q a - PrimeGap186.fullDiscrepancy fdiff q a := by
          intro q
          rw [hf_sub]
          let Dlin : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ :=
            Finsupp.linearCombination ℂ (fun n : ℕ =>
              (if n % q = a % q then (1 : ℂ) else 0) -
                (if Nat.Coprime n q then (1 : ℂ) else 0) / (q.totient : ℂ))
          have hD : ∀ g, Dlin g = PrimeGap186.fullDiscrepancy g q a := fun g => by
            simp only [Dlin, Finsupp.linearCombination_apply,
              PrimeGap186.fullDiscrepancy_eq_finsupp_sum, smul_eq_mul,
              mul_sub, ← mul_div_assoc, mul_ite, mul_one, mul_zero]
          rw [← hD, ← hD, ← hD, map_sub]
        have hΛ_bound : ∑ q ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy fΛ q a‖ ≤
            KΛ * x / (Real.log x) ^ (A + 1) := by
          let U : ℝ := (2 * x) ^ (1 / 5 : ℝ)
          have hU0 : 0 ≤ U := Real.rpow_nonneg (by positivity) _
          have hU5 : U ^ (5 : ℕ) = 2 * x := by
            dsimp only [U]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          have hcut : (Rk : ℝ) ≤ U ^ (5 : ℕ) := by
            rw [hU5]
            exact (Nat.cast_le.mpr hRkR).trans (Nat.floor_le (by positivity))
          have hhb := sum_norm_subinterval_heathBrown_le 5 (by omega) U hU0 L Rk hcut (qstarSqf x ε₀) a
          have hAlo : x / 2 ≤ (L : ℝ) := by
            have := Nat.le_ceil x; linarith
          have hAB : (L : ℝ) ≤ (Rk : ℝ) := Nat.cast_le.mpr hLRk
          have hBhi : (Rk : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hRkR).trans (Nat.floor_le (by positivity))
          have hceilL : ⌈(L : ℝ)⌉₊ = L := Nat.ceil_natCast L
          have hfloorR : ⌊(Rk : ℝ)⌋₊ = Rk := Nat.floor_natCast Rk
          have hj1 := hb1 x hx1 (L : ℝ) (Rk : ℝ) hAlo hAB hBhi a ha
          have hj2 := hb2 x hx2 (L : ℝ) (Rk : ℝ) hAlo hAB hBhi a ha
          have hj3 := hb3 x hx3' (L : ℝ) (Rk : ℝ) hAlo hAB hBhi a ha
          have hj4 := hb4 x hx4 (L : ℝ) (Rk : ℝ) hAlo hAB hBhi a ha
          have hj5 := hb5 x hx5 (L : ℝ) (Rk : ℝ) hAlo hAB hBhi a ha
          simp only [hceilL, hfloorR] at hj1 hj2 hj3 hj4 hj5
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hhb
          have hchoose : (Nat.choose 5 1 : ℝ) = 5 ∧ (Nat.choose 5 2 : ℝ) = 10 ∧
              (Nat.choose 5 3 : ℝ) = 10 ∧ (Nat.choose 5 4 : ℝ) = 5 ∧ (Nat.choose 5 5 : ℝ) = 1 := by
            have c1 : Nat.choose 5 1 = 5 := by decide
            have c2 : Nat.choose 5 2 = 10 := by decide
            have c3 : Nat.choose 5 3 = 10 := by decide
            have c4 : Nat.choose 5 4 = 5 := by decide
            have c5 : Nat.choose 5 5 = 1 := by decide
            exact ⟨by exact_mod_cast c1, by exact_mod_cast c2, by exact_mod_cast c3,
              by exact_mod_cast c4, by exact_mod_cast c5⟩
          rw [hchoose.1, hchoose.2.1, hchoose.2.2.1, hchoose.2.2.2.1, hchoose.2.2.2.2] at hhb
          have hsum_le : ∑ q ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy fΛ q a‖ ≤
              KΛ * x / (Real.log x) ^ (A + 2) := by
            refine hhb.trans ?_
            have h1 := mul_le_mul_of_nonneg_left hj1 (by norm_num : (0 : ℝ) ≤ 5)
            have h2 := mul_le_mul_of_nonneg_left hj2 (by norm_num : (0 : ℝ) ≤ 10)
            have h3 := mul_le_mul_of_nonneg_left hj3 (by norm_num : (0 : ℝ) ≤ 10)
            have h4 := mul_le_mul_of_nonneg_left hj4 (by norm_num : (0 : ℝ) ≤ 5)
            have h5 := mul_le_mul_of_nonneg_left hj5 (by norm_num : (0 : ℝ) ≤ 1)
            refine (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5).trans
              (le_of_eq ?_)
            dsimp only [KΛ]
            ring
          refine hsum_le.trans ?_
          apply div_le_div_of_nonneg_left (by dsimp only [KΛ]; positivity)
            (Real.rpow_pos_of_pos hlogx_pos _)
          exact Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith)
        have hpp_bound : ∑ q ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy fdiff q a‖ ≤
            1 * x / (Real.log x) ^ (A + 1) := by
          have hsub_sqf : qstarSqf x ε₀ ⊆ (Finset.Icc 1 ⌊x ^ (3 / 5 : ℝ)⌋₊).filter Squarefree := by
            intro q hq
            exact Finset.mem_filter.mpr ⟨qstarSqf_subset_rpow (by linarith) hε₀ hq,
              (Finset.mem_filter.mp hq).2⟩
          have hI_sub : Finset.Icc L Rk ⊆ Finset.Ioc 0 ⌊2 * x⌋₊ := fun m hm =>
            Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
              (Finset.mem_Icc.mp hm).2.trans hRkR⟩
          have hpp := hXpp x hxpp ⌊x ^ (3 / 5 : ℝ)⌋₊ (Finset.Icc L Rk) (fun _ => a)
            (Nat.floor_le (Real.rpow_nonneg hxpos.le _)) hI_sub
          simp only [pow_zero, one_mul] at hpp
          have hpp2 : ∑ q ∈ (Finset.Icc 1 ⌊x ^ (3 / 5 : ℝ)⌋₊).filter Squarefree,
              ‖PrimeGap186.fullDiscrepancy fdiff q a‖ ≤ 1 * x / (Real.log x) ^ (A + 1) := by
            rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
            have hmul := mul_le_mul_of_nonneg_left hpp hxpos.le
            have : x * ((Real.log x) ^ (A + 1) / x *
                ∑ q ∈ (Finset.Icc 1 ⌊x ^ (3 / 5 : ℝ)⌋₊).filter Squarefree,
                  ‖PrimeGap186.fullDiscrepancy fdiff q a‖) =
                (∑ q ∈ (Finset.Icc 1 ⌊x ^ (3 / 5 : ℝ)⌋₊).filter Squarefree,
                  ‖PrimeGap186.fullDiscrepancy fdiff q a‖) * (Real.log x) ^ (A + 1) := by
              field_simp [hxpos.ne']
            linarith
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_sqf (fun _ _ _ => norm_nonneg _)).trans hpp2
        calc ∑ q ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy fp q a‖
            ≤ ∑ q ∈ qstarSqf x ε₀,
                (‖PrimeGap186.fullDiscrepancy fΛ q a‖ + ‖PrimeGap186.fullDiscrepancy fdiff q a‖) := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [hlin_sub q]
              exact norm_sub_le _ _
          _ = (∑ q ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy fΛ q a‖) +
              (∑ q ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy fdiff q a‖) :=
              Finset.sum_add_distrib
          _ ≤ KΛ * x / (Real.log x) ^ (A + 1) + 1 * x / (Real.log x) ^ (A + 1) := add_le_add hΛ_bound hpp_bound
          _ = (KΛ + 1) * x / (Real.log x) ^ (A + 1) := by ring
    let c_wt : {q // q ∈ qstarSqf x ε₀} → ℕ → ℂ := fun q n =>
      (if n % q.1 = a % q.1 then (1 : ℂ) else 0) -
        (if Nat.Coprime n q.1 then (1 : ℂ) else 0) / (q.1.totient : ℂ)
    have hlin_sum : ∀ (k : ℕ) (w : ℕ → ℂ) (q : {q // q ∈ qstarSqf x ε₀}),
        PrimeGap186.fullDiscrepancy (∑ n ∈ Finset.range k, Finsupp.single (L + n) (w (L + n))) q.1 a =
        ∑ n ∈ Finset.range k, w (L + n) * c_wt q (L + n) := by
      intro k w q
      let Dlin : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (c_wt q)
      have hD : ∀ g, Dlin g = PrimeGap186.fullDiscrepancy g q.1 a := fun g => by
        simp only [Dlin, c_wt, Finsupp.linearCombination_apply,
          PrimeGap186.fullDiscrepancy_eq_finsupp_sum, smul_eq_mul,
          mul_sub, ← mul_div_assoc, mul_ite, mul_one, mul_zero]
      rw [← hD, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [Dlin, Finsupp.linearCombination_single, smul_eq_mul]
    have hparts := PrimeGap186.sum_norm_prime_interval_le_of_joint_log_prefix_bound
      c_wt L Nlen hL2 ((KΛ + 1) * x / (Real.log x) ^ (A + 1)) (by
        intro k hk
        rw [Finset.univ_eq_attach, Finset.sum_attach (qstarSqf x ε₀)
          (fun q => ‖∑ n ∈ Finset.range k,
            if (L + n).Prime then (Real.log (L + n : ℕ) : ℂ) *
              ((if (L + n) % q = a % q then (1 : ℂ) else 0) -
                (if Nat.Coprime (L + n) q then (1 : ℂ) else 0) / (q.totient : ℂ))
            else 0‖)]
        have hrew : ∀ q ∈ qstarSqf x ε₀,
            (∑ n ∈ Finset.range k,
              if (L + n).Prime then (Real.log (L + n : ℕ) : ℂ) *
                ((if (L + n) % q = a % q then (1 : ℂ) else 0) -
                  (if Nat.Coprime (L + n) q then (1 : ℂ) else 0) / (q.totient : ℂ))
              else 0) =
            PrimeGap186.fullDiscrepancy
              (∑ n ∈ Finset.range k,
                Finsupp.single (L + n)
                  (if (L + n).Prime then (Real.log (L + n : ℕ) : ℂ) else 0)) q a := by
          intro q hq
          rw [hlin_sum k (fun m => if m.Prime then (Real.log (m : ℕ) : ℂ) else 0) ⟨q, hq⟩]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only [c_wt]
          split_ifs <;> simp
        calc ∑ q ∈ qstarSqf x ε₀,
              ‖∑ n ∈ Finset.range k,
                if (L + n).Prime then (Real.log (L + n : ℕ) : ℂ) *
                  ((if (L + n) % q = a % q then (1 : ℂ) else 0) -
                    (if Nat.Coprime (L + n) q then (1 : ℂ) else 0) / (q.totient : ℂ))
                else 0‖
            = ∑ q ∈ qstarSqf x ε₀,
                ‖PrimeGap186.fullDiscrepancy
                  (∑ n ∈ Finset.range k,
                    Finsupp.single (L + n)
                      (if (L + n).Prime then (Real.log (L + n : ℕ) : ℂ) else 0)) q a‖ :=
              Finset.sum_congr rfl fun q hq => by rw [hrew q hq]
          _ ≤ (KΛ + 1) * x / (Real.log x) ^ (A + 1) := hseg_bound k hk)
    have hfinal_eq : ∑ d ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy pfs d a‖ =
        ∑ q : {q // q ∈ qstarSqf x ε₀},
          ‖∑ n ∈ Finset.range Nlen, if (L + n).Prime then c_wt q (L + n) else 0‖ := by
      rw [Finset.univ_eq_attach]
      symm
      rw [Finset.sum_attach (qstarSqf x ε₀) (fun q =>
        ‖∑ n ∈ Finset.range Nlen, if (L + n).Prime then
          ((if (L + n) % q = a % q then (1 : ℂ) else 0) -
            (if Nat.Coprime (L + n) q then (1 : ℂ) else 0) / (q.totient : ℂ))
          else 0‖)]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hpfs_range : pfs = ∑ n ∈ Finset.range Nlen,
          Finsupp.single (L + n) (if (L + n).Prime then (1 : ℂ) else 0) := by
        have himg : (Finset.range Nlen).image (fun n => L + n) = Finset.Icc L R := by
          ext m
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro ⟨n, hn, rfl⟩; omega
          · intro ⟨h1, h2⟩; exact ⟨m - L, by omega, by omega⟩
        dsimp only [pfs]
        rw [← himg, Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
      rw [hpfs_range, hlin_sum Nlen (fun m => if m.Prime then (1 : ℂ) else 0) ⟨q, hq⟩]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [c_wt]
      split_ifs <;> simp
    rw [hfinal_eq]
    refine hparts.trans ?_
    have hlogL : Real.log x ≤ Real.log (L : ℝ) :=
      Real.log_le_log hxpos (Nat.le_ceil x)
    calc (KΛ + 1) * x / (Real.log x) ^ (A + 1) / Real.log (L : ℝ)
        ≤ (KΛ + 1) * x / (Real.log x) ^ (A + 1) / Real.log x :=
          div_le_div_of_nonneg_left (by dsimp only [KΛ]; positivity) hlogx_pos hlogL
      _ = (KΛ + 1) * x / ((Real.log x) ^ (A + 1) * Real.log x) := div_div _ _ _
      _ ≤ (KΛ + 1) * x / (Real.log x) ^ A := by
          apply div_le_div_of_nonneg_left (by dsimp only [KΛ]; positivity)
            (Real.rpow_pos_of_pos hlogx_pos _)
          rw [Real.rpow_add hlogx_pos, Real.rpow_one]
          have h1 : 1 ≤ Real.log x * Real.log x := by nlinarith
          calc (Real.log x) ^ A = (Real.log x) ^ A * 1 := (mul_one _).symm
            _ ≤ (Real.log x) ^ A * (Real.log x * Real.log x) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hlogx_pos _).le
            _ = (Real.log x) ^ A * Real.log x * Real.log x := by ring
      _ ≤ C * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le)
            (Real.rpow_pos_of_pos hlogx_pos _).le
  · have hxX0_lt : x < X0 := lt_of_not_ge hxX0
    have hq_card : ((qstarSqf x ε₀).card : ℝ) ≤ X0 := by
      have hsub : qstarSqf x ε₀ ⊆ Finset.Icc 1 ⌊x⌋₊ := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hc : (qstarSqf x ε₀).card ≤ ⌊x⌋₊ := by
        calc (qstarSqf x ε₀).card ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_le_card hsub
          _ = ⌊x⌋₊ := by simp
      exact ((Nat.cast_le.mpr hc).trans (Nat.floor_le hxpos.le)).trans hxX0_lt.le
    have hterm_triv : ∀ d ∈ qstarSqf x ε₀,
        ‖PrimeGap186.fullDiscrepancy pfs d a‖ ≤ 4 * X0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
      have hdφ : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hpfs_card : (pfs.support.card : ℝ) ≤ 2 * X0 := by
        have hsub : pfs.support ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
          intro n hn
          have hne : pfs n ≠ 0 := Finsupp.mem_support_iff.mp hn
          rw [hpfs_apply] at hne
          by_cases hmem : n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
          · have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hxpos).ne'
            exact Finset.mem_Icc.mpr ⟨h1.trans (Finset.mem_Icc.mp hmem).1, (Finset.mem_Icc.mp hmem).2⟩
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem)] at hne
            exact absurd rfl hne
        have hc : pfs.support.card ≤ ⌊2 * x⌋₊ := by
          calc pfs.support.card ≤ (Finset.Icc 1 ⌊2 * x⌋₊).card := Finset.card_le_card hsub
            _ = ⌊2 * x⌋₊ := by simp
        exact ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))).trans (by linarith)
      have hnorm_pfs : ∀ n, ‖pfs n‖ ≤ 1 := by
        intro n; rw [hpfs_apply]; split_ifs <;> simp
      have hsum_pfs : ∑ n ∈ pfs.support, ‖pfs n‖ ≤ 2 * X0 := by
        calc ∑ n ∈ pfs.support, ‖pfs n‖ ≤ ∑ _n ∈ pfs.support, (1 : ℝ) :=
              Finset.sum_le_sum fun n _ => hnorm_pfs n
          _ = (pfs.support.card : ℝ) := by simp
          _ ≤ 2 * X0 := hpfs_card
      unfold PrimeGap186.fullDiscrepancy PrimeGap186.progressionMass PrimeGap186.reducedMass
      have h1 : ‖∑ n ∈ pfs.support, if n % d = a % d then pfs n else 0‖ ≤ 2 * X0 :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => by split_ifs <;> simp).trans hsum_pfs)
      have h2 : ‖(∑ n ∈ pfs.support, if Nat.Coprime n d then pfs n else 0) / (d.totient : ℂ)‖ ≤ 2 * X0 := by
        rw [norm_div, Complex.norm_natCast]
        calc ‖∑ n ∈ pfs.support, if Nat.Coprime n d then pfs n else 0‖ / (d.totient : ℝ)
            ≤ ‖∑ n ∈ pfs.support, if Nat.Coprime n d then pfs n else 0‖ / 1 :=
              div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hdφ
          _ = ‖∑ n ∈ pfs.support, if Nat.Coprime n d then pfs n else 0‖ := div_one _
          _ ≤ 2 * X0 :=
              (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => by split_ifs <;> simp).trans hsum_pfs)
      calc ‖(∑ n ∈ pfs.support, if n % d = a % d then pfs n else 0) -
              (∑ n ∈ pfs.support, if Nat.Coprime n d then pfs n else 0) / (d.totient : ℂ)‖
          ≤ ‖∑ n ∈ pfs.support, if n % d = a % d then pfs n else 0‖ +
            ‖(∑ n ∈ pfs.support, if Nat.Coprime n d then pfs n else 0) / (d.totient : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 * X0 + 2 * X0 := add_le_add h1 h2
        _ = 4 * X0 := by ring
    have hlog_le : (Real.log x) ^ A ≤ (Real.log X0) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hxpos hxX0_lt.le) hA.le
    calc ∑ d ∈ qstarSqf x ε₀, ‖PrimeGap186.fullDiscrepancy pfs d a‖
        ≤ ∑ _d ∈ qstarSqf x ε₀, 4 * X0 := Finset.sum_le_sum hterm_triv
      _ = ((qstarSqf x ε₀).card : ℝ) * (4 * X0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X0 * (4 * X0) := mul_le_mul_of_nonneg_right hq_card (by linarith)
      _ = 4 * X0 ^ 2 := by ring
      _ ≤ (4 * X0 ^ 2 * (Real.log X0) ^ A / 3) * x / (Real.log x) ^ A := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
          have hlogX0 : 0 < (Real.log X0) ^ A := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
          have h1 : 4 * X0 ^ 2 * (Real.log x) ^ A ≤ 4 * X0 ^ 2 * (Real.log X0) ^ A :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
          have h2 : 4 * X0 ^ 2 * (Real.log X0) ^ A ≤ (4 * X0 ^ 2 * (Real.log X0) ^ A / 3) * x := by
            have h3x : (1 : ℝ) ≤ x / 3 := by linarith
            calc 4 * X0 ^ 2 * (Real.log X0) ^ A
                = 4 * X0 ^ 2 * (Real.log X0) ^ A * 1 := (mul_one _).symm
              _ ≤ 4 * X0 ^ 2 * (Real.log X0) ^ A * (x / 3) :=
                  mul_le_mul_of_nonneg_left h3x (by positivity)
              _ = (4 * X0 ^ 2 * (Real.log X0) ^ A / 3) * x := by ring
          exact h1.trans h2
      _ ≤ C * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hxpos.le)
            (Real.rpow_pos_of_pos hlogx_pos _).le

end Bgp212HarmanAux

theorem Conjectures.TwinPrimes.Bgp212HarmanReduction : (by
  classical
  exact
    let AsympEq (lo hi x y : ℝ) : Prop := lo * y ≤ x ∧ x ≤ hi * y
    let IsCoefficientSequence (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
      ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l
    let LocatedAtScale (c₀ c₁ : ℝ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ n ≥ (1 : ℕ), α n ≠ 0 → c₀ * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ c₁ * N
    let dconv (α β : ℕ → ℂ) : ℕ → ℂ :=
      fun n ↦ ∑ d ∈ n.divisors, α d * β (n / d)
    let sumError (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
      (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
        (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n
    let CoprimeBelow (a : ℕ) (x : ℝ) : Prop :=
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → Nat.Coprime a p
    let HasEquidistribution (x : ℝ) (D : Finset ℕ) (f : ℕ → ℂ) (a : ℕ) (A C : ℝ) : Prop :=
      ∑ d ∈ D with Squarefree d, ‖sumError f d a‖ ≤ C * x / (Real.log x) ^ A
    let IsSmoothAtScale (c C : ℝ) (b : ℕ → ℝ) (m : ℕ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∃ ψ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
        (∀ t : ℝ, ψ t ≠ 0 → t ∈ Set.Icc c C) ∧
        (∀ (j : ℕ) (t : ℝ), ‖iteratedDeriv j ψ t‖ ≤ b j * (Real.log N) ^ m j) ∧
        ∀ n : ℕ, α n = ψ ((n : ℝ) / N)
    let HasSiegelWalfisz (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
          ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
            (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
          S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B
    let slack : ℝ :=
      1 / 10 ^ 10
    let dyadic (x : ℝ) : Finset ℕ :=
      Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊
    let primeIndicator : ℕ → ℂ :=
      fun n ↦ if n.Prime then 1 else 0
    let primeInterval (x : ℝ) (n : ℕ) : ℂ :=
      if n ∈ dyadic x then primeIndicator n else 0
    let δ : ℝ := 41 / 2500
    let ε : ℝ := 1 / 125
    let n : ℕ := 1
    let A (i : Fin (n + 1)) : ℝ := (i.val : ℝ) * (53 / 200) - 1 / 125
    let gap212Cap (m : ℕ) : ℝ :=
      if m = 0 then 0
        else if m = 1 then 777 / 5000
        else if m = 2 then 794 / 5000
        else if m = 3 then 875 / 5000
        else if m = 4 then 917 / 5000
        else if m = 5 then 953 / 5000
        else if m = 6 then 983 / 5000
        else if m = 7 then 1016 / 5000
        else if m = 8 then 1042 / 5000
        else if m = 9 then 1063 / 5000
        else 1081 / 5000
    let B (_ : Fin n) (m : ℕ) : ℝ := gap212Cap m
    let Qgen (x : ℝ) (j j' : Fin n) (m m' : ℕ) (ε₀ : ℝ) : Set ℕ :=
      {q | ∃ (e e' : ℕ) (f : Fin m → ℕ) (f' : Fin m' → ℕ),
        q = e * e' * (∏ i, f i) * (∏ i, f' i) ∧ 1 ≤ q ∧ (q : ℝ) ≤ x ∧
        ((∏ i, f i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * B j m) ∧
        ((∏ i, f' i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * B j' m') ∧
        ((e * ∏ i, f i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * (A j.succ - ε)) ∧
        ((e' * ∏ i, f' i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * (A j'.succ + ε)) ∧
        (∀ r : ℕ, r.Prime → r ∣ e * e' → (r : ℝ) < x ^ δ) ∧
        (∀ i, x ^ δ ≤ (f i : ℝ)) ∧ (∀ i, x ^ δ ≤ (f' i : ℝ))}
    let Qstar (x ε₀ : ℝ) : Set ℕ :=
      ⋃ j : Fin n, ⋃ j' : Fin n,
        ⋃ m ∈ Finset.Iic ⌊1 / δ⌋₊, ⋃ m' ∈ Finset.Iic ⌊1 / δ⌋₊, Qgen x j j' m m' ε₀
    let HasEquidistributionOverQstar (x ε₀ : ℝ) (f : ℕ → ℂ)
        (a : ℕ) (A C : ℝ) : Prop :=
      HasEquidistribution x {q ∈ Finset.Icc 1 ⌊x⌋₊ | q ∈ Qstar x ε₀} f a A C
    (∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi),
      ∀ ε₀ > (0 : ℝ), ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ x ≥ (3 : ℝ), ∀ f : ℕ → ℂ, ∀ a : ℕ,
      let TypeI (x ξ₁ : ℝ) (f : ℕ → ℂ) : Prop :=
        ∃ α β : ℕ → ℂ, ∃ M ≥ (1 : ℝ), ∃ N ≥ (1 : ℝ),
          f = dconv α β ∧
          IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α ∧ IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β ∧
          LocatedAtScale scaleLo scaleHi α M ∧ LocatedAtScale scaleLo scaleHi β N ∧
          AsympEq asympLo asympHi (M * N) x ∧ IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow β N ∧
          x ^ (ξ₁ - slack) ≤ N
      let TypeII (x ξ₂ : ℝ) (f : ℕ → ℂ) : Prop :=
        ∃ α β : ℕ → ℂ, ∃ M ≥ (1 : ℝ), ∃ N ≥ (1 : ℝ),
          f = dconv α β ∧
          IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α ∧ IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β ∧
          LocatedAtScale scaleLo scaleHi α M ∧ LocatedAtScale scaleLo scaleHi β N ∧
          AsympEq asympLo asympHi (M * N) x ∧ HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow α M ∧ HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow β N ∧
          x ^ (ξ₂ - slack) ≤ N ∧ N ≤ x ^ (1 - ξ₂ + slack)
      let TypeIII (x ξ₃ : ℝ) (f : ℕ → ℂ) : Prop :=
        ∃ α ψ₁ ψ₂ ψ₃ : ℕ → ℂ,
          ∃ M ≥ (1 : ℝ), ∃ N₁ ≥ (1 : ℝ), ∃ N₂ ≥ (1 : ℝ), ∃ N₃ ≥ (1 : ℝ),
          f = dconv (dconv (dconv α ψ₁) ψ₂) ψ₃ ∧
          IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α ∧ IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₁ ∧
          IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₂ ∧ IsCoefficientSequence coeffConst coeffFstPow coeffSndPow ψ₃ ∧
          LocatedAtScale scaleLo scaleHi α M ∧
          IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₁ N₁ ∧ IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₂ N₂ ∧ IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow ψ₃ N₃ ∧
          AsympEq asympLo asympHi (M * N₁ * N₂ * N₃) x ∧
          x ^ (1 - 2 * ξ₃ - slack) ≤ N₁ ∧ N₁ ≤ x ^ (ξ₃ + slack) ∧
          x ^ (1 - 2 * ξ₃ - slack) ≤ N₂ ∧ N₂ ≤ x ^ (ξ₃ + slack) ∧
          x ^ (1 - 2 * ξ₃ - slack) ≤ N₃ ∧ N₃ ≤ x ^ (ξ₃ + slack) ∧
          x ^ (1 - ξ₃ - slack) ≤ N₁ * N₂ ∧
          x ^ (1 - ξ₃ - slack) ≤ N₁ * N₃ ∧
          x ^ (1 - ξ₃ - slack) ≤ N₂ * N₃
      (TypeI x (19 / 50) f ∨ TypeII x (2 / 5) f ∨ TypeIII x (2 / 5) f) → CoprimeBelow a x →
        HasEquidistributionOverQstar x ε₀ f a A C) →
      ∀ ε₀ > (0 : ℝ), ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ x ≥ (3 : ℝ), ∀ a : ℕ, CoprimeBelow a x →
      HasEquidistributionOverQstar x ε₀ (primeInterval x) a A C) := by
  exact Bgp212HarmanAux.main_reduction
