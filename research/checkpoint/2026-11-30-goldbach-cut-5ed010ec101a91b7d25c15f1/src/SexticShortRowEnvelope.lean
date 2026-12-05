import SexticShortRowFibres

namespace GoldbachSexticCompletedRowSplit

open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve (Supported mem_fullRange)
open OAI.CanonicalRowCompletion (idealRowHom)
open OAI.CompletedGauss (primaryGenerator)
open GoldbachSexticEisensteinCompletion (freeRange)
open GoldbachSexticActualBootstrap (improved_ideal_row_bound actual_uniform_transposed_endpoint)
open GoldbachSexticFreeBootstrap (UniformTransposedCapacity forwardEnvelope)
open GoldbachSexticCumulativeBootstrap (nextExponent)
open GoldbachSexticDivisorAssembly (coeffMass)
open UniqueFactorizationMonoid (normalizedFactors squarefree_iff_nodup_normalizedFactors)
open scoped BigOperators Classical

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def freeSexticEnvelope (ε A L : ℝ) : ℝ :=
  (A * L) ^ ε *
    (A + L + A ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) + A ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ))

def shortSexticEnvelope (ε K U L : ℝ) : ℝ :=
  (K * L) ^ ε *
    (K + U * L + K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) + K ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ))

private theorem mixed_dominates_sevenSixths_left {A L : ℝ} (hA : 1 ≤ A) (hAL : A ≤ L) :
    A ^ (7 / 6 : ℝ) ≤ A ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ) := by
  have hAp := zero_lt_one.trans_le hA
  calc
    _ = A ^ (1 / 3 : ℝ) * A ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add hAp]
      congr 1
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hAp.le hAL (by norm_num)) (by positivity)

private theorem mixed_dominates_sevenSixths_right {A L : ℝ} (hL : 1 ≤ L) (hLA : L ≤ A) :
    L ^ (7 / 6 : ℝ) ≤ A ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ) := by
  have hLp := zero_lt_one.trans_le hL
  calc
    _ = L ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add hLp]
      congr 1
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hLp.le hLA (by norm_num)) (by positivity)

/-- Intersect the two actual free-ideal operators at their own fibre scales. -/
theorem free_energy_le_of_uniform (hU : UniformTransposedCapacity (7 / 6)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (cols : Finset Id), (∀ J ∈ cols, Supported J ∧ Squarefree J) →
      ∀ L : ℝ, 1 ≤ L → (∀ J ∈ cols, N[J] ≤ L) → ∀ A : ℝ, 1 ≤ A → ∀ c : Id → ℂ,
        (∑ I ∈ freeRange A, ‖∑ J ∈ cols, idealRowHom (primaryGenerator I) J * c J‖ ^ 2) ≤
          C * freeSexticEnvelope ε A L * ∑ J ∈ cols, ‖c J‖ ^ 2 := by
  obtain ⟨T, hT, hTran⟩ := hU ε hε
  obtain ⟨F, hF, hFwd⟩ := improved_ideal_row_bound (α := 7 / 6) le_rfl hU ε hε
  let C := max (2 * T) F
  refine ⟨C, hF.trans_le (le_max_right _ _), ?_⟩
  intro cols hcols L hL hNorm A hA c
  have hmass : 0 ≤ ∑ J ∈ cols, ‖c J‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hEnv : 0 ≤ freeSexticEnvelope ε A L := by unfold freeSexticEnvelope; positivity
  rcases le_total A L with hAL | hLA
  · apply (hTran cols hcols L hL hNorm A hA c).trans
    apply mul_le_mul_of_nonneg_right _ hmass
    calc
      _ ≤ (2 * T) * freeSexticEnvelope ε A L := by
        unfold freeSexticEnvelope
        have hr := mixed_dominates_sevenSixths_left hA hAL
        have hp : 0 ≤ A ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) := by positivity
        have hq : 0 ≤ A ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ) := by positivity
        have hnum : A ^ (7 / 6 : ℝ) + L + A ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) +
              A ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ) ≤
            2 * (A + L + A ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) + A ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)) := by
          linarith only [hr, hp, hq, hA, hL]
        simpa only [mul_assoc, mul_left_comm] using
          mul_le_mul_of_nonneg_left hnum (show 0 ≤ T * (A * L) ^ ε by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hEnv
  · have hrs (I : Id) (hI : I ∈ freeRange A) : Supported I :=
      (mem_fullRange.mp (Finset.mem_filter.mp hI).1).1
    have hrn (I : Id) (hI : I ∈ freeRange A) : N[I] ≤ A :=
      (mem_fullRange.mp (Finset.mem_filter.mp hI).1).2
    have hcf (J : Id) (hJ : J ∈ cols) (P : Id) : (normalizedFactors J).count P < 6 :=
      ((Multiset.nodup_iff_count_le_one.mp
        ((squarefree_iff_nodup_normalizedFactors (hcols J hJ).1.1).mp (hcols J hJ).2)) P).trans_lt (by decide)
    have hf := hFwd A L hA hL (freeRange A) cols c hrs hrn (fun J hJ => (hcols J hJ).1) hcf hNorm
    have hα : nextExponent (7 / 6) = 7 / 6 := by norm_num [nextExponent]
    have hf' :
        (∑ I ∈ freeRange A, ‖∑ J ∈ cols, idealRowHom (primaryGenerator I) J * c J‖ ^ 2) ≤
          F * forwardEnvelope (7 / 6) ε A L * ∑ J ∈ cols, ‖c J‖ ^ 2 := by
      simpa only [hα, coeffMass, mul_comm] using hf
    apply hf'.trans
    apply mul_le_mul_of_nonneg_right _ hmass
    calc
      _ ≤ F * freeSexticEnvelope ε A L := by
        unfold forwardEnvelope freeSexticEnvelope
        have hm := mixed_dominates_sevenSixths_right hL hLA
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left _ (by positivity)) hF.le
        linarith only [hm, hL]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hEnv

private def reciprocalSquareMass : ℝ := ∑' I : Id, ‖OAI.CubicEisenstein.fullIdealWeight 2 I‖

private theorem reciprocalSquareMass_nonneg : 0 ≤ reciprocalSquareMass :=
  tsum_nonneg fun _ => norm_nonneg _

private theorem reciprocalSquare_sum_le (powers : Finset Id) (h : ∀ I ∈ powers, I ≠ 0) :
    (∑ I ∈ powers, N[I] ^ (-2 : ℝ)) ≤ reciprocalSquareMass := by
  have hs := OAI.CubicEisenstein.fullIdealWeight_summable_norm 2 (by norm_num)
  refine le_trans ?_ (hs.sum_le_tsum powers (fun _ _ => norm_nonneg _))
  apply Finset.sum_le_sum
  intro I hI
  rw [OAI.CubicEisenstein.fullIdealWeight, ite_eq_right (h I hI)]
  have hn := zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one I (h I hI))
  change N[I] ^ (-2 : ℝ) ≤ ‖((Ideal.absNorm I : ℕ) : ℂ) ^ (-2 : ℂ)‖
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn]
  norm_num

private theorem scale_power_sum_le {K U p : ℝ} (hK : 1 ≤ K) (hp : 1 / 3 ≤ p) :
    (∑ D ∈ shortPowers K U, (K / N[D] ^ 6) ^ p) ≤ reciprocalSquareMass * K ^ p := by
  have hK0 := zero_le_one.trans hK
  have hpp : 0 ≤ K ^ p := Real.rpow_nonneg hK0 _
  calc
    _ ≤ ∑ D ∈ shortPowers K U, N[D] ^ (-2 : ℝ) * K ^ p := by
      refine Finset.sum_le_sum fun D hD => ?_
      have hN := shortPowers_norm_ge_one hD
      have hN0 := zero_le_one.trans hN
      have hnorm : (N[D] ^ 6) ^ p = N[D] ^ ((6 : ℝ) * p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
        norm_num
      rw [Real.div_rpow hK0 (pow_nonneg hN0 _), hnorm, div_eq_mul_inv, ← Real.rpow_neg hN0,
        mul_comm (K ^ p)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hp])) hpp
    _ = (∑ D ∈ shortPowers K U, N[D] ^ (-2 : ℝ)) * K ^ p := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (reciprocalSquare_sum_le _ (fun _ => shortPowers_ne_zero)) hpp

private theorem shortPowers_card_le (K U : ℝ) (hU : 1 ≤ U) :
    ((shortPowers K U).card : ℝ) ≤ 128 * U :=
  OAI.DescentFiberCost.finite_ideal_count_real _ _ hU
    (fun _ => shortPowers_ne_zero) (fun _ => shortPowers_norm_le (zero_le_one.trans hU))

private theorem short_sum_envelope_le {ε K U L : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (hU : 1 ≤ U) (hL : 1 ≤ L) :
    (∑ D ∈ shortPowers K U, freeSexticEnvelope ε (K / N[D] ^ 6) L) ≤
      max reciprocalSquareMass 128 * shortSexticEnvelope ε K U L := by
  let cap (D : Id) := K / N[D] ^ 6
  let S (A : ℝ) := A + L + A ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) + A ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)
  let C := max reciprocalSquareMass 128
  have hS (D : Id) (hD : D ∈ shortPowers K U) : 0 ≤ S (cap D) := by
    dsimp [S, cap]
    positivity
  have hA (D : Id) (hD : D ∈ shortPowers K U) : cap D ≤ K :=
    div_le_self (zero_le_one.trans hK) (one_le_pow₀ (shortPowers_norm_ge_one hD))
  have hL0 := zero_le_one.trans hL
  have hC₁ : reciprocalSquareMass ≤ C := le_max_left _ _
  have hC₂ : (128 : ℝ) ≤ C := le_max_right _ _
  have h1 : ∑ D ∈ shortPowers K U, cap D ≤ C * K := by
    have h := scale_power_sum_le (K := K) (U := U) (p := 1) hK (by norm_num)
    simp only [Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC₁ (zero_le_one.trans hK))
  have hcard : ((shortPowers K U).card : ℝ) * L ≤ C * (U * L) := by
    calc
      _ ≤ (128 * U) * L := mul_le_mul_of_nonneg_right (shortPowers_card_le K U hU) hL0
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hC₂ (by positivity)
  have hp (p : ℝ) (hp₀ : 1 / 3 ≤ p) :
      (∑ D ∈ shortPowers K U, cap D ^ p) ≤ C * K ^ p :=
    (scale_power_sum_le hK hp₀).trans (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  have hmix₁ := mul_le_mul_of_nonneg_right (hp (5 / 6) (by norm_num))
    (Real.rpow_nonneg hL0 (1 / 3 : ℝ))
  have hmix₂ := mul_le_mul_of_nonneg_right (hp (1 / 3) le_rfl)
    (Real.rpow_nonneg hL0 (5 / 6 : ℝ))
  have hsum :
      (∑ D ∈ shortPowers K U, S (cap D)) ≤
        C * (K + U * L + K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) + K ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)) := by
    simp only [S, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    simp only [mul_add]
    exact add_le_add
      (add_le_add (add_le_add h1 hcard)
        (by simpa only [mul_assoc] using hmix₁))
      (by simpa only [mul_assoc] using hmix₂)
  calc
    _ ≤ ∑ D ∈ shortPowers K U, (K * L) ^ ε * S (cap D) := by
      apply Finset.sum_le_sum
      intro D hD
      apply mul_le_mul_of_nonneg_right _ (hS D hD)
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (hA D hD) hL0) hε
    _ = (K * L) ^ ε * ∑ D ∈ shortPowers K U, S (cap D) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (K * L) ^ ε by positivity)
      simpa only [shortSexticEnvelope, C, mul_left_comm, mul_assoc] using hh

/-- The short sixth-power sector retains exactly the transposed mixed term. -/
theorem shortRows_energy_le_of_uniform (hU : UniformTransposedCapacity (7 / 6)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K U L : ℝ), 1 ≤ K → 1 ≤ U → 1 ≤ L →
      ∀ (cols : Finset Id), (∀ J ∈ cols, Supported J ∧ Squarefree J) →
        (∀ J ∈ cols, N[J] ≤ L) → ∀ a : Id → ℂ,
        (∑ z ∈ shortRows K U, ‖∑ J ∈ cols, idealRowHom z J * a J‖ ^ 2) ≤
          C * shortSexticEnvelope ε K U L * ∑ J ∈ cols, ‖a J‖ ^ 2 := by
  obtain ⟨A, hA, hfree⟩ := free_energy_le_of_uniform hU ε hε
  let C := max reciprocalSquareMass 128
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 128).trans_le (le_max_right _ _)
  refine ⟨216 * A * C, by positivity, ?_⟩
  intro K U L hK hU' hL cols hs hn a
  have hh := shortRows_energy_le_free_fibres K U hK hU' cols a (fun X => A * freeSexticEnvelope ε X L)
    (fun X hX => by unfold freeSexticEnvelope; positivity) (hfree cols hs L hL hn)
  rw [← Finset.mul_sum] at hh
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have he := short_sum_envelope_le hε.le hK hU' hL
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 216 * A by positivity)
  simpa only [C, mul_assoc] using h

end
end GoldbachSexticCompletedRowSplit

#print axioms GoldbachSexticCompletedRowSplit.shortRows_energy_le_of_uniform
