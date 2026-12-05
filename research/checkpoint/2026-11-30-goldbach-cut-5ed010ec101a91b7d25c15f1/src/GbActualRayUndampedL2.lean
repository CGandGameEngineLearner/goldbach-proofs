import GbActualMaskedUndampedL2
import GbActualDualGaussRaySaving

namespace GoldbachActualRayUndampedL2

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (norm_at_least_one primaryGenerator squarefreeGaussCoefficient)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open GoldbachDampedMovingL2Scale GoldbachActualMaskedUndampedL2 GoldbachModFourSixthRaySelector
open GoldbachFixedRayUndampedShift GoldbachActualDualGaussRaySaving
open GoldbachSexticBandKernel (gaussAmplitude)
open scoped Classical BigOperators ContDiff

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

private theorem finite_weighted_energy {ι κ : Type} (T : Finset ι) (R : Finset κ)
    (A : κ → ι → ℂ) (g : κ → ℂ) (B E : ℝ)
    (hg : ∀ r ∈ R, ‖g r‖ ≤ B) (hA : ∀ r ∈ R, (∑ i ∈ T, ‖A r i‖ ^ 2) ≤ E) :
    (∑ i ∈ T, ‖∑ r ∈ R, g r * A r i‖ ^ 2) ≤ (R.card : ℝ) ^ 2 * B ^ 2 * E := by
  calc
    _ ≤ ∑ i ∈ T, (R.card : ℝ) * ∑ r ∈ R, ‖g r * A r i‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => OAI.CubicEisenstein.norm_sum_sq_le_card R (fun r => g r * A r i))
    _ = (R.card : ℝ) * ∑ i ∈ T, ∑ r ∈ R, ‖g r * A r i‖ ^ 2 := (Finset.mul_sum ..).symm
    _ = (R.card : ℝ) * ∑ r ∈ R, ‖g r‖ ^ 2 * ∑ i ∈ T, ‖A r i‖ ^ 2 := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun r _ => by simp only [norm_mul, mul_pow, Finset.mul_sum])
    _ ≤ (R.card : ℝ) * ∑ _r ∈ R, B ^ 2 * E := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum (fun r hr => mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (hg r hr) 2) (hA r hr)
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg B))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 1100000 in
/-- The twelve shifts realizing the actual mod-four phase only enlarge the
row cap by a fixed constant. The ideal mask remains precisely the original one. -/
theorem actual_ray_undamped_sixth_free_energy (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (σ ε η : ℝ) (hσ : 1 / 20 < σ) (hσ' : σ ≤ 1 / 4) (hε : 0 < ε)
    (hη : 0 < η) (hη' : η < 1 / 4) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ W : ℝ → ℂ, Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∃ C : ℝ, 0 < C ∧ ∀ (t : O), t ≠ 0 →
      ∀ (D : ℕ) (Y U K : ℝ), 0 < Y → b * Y ≤ D → 0 < U → 1 ≤ K →
      L * N[J[t]] * K * U ^ 6 ≤ Y ^ (1 + σ) → ∀ T : Finset O,
      (∀ c ∈ T, c ≠ 0 ∧ N[J[c]] ≤ K ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[c]).count P < 6) →
      ∀ (M : Id), M ≠ 0 → ∀ (G : Coord → ℂ) (B : ℝ), 0 ≤ B →
      (∀ r, odd r → ‖G r‖ ≤ B) →
      (∑ c ∈ T, ‖∑ I ∈ outsideIdealsUpTo (primeSupport M ∪ reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * idealRowHom (t * c) I * W (N[I] / Y) * G (residue (primaryGenerator I))‖ ^ 2) ≤
        C * B ^ 2 * dampedSixthEnvelope σ ε (L * N[J[t]] * K) b Y U * N[M] ^ (2 * η) := by
  let P := Fin 3 × Fin 2 × Fin 2
  let s (j : P) := rayShift j.1 j.2.1 j.2.2
  let n (j : P) := N[J[s j]]
  let L := 1 + ∑ j : P, n j
  let R : Finset Coord := Finset.univ.filter odd
  let A := (R.card : ℝ) + 1
  have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  have hN1 (j : P) : 1 ≤ n j := norm_at_least_one _
    (Ideal.span_singleton_eq_bot.not.mpr (rayShift_ne_zero j.1 j.2.1 j.2.2))
  have hNL (j : P) : n j ≤ L :=
    (Finset.single_le_sum (f := n) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨L, hL, ?_⟩
  intro W hs hW
  obtain ⟨C, hC, hBound⟩ := actual_masked_undamped_sixth_free_energy q χ W a b ha hb hs hW σ ε η hσ hσ' hε hη hη'
  refine ⟨A ^ 2 * (144 * C), by unfold A; positivity, ?_⟩
  intro t ht D Y U K hY hD hU hK hScale T hT M hM G B hB hG
  let F := outsideIdealsUpTo (primeSupport M ∪ reflectionExcludedPrimes q) D
  let f (c : O) (I : Id) := baseChangeWeight χ I * idealRowHom (t * c) I * W (N[I] / Y)
  let d (j : P) (c : O) := ∑ I ∈ F, baseChangeWeight χ I * idealRowHom ((t * s j) * c) I * W (N[I] / Y)
  let E := C * dampedSixthEnvelope σ ε (L * N[J[t]] * K) b Y U * N[M] ^ (2 * η)
  have hE : 0 ≤ E := by
    apply mul_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply mul_nonneg hC.le
    exact dampedSixthEnvelope_nonneg _ _ _ _ _ _
      (mul_nonneg (mul_nonneg (zero_le_one.trans hL) (Nat.cast_nonneg _)) (zero_le_one.trans hK))
      (zero_le_one.trans hb) hY.le hU.le
  have hd (j : P) : (∑ c ∈ T, ‖d j c‖ ^ 2) ≤ E := by
    let K' := (L / n j) * K
    have hn := zero_lt_one.trans_le (hN1 j)
    have hK' : K ≤ K' := le_mul_of_one_le_left (zero_le_one.trans hK) ((one_le_div hn).mpr (hNL j))
    have hKN : N[J[t * s j]] * K' = L * N[J[t]] * K := by
      rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]
      change (N[J[t]] * n j) * ((L / n j) * K) = _
      field_simp [hn.ne'] <;> ring
    have h := hBound (t * s j) (mul_ne_zero ht (rayShift_ne_zero j.1 j.2.1 j.2.2)) D Y U K' hY hD hU
      (hK.trans hK') (by rw [hKN]; exact hScale) T
      (fun c hc => ⟨(hT c hc).1, (hT c hc).2.1.trans hK', (hT c hc).2.2⟩) M hM
    rw [hKN] at h
    exact h
  let u (r : Coord) (c : O) := ∑ I ∈ F, if residue (primaryGenerator I) = r then f c I else 0
  have hu (r : Coord) (hr : r ∈ R) : (∑ c ∈ T, ‖u r c‖ ^ 2) ≤ 144 * E := by
    have hro := (Finset.mem_filter.mp hr).2
    let g (j : P) := raySelectorCoeff r j.1 j.2.1 j.2.2
    have hU (c : O) : u r c = (∑ j : P, g j * d j c) / 12 := by
      have h := oriented_expansion q χ M D W Y (t * c) r hro
      dsimp only at h
      change (∑ I ∈ F, if residue (primaryGenerator I) = r then
        baseChangeWeight χ I * idealRowHom (t * c) I * W (N[I] / Y) else 0) = _
      rw [h]
      simp only [P, Fintype.sum_prod_type, g, d, s, F, mul_right_comm t c]
    calc
      _ ≤ ∑ c ∈ T, ‖∑ j : P, g j * d j c‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro c _
        rw [hU, norm_div]
        exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _))
          (div_le_self (norm_nonneg _) (by norm_num)) 2
      _ ≤ (Finset.univ.card : ℝ) ^ 2 * (1 : ℝ) ^ 2 * E :=
        finite_weighted_energy T (Finset.univ : Finset P) d g 1 E
          (fun j _ => (norm_raySelectorCoeff r hro j.1 j.2.1 j.2.2).le) (fun j _ => hd j)
      _ = _ := by norm_num [P, Fintype.card_prod]
  have hSum (c : O) : (∑ I ∈ F, f c I * G (residue (primaryGenerator I))) = ∑ r ∈ R, G r * u r c :=
    weighted_expansion q χ M D W Y (t * c) G
  change (∑ c ∈ T, ‖∑ I ∈ F, f c I * G (residue (primaryGenerator I))‖ ^ 2) ≤ _
  simp_rw [hSum]
  calc
    _ ≤ (R.card : ℝ) ^ 2 * B ^ 2 * (144 * E) :=
      finite_weighted_energy T R u G B (144 * E)
        (fun r hr => hG r (Finset.mem_filter.mp hr).2) hu
    _ ≤ A ^ 2 * B ^ 2 * (144 * E) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by unfold A; linarith) 2) (sq_nonneg B)) (by positivity)
    _ = _ := by unfold E; ring

#print axioms actual_ray_undamped_sixth_free_energy

end
end GoldbachActualRayUndampedL2
