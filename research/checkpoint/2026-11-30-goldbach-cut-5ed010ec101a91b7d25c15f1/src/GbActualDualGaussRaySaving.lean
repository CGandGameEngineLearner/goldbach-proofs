import GbFixedRayUndampedShift
import GbSquarefreeDualGaussPhase

namespace GoldbachActualDualGaussRaySaving

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase
open OAI.ActualEisensteinCoordinates (residue lift residue_lift)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec squarefreeGaussCoefficient)
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes primaryGenerator_admissible)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo baseChangeWeight_zero_of_not_squarefree)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals outsideSquarefree_admissible)
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open OAI.QuadraticGaussRay (fixedGValue fixedGQuotientValue residueQuotientFour_mk)
open OAI.IdealMobiusDivisorSum (primeSupport)
open GoldbachModFourSixthRaySelector GoldbachFixedRayUndampedShift GoldbachSquarefreeDualGaussPhase
open GoldbachSexticBandKernel (gaussAmplitude)
open scoped Classical BigOperators ContDiff

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

private theorem norm_fixedG (r : Coord) : ‖fixedGValue r‖ ≤ 2 := by
  have h := OAI.RayFourExpansion.fixedGQuotientValue_norm_le_two
    (Ideal.Quotient.mk (Ideal.span {(4 : O)}) (lift r))
  simpa only [fixedGQuotientValue, residueQuotientFour_mk, residue_lift] using h

private theorem norm_sign (r : Coord) : ‖(normParity r : ℂ)‖ = 1 := by
  unfold normParity
  split_ifs <;> norm_num

def sourceDualRayWeight (right : Bool) (J : Coord → ℂ) (r : Coord) : ℂ :=
  fixedGValue r * J r * if right then star (normParity r : ℂ) else 1

theorem norm_sourceDualRayWeight (right : Bool) (J : Coord → ℂ) (B : ℝ)
    (hJ : ∀ r, odd r → ‖J r‖ ≤ B) (r : Coord) (hr : odd r) :
    ‖sourceDualRayWeight right J r‖ ≤ 2 * B := by
  have hη : ‖(if right then star (normParity r : ℂ) else 1 : ℂ)‖ = 1 := by
    cases right
    · simp
    · rw [ite_eq_left rfl, norm_star, norm_sign]
  unfold sourceDualRayWeight
  rw [norm_mul, norm_mul, hη, mul_one]
  exact mul_le_mul (norm_fixedG r) (hJ r hr) (norm_nonneg _) (by norm_num)

/-- Exact arithmetic conversion, before placing any analytic conditions on W. -/
theorem source_dual_gauss_window_eq (q : ℕ) (χ : DirichletCharacter ℂ q)
    (right : Bool) (J : Coord → ℂ) (c : O) (M : Id) (D : ℕ) (Y : ℝ) (W : ℝ → ℂ) :
    let S := primeSupport M ∪ reflectionExcludedPrimes q
    (∑ I ∈ outsideSquarefreeIdeals S D, squarefreeGaussCoefficient I * gaussAmplitude right I *
      χ I.absNorm * idealRowHom c I * W (N[I] / Y) * J (residue (primaryGenerator I))) =
      ∑ I ∈ outsideIdealsUpTo S D, baseChangeWeight χ I * idealRowHom c I *
        sourceDualRayWeight right J (residue (primaryGenerator I)) * W (N[I] / Y) := by
  let S := primeSupport M ∪ reflectionExcludedPrimes q
  let F := outsideSquarefreeIdeals S D
  let X (I : Id) := squarefreeGaussCoefficient I * gaussAmplitude right I * χ I.absNorm * idealRowHom c I *
    W (N[I] / Y) * J (residue (primaryGenerator I))
  let A (I : Id) := baseChangeWeight χ I * idealRowHom c I * sourceDualRayWeight right J (residue (primaryGenerator I)) *
    W (N[I] / Y)
  have hbad : fixedBadPrimes ⊆ S := (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
  have hEq (I : Id) (hI : I ∈ F) : X I = A I := by
    have hAdm := outsideSquarefree_admissible S D hbad I hI
    have hGen := primaryGenerator_spec I (primaryGenerator_admissible I hAdm)
    have hSup : Supported I := ⟨hAdm.1, hAdm.2.2⟩
    have hPar := actual_norm_label (primaryGenerator I) hGen.2 (by rwa [hGen.1])
    rw [hGen.1] at hPar
    unfold X A sourceDualRayWeight baseChangeWeight
    cases right
    · rw [squarefree_source_dual_phase I hSup hAdm.2.1]
      simp only [Bool.false_eq_true, ite_false, mul_one]
      ac_rfl
    · rw [squarefree_source_dual_phase_right I hSup hAdm.2.1, hPar]
      simp only [ite_true]
      ac_rfl
  change (∑ I ∈ F, X I) = ∑ I ∈ outsideIdealsUpTo S D, A I
  calc
    _ = ∑ I ∈ F, A I := Finset.sum_congr rfl hEq
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro I hI hNot
      have hN : ¬ Squarefree I := fun hsq => hNot (Finset.mem_filter.mpr ⟨hI, hsq⟩)
      simp only [A, baseChangeWeight_zero_of_not_squarefree χ I hN, zero_mul]

/-- The actual normalized cubic source phase and raw sextic Poisson Gauss
phase admit the undamped saving in either orientation and any fixed ray class. -/
theorem actual_source_dual_gauss_window_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (right : Bool) (J : Coord → ℂ) (B : ℝ),
      0 ≤ B → (∀ r, odd r → ‖J r‖ ≤ B) → ∀ (c : O), c ≠ 0 → ∀ (M : Id), M ≠ 0 →
      ∀ (D : ℕ) (Y : ℝ), 0 < Y → b * Y ≤ D →
      ‖∑ I ∈ outsideSquarefreeIdeals (primeSupport M ∪ reflectionExcludedPrimes q) D,
        squarefreeGaussCoefficient I * gaussAmplitude right I * χ I.absNorm * idealRowHom c I *
          W (N[I] / Y) * J (residue (primaryGenerator I))‖ ≤
          C * B * N[Ideal.span {c}] * N[M] ^ (1 / 10000 : ℝ) * Y ^ (71 / 75 + 1 / 1000 : ℝ) := by
  obtain ⟨C, hC, hA⟩ := actual_ray_weight_shifted_bound q χ W a b ha hb hs hW
  refine ⟨2 * C, by positivity, ?_⟩
  intro right J B hB hJ c hc M hM D Y hY hD
  have hSum := source_dual_gauss_window_eq q χ right J c M D Y W
  dsimp only at hSum
  rw [hSum]
  simp only [mul_right_comm (baseChangeWeight χ _ * idealRowHom c _) (sourceDualRayWeight right J _) (W _)]
  exact (hA (sourceDualRayWeight right J) (2 * B) (by positivity)
    (norm_sourceDualRayWeight right J B hJ) c hc M hM D Y hY hD).trans_eq (by ring)

#print axioms actual_source_dual_gauss_window_bound
#print axioms source_dual_gauss_window_eq
#print axioms norm_sourceDualRayWeight

end
end GoldbachActualDualGaussRaySaving
