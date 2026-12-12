import GbModFourSixthRaySelector
import GbUndampedMovingShift

namespace GoldbachFixedRayUndampedShift

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec)
open OAI.CanonicalQuadraticSieve (Supported primaryGenerator_admissible)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo baseChangeWeight_zero_of_not_squarefree)
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open OAI.IdealMobiusDivisorSum (primeSupport)
open GoldbachModFourSixthRaySelector GoldbachUndampedMovingShift
open scoped Classical BigOperators ContDiff

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

theorem oriented_expansion (q : ℕ) (χ : DirichletCharacter ℂ q) (M : Id) (D : ℕ)
    (W : ℝ → ℂ) (Y : ℝ) (c : O) (r : Coord) (hr : odd r) :
    let F := outsideIdealsUpTo (primeSupport M ∪ reflectionExcludedPrimes q) D
    (∑ I ∈ F, if residue (primaryGenerator I) = r then
      baseChangeWeight χ I * idealRowHom c I * W (N[I] / Y) else 0) =
      (∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, raySelectorCoeff r j e f *
        ∑ I ∈ F, baseChangeWeight χ I * idealRowHom (c * rayShift j e f) I * W (N[I] / Y)) / 12 := by
  let S := primeSupport M ∪ reflectionExcludedPrimes q
  let F := outsideIdealsUpTo S D
  let A (I : Id) := baseChangeWeight χ I
  let w (I : Id) := W (N[I] / Y)
  let u (I : Id) (j : Fin 3) (e f : Fin 2) := A I * idealRowHom (c * rayShift j e f) I * w I
  let g := raySelectorCoeff r
  change (∑ I ∈ F, if residue (primaryGenerator I) = r then A I * idealRowHom c I * w I else 0) =
    (∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, g j e f * ∑ I ∈ F, u I j e f) / 12
  have hTerm (I : Id) (hI : I ∈ F) :
      (if residue (primaryGenerator I) = r then A I * idealRowHom c I * w I else 0) =
        (∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, g j e f * u I j e f) / 12 := by
    by_cases hsq : Squarefree I
    · have hbad : OAI.CanonicalQuadraticSieve.fixedBadPrimes ⊆ S :=
        (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
      have hAdm := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mpr ⟨hI, hsq⟩)
      have hGen := primaryGenerator_spec I (primaryGenerator_admissible I hAdm)
      have hSup : Supported (Ideal.span {primaryGenerator I}) := by
        rw [hGen.1]
        exact ⟨hAdm.1, hAdm.2.2⟩
      have hProj := actual_rowHom_residue_selector (primaryGenerator I) hGen.2 hSup c r hr
      rw [hGen.1] at hProj
      calc
        _ = A I * ((if residue (primaryGenerator I) = r then 1 else 0) * idealRowHom c I) * w I := by
          split_ifs <;> simp
        _ = A I * ((∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2,
            g j e f * idealRowHom (c * rayShift j e f) I) / 12) * w I := by rw [hProj]
        _ = _ := by
          rw [← mul_div_assoc, div_mul_eq_mul_div]
          apply congrArg (fun z : ℂ => z / 12)
          simp only [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro e _
          apply Finset.sum_congr rfl
          intro f _
          unfold u
          ac_rfl
    · have hA : A I = 0 := baseChangeWeight_zero_of_not_squarefree χ I hsq
      simp only [u, hA, zero_mul, mul_zero, Finset.sum_const_zero, ite_self, zero_div]
  calc
    _ = ∑ I ∈ F, (∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, g j e f * u I j e f) / 12 :=
      Finset.sum_congr rfl hTerm
    _ = (∑ I ∈ F, ∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, g j e f * u I j e f) / 12 :=
      (Finset.sum_div _ _ _).symm
    _ = _ := by
      apply congrArg (fun z : ℂ => z / 12)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun f _ => (Finset.mul_sum ..).symm)

/-- Uniform cancellation in each actual mod-four residue of the cubic/sextic
Gauss coefficient, with the same source window and moving coprimality mask. -/
theorem actual_residue_shifted_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : O), c ≠ 0 → ∀ (M : Id), M ≠ 0 → ∀ (D : ℕ) (Y : ℝ),
      0 < Y → b * Y ≤ D → ∀ (r : Coord), odd r →
      ‖∑ I ∈ outsideIdealsUpTo (primeSupport M ∪ reflectionExcludedPrimes q) D,
        if residue (primaryGenerator I) = r then
          baseChangeWeight χ I * idealRowHom c I * W (N[I] / Y) else 0‖ ≤
          C * N[Ideal.span {c}] * N[M] ^ (1 / 10000 : ℝ) * Y ^ (71 / 75 + 1 / 1000 : ℝ) := by
  obtain ⟨C, hC, hB⟩ := actual_undamped_shifted_mask_bound q χ W a b ha hb hs hW
  let n (j : Fin 3) (e f : Fin 2) := N[Ideal.span {rayShift j e f}]
  let L := ∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, n j e f
  have hL : 0 ≤ L := Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun f _ => Nat.cast_nonneg _)))
  refine ⟨C * (L + 1), by positivity, ?_⟩
  intro c hc M hM D Y hY hD r hr
  let F := outsideIdealsUpTo (primeSupport M ∪ reflectionExcludedPrimes q) D
  let A (j : Fin 3) (e f : Fin 2) := raySelectorCoeff r j e f * ∑ I ∈ F,
    baseChangeWeight χ I * idealRowHom (c * rayShift j e f) I * W (N[I] / Y)
  let E := C * N[Ideal.span {c}] * N[M] ^ (1 / 10000 : ℝ) * Y ^ (71 / 75 + 1 / 1000 : ℝ)
  have hE : 0 ≤ E := by unfold E; positivity
  have hEach (j : Fin 3) (e f : Fin 2) : ‖A j e f‖ ≤ E * n j e f := by
    have ht := hB (c * rayShift j e f) (mul_ne_zero hc (rayShift_ne_zero j e f)) M hM D Y hY hD
    unfold A
    rw [norm_mul, norm_raySelectorCoeff r hr, one_mul]
    apply ht.trans_eq
    rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]
    unfold E n
    ring
  have hSum : ‖∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, A j e f‖ ≤ E * L := by
    calc
      _ ≤ ∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, ‖A j e f‖ := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro e _
        exact norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, E * n j e f :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun f _ => hEach j e f)))
      _ = E * L := by simp only [L, Finset.mul_sum]
  rw [oriented_expansion q χ M D W Y c r hr, norm_div]
  change ‖∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, A j e f‖ / ‖(12 : ℂ)‖ ≤ _
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ ‖∑ j : Fin 3, ∑ e : Fin 2, ∑ f : Fin 2, A j e f‖ := div_le_self (norm_nonneg _) (by norm_num)
    _ ≤ E * L := hSum
    _ ≤ E * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hE
    _ = _ := by unfold E; ring

theorem weighted_expansion (q : ℕ) (χ : DirichletCharacter ℂ q) (M : Id) (D : ℕ)
    (W : ℝ → ℂ) (Y : ℝ) (c : O) (G : Coord → ℂ) :
    let F := outsideIdealsUpTo (primeSupport M ∪ reflectionExcludedPrimes q) D
    let A (I : Id) := baseChangeWeight χ I * idealRowHom c I * W (N[I] / Y)
    (∑ I ∈ F, A I * G (residue (primaryGenerator I))) =
      ∑ r ∈ Finset.univ.filter odd, G r * ∑ I ∈ F, if residue (primaryGenerator I) = r then A I else 0 := by
  let S := primeSupport M ∪ reflectionExcludedPrimes q
  let F := outsideIdealsUpTo S D
  let R : Finset Coord := Finset.univ.filter odd
  let A (I : Id) := baseChangeWeight χ I * idealRowHom c I * W (N[I] / Y)
  change (∑ I ∈ F, A I * G (residue (primaryGenerator I))) =
    ∑ r ∈ R, G r * ∑ I ∈ F, if residue (primaryGenerator I) = r then A I else 0
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hsq : Squarefree I
  · have hbad : OAI.CanonicalQuadraticSieve.fixedBadPrimes ⊆ S :=
      (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
    have hAdm := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mpr ⟨hI, hsq⟩)
    have hGen := primaryGenerator_spec I (primaryGenerator_admissible I hAdm)
    have hSup : Supported (Ideal.span {primaryGenerator I}) := by
      rw [hGen.1]
      exact ⟨hAdm.1, hAdm.2.2⟩
    have hMem : residue (primaryGenerator I) ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, supported_residue_odd _ hSup⟩
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hMem, ite_true]
    exact mul_comm ..
  · have hA : A I = 0 := by unfold A; rw [baseChangeWeight_zero_of_not_squarefree χ I hsq, zero_mul, zero_mul]
    simp [hA]

/-- Any fixed mod-four Gauss/ray multiplier has the same cancellation. -/
theorem actual_ray_weight_shifted_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Coord → ℂ) (B : ℝ), 0 ≤ B → (∀ r, odd r → ‖G r‖ ≤ B) →
      ∀ (c : O), c ≠ 0 → ∀ (M : Id), M ≠ 0 → ∀ (D : ℕ) (Y : ℝ),
        0 < Y → b * Y ≤ D →
        ‖∑ I ∈ outsideIdealsUpTo (primeSupport M ∪ reflectionExcludedPrimes q) D,
          baseChangeWeight χ I * idealRowHom c I * W (N[I] / Y) * G (residue (primaryGenerator I))‖ ≤
          C * B * N[Ideal.span {c}] * N[M] ^ (1 / 10000 : ℝ) * Y ^ (71 / 75 + 1 / 1000 : ℝ) := by
  obtain ⟨C, hC, hB⟩ := actual_residue_shifted_bound q χ W a b ha hb hs hW
  let R : Finset Coord := Finset.univ.filter odd
  refine ⟨((R.card : ℝ) + 1) * C, by positivity, ?_⟩
  intro G B hB0 hG c hc M hM D Y hY hD
  let S := primeSupport M ∪ reflectionExcludedPrimes q
  let F := outsideIdealsUpTo S D
  let A (I : Id) := baseChangeWeight χ I * idealRowHom c I * W (N[I] / Y)
  let P (r : Coord) := ∑ I ∈ F, if residue (primaryGenerator I) = r then A I else 0
  let E := C * N[Ideal.span {c}] * N[M] ^ (1 / 10000 : ℝ) * Y ^ (71 / 75 + 1 / 1000 : ℝ)
  have hE : 0 ≤ E := by unfold E; positivity
  have hWeighted : (∑ I ∈ F, A I * G (residue (primaryGenerator I))) = ∑ r ∈ R, G r * P r :=
    weighted_expansion q χ M D W Y c G
  change ‖∑ I ∈ F, A I * G (residue (primaryGenerator I))‖ ≤ _
  rw [hWeighted]
  calc
    _ ≤ ∑ r ∈ R, ‖G r * P r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ R, B * E := by
      apply Finset.sum_le_sum
      intro r hr
      have ho := (Finset.mem_filter.mp hr).2
      rw [norm_mul]
      exact mul_le_mul (hG r ho) (hB c hc M hM D Y hY hD r ho) (norm_nonneg _) hB0
    _ = (R.card : ℝ) * (B * E) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((R.card : ℝ) + 1) * (B * E) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB0 hE)
    _ = _ := by unfold E; ring

#print axioms actual_residue_shifted_bound
#print axioms actual_ray_weight_shifted_bound
#print axioms oriented_expansion
#print axioms weighted_expansion

end
end GoldbachFixedRayUndampedShift
