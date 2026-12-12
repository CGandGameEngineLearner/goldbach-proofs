import GbActualShortColumns
import GbActualHalfDiskReceiver
import GbDoubleDiskScales

namespace GoldbachNormalizedOutsideDisk

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CanonicalQuadraticSieve (idealRange)
open OAI.SecondPassArithmetic (firstFrequencyDisk mem_firstFrequencyDisk normHeightTwist normHeightTwist_norm_le)
open OAI.ConcretePrimeRowBridge (idealGenerator)
open GoldbachSexticFixedLabelWidth GoldbachSexticDirectDetector
open GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly
open GoldbachSmoothedRowMajorant GoldbachActualHalfDiskReceiver
open GoldbachActualShortColumns GoldbachFarPoissonScale GoldbachDoubleDiskScales
open scoped Classical BigOperators SchwartzMap ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

noncomputable def HasSmallCommonDualBudget (Φ : 𝓢(ℝ, ℂ)) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a b : ℝ) : Prop :=
  ∃ degree : ℕ, ∀ W : ℝ → ℂ, Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
    ∀ M Dm : ℝ, 0 ≤ M → (∀ s, ‖W s‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
      ∀ (D : ℕ) (θ Z k y r ν w : ℝ), 1 < Z →
        497 / 500 ≤ k → 249 / 250 ≤ y → 0 ≤ r → r ≤ 23 / 10000 →
        0 ≤ ν → ν ≤ 77 / 100000 → 0 ≤ w → w ≤ 1 / 100000 →
        k + 2 * r ≤ 99901 / 100000 → y + ν + r ≤ 1 →
        b = Z ^ w → b * Z ^ y ≤ D →
        ∀ (Ψ : O →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
        ∀ m : O, m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
        ∀ f : idealRange (Z ^ ν),
          let S := reflectionExcludedPrimes q
          let X := Z ^ y
          let coef := outsideCoefficient S (normHeightTwist Ψ θ) m (idealGenerator f.val) W X
          ‖smallCommonDual Φ Z (Z ^ k) (outsideColumns S D b X) coef‖ / X ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 663 / 4000)

noncomputable def HasNormalizedOutsideDiskBound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (scale : ℝ) : Prop :=
  ∃ degree : ℕ, ∀ W : ℝ → ℂ, Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
    ∀ M Dm : ℝ, 0 ≤ M → (∀ s, ‖W s‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
      ∀ (D : ℕ) (θ Z k X r ν : ℝ), 1 < Z → 0 ≤ k → 0 ≤ r → 0 ≤ ν →
        0 < X → 1 ≤ b * X → b ≤ Z ^ (1 / 100000 : ℝ) → b * X ≤ D →
        k + 2 * r ≤ 99901 / 100000 → X ≤ Z ^ (1 - ν - r) →
        ∀ (Ψ : O →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
        ∀ m : O, m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
        ∀ f : idealRange (Z ^ ν),
          let S := reflectionExcludedPrimes q
          (∑ z ∈ (firstFrequencyDisk (Z ^ k / scale)).erase 0,
            ‖(Real.sqrt X : ℂ)⁻¹ *
              outsideCanonicalRow S D (reflectionExcludedPrimes_bad q)
                (normHeightTwist Ψ θ) m (idealGenerator f.val) z W X‖ ^ 2) ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 663 / 4000)

set_option maxHeartbeats 1600000 in
/-- The combined physical and Poisson bound on the normalized outside row. -/
theorem half_disk_of_small_common_dual {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (hb : 1 ≤ b) (v : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ)) (Cw : ℝ) (hCw : 0 ≤ Cw)
    (hΦ : ∀ t, Φ t = (v t : ℂ)) (hCut : Function.support Φ ⊆ Set.Iic 1)
    (hv : ∀ t, 0 ≤ v t ∧ v t ≤ Cw) (hvOne : ∀ t, |t| ≤ 1 / 2 → v t = 1)
    (hDual : HasSmallCommonDualBudget Φ χ a b) : HasNormalizedOutsideDiskBound χ a b 2 := by
  obtain ⟨degree, hDualW⟩ := hDual
  obtain ⟨C₁, hC₁, hDirect⟩ := normalized_direct_disk_of_budget
  obtain ⟨C₂, hC₂, hWeighted⟩ := normalized_weighted_energy_of_smallCommonDual
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨C₃, hC₃, hSmall⟩ := hDualW W hsW hW M Dm hM hWM hDm
  let Ca := 3 * C₁ * b * M ^ 2
  let Cb := C₂ * Cw * b * M ^ 2
  have hCa : 0 ≤ Ca := by unfold Ca; positivity
  have hCb : 0 ≤ Cb := by unfold Cb; positivity
  refine ⟨Ca + Cb + C₃, by linarith only [hCa, hCb, hC₃], ?_⟩
  intro D θ Z k X r ν hZ hk hr hν hX hBX hbZ hD hrow hcol Ψ hΨ m hm hmCap f
  let S := reflectionExcludedPrimes q
  let hbad := reflectionExcludedPrimes_bad q
  let Ψ' := normHeightTwist Ψ θ
  let l := idealGenerator f.val
  let K := Z ^ k
  let rows := (firstFrequencyDisk (K / 2)).erase 0
  let cols := outsideColumns S D b X
  let coef := outsideCoefficient S Ψ' m l W X
  let F (z : O) := ‖∑ I ∈ cols, coef I * idealRowHom z I‖ ^ 2
  let E := Z ^ (1 - r + 663 / 4000)
  let T := (1 + ‖θ‖) ^ degree
  let y := Real.logb Z X
  let w := Real.logb Z b
  let ell := w + y
  have hz := zero_lt_one.trans hZ
  have hb0 := zero_le_one.trans hb
  have hK : 1 ≤ K := Real.one_le_rpow hZ.le hk
  have hE : 0 ≤ E := by unfold E; positivity
  have hT : 1 ≤ T := by unfold T; exact one_le_pow₀ (by linarith [norm_nonneg θ])
  have hΨ' : ∀ z, ‖Ψ' z‖ ≤ 1 :=
    fun z => (normHeightTwist_norm_le Ψ θ z).trans (hΨ.norm_le (initialBase_norm χ) z)
  have hXp : Z ^ y = X := Real.rpow_logb hz hZ.ne' hX
  have hbp : Z ^ w = b := Real.rpow_logb hz hZ.ne' (zero_lt_one.trans_le hb)
  have hw0 : 0 ≤ w := Real.logb_nonneg hZ hb
  have hw : w ≤ 1 / 100000 :=
    (Real.rpow_le_rpow_left_iff hZ).mp (hbp ▸ hbZ)
  have hy : y + ν + r ≤ 1 := by
    have h := (Real.rpow_le_rpow_left_iff hZ).mp (hXp ▸ hcol)
    linarith only [h]
  have hEll : b * X = Z ^ ell := by
    rw [Real.rpow_add hz, hbp, hXp]
  have hEllBudget : ell + r ≤ 1 + 1 / 100000 := by unfold ell; linarith only [hy, hν, hw]
  have hSub : rows ⊆ disk K := by
    intro z hz'
    obtain ⟨h0, hcap⟩ := Finset.mem_erase.mp hz'
    exact (OAI.TruncatedPrincipalPoisson.mem_rowNormDisk_floor (zero_le_one.trans hK) z).mpr
      ⟨h0, ((mem_firstFrequencyDisk _ _).mp hcap).trans (by linarith only [hK])⟩
  have hEq (z : O) :
      ‖(Real.sqrt X : ℂ)⁻¹ * outsideCanonicalRow S D hbad Ψ' m l z W X‖ ^ 2 = F z / X := by
    rw [outsideCanonicalRow_eq_operator S D hbad (reflectionExcludedPrimes_prime q)
      Ψ' m l z W b X hX (fun t ht => (hsW ht).2) hD]
    unfold F
    simp only [mul_comm (idealRowHom z _)]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt hX.le]
    ring
  change (∑ z ∈ rows, ‖(Real.sqrt X : ℂ)⁻¹ *
    outsideCanonicalRow S D hbad Ψ' m l z W X‖ ^ 2) ≤ (Ca + Cb + C₃) * T * E
  simp_rw [hEq, ← Finset.sum_div]
  by_cases hShort : k / 6 + ell + 1 / 500000 ≤ 1 - r + 663 / 4000 ∧
      5 * k / 6 + ell / 3 + 1 / 500000 ≤ 1 - r + 663 / 4000
  · have hDet : directDetectorEnvelope (1 / 1000000) K (b * X) ≤ 3 * E := by
      rw [hEll]
      exact direct_budget hZ.le hr hrow hEllBudget hShort.1 hShort.2
    have h := hDirect S D hbad Ψ' hΨ' m l W b X M K (3 * E) hX hBX hK hM hWM hDet
    have hSum : (∑ z ∈ rows, F z) ≤ energy (disk K) cols (fun _ => 1) coef := by
      simpa only [energy, F, one_mul] using
        Finset.sum_le_sum_of_subset_of_nonneg hSub (f := F) (fun z _ _ => sq_nonneg _)
    calc
      _ ≤ energy (disk K) cols (fun _ => 1) coef / X := div_le_div_of_nonneg_right hSum hX.le
      _ ≤ C₁ * b * M ^ 2 * (3 * E) := h
      _ = Ca * E := by unfold Ca; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hE
        exact (by linarith only [hCb, hC₃] : Ca ≤ Ca + Cb + C₃).trans
          (le_mul_of_one_le_right (by linarith only [hCa, hCb, hC₃]) hT)
  · obtain ⟨hkF, hyF, hrF, hνF⟩ := residual_constraints hr hν hw hrow hy (by
      rcases le_or_gt (k / 6 + ell + 1 / 500000) (1 - r + 663 / 4000) with h | h
      · exact Or.inr (lt_of_not_ge (fun h' => hShort ⟨h, h'⟩))
      · exact Or.inl h)
    have hDual₀ : ‖smallCommonDual Φ Z K cols coef‖ / X ≤ C₃ * T * E := by
      have h := hSmall D θ Z k y r ν w hZ hkF hyF hr hrF hν hνF hw0 hw hrow hy hbp.symm
        (by rwa [hXp]) Ψ hΨ m hm hmCap f
      dsimp only at h
      rw [hXp] at h
      exact h
    have hWeight := hWeighted S D hbad Ψ' hΨ' m l W b X M Z k ell r hX hZ.le hk hr hrow
      (by unfold ell; linarith only [hw0, hyF]) hEllBudget hEll hM hWM v Φ Cw (C₃ * T * E)
      hCw hΦ hCut hv hDual₀
    have hSum : (∑ z ∈ rows, F z) ≤ energy (disk K) cols (radialWeight v K) coef :=
      half_disk_energy_le cols coef v (fun t => (hv t).1) hvOne (zero_lt_one.trans_le hK) rows (by rfl)
    calc
      _ ≤ energy (disk K) cols (radialWeight v K) coef / X := div_le_div_of_nonneg_right hSum hX.le
      _ ≤ Cb * E + C₃ * T * E := hWeight
      _ ≤ Cb * T * E + C₃ * T * E :=
        add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCb hT) hE) le_rfl
      _ = (Cb + C₃) * T * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hCa]) (zero_le_one.trans hT)) hE

#print axioms half_disk_of_small_common_dual

end GoldbachNormalizedOutsideDisk
