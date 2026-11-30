import GbActualFarGramPoissonArithmetic

namespace GoldbachActualFarGramPoissonArithmetic

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.ConcreteTraceCRT
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes supported_mul_iff)
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open OAI.DisjointSexticGauss GoldbachSexticDirectDetector GoldbachUnitRowLongRefinement
open GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly
open UniqueFactorizationMonoid (moebius)
open scoped BigOperators Classical SchwartzMap ComplexConjugate

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

private theorem far_pairs_eq_filter_offDiag (cols : Finset Id) (d : ℕ) :
    (cols ×ˢ cols).filter (fun p => farNormGap d p.1 p.2) =
      cols.offDiag.filter (fun p => farNormGap d p.1 p.2) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨hI, hJ⟩, hf⟩
    exact ⟨⟨hI, hJ, far_gap_ne hf⟩, hf⟩
  · rintro ⟨⟨hI, hJ, _⟩, hf⟩
    exact ⟨⟨hI, hJ⟩, hf⟩

private theorem far_cols_eq_filter (cols : Finset Id) (d : ℕ) (I : Id) :
    cols \ nearNormColumns cols d I = cols.filter (farNormGap d I) := by
  ext J
  simp only [Finset.mem_sdiff, nearNormColumns, Finset.mem_filter, farNormGap]
  tauto

/-- The weighted actual finite Gram sum is indexed by coprime quotient
pairs within each exact common-ideal fiber. The norm gap remains a condition
on the two original columns. -/
theorem weighted_outside_norm_far_gram_eq_gcd
    (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (b X K : ℝ) (v : ℝ → ℝ) (d : ℕ) :
    let cols := outsideColumns S D b X
    let coeff := outsideCoefficient S Ψ m f W X
    (∑ z ∈ disk K, (radialWeight v K z : ℂ) * outsideNormFarGram S D Ψ m f z W b X d) =
      (X : ℂ)⁻¹ * ∑ G ∈ gcdIndices cols, ∑ p ∈ farResidualPairs cols G d,
        (coeff (G * p.1) * star (coeff (G * p.2))) *
          kernel (disk K) (radialWeight v K) (G * p.1) (G * p.2) := by
  let cols := outsideColumns S D b X
  let coeff := outsideCoefficient S Ψ m f W X
  let rows := disk K
  let w := radialWeight v K
  let c (z : O) (I : Id) := idealRowHom z I * coeff I
  let F (p : Id × Id) := pairContribution rows w coeff p
  have hcols (I : Id) (hI : I ∈ cols) : Supported I := by
    have h := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
    exact ⟨h.1, h.2.2⟩
  have hGram (z : O) :
      (∑ I ∈ cols, ∑ J ∈ cols \ nearNormColumns cols d I, c z I * star (c z J)) =
        ∑ p ∈ cols.offDiag.filter (fun p => farNormGap d p.1 p.2), c z p.1 * star (c z p.2) := by
    rw [← far_pairs_eq_filter_offDiag, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro I _
    rw [← Finset.sum_filter, far_cols_eq_filter]
  have hG :
      (∑ p ∈ cols.offDiag.filter (fun p => farNormGap d p.1 p.2), F p) =
        ∑ G ∈ gcdIndices cols, ∑ p ∈ farResidualPairs cols G d, F (G * p.1, G * p.2) := by
    let T (p : Id × Id) := if farNormGap d p.1 p.2 then F p else 0
    have hGroup : (∑ G ∈ gcdIndices cols, ∑ p ∈ gcdFiber cols G, T p) =
        ∑ p ∈ cols.offDiag, T p :=
      Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem pairGcd hp) _
    rw [Finset.sum_filter]
    change (∑ p ∈ cols.offDiag, T p) = _
    rw [← hGroup]
    apply Finset.sum_congr rfl
    intro G hG
    have hG0 := (gcdIndices_supported cols hcols G hG).1
    rw [sum_gcdFiber_eq_sum_residual cols G hG0 hcols T, farResidualPairs, Finset.sum_filter]
  change (∑ z ∈ rows, (w z : ℂ) * ((X : ℂ)⁻¹ *
    (∑ I ∈ cols, ∑ J ∈ cols \ nearNormColumns cols d I, c z I * star (c z J)))) = _
  simp_rw [hGram, mul_left_comm _ ((X : ℂ)⁻¹), ← Finset.mul_sum]
  apply congrArg (fun t : ℂ => (X : ℂ)⁻¹ * t)
  calc
    _ = ∑ p ∈ cols.offDiag.filter (fun p => farNormGap d p.1 p.2),
        ∑ z ∈ rows, (w z : ℂ) * (c z p.1 * star (c z p.2)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ p ∈ cols.offDiag.filter (fun p => farNormGap d p.1 p.2), F p := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp only [F]
      rw [pairContribution, kernel, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp only [c, star_mul]
      ring
    _ = _ := hG

/-- Exact dual-band expansion of the actual far-column Gram sum. Each
Möbius divisor uses the row dilation `K / N[E]`; the two coprime residual
columns use their original coefficients at `G * A` and `G * B`. -/
theorem weighted_outside_norm_far_gram_eq_dual_bands
    (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (b X K : ℝ) (hK : 0 < K) (v : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hΦ : ∀ t, Φ t = (v t : ℂ)) (hcut : Function.support Φ ⊆ Set.Iic 1) (d : ℕ) :
    let cols := outsideColumns S D b X
    let coeff := outsideCoefficient S Ψ m f W X
    (∑ z ∈ disk K, (radialWeight v K z : ℂ) * outsideNormFarGram S D Ψ m f z W b X d) =
      (X : ℂ)⁻¹ * ∑ G ∈ gcdIndices cols, ∑ p ∈ farResidualPairs cols G d,
        (coeff (G * p.1) * star (coeff (G * p.2))) * ∑ E ∈ idealDivisors G,
          let R := K / N[E]
          let e := ConcretePrimeRowBridge.idealGenerator E
          (moebius E : ℂ) * (idealRowHom e p.1 * star (idealRowHom e p.2)) *
            (((R : ℂ) * fixedPairRoot p.1 p.2 * oppositeExcessPhase p.1 p.2 /
              ((Real.sqrt (radicalNorm p.1) * Real.sqrt (radicalNorm p.2) : ℝ) : ℂ)) *
              ∑' j, dualBand Φ R p.1 p.2 j) := by
  let cols := outsideColumns S D b X
  let coeff := outsideCoefficient S Ψ m f W X
  dsimp only
  rw [weighted_outside_norm_far_gram_eq_gcd S D hbad Ψ m f W b X K v d]
  apply congrArg (fun t : ℂ => (X : ℂ)⁻¹ * t)
  apply Finset.sum_congr rfl
  intro G hG
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hoff, hcop⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  obtain ⟨hAp, hBp, hne⟩ := Finset.mem_offDiag.mp hoff
  have hcols (I : Id) (hI : I ∈ cols) : Supported I ∧ Squarefree I := by
    have h := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
    exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩
  have hGs := gcdIndices_supported cols (fun I hI => (hcols I hI).1) G hG
  have hA := hcols _ ((mem_residualCols cols G p.1 hGs.1).mp hAp)
  have hB := hcols _ ((mem_residualCols cols G p.2 hGs.1).mp hBp)
  have hAs := ((supported_mul_iff _ _).mp hA.1).2
  have hBs := ((supported_mul_iff _ _).mp hB.1).2
  obtain ⟨hAf, hBf⟩ := mul_left_quotients_SixthPowerFree hA.2 hB.2 hAs hBs
  rw [common_pair_disk_kernel_eq_dual_bands v Φ hΦ hcut K hK G p.1 p.2 hGs hAs hBs hcop hne hAf hBf]

/-- The full weighted square, with only the diagonal removed. Within each
exact gcd fiber both residual columns vary independently except for their
coprimality condition. -/
theorem weighted_outside_energy_eq_diagonal_add_dual_bands
    (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (b X K : ℝ) (hK : 0 < K) (v : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hΦ : ∀ t, Φ t = (v t : ℂ)) (hcut : Function.support Φ ⊆ Set.Iic 1) :
    let cols := outsideColumns S D b X
    let coeff := outsideCoefficient S Ψ m f W X
    energy (disk K) cols (radialWeight v K) coeff =
      diagonal (disk K) cols (radialWeight v K) coeff +
        (∑ G ∈ gcdIndices cols, ∑ p ∈ residualPairs cols G,
          (coeff (G * p.1) * star (coeff (G * p.2))) * ∑ E ∈ idealDivisors G,
            let R := K / N[E]
            let e := ConcretePrimeRowBridge.idealGenerator E
            (moebius E : ℂ) * (idealRowHom e p.1 * star (idealRowHom e p.2)) *
              (((R : ℂ) * fixedPairRoot p.1 p.2 * oppositeExcessPhase p.1 p.2 /
                ((Real.sqrt (radicalNorm p.1) * Real.sqrt (radicalNorm p.2) : ℝ) : ℂ)) *
                ∑' j, dualBand Φ R p.1 p.2 j)).re := by
  let cols := outsideColumns S D b X
  let coeff := outsideCoefficient S Ψ m f W X
  let rows := disk K
  let w := radialWeight v K
  change energy rows cols w coeff = _
  have hcols (I : Id) (hI : I ∈ cols) : Supported I ∧ Squarefree I := by
    have h := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
    exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩
  have hs : ∀ I ∈ cols, Supported I := fun I hI => (hcols I hI).1
  rw [energy_eq_diagonal_add_gcd rows cols w coeff hs]
  apply congrArg (fun t : ℂ => diagonal rows cols w coeff + t.re)
  apply Finset.sum_congr rfl
  intro G hG
  have hGs := gcdIndices_supported cols hs G hG
  rw [sum_gcdFiber_eq_sum_residual cols G hGs.1 hs]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hoff, hcop⟩ := Finset.mem_filter.mp hp
  obtain ⟨hAp, hBp, hne⟩ := Finset.mem_offDiag.mp hoff
  have hA := hcols _ ((mem_residualCols cols G p.1 hGs.1).mp hAp)
  have hB := hcols _ ((mem_residualCols cols G p.2 hGs.1).mp hBp)
  have hAs := ((supported_mul_iff _ _).mp hA.1).2
  have hBs := ((supported_mul_iff _ _).mp hB.1).2
  obtain ⟨hAf, hBf⟩ := mul_left_quotients_SixthPowerFree hA.2 hB.2 hAs hBs
  rw [pairContribution, common_pair_disk_kernel_eq_dual_bands v Φ hΦ hcut K hK G p.1 p.2 hGs
    hAs hBs hcop hne hAf hBf]

end

end GoldbachActualFarGramPoissonArithmetic

#print axioms GoldbachActualFarGramPoissonArithmetic.weighted_outside_norm_far_gram_eq_dual_bands
#print axioms GoldbachActualFarGramPoissonArithmetic.weighted_outside_energy_eq_diagonal_add_dual_bands
