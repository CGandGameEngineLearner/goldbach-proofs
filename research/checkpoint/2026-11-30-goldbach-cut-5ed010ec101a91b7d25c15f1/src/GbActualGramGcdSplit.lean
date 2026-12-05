import GbActualFarGramPoissonAssembly

namespace GoldbachActualFarGramPoissonArithmetic

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes supported_mul_iff)
open OAI.IdealMobiusDivisorSum (idealDivisors)
open OAI.DisjointSexticGauss GoldbachSexticDirectDetector
open GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly
open UniqueFactorizationMonoid (moebius)
open scoped BigOperators Classical SchwartzMap

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def dualPairKernel (Φ : 𝓢(ℝ, ℂ)) (K : ℝ) (G A B : Id) : ℂ :=
  ∑ E ∈ idealDivisors G,
    let X := K / N[E]
    let e := ConcretePrimeRowBridge.idealGenerator E
    (moebius E : ℂ) * (idealRowHom e A * star (idealRowHom e B)) *
      (((X : ℂ) * fixedPairRoot A B * oppositeExcessPhase A B /
        ((Real.sqrt (radicalNorm A) * Real.sqrt (radicalNorm B) : ℝ) : ℂ)) *
        ∑' j, dualBand Φ X A B j)

/-- Split the actual weighted row energy at any condition on the exact
common ideal. Only the first part uses Poisson. The other part retains its
physical square kernel for the direct detector. -/
theorem weighted_outside_energy_eq_diagonal_add_split
    (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (b X K : ℝ) (hK : 0 < K) (v : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hΦ : ∀ t, Φ t = (v t : ℂ)) (hcut : Function.support Φ ⊆ Set.Iic 1) (P : Id → Prop) :
    let cols := outsideColumns S D b X
    let coeff := outsideCoefficient S Ψ m f W X
    let rows := disk K
    let w := radialWeight v K
    energy rows cols w coeff =
      diagonal rows cols w coeff +
        (∑ G ∈ (gcdIndices cols).filter P, ∑ p ∈ residualPairs cols G,
          (coeff (G * p.1) * star (coeff (G * p.2))) * dualPairKernel Φ K G p.1 p.2).re +
        (∑ G ∈ (gcdIndices cols).filter (fun G => ¬ P G), ∑ p ∈ residualPairs cols G,
          pairContribution rows w coeff (G * p.1, G * p.2)).re := by
  let cols := outsideColumns S D b X
  let coeff := outsideCoefficient S Ψ m f W X
  let rows := disk K
  let w := radialWeight v K
  change energy rows cols w coeff = _
  let F (p : Id × Id) := pairContribution rows w coeff p
  let raw (G : Id) := ∑ p ∈ residualPairs cols G, F (G * p.1, G * p.2)
  have hcols (I : Id) (hI : I ∈ cols) : Supported I ∧ Squarefree I := by
    have h := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
    exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩
  have hs : ∀ I ∈ cols, Supported I := fun I hI => (hcols I hI).1
  have hRaw : (∑ G ∈ gcdIndices cols, ∑ p ∈ gcdFiber cols G, F p) =
      ∑ G ∈ gcdIndices cols, raw G := by
    apply Finset.sum_congr rfl
    intro G hG
    exact sum_gcdFiber_eq_sum_residual cols G (gcdIndices_supported cols hs G hG).1 hs F
  have hDual : (∑ G ∈ (gcdIndices cols).filter P, raw G) =
      ∑ G ∈ (gcdIndices cols).filter P, ∑ p ∈ residualPairs cols G,
        (coeff (G * p.1) * star (coeff (G * p.2))) * dualPairKernel Φ K G p.1 p.2 := by
    apply Finset.sum_congr rfl
    intro G hG
    have hGs := gcdIndices_supported cols hs G (Finset.mem_filter.mp hG).1
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hoff, hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨hAp, hBp, hne⟩ := Finset.mem_offDiag.mp hoff
    have hA := hcols _ ((mem_residualCols cols G p.1 hGs.1).mp hAp)
    have hB := hcols _ ((mem_residualCols cols G p.2 hGs.1).mp hBp)
    have hAs := ((supported_mul_iff _ _).mp hA.1).2
    have hBs := ((supported_mul_iff _ _).mp hB.1).2
    obtain ⟨hAf, hBf⟩ := mul_left_quotients_SixthPowerFree hA.2 hB.2 hAs hBs
    dsimp only [F]
    rw [pairContribution, common_pair_disk_kernel_eq_dual_bands v Φ hΦ hcut K hK G p.1 p.2 hGs
      hAs hBs hcop hne hAf hBf]
    rfl
  rw [energy_eq_diagonal_add_gcd rows cols w coeff hs]
  change diagonal rows cols w coeff + (∑ G ∈ gcdIndices cols, ∑ p ∈ gcdFiber cols G, F p).re = _
  rw [hRaw, ← Finset.sum_filter_add_sum_filter_not (s := gcdIndices cols) P raw,
    Complex.add_re, hDual, add_assoc]

end

end GoldbachActualFarGramPoissonArithmetic

#print axioms GoldbachActualFarGramPoissonArithmetic.weighted_outside_energy_eq_diagonal_add_split
