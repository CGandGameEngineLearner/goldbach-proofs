import GbUnitCubeNearNormGram
import GbSexticAnalyticArithmetic

namespace GoldbachActualFarGramPoissonArithmetic

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.ConcreteTraceCRT
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes supported_mul_iff)
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open OAI.DisjointSexticGauss GoldbachSexticDirectDetector GoldbachUnitRowLongRefinement
open GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly
open UniqueFactorizationMonoid (moebius normalizedFactors)
open scoped BigOperators Classical SchwartzMap ComplexConjugate

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def farNormGap (d : ℕ) (I J : Id) : Prop :=
  ¬ (I.absNorm - d ≤ J.absNorm ∧ J.absNorm ≤ I.absNorm + d)

def farResidualPairs (cols : Finset Id) (G : Id) (d : ℕ) : Finset (Id × Id) :=
  (residualPairs cols G).filter (fun p => farNormGap d (G * p.1) (G * p.2))

theorem far_gap_ne {d : ℕ} {I J : Id} (h : farNormGap d I J) : I ≠ J := by
  rintro rfl
  exact h ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩

/-- A single radial kernel on the row disk, in the exact coprime dual-band
normalization. There is no principal row contribution for distinct ideals. -/
theorem kernel_disk_eq_dual_bands (v : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hΦ : ∀ t, Φ t = (v t : ℂ)) (hcut : Function.support Φ ⊆ Set.Iic 1)
    (K : ℝ) (hK : 0 < K) (A B : Id) (hA : Supported A) (hB : Supported B)
    (hAB : IsCoprime A B) (hne : A ≠ B)
    (hAf : SixthPowerFree A) (hBf : SixthPowerFree B) :
    kernel (disk K) (radialWeight v K) A B =
      ((K : ℂ) * fixedPairRoot A B * oppositeExcessPhase A B /
        ((Real.sqrt (radicalNorm A) * Real.sqrt (radicalNorm B) : ℝ) : ℂ)) *
        ∑' j, dualBand Φ K A B j := by
  let f (z : O) := (idealRowHom z A * star (idealRowHom z B)) * Φ (‖eisEmbedding z‖ ^ 2 / K)
  have hsupp (z : O) (hz : z ∉ disk K) : f z = 0 := by
    by_cases hz0 : z = 0
    · subst z
      dsimp only [f]
      rw [opposite_row_zero A B hA hB hne, zero_mul]
    · have hzpos : 0 < GoldbachSexticLatticeBands.rowNorm z :=
        Nat.pos_of_ne_zero (GoldbachSexticLatticeBands.rowNorm_ne_zero hz0)
      have hZ : K < (GoldbachSexticLatticeBands.rowNorm z : ℝ) := by
        by_contra! hle
        exact hz (ConcretePrimeRowBridge.mem_rowNormDisk.mpr
          ⟨hzpos, (Nat.le_floor_iff hK.le).mpr hle⟩)
      have hratio : 1 < ‖eisEmbedding z‖ ^ 2 / K := by
        rw [eisEmbedding_norm_sq_eq_absNorm_span]
        exact (lt_div_iff₀ hK).mpr (by simpa only [one_mul, GoldbachSexticLatticeBands.rowNorm] using hZ)
      have hzero : Φ (‖eisEmbedding z‖ ^ 2 / K) = 0 := by
        by_contra hnot
        exact (not_le_of_gt hratio) (hcut hnot)
      simp only [f, hzero, mul_zero]
  calc
    _ = ∑ z ∈ disk K, f z := by
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [f]
      rw [hΦ, radialWeight, mul_comm]
    _ = ∑' z, f z := (tsum_eq_sum hsupp).symm
    _ = _ := oppositePoisson_eq_dualBands A B hA hB hAB hne hAf hBf Φ K hK

private theorem divisor_ne_zero {G E : Id} (hG : G ≠ 0) (hE : E ∈ idealDivisors G) :
    E ≠ 0 := by
  obtain ⟨Q, hQ⟩ := (mem_idealDivisors hG).mp hE
  intro h0
  exact hG (by rw [hQ, h0, zero_mul])

theorem mul_left_quotients_SixthPowerFree {G A B : Id}
    (hA : Squarefree (G * A)) (hB : Squarefree (G * B))
    (ha : Supported A) (hb : Supported B) : SixthPowerFree A ∧ SixthPowerFree B := by
  have hsa := hA.squarefree_of_dvd (show A ∣ G * A from dvd_mul_left A G)
  have hsb := hB.squarefree_of_dvd (show B ∣ G * B from dvd_mul_left B G)
  exact ⟨sixthPowerFree_of_factor_counts A ha.1 (fun P =>
      (Multiset.nodup_iff_count_le_one.mp
        ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors ha.1).mp hsa) P).trans_lt (by decide)),
    sixthPowerFree_of_factor_counts B hb.1 (fun P =>
      (Multiset.nodup_iff_count_le_one.mp
        ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hb.1).mp hsb) P).trans_lt (by decide))⟩

/-- Exact Möbius divisor dilation plus Poisson expansion for a pair, after
dividing out the greatest common ideal. -/
theorem common_pair_disk_kernel_eq_dual_bands (v : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hΦ : ∀ t, Φ t = (v t : ℂ)) (hcut : Function.support Φ ⊆ Set.Iic 1)
    (K : ℝ) (hK : 0 < K) (G A B : Id) (hG : Supported G) (hA : Supported A)
    (hB : Supported B) (hAB : IsCoprime A B) (hne : A ≠ B)
    (hAf : SixthPowerFree A) (hBf : SixthPowerFree B) :
    kernel (disk K) (radialWeight v K) (G * A) (G * B) =
      ∑ E ∈ idealDivisors G,
        let X := K / N[E]
        let e := ConcretePrimeRowBridge.idealGenerator E
        (moebius E : ℂ) * (idealRowHom e A * star (idealRowHom e B)) *
          (((X : ℂ) * fixedPairRoot A B * oppositeExcessPhase A B /
            ((Real.sqrt (radicalNorm A) * Real.sqrt (radicalNorm B) : ℝ) : ℂ)) *
            ∑' j, dualBand Φ X A B j) := by
  have hGA := (supported_mul_iff G A).mpr ⟨hG, hA⟩
  rw [kernel_eq_mobius_coprime _ _ _ _ hGA, gcdQuot_mul_common G A B hG.1 hAB,
    gcdQuot_mul_common G B A hG.1 hAB.symm, ← Ideal.mul_sup, hAB.sup_eq,
    ← Ideal.one_eq_top, mul_one]
  apply Finset.sum_congr rfl
  intro E hE
  have hE0 := divisor_ne_zero hG.1 hE
  have hEpos : 0 < N[E] := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hE0 (Ideal.absNorm_eq_zero_iff.mp h))
  dsimp only
  rw [kernel_radial_dilate v K hK.le E A B hE0,
    kernel_disk_eq_dual_bands v Φ hΦ hcut _ (div_pos hK hEpos) A B hA hB hAB hne hAf hBf]
  simp only [mul_assoc]

end

end GoldbachActualFarGramPoissonArithmetic

#print axioms GoldbachActualFarGramPoissonArithmetic.common_pair_disk_kernel_eq_dual_bands
