import GbActualGramGcdSplit

namespace GoldbachSmoothedRowMajorant

open OAI GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly
open OAI.ActualEisensteinCubic OAI.ConcreteTraceCRT OAI.CanonicalRowCompletion
open OAI.SecondPassArithmetic (firstFrequencyDisk mem_firstFrequencyDisk)
open scoped BigOperators Classical ContDiff SchwartzMap

/-- A fixed smooth radial majorant for the half disk. Its values are real
and its support meets the truncation hypothesis in the exact Poisson formula. -/
theorem exists_half_disk_majorant :
    ∃ v : ℝ → ℝ, ∃ Φ : 𝓢(ℝ, ℂ), ∃ Cw : ℝ, 0 < Cw ∧
      (∀ t, Φ t = (v t : ℂ)) ∧ Function.support Φ ⊆ Set.Iic 1 ∧
      (∀ t, 0 ≤ v t ∧ v t ≤ Cw) ∧ (∀ t, |t| ≤ 1 / 2 → v t = 1) := by
  have hSub : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro t ht
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  obtain ⟨U, hUs, _, hUSupport, hUOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_Ioo isClosed_Icc hSub
  let v (t : ℝ) := (U t) ^ 2
  let f : ℝ → ℂ := fun t => (v t : ℂ)
  have hSupport : Function.support f ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    have hU : t ∈ Function.support U := by
      intro h
      exact ht (by simp [f, v, h])
    rw [hUSupport] at hU
    exact ⟨hU.1.le, hU.2.le⟩
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hSupport
  have hfs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (hUs.pow 2)
  let Φ := hfc.toSchwartzMap hfs
  have hΦ (t : ℝ) : Φ t = (v t : ℂ) := rfl
  refine ⟨v, Φ, SchwartzMap.seminorm ℝ 0 0 Φ + 1, by positivity, hΦ, ?_, ?_, ?_⟩
  · intro t ht
    exact (hSupport ht).2
  · intro t
    have he : ‖Φ t‖ = v t := by
      rw [hΦ, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact ⟨sq_nonneg _, (he ▸ SchwartzMap.norm_le_seminorm ℝ Φ t).trans (by linarith)⟩
  · intro t ht
    change (U t) ^ 2 = 1
    rw [(hUOne t).mp (by simpa only [Set.mem_Icc, abs_le] using ht), one_pow]

/-- The exact weighted rows at radius K control the original half disk at the
same normalization, for arbitrary finite column coefficients. -/
theorem half_disk_energy_le (cols : Finset (Ideal O)) (coeff : Ideal O → ℂ)
    (v : ℝ → ℝ) (hv : ∀ t, 0 ≤ v t) (hvOne : ∀ t, |t| ≤ 1 / 2 → v t = 1)
    {K : ℝ} (hK : 0 < K) (rows : Finset O) (hRows : rows ⊆ (firstFrequencyDisk (K / 2)).erase 0) :
    (∑ z ∈ rows, ‖∑ I ∈ cols, coeff I * idealRowHom z I‖ ^ 2) ≤
      energy (disk K) cols (radialWeight v K) coeff := by
  have hz (z : O) (hz : z ∈ rows) := Finset.mem_erase.mp (hRows hz)
  have hSub : rows ⊆ disk K := by
    intro z hz'
    obtain ⟨hzero, hnorm⟩ := hz z hz'
    exact (TruncatedPrincipalPoisson.mem_rowNormDisk_floor hK.le z).mpr
      ⟨hzero, ((mem_firstFrequencyDisk _ _).mp hnorm).trans (by linarith)⟩
  have hOne (z : O) (hz' : z ∈ rows) : radialWeight v K z = 1 := by
    have h := (mem_firstFrequencyDisk _ _).mp (hz z hz').2
    unfold radialWeight
    apply hvOne
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ hK).mpr (h.trans_eq (by ring))
  let f (z : O) := ‖∑ I ∈ cols, coeff I * idealRowHom z I‖ ^ 2
  change (∑ z ∈ rows, f z) ≤ ∑ z ∈ disk K, radialWeight v K z * f z
  have hEq : (∑ z ∈ rows, f z) = ∑ z ∈ rows, radialWeight v K z * f z := by
    apply Finset.sum_congr rfl
    intro z hz'
    rw [hOne z hz', one_mul]
  rw [hEq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun z _ _ => mul_nonneg (hv _) (sq_nonneg _))

#print axioms exists_half_disk_majorant
#print axioms half_disk_energy_le

end GoldbachSmoothedRowMajorant
