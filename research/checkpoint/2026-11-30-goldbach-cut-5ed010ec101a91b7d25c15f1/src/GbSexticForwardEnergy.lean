import GbSexticAnalyticArithmetic

open scoped BigOperators Classical SchwartzMap ContDiff
open OAI.ActualEisensteinCubic (O eisEmbedding_norm_sq_eq_absNorm_span)
open OAI.CanonicalQuadraticSieve (Supported supported_primaryGenerator_ne_zero)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec)
open OAI.CanonicalRowCompletion (idealRowHom)
open OAI.ConcretePrimeRowBridge (mem_rowNormDisk)
open OAI.ConcreteTraceCRT (eisEmbedding)
open GoldbachSexticDivisorAssembly (disk radialWeight)
open GoldbachSexticGcdEnergy (energy)

namespace GoldbachSexticForwardEnergy

local notation "Id" => Ideal O

noncomputable def majorantBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def majorantWeight : ℝ → ℝ := fun t => majorantBump t

noncomputable def majorantSchwartz : 𝓢(ℝ, ℂ) :=
  (majorantBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp majorantBump.contDiff)

theorem majorantSchwartz_apply (t : ℝ) : majorantSchwartz t = (majorantWeight t : ℂ) := rfl

theorem majorantSchwartz_support : Function.support majorantSchwartz ⊆ Set.Iic 1 := by
  intro t ht
  have h : t ∈ Function.support majorantBump := by
    intro ht0
    apply ht
    rw [majorantSchwartz_apply]
    change (majorantBump t : ℂ) = 0
    exact_mod_cast ht0
  rw [majorantBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h
  exact (le_abs_self t).trans h.le

theorem majorantWeight_bounds (t : ℝ) : 0 ≤ majorantWeight t ∧ majorantWeight t ≤ 1 :=
  ⟨majorantBump.nonneg, majorantBump.le_one⟩

theorem majorantWeight_at_short_radius {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1 / 2) :
    majorantWeight t = 1 := by
  apply majorantBump.one_of_mem_closedBall
  change dist t 0 ≤ 1 / 2
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg h₀] using h₁

theorem forward_energy_le_majorant (rows cols : Finset Id) (a : Id → ℂ) {A : ℝ} (hA : 0 < A)
    (hrows : ∀ I ∈ rows, Supported I) (hcap : ∀ I ∈ rows, (Ideal.absNorm I : ℝ) ≤ A) :
    (∑ I ∈ rows, ‖∑ J ∈ cols, a J * idealRowHom (primaryGenerator I) J‖ ^ 2) ≤
      energy (disk (2 * A)) cols (radialWeight majorantWeight (2 * A)) a := by
  have hcap2 : 0 < 2 * A := by positivity
  have hspan (I : Id) (hI : I ∈ rows) : Ideal.span {primaryGenerator I} = I :=
    (primaryGenerator_spec I (supported_primaryGenerator_ne_zero I (hrows I hI))).1
  have hmem (I : Id) (hI : I ∈ rows) : primaryGenerator I ∈ disk (2 * A) := by
    rw [disk, mem_rowNormDisk, hspan I hI]
    refine ⟨Nat.pos_of_ne_zero (fun h => (hrows I hI).1 (Ideal.absNorm_eq_zero_iff.mp h)), ?_⟩
    exact (Nat.le_floor_iff hcap2.le).2 ((hcap I hI).trans (by linarith))
  have hwall (I : Id) (hI : I ∈ rows) :
      radialWeight majorantWeight (2 * A) (primaryGenerator I) = 1 := by
    rw [radialWeight, eisEmbedding_norm_sq_eq_absNorm_span, hspan I hI]
    apply majorantWeight_at_short_radius (by positivity)
    exact (div_le_iff₀ hcap2).2 (by linarith only [hcap I hI])
  have hinj : Set.InjOn (primaryGenerator : Id → O) ↑rows := by
    intro I hI J hJ he
    change I ∈ rows at hI
    change J ∈ rows at hJ
    rw [← hspan I hI, ← hspan J hJ, he]
  let f (z : O) := radialWeight majorantWeight (2 * A) z * ‖∑ J ∈ cols, a J * idealRowHom z J‖ ^ 2
  calc
    _ = ∑ I ∈ rows, f (primaryGenerator I) := by
      apply Finset.sum_congr rfl
      intro I hI
      simp only [f, hwall I hI, one_mul]
    _ = ∑ z ∈ rows.image primaryGenerator, f z := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => by obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hz; exact hmem I hI)
      (fun z _ _ => mul_nonneg (majorantWeight_bounds _).1 (sq_nonneg _))

end GoldbachSexticForwardEnergy

#print axioms GoldbachSexticForwardEnergy.majorantSchwartz_support
#print axioms GoldbachSexticForwardEnergy.forward_energy_le_majorant
