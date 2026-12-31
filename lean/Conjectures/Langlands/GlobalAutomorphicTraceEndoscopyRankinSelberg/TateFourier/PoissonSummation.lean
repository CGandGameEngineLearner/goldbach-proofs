
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.LatticeQuotient


/-!
Poisson summation on a discrete cocompact additive lattice. We unfold over
a fundamental domain, with its actual Haar volume. All continuous characters
trivial on the lattice occur in the final sum. The finite level is internal.
-/

noncomputable section
open MeasureTheory Set Topology
open scoped Pointwise
namespace LFInfra.TateFourier.Poisson

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] {Γ D : AddSubgroup G} {F : Set G}
  {μ : Measure G} [μ.IsAddHaarMeasure] {f : G → ℂ}

/-- Fourier integral at a frequency of the lattice quotient. -/
def coefficient (μ : Measure G) (f : G → ℂ) (χ : Dual Γ) : ℂ :=
  ∫ x, f x * χ.val x ∂μ

omit [IsTopologicalAddGroup G] in
theorem integrable_coefficient (hf : IsLocallyConstant f) (hc : HasCompactSupport f)
    (χ : Dual Γ) : Integrable (fun x ↦ f x * χ.val x) μ :=
  (hf.continuous.mul χ.property.1).integrable_of_hasCompactSupport
    (hc.mul_right (f' := χ.val))

/-- Translation by a period of the test function kills every frequency nontrivial on it. -/
theorem coefficient_zero (χ : Dual Γ) {p : G}
    (hp : p ∈ periods f) (hne : χ.val p ≠ 1) : coefficient μ f χ = 0 := by
  apply eq_zero_of_mul_eq_self_left hne
  rw [coefficient, ← integral_const_mul]
  refine Eq.trans ?_ ((measurePreserving_vadd p μ).integral_comp
    (measurableEmbedding_const_vadd p) (fun x ↦ f x * χ.val x))
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change χ.val p * (f x * χ.val x) = f (p + x) * χ.val (p + x)
  rw [AddChar.map_add_eq_mul, add_comm p, (show Function.Periodic f p from hp) x, mul_left_comm]

theorem off_level (hf : IsLocallyConstant f) (hc : HasCompactSupport f) (χ : Dual Γ)
    (h : χ ∉ range (inflate Γ (level Γ f) (lattice_le_level Γ) (level_open Γ hf hc))) :
    coefficient μ f χ = 0 := by
  by_contra hn
  apply h
  apply mem_range_inflate
  intro x hx
  obtain ⟨a, ha, p, hp, rfl⟩ := AddSubgroup.mem_sup.mp hx
  rw [AddChar.map_add_eq_mul, χ.property.2 a ha, one_mul]
  exact by_contra fun hne ↦ hn (coefficient_zero χ hp hne)

variable [Countable Γ]

/-- Unfolding as an integral over a fundamental domain. Absolute convergence
follows from the nonnegative unfolding identity applied to the norm. -/
theorem unfold_integral (hF : IsAddFundamentalDomain Γ F μ) (hi : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x in F, ∑' γ : Γ, f (γ + x) ∂μ := by
  rw [hF.integral_eq_tsum'' f hi]
  symm
  apply integral_tsum
  · exact fun γ ↦ (hi.1.comp_quasiMeasurePreserving
      (measurePreserving_vadd γ μ).quasiMeasurePreserving).restrict
  · exact (hF.lintegral_eq_tsum'' (‖f ·‖ₑ)).symm.trans_ne (ne_of_lt hi.2)

/-- Orthogonality on a fundamental domain via translation invariance. -/
theorem domain_zero (hF : IsAddFundamentalDomain Γ F μ)
    (hle : Γ ≤ D) {χ : AddChar (G ⧸ D) ℂ} (hne : χ ≠ 0) :
    ∫ x in F, χ (x : G ⧸ D) ∂μ = 0 := by
  obtain ⟨a, ha⟩ := AddChar.ne_zero_iff.mp hne
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective D a
  let π := QuotientAddGroup.mk' D
  let g (x : G) := χ (π x)
  have hinv (γ : Γ) (x : G) : g (γ +ᵥ x) = g x := by
    have hk : π γ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (hle γ.property)
    change χ (π ((γ : G) + x)) = χ (π x)
    rw [map_add, hk, zero_add]
  apply eq_zero_of_mul_eq_self_left ha
  calc
    χ (π b) * (∫ x in F, g x ∂μ) = ∫ x in F, g (b + x) ∂μ := by
      rw [← integral_const_mul]
      simp only [g, map_add, AddChar.map_add_eq_mul]
    _ = ∫ x in b +ᵥ F, g x ∂μ :=
      ((measurePreserving_vadd b μ).setIntegral_image_emb
        (measurableEmbedding_const_vadd b) g F).symm
    _ = ∫ x in F, g x ∂μ := (hF.vadd_of_comm b).setIntegral_eq hF hinv

/-- The finite dual sum is concentrated on the origin of the finite quotient. -/
def kernel (D : AddSubgroup G) [Finite (G ⧸ D)] (x : G) : ℂ :=
  ∑ χ : AddChar (G ⧸ D) ℂ, χ (x : G ⧸ D)

theorem domain_kernel [Finite (G ⧸ D)] (hF : IsAddFundamentalDomain Γ F μ)
    (hm : μ F ≠ ⊤) (hle : Γ ≤ D) (ho : IsOpen (D : Set G)) :
    ∫ x in F, kernel D x ∂μ = (μ.real F : ℂ) := by
  let : IsFiniteMeasure (μ.restrict F) := isFiniteMeasure_restrict.mpr hm
  let : DiscreteTopology (G ⧸ D) := QuotientAddGroup.discreteTopology ho
  have hint (χ : AddChar (G ⧸ D) ℂ) :
      Integrable (fun x : G ↦ χ (x : G ⧸ D)) (μ.restrict F) :=
    Integrable.of_bound ((show Continuous χ from continuous_of_discreteTopology).comp
      QuotientAddGroup.continuous_mk).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ (χ.norm_apply _).le)
  unfold kernel
  rw [integral_finsetSum _ (fun χ _ ↦ hint χ), Finset.sum_eq_single 0]
  · simp
  · exact fun _ _ h ↦ domain_zero hF hle h
  · simp

theorem finite_level_sum [Finite (G ⧸ level Γ f)]
    (hF : IsAddFundamentalDomain Γ F μ) (hm : μ F ≠ ⊤)
    (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∑ χ : AddChar (G ⧸ level Γ f) ℂ, coefficient μ f
        (inflate Γ _ (lattice_le_level Γ) (level_open Γ hf hc) χ) =
      (μ.real F : ℂ) * ∑' γ : Γ, f γ := by
  let D := level Γ f
  let π := QuotientAddGroup.mk' D
  have hle : Γ ≤ D := lattice_le_level Γ
  have ho : IsOpen (D : Set G) := level_open Γ hf hc
  have hi (χ : AddChar (G ⧸ D) ℂ) : Integrable (fun x ↦ f x * χ (π x)) μ :=
    integrable_coefficient hf hc (inflate Γ D hle ho χ)
  have hprod : (fun x ↦ f x * kernel D x) =
      fun x ↦ ∑ χ : AddChar (G ⧸ D) ℂ, f x * χ (π x) := by
    funext x
    unfold kernel
    rw [Finset.mul_sum]
    rfl
  have hsum : Integrable (fun x ↦ f x * kernel D x) μ := by
    rw [hprod]
    exact integrable_finsetSum _ fun χ _ ↦ hi χ
  have hperiod (γ : Γ) (x : G) : kernel D (γ + x) = kernel D x := by
    have hk : π γ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (hle γ.property)
    have he : π (γ + x) = π x := by rw [map_add, hk, zero_add]
    exact Finset.sum_congr rfl fun χ _ ↦ congrArg χ he
  calc
    _ = ∫ x, f x * kernel D x ∂μ := by
      rw [hprod, integral_finsetSum _ (fun χ _ ↦ hi χ)]
      rfl
    _ = ∫ x in F, kernel D x * (∑' γ : Γ, f γ) ∂μ := by
      rw [unfold_integral hF hsum]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x ↦ ?_
      simp_rw [hperiod, tsum_mul_right]
      by_cases hx : x ∈ D
      · rw [shift_sum Γ x hx, mul_comm]
      · have hk : kernel D x = 0 :=
          AddChar.sum_apply_eq_zero_iff_ne_zero.mpr
            (mt (QuotientAddGroup.eq_zero_iff x).mp hx)
        rw [hk, mul_zero, zero_mul]
    _ = _ := by rw [integral_mul_const, domain_kernel hF hm hle ho]

omit [Countable Γ] in
/-- The spectral support is finite even when the full annihilator is infinite. -/
theorem spectral_support [CompactSpace (G ⧸ Γ)]
    (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    Function.HasFiniteSupport (coefficient (Γ := Γ) μ f) := by
  let : Finite (G ⧸ level Γ f) := finite_level Γ hf hc
  exact (Set.finite_range (inflate Γ _ (lattice_le_level Γ) (level_open Γ hf hc))).subset
    fun χ hχ ↦ by_contra fun h ↦ hχ (off_level hf hc χ h)

/-- Poisson summation in a convergence-aware form. The spectrum is the entire
annihilator of Γ. The covolume is the actual mass of a fundamental domain. -/
theorem lattice_hasSum [CompactSpace (G ⧸ Γ)]
    (hF : IsAddFundamentalDomain Γ F μ) (hm : μ F ≠ ⊤)
    (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    HasSum (coefficient (Γ := Γ) μ f) ((μ.real F : ℂ) * ∑' γ : Γ, f γ) := by
  let : Finite (G ⧸ level Γ f) := finite_level Γ hf hc
  apply ((inflate_injective Γ _ (lattice_le_level Γ) (level_open Γ hf hc)).hasSum_iff
    (off_level hf hc)).mp
  rw [← finite_level_sum hF hm hf hc]
  exact hasSum_fintype _

/-- Discrete cocompact Poisson formula, with finite supports on both sides. -/
theorem lattice [T1Space G] [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]
    (hF : IsAddFundamentalDomain Γ F μ) (hm : μ F ≠ ⊤)
    (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    Function.HasFiniteSupport (fun γ : Γ ↦ f γ) ∧
    Function.HasFiniteSupport (coefficient (Γ := Γ) μ f) ∧
    (∑' γ : Γ, f γ) = (μ.real F : ℂ)⁻¹ * ∑' χ : Dual Γ, (∫ x, f x * χ.val x ∂μ) := by
  refine ⟨lattice_support Γ hc, spectral_support hf hc, ?_⟩
  have hn : (μ.real F : ℂ) ≠ 0 := by
    exact_mod_cast (measureReal_ne_zero_iff hm).mpr (hF.measure_ne_zero (NeZero.ne μ))
  change _ = (μ.real F : ℂ)⁻¹ * ∑' χ : Dual Γ, coefficient μ f χ
  rw [(lattice_hasSum hF hm hf hc).tsum_eq, inv_mul_cancel_left₀ hn]

end LFInfra.TateFourier.Poisson
