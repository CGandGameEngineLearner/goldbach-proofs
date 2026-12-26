import Mathlib

open Finset Module Submodule
open scoped RealInnerProductSpace

namespace RankDescent

/-- Rescaling the individual projected columns cannot increase their span. -/
private theorem image_span_le {ι E F : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : Finset ι) (v : ι → E) (T : E →ₗ[ℝ] F) (u : ι → F)
    (hu : ∀ i ∈ L, u i ∈ ℝ ∙ T (v i)) :
    span ℝ (u '' (L : Set ι)) ≤ Submodule.map T (span ℝ (v '' (L : Set ι))) := by
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  have hm : v i ∈ span ℝ (v '' (L : Set ι)) := subset_span ⟨i, hi, rfl⟩
  exact ((span_singleton_le_iff_mem _ _).mpr (mem_map_of_mem hm)) (hu i hi)

/-- The rescaled projections of a plane have rank at most two. -/
theorem projected_plane {ι E F : Type} [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Finset ι) (v : ι → E) (T : E →ₗ[ℝ] F) (u : ι → F)
    (hp : finrank ℝ (span ℝ (v '' (L : Set ι))) ≤ 2)
    (hu : ∀ i ∈ L, u i ∈ ℝ ∙ T (v i)) :
    finrank ℝ (span ℝ (u '' (L : Set ι))) ≤ 2 :=
  (finrank_mono (image_span_le L v T u hu)).trans ((finrank_map_le T _).trans hp)

/-- A projected plane meeting the kernel in one direction and surviving
in another has one-dimensional image. Every surviving unit vector on it
therefore agrees with every other up to sign. -/
theorem projected_collapse {ι E F : Type} [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Finset ι) (v : ι → E) (T : E →ₗ[ℝ] F) (u : ι → F)
    (hp : finrank ℝ (span ℝ (v '' (L : Set ι))) ≤ 2)
    (hv : ∀ i ∈ L, v i ≠ 0)
    (hn : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → v j ∉ ℝ ∙ v i)
    (hu : ∀ i ∈ L, u i ∈ ℝ ∙ T (v i))
    (k : ι) (hk : k ∈ L) (hz : T (v k) = 0)
    (hpos : ∃ i ∈ L, T (v i) ≠ 0) :
    (∀ i ∈ L.erase k, T (v i) ≠ 0) ∧
      ∀ i ∈ L.erase k, ∀ j ∈ L.erase k, ‖u i‖ = 1 → ‖u j‖ = 1 → ⟪u i, u j⟫ ^ 2 = 1 := by
  let U := span ℝ (v '' (L : Set ι))
  have hmem (i : ι) (hi : i ∈ L) : v i ∈ U := subset_span ⟨i, hi, rfl⟩
  -- Both summands in rank-nullity are positive, so each is one.
  have hdim := (T.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective U.subtype U.subtype_injective _).finrank_eq,
    Submodule.map_comap_subtype] at hdim
  have hkline : ℝ ∙ v k ≤ U ⊓ T.ker :=
    (span_singleton_le_iff_mem _ _).mpr ⟨hmem k hk, LinearMap.mem_ker.mpr hz⟩
  have hker := finrank_mono hkline
  rw [finrank_span_singleton (hv k hk)] at hker
  obtain ⟨a, ha, hTa⟩ := hpos
  have haLine : ℝ ∙ T (v a) ≤ Submodule.map T U :=
    (span_singleton_le_iff_mem _ _).mpr (mem_map_of_mem (hmem a ha))
  have him := finrank_mono haLine
  rw [finrank_span_singleton hTa] at him
  change finrank ℝ U ≤ 2 at hp
  constructor
  · have heq := eq_of_le_of_finrank_le hkline (by
      rw [finrank_span_singleton (hv k hk)]
      omega)
    intro i hi hi0
    obtain ⟨hne, hiL⟩ := mem_erase.mp hi
    apply hn k hk i hiL hne.symm
    rw [heq]
    exact ⟨hmem i hiL, LinearMap.mem_ker.mpr hi0⟩
  · have hm (i : ι) (hi : i ∈ L.erase k) : u i ∈ Submodule.map T U :=
      image_span_le L v T u hu (subset_span ⟨i, (mem_erase.mp hi).2, rfl⟩)
    intro i hi j hj hi1 hj1
    have hne : u i ≠ 0 := by
      intro heq
      simp [heq] at hi1
    have hline : ℝ ∙ u i ≤ Submodule.map T U :=
      (span_singleton_le_iff_mem _ _).mpr (hm i hi)
    have heq := eq_of_le_of_finrank_le hline (by
      rw [finrank_span_singleton hne]
      omega)
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (heq.symm ▸ hm j hj : u j ∈ ℝ ∙ u i)
    rw [← hc, norm_smul, Real.norm_eq_abs, hi1, mul_one] at hj1
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hi1, one_pow,
      mul_one, ← sq_abs, hj1, one_pow]

end RankDescent
