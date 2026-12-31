import Mathlib

namespace GD
open Filter Topology

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

theorem krullSep (H : Subgroup Gal(Ω/K)) (ho : IsOpen (H : Set Gal(Ω/K)))
    (g : Gal(Ω/K)) (hg : g ∉ H) :
    ∃ (z : Ω) (S : Finset Ω), g z ≠ z ∧ (∀ h ∈ H, h z = z) ∧
      ∀ h : Gal(Ω/K), (∀ x ∈ S, h x = x) → h ∈ H := by
  classical
  let A : ClosedSubgroup Gal(Ω/K) := ⟨H, OpenSubgroup.isClosed ⟨H, ho⟩⟩
  have hg' : g ∉ (IntermediateField.fixedField H).fixingSubgroup := by
    rw [show H = A.toSubgroup from rfl, InfiniteGalois.fixingSubgroup_fixedField]
    exact hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg'
  push Not at hg'
  obtain ⟨z, hz, hgz⟩ := hg'
  obtain ⟨F, hF, hFH⟩ := (krullTopology_mem_nhds_one_iff K Ω _).mp (ho.mem_nhds H.one_mem)
  let b := Module.finBasis K F
  refine ⟨z, Finset.univ.image (fun i => (b i).val), hgz,
    (IntermediateField.mem_fixedField_iff H z).mp hz, fun h hh => hFH ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hb (i) : h (b i).val = (b i).val :=
    hh _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have he : h.toAlgHom.comp F.val = F.val := by
    apply AlgHom.toLinearMap_injective
    exact b.ext hb
  exact DFunLike.congr_fun he (⟨x, hx⟩ : F)

theorem krullMatrix {E : Type} [NormedField E] {n : ℕ}
    (R : Gal(Ω/K) →* Matrix (Fin n) (Fin n) E)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Ω, ∀ g : Gal(Ω/K),
      (∀ z ∈ S, g z = z) → ∀ a b, ‖(R g - 1) a b‖ < ε) : Continuous R := by
  apply continuous_of_tendsto_nhds_one R
  change Tendsto (fun g => fun i j => R g i j) (𝓝 1)
    (𝓝 (fun i j => (1 : Matrix (Fin n) (Fin n) E) i j))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨S, hS⟩ := hc ε hε
  have hfix : ∀ᶠ g : Gal(Ω/K) in 𝓝 1, ∀ z ∈ S, g z = z := by
    apply (eventually_all_finset S).mpr
    intro z _
    exact (stabilizer_isOpen_of_isIntegral (K := K) z).mem_nhds (Subgroup.one_mem _)
  filter_upwards [hfix] with g hg
  simpa only [dist_eq_norm, Matrix.sub_apply] using hS g hg i j

end GD
