import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# The projector onto the simultaneous generalized eigenspaces with selected eigenvalues

`f i` are commuting endomorphisms of a finite-dimensional vector space `M` over an algebraically
closed field, and `good` is a condition on the systems of eigenvalues `χ : ι → K`. `M` is the
direct sum of the simultaneous generalized eigenspaces `⨅ i, (f i).maxGenEigenspace (χ i)`;
`ordPart f good` is the sum of those with `good χ`, `restPart f good` the sum of the others, and
`proj f good hcomm` is the projector onto the first along the second (`isCompl`,
`isIdempotentElem_proj`, `range_proj`).

For the ordinary projector of Hida, `f` is the family of the operators `U_p` and `good χ` says
that every `χ p` is a `p`-adic unit.

* `proj_mem`: if a subspace `p` is stable under all `f i`, then `proj` maps `p` into `p`; and if
  every element of `p` in a simultaneous generalized eigenspace with a good system of eigenvalues
  lies in a subspace `Z`, then `proj` maps `p` into `Z`.
-/

noncomputable section

open Module Module.End Set

namespace New.BrumerStark.OrdinaryPart

variable {K M ι : Type*} [Field K] [IsAlgClosed K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] (f : ι → End K M) (good : (ι → K) → Prop)

/-- The sum of the simultaneous generalized eigenspaces with a good system of eigenvalues. -/
def ordPart : Submodule K M :=
  ⨆ (χ : ι → K) (_ : good χ), ⨅ i, (f i).maxGenEigenspace (χ i)

/-- The sum of the other simultaneous generalized eigenspaces. -/
def restPart : Submodule K M :=
  ⨆ (χ : ι → K) (_ : ¬good χ), ⨅ i, (f i).maxGenEigenspace (χ i)

variable {f}

omit [IsAlgClosed K] [FiniteDimensional K M] in
theorem mapsTo_of_commute (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) (i j : ι) (φ : K) :
    MapsTo (f i) ((f j).maxGenEigenspace φ) ((f j).maxGenEigenspace φ) := by
  rcases eq_or_ne j i with rfl | hij
  · exact mapsTo_maxGenEigenspace_of_comm (Commute.refl _) φ
  · exact mapsTo_maxGenEigenspace_of_comm (hcomm hij) φ

/-- `M = ordPart ⊕ restPart`. -/
theorem isCompl (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) :
    IsCompl (ordPart f good) (restPart f good) := by
  have htop := iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f (mapsTo_of_commute hcomm)
    (fun i ↦ iSup_maxGenEigenspace_eq_top (f i))
  have hind := independent_iInf_maxGenEigenspace_of_forall_mapsTo f (mapsTo_of_commute hcomm)
  refine ⟨?_, ?_⟩
  · exact hind.disjoint_biSup_biSup (s := {χ | good χ}) (t := {χ | ¬good χ})
      (Set.disjoint_left.2 fun χ h1 h2 ↦ h2 h1)
  · rw [codisjoint_iff, ordPart, restPart, ← iSup_split]
    exact htop

variable (f)

/-- The projector onto `ordPart f good` along `restPart f good`. -/
def proj (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) : End K M :=
  (ordPart f good).projection (restPart f good) (isCompl good hcomm)

variable {f}

theorem isIdempotentElem_proj (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) :
    IsIdempotentElem (proj f good hcomm) :=
  Submodule.isIdempotentElem_projection (isCompl good hcomm)

theorem range_proj (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) :
    LinearMap.range (proj f good hcomm) = ordPart f good :=
  Submodule.range_projection (isCompl good hcomm)

theorem proj_apply_of_mem (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) {m : M}
    (hm : m ∈ ordPart f good) : proj f good hcomm m = m :=
  Submodule.projection_apply_of_mem_left (isCompl good hcomm) hm

/-- An element of a subspace `p` stable under all `f i` is the sum of an element of the sum of the
good simultaneous generalized eigenspaces of `p` and an element of the sum of the others. -/
theorem exists_add_of_mapsTo (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (p : Submodule K M) (hp : ∀ i, MapsTo (f i) p p) {m : M} (hm : m ∈ p) :
    ∃ a ∈ ⨆ (χ : ι → K) (_ : good χ), p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i),
      ∃ b ∈ ⨆ (χ : ι → K) (_ : ¬good χ), p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i), a + b = m := by
  have hg : Pairwise fun i j ↦ Commute ((f i).restrict (hp i)) ((f j).restrict (hp j)) :=
    fun i j hij ↦ LinearMap.ext fun x ↦ Subtype.ext
      (congrArg (fun T : End K M ↦ T x.1) (hcomm hij).eq)
  have htop := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun i ↦ (f i).restrict (hp i)) hg (fun i ↦ iSup_maxGenEigenspace_eq_top _)
  have h1 : ⨆ χ : ι → K, p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i) = p := by
    have h2 := congrArg (Submodule.map p.subtype) htop
    rw [Submodule.map_iSup, Submodule.map_subtype_top] at h2
    have h3 : ∀ χ : ι → K, p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i) =
        Submodule.map p.subtype (⨅ i, maxGenEigenspace ((f i).restrict (hp i)) (χ i)) :=
      fun χ ↦ Submodule.inf_iInf_maxGenEigenspace_of_forall_mapsTo f p hp
    exact (iSup_congr h3).trans h2
  rw [iSup_split _ good] at h1
  rw [← h1] at hm
  exact Submodule.mem_sup.1 hm

/-- The projector respects a stable subspace `p`, and maps it into `Z` when the good simultaneous
generalized eigenvectors of `p` lie in `Z`. -/
theorem proj_mem (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) (p Z : Submodule K M)
    (hp : ∀ i, MapsTo (f i) p p)
    (hZ : ∀ χ : ι → K, good χ → p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i) ≤ Z) {m : M}
    (hm : m ∈ p) : proj f good hcomm m ∈ p ⊓ Z := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mapsTo good hcomm p hp hm
  have hle1 : (⨆ (χ : ι → K) (_ : good χ), p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i)) ≤
      ordPart f good := iSup₂_mono fun χ _ ↦ inf_le_right
  have hle2 : (⨆ (χ : ι → K) (_ : ¬good χ), p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i)) ≤
      restPart f good := iSup₂_mono fun χ _ ↦ inf_le_right
  have ha_ord : a ∈ ordPart f good := hle1 ha
  have hb_rest : b ∈ restPart f good := hle2 hb
  have e : proj f good hcomm (a + b) = a := by
    rw [map_add, proj_apply_of_mem good hcomm ha_ord]
    have h1 : proj f good hcomm b = 0 :=
      Submodule.projection_apply_right (isCompl good hcomm) ⟨b, hb_rest⟩
    rw [h1, add_zero]
  rw [e]
  have hle3 : (⨆ (χ : ι → K) (_ : good χ), p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i)) ≤ p :=
    iSup₂_le fun χ _ ↦ inf_le_left
  have hle4 : (⨆ (χ : ι → K) (_ : good χ), p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i)) ≤ Z :=
    iSup₂_le fun χ hχ ↦ hZ χ hχ
  exact ⟨hle3 ha, hle4 ha⟩

end New.BrumerStark.OrdinaryPart
