import Mathlib

namespace GD
open Topology Filter

theorem compactSpan (K : Type) [NontriviallyNormedField K] [CompleteSpace K]
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [T2Space M] [Module K M] [ContinuousSMul K M] [FiniteDimensional K M]
    {r : X → M} (hr : Continuous r) (z : X) (o : Set M) (ho : IsOpen o) (h0 : 0 ∈ o) :
    ∀ᶠ x in 𝓝 z, ∀ f : M →ₗ[K] M, (∀ y, f (r y) ∈ Set.range r) → f (r x - r z) ∈ o := by
  classical
  obtain ⟨ι, a, -, hspan, hi⟩ := exists_linearIndependent' K r
  let S := Submodule.span K (Set.range (r ∘ a))
  let b : Module.Basis ι K S := Module.Basis.span hi
  haveI : Finite ι := hi.finite
  letI := Fintype.ofFinite ι
  have hS (x : X) : r x ∈ S := by
    dsimp [S]
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self x)
  let w : X → S := fun x => ⟨r x, hS x⟩
  have hw : Continuous w := hr.subtype_mk hS
  let F : X × (ι → X) → M := fun p =>
    ∑ i, b.repr (w p.1 - w z) i • r (p.2 i)
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro i _
    have hc : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    exact (hc.comp ((hw.comp continuous_fst).sub continuous_const)).smul
      (hr.comp ((continuous_apply i).comp continuous_snd))
  have hp : ({z} : Set X) ×ˢ (Set.univ : Set (ι → X)) ⊆ F ⁻¹' o := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    change x = z at hx
    subst x
    simpa [F] using h0
  obtain ⟨u, v, hu, -, hzu, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (ho.preimage hF) hp
  filter_upwards [hu.mem_nhds (hzu (Set.mem_singleton z))] with x hx f hf
  choose y hy using fun i => hf (a i)
  have hd : F (x, y) ∈ o := huv (show (x, y) ∈ u ×ˢ v from ⟨hx, hv (Set.mem_univ _)⟩)
  have he := congrArg (f.comp S.subtype) (b.sum_repr (w x - w z))
  rw [map_sum] at he
  change _ = f (r x - r z) at he
  rw [← he]
  have hb (i : ι) : (b i : M) = r (a i) :=
    congrArg Subtype.val (Module.Basis.span_apply hi i)
  simpa only [F, hy, map_smul, LinearMap.comp_apply, Submodule.subtype_apply, hb] using hd

end GD
