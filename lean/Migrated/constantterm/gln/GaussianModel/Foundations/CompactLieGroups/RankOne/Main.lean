-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.CompactLieGroups.Basic
import GaussianModel.Foundations.CompactLieGroups.RankOne.CentralExtension
import GaussianModel.Foundations.CompactLieGroups.RankOne.Subgroups
import GaussianModel.Foundations.CompactLieGroups.LieAlgebra

namespace GaussianFoundations.Lie
open Topology Function Subgroup
open Set hiding center centralizer mem_center_iff
variable {G H : Type} [Group G] [TopologicalSpace G] [T2Space G] [Group H] [TopologicalSpace H] [T2Space H]

theorem isQuaternionic_iff : IsQuaternionic G ↔ ∃ f : S3 →* G, Continuous f ∧ Surjective f := by
  refine ⟨?_, fun ⟨f, c, s⟩ => ?_⟩
  · rintro (h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact ⟨1, continuous_const, surjective_to_subsingleton _⟩
    · exact ⟨e.symm.toMonoidHom.comp rot, e.symm.continuous.comp continuous_rot, e.symm.surjective.comp rot_surjective⟩
    · have e := S3.equivSU2.trans e.symm
      exact ⟨e, e.continuous, e.surjective⟩
  by_cases t : f.ker = ⊤
  · exact .inl (subsingleton_of_forall_eq 1 (s.forall.2 fun _ => t.ge trivial))
  have n (q) (h : f q = 1) := S3.normal f.ker t h
  by_cases h : f (-1) = 1
  · exact .inr <| .inl <| equiv_of_same_ker f c s rot continuous_rot rot_surjective fun q => by grind [rot_eq_one]
  · exact .inr <| .inr <| equiv_of_same_ker f c s S3.equivSU2.toMonoidHom S3.equivSU2.continuous S3.equivSU2.surjective fun q =>
      .trans (by grind) S3.equivSU2.toMulEquiv.map_eq_one_iff.symm

theorem IsQuaternionic.of_surjective (h : IsQuaternionic G) (p : G →* H) (c : Continuous p) (s : Surjective p) : IsQuaternionic H :=
  have ⟨f, k, t⟩ := isQuaternionic_iff.1 h
  isQuaternionic_iff.2 ⟨p.comp f, c.comp k, s.comp t⟩

theorem IsQuaternionic.bijective (h : IsQuaternionic G) (p : G →* SU2) (c : Continuous p) {g} (n : p g ≠ 1) : Bijective p := by
  obtain ⟨f, k, s⟩ := isQuaternionic_iff.1 h
  obtain ⟨q, rfl⟩ := s g
  have e := S3.equivSU2.symm
  have b : Bijective (p ∘ f) := (e.bijective.of_comp_iff' _).1 <|
    S3.bijective (e.toMonoidHom.comp (p.comp f)) (e.continuous.comp (c.comp k)) fun h => n (by simpa using congr($h q))
  exact ⟨b.1.of_comp_right s, b.2.of_comp⟩

theorem IsQuaternionic.injective (h : IsQuaternionic G) (p : G →* SU2) (c : Continuous p) (s : Surjective p) : Injective p :=
  have ⟨g, e⟩ := s (S3.equivSU2 S3.I)
  (h.bijective p c (g := g) (by simp [e, S3.ext_iff])).1

variable [IsTopologicalGroup G] [CompactSpace G]

theorem SU2.finite_or_surjective (p : G →* SU2) (c : Continuous p) (i : Injective p) (h : IsQuaternionic (connectedComponentOfOne G)) :
    Finite G ∨ Surjective p := by
  refine or_iff_not_imp_right.2 fun n => ?_
  have := IsLie.of_injective p c i
  have one (g : connectedComponentOfOne G) : p g = 1 := by_contra fun e =>
    n (.of_comp (h.bijective (p.comp (Subgroup.subtype _)) (c.comp continuous_subtype_val) e).2)
  have : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one <| isOpen_of_Exp_mem (S := ⊥) fun X =>
    (map_eq_one_iff p i).1 (one ⟨_, (isPreconnected_range continuous_Exp).subset_connectedComponent ⟨0, Exp_zero⟩ ⟨X, rfl⟩⟩)
  exact finite_of_compact_of_discrete

theorem SU2.finite_or_eq_top {K : Subgroup SU2} (c : IsClosed (K : Set SU2)) (h : IsQuaternionic (connectedComponentOfOne K)) : Finite K ∨ K = ⊤ :=
  have : CompactSpace K := isCompact_iff_compactSpace.1 c.isCompact
  (finite_or_surjective K.subtype continuous_subtype_val Subtype.val_injective h).imp_right fun s => K.range_subtype ▸ MonoidHom.range_eq_top.2 s

variable [IsLie G]

theorem isOpen_sup_centralizer {K : Subgroup G} (c : IsClosed (K : Set G)) :
    IsOpen ((K ⊔ centralizer K).subgroupOf (normalizer K) : Set (normalizer (K : Set G))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 c.isCompact
  let E := embedded K
  refine isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [E.trace.eventually_inner E.ρ E.cont E.unit (fun z => (K.normalizerMonoidHom z).toMonoidHom)
    (.subtype_mk (f := fun p : normalizer (K : Set G) × K => p.1.1 * p.2.1 * p.1.1⁻¹) (by fun_prop) _) (o := 1) (by simp)] with z ⟨a, h⟩
  refine mem_subgroupOf.2 ((Subgroup.mul_mem_cancel_left _ (mem_sup_left a.2)).1 (mem_sup_right fun x m => ?_))
  have : z.1 * x * z.1⁻¹ = a.1⁻¹ * x * a := congr($(E.inj (h ⟨x, m⟩)).1)
  simpa [mul_assoc] using congr(a.1 * $this.symm * z.1)

end GaussianFoundations.Lie
