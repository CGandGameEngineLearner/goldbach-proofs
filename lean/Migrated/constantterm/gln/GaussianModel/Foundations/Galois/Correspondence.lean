-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Galois.GroupLifting

namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {K L : Lin} [Tensor K] [Complete K] [Tensor L]

def SitedFieldEmbedding.IsLargest (i : SitedFieldEmbedding K L) : Prop :=
  i.range.IsGalois ∧ ∀ (M : Lin) [Tensor M] [Complete M] (j : SitedFieldEmbedding K M), j.range.IsGalois → ∃ τ : SitedFieldEmbedding M L, τ.comp j = i

variable [Complete L]

theorem IsClosure.isLargest {i : SitedFieldEmbedding K L} (h : IsClosure i.range ⊤) (rich : (⊤ : SubField K).Rich) : i.IsLargest :=
  ⟨h.1.isGalois, fun _ _ _ j g =>
    let ⟨r, inv⟩ := j.exists_inverse
    let ⟨τ, _, e⟩ := h.embeds g.top (rich.image j) (i.compPartialFieldEmb r) fun _ _ _ ⟨_, _, e⟩ => ⟨_, trivial, e⟩
    ⟨τ.total, SitedFieldEmbedding.ext (by simp [e, inv])⟩⟩

theorem theorem_B (rich : (⊤ : SubField K).Rich) : ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (i : SitedFieldEmbedding K L), i.IsLargest ∧
    ∀ (M : Lin) [Tensor M] [Complete M] (k : SitedFieldEmbedding L M), k.range.IsGalois → k.Surjective :=
  let ⟨L, _, _, i, h⟩ := isGalois_top.exists_closure rich
  ⟨L, _, ‹_›, i, h.isLargest rich, fun M _ _ k g _ _ X => k.range_apply.1 ((h.self (rich.image i)).2 M k ⊤ g.top (X := X) trivial)⟩

theorem theorem_B_unique {M : Lin} [Tensor M] [Complete M] {i : SitedFieldEmbedding K L} {j : SitedFieldEmbedding K M} (h : i.IsLargest) (k : j.IsLargest) :
    ∃ τ : SitedFieldEmbedding M L, τ.Surjective ∧ τ.comp j = i := by
  obtain ⟨τ, e⟩ := h.2 M j k.1; obtain ⟨σ, rfl⟩ := k.2 L i h.1
  obtain ⟨G, _, _, _, _, _, ρ, -, fix⟩ := h.1
  obtain ⟨g, q⟩ := ρ.conjugate (τ.comp σ).toPoint (SitedFieldEmbedding.id L).toPoint fun _ _ _ x => by
    obtain ⟨X, -, rfl⟩ := fix.le x; exact congrArg (· X) e.symm
  exact ⟨τ, fun X => ⟨_, (q X).symm⟩, e⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (ρ : Action G L) (f : ρ.Faithful)
include f

variable [T2Space G]

theorem generated_by_lie {F : SubField L} (h : ∀ N (H : Type) [Group H] [MetricSpace H] [IsTopologicalGroup H] [CompactSpace H],
    NoSmallSubgroups H → GalExt ρ.fixed N H → N ≤ F) : F = ⊤ := top_unique fun ι _ X _ => F.closed.of_dist fun ε e0 => by
  obtain ⟨H, _, _, _, -, -, π, lie, c, s, small⟩ := exists_lie G (Metric.tendsto_nhds.1 ((ρ.continuous X).tendsto 1) (ε / 3) (by positivity))
  have := s.compactSpace c
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c).isCompact
  obtain ⟨Y, y, d⟩ := (ρ.restrict π.ker).near_fixed (X := X) (ε := ε / 3) fun g => le_of_lt (by simpa [dist_comm] using small g g.2)
  obtain ⟨E, e⟩ := f.galExt
  obtain ⟨N, E', m, -⟩ := E.quotient π c s
  exact ⟨Y, h N H lie E' (by simpa [m, e] using y), by linarith⟩

variable (rich : ρ.fixed.Rich)
include rich

theorem theorem_A : BijOn (fun H : Subgroup G => ρ.fixedBy H) {H | IsClosed (H : Set G)} {F | ρ.fixed ≤ F} :=
  InvOn.bijOn (f' := ρ.fixing) ⟨fun _ => ρ.fixing_fixedBy f, fun _ => ρ.fixedBy_fixing f rich⟩
    (fun _ _ _ _ _ x => ρ.fixedBy_apply.2 fun g _ => ρ.fixed_apply.1 x g) fun F _ => ρ.isClosed_fixing F

end GaussianFoundations.Galois
