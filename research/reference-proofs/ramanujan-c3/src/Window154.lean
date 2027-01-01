import Iso154
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {χ : Subgroup.center G →* ℂˣ} (A : Phase χ)
  [MeasurableSpace (ModCenter G)] (μ : Measure (ModCenter G))

variable [BorelSpace (ModCenter G)] {f : G → ℂ}
theorem member (ho : IsOpen (K : Set G)) (hf : ∀ g, ∀ a ∈ K, f (g*a) = f g)
    (hc : Cov χ f) {c : ModCenter G → ℝ} (hm : MemLp c 2 μ)
    (hb : ∀ g : G, ‖f g‖ ≤ c ↑g) : f ∈ space A μ := by
  have ht := fixed_cont ho hf
  refine ⟨hc,ht,hm.mono (coord_cont A hc ht).aestronglyMeasurable ?_⟩
  apply Filter.Eventually.of_forall
  intro q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  rw [coord_norm A hc]
  exact (hb g).trans (le_abs_self _)

theorem member_cut (ho : IsOpen (K : Set G)) (hf : ∀ g, ∀ a ∈ K, f (g*a) = f g)
    (hc : Cov χ f) {c : ModCenter G → ℝ} (hm : MemLp c 2 μ)
    (he : ∀ g : G, c ↑g = ‖f g‖) (s : Finset G) : cut K s f ∈ space A μ := by
  apply member A μ ho (cut_fixed hf) _ hm
  · intro g
    rw [he]
    unfold cut
    split <;> simp
  · intro g z
    have e : (↑(g*z.val) : ModCenter G) = ↑g := QuotientGroup.mk_mul_of_mem g z.property
    unfold cut
    rw [e,hc]
    split <;> simp

#print axioms member_cut
