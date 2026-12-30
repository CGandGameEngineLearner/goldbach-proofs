import Cut152
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open scoped Classical

variable [MeasurableSpace (ModCenter G)] [BorelSpace (ModCenter G)]
    [SecondCountableTopology (ModCenter G)] [T2Space (ModCenter G)] [LocallyCompactSpace (ModCenter G)]
    {μ : Measure (ModCenter G)} [μ.Regular]


def L2Norm (R : Translation G V) (μ : Measure (ModCenter G)) := ∀ (f : V) (c : ModCenter G → ℝ),
  (∀ g : G, c ↑g = ‖R.eval f g‖) → ENNReal.ofReal ‖f‖ = eLpNorm c 2 μ

theorem realized_closure (ho : IsOpen (K : Set G)) (R : Translation G V) (hr : L2Norm R μ)
    {f : V} {c : ModCenter G → ℝ} (hc : MemLp c 2 μ)
    (he : ∀ g : G, c ↑g = ‖R.eval f g‖)
    (b : Finset G → V) (hb : ∀ s, R.eval (b s) = cut K s (R.eval f)) :
    f ∈ closure (Set.range b) := by
  apply closure_of_tail ho hc b
  intro s
  apply hr
  intro g
  rw [map_sub,Pi.sub_apply,hb]
  exact cut_norm s (R.eval f) he g

open scoped InnerProductSpace
omit [MeasurableSpace (ModCenter G)] [TopologicalSpace G] [SecondCountableTopology (ModCenter G)] [T2Space (ModCenter G)]
    [LocallyCompactSpace (ModCenter G)] [BorelSpace (ModCenter G)] [IsTopologicalGroup G] in
theorem diagonal_read {π : G →* End ℂ V} (x : V) {c : ModCenter G → ℝ}
    (hc : Descends π x x c) (g : G) : c ↑g = ‖(innerSL ℂ x) (π g x)‖ := by
  change c ↑g = ‖⟪x,π g x⟫_ℂ‖
  rw [hc,← inner_conj_symm (𝕜 := ℂ) (π g x) x, RCLike.norm_conj]

#print axioms realized_closure
#print axioms diagonal_read
