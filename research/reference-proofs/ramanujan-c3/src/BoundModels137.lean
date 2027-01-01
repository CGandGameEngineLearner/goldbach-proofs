import RankBounds137
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
attribute [local instance] analytic analytic_group analytic_t2

theorem models_of_bounds (h : UniformBound D B) (hr : RankBound m) :
    SimultaneousModels D B := by
  obtain ⟨R,h⟩ := h
  obtain ⟨S,n,k,hk⟩ := hr R
  apply simultaneous
  refine ⟨analytic m,inferInstance,inferInstance,analytic_coeff,_,ball m S,n,k,
    compact_cut B R,compact_ball m S,?_⟩
  intro Q φ he hb
  obtain ⟨g,hg,hw,hs⟩ := h Q φ he hb
  obtain ⟨i,u,hu,eq⟩ := hk (shifted (baseKind Q φ he) g.val) hs
  exact ⟨g,i,⟨u,hu⟩,hg,in_ball R φ g hw,eq⟩

#print axioms models_of_bounds
