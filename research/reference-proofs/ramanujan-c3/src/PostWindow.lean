import CellAgreement
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration WordComparison
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] [TopologicalSpace W] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
  (D : WeilFrame W) (φ : W →* Δ) (f : V →ₗ[ℂ] U)
  (S : LegMaps V W G J n) (T : LegMaps U Δ G J n)
local instance (L : LegMaps U Δ G J n) (C : Coefficient G J n) : AddCommGroup (L.M C) := L.add C
local instance (L : LegMaps U Δ G J n) (C : Coefficient G J n) : Module ℂ (L.M C) := L.linear C

theorem post_window (h : WindowComparison D φ f S T) (g : End ℂ U)
    (hg : LegComparison (MonoidHom.id Δ) g T T) : WindowComparison D φ (g.comp f) S T := by
  intro C
  obtain ⟨c,hc,ha⟩ := h C
  obtain ⟨t,tc,te,ta⟩ := hg C
  let w : SlotWindow D φ (S.act C) (T.act C) := {
    X := c.X
    diagonal := c.diagonal
    overlap := c.overlap
    matrix := fun x => t.comp (c.matrix x)
    constant := fun x y h v l => c.constant x y h v (l.comp t)
    inertia := by
      intro j a
      obtain ⟨x,hx,e⟩ := c.inertia j a
      refine ⟨x,hx,fun v => ?_⟩
      simp only [LinearMap.comp_apply,e]
      exact te _ _
    rotation := by
      intro j
      obtain ⟨x,hx,e⟩ := c.rotation j
      refine ⟨x,hx,fun v => ?_⟩
      simp only [LinearMap.comp_apply,e]
      exact te _ _
  }
  refine ⟨w,fun v => ?_,fun y => ?_⟩
  · exact (congrArg t (hc v)).trans (tc _)
  · exact (ta _).trans (congrArg g (ha y))
