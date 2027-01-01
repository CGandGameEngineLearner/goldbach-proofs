import RootOrbit147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


theorem compact_all (h : Uniform L) (X : Square m) : CompactOrbit L X := by
  obtain ⟨R,hR⟩ := h
  have := compact_bound L R hR
  have ha : Continuous (fun g : L.topologicalClosure => g.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  have hb : Continuous (fun g : L.topologicalClosure => (g.val⁻¹).val) :=
    Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)
  have hc := (ha.mul (continuous_const (y := X))).mul hb
  refine ⟨_,isCompact_range hc,?_⟩
  intro g hg
  exact ⟨⟨g,L.le_topologicalClosure hg⟩,rfl⟩

theorem root_criterion : RootBounds C ↔ SimpleVelocity C := by
  rw [← rotations_iff_velocity]
  refine ⟨fun h => bounded_of_adjoint C (adjoint_of_root C h),fun h i => ?_⟩
  exact ⟨compact_all h _,compact_all h _⟩

#print axioms root_criterion
