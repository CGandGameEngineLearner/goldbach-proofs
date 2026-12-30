import RightConsequence153
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem fixed_cont (ho : IsOpen (K : Set G)) {f : G → ℂ}
    (hf : ∀ g, ∀ a ∈ K, f (g*a) = f g) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun g => (continuousAt_const (y := f g)).congr ?_
  have h : ∀ᶠ y in nhds g, g⁻¹ * y ∈ K :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (ho.eventually_mem (by simp))
  filter_upwards [h] with y hy
  simpa using (hf g _ hy).symm

section
variable (K : Subgroup G)
def cell (g : G) := ((↑g : ModCenter G) : ModCenter G ⧸ K.map (QuotientGroup.mk' (Subgroup.center G)))
def rep (g : G) : G := (cell K g).out.out

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem rep_spec (g : G) : ∃ a ∈ K, ∃ z : Subgroup.center G, (rep K g)⁻¹*g = a*z.val := by
  let p := QuotientGroup.mk' (Subgroup.center G)
  have he : cell K (rep K g) = cell K g := by
    unfold cell rep
    rw [show (↑(cell K g).out.out : ModCenter G) = (cell K g).out from Quotient.out_eq _]
    exact Quotient.out_eq _
  obtain ⟨a,ha,ea⟩ := Subgroup.mem_map.mp (QuotientGroup.eq.mp he)
  have e : p a = p ((rep K g)⁻¹*g) := by rw [map_mul,map_inv];exact ea
  have hz : a⁻¹*((rep K g)⁻¹*g) ∈ Subgroup.center G := QuotientGroup.eq.mp e
  exact ⟨a,ha,⟨_,hz⟩,(mul_inv_cancel_left _ _).symm⟩

#print axioms fixed_cont
#print axioms rep_spec
