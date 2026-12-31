import Conjectures.LanglandsBridges.Assembly.LeviRepresentation
namespace V1Assembly.TraceRoute
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {J : Subgroup G} {h : G → ℂ}

theorem orbitRealization (nh : h ≠ 0) (jo : IsOpen (J : Set G))
    (fix : ∀ a ∈ J, ∀ x, h (x*a) = h x)
    (stable : ∀ y ∈ orbit h, ∀ g, (fun x => y (x*g)) ∈ orbit h)
    (simple : ∀ y ∈ orbit h, y ≠ 0 → orbit y = orbit h) : Realized J h := by
  let ρ : Representation ℂ G (orbit h) := {
    toFun g := {
      toFun := fun x => ⟨fun a => x.val (a*g),stable _ x.property g⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
    map_one' := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext a
      exact congrArg x.val (mul_one a)
    map_mul' g u := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext a
      exact congrArg x.val (mul_assoc a g u).symm }
  let v : orbit h := ⟨h,Submodule.subset_span ⟨1,by simp⟩⟩
  refine ⟨ρ,v,rfl,fun e => nh (congrArg Subtype.val e),fun _ _ _ => rfl,?_,?_,?_,?_⟩
  · intro y
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [((orbitSmooth jo fix y.property).eventually_eq g)] with u hu
    exact Subtype.ext hu
  · intro y hy
    have irr := simple _ y.property (fun e => hy (Subtype.ext e))
    apply eq_top_iff.mpr
    intro z _
    have hz : z.val ∈ orbit y.val := irr.symm ▸ z.property
    let C := Submodule.span ℂ (Set.range (fun g => ρ g y))
    have inc : orbit y.val ≤ C.map (orbit h).subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact ⟨ρ a y,Submodule.subset_span ⟨a,rfl⟩,rfl⟩
    obtain ⟨w,hw,e⟩ := inc hz
    exact (show w = z from Subtype.ext e) ▸ hw
  · exact fun j hj => Subtype.ext (funext (fix j hj))
  intro n a c b
  have eval (x : G) :
      (∑ i, c i • ρ (a i) v : orbit h).val x = ∑ i, c i * h (x*a i) := by
    rw [Submodule.coe_sum,Finset.sum_apply]
    rfl
  constructor
  · intro e
    apply Subtype.ext
    funext x
    exact (eval x).trans (e x)
  intro e x
  rw [← eval,e]
  rfl

#print axioms orbitRealization
end V1Assembly.TraceRoute
