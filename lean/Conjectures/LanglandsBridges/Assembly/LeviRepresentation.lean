import Conjectures.LanglandsBridges.Assembly.LeviConstituent
namespace V1Assembly.TraceRoute
variable {G : Type} [Group G] [TopologicalSpace G] {Δ J : Subgroup G} {f h : G → ℂ}
noncomputable def Constituent.rep (D : Constituent Δ J f h) :
    Representation ℂ G (orbit h) where
  toFun g := {
    toFun := fun x => ⟨fun a => x.val (a*g),D.2.2.2.1 _ x.property g⟩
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
    exact congrArg x.val (mul_assoc a g u).symm

def Realized (J : Subgroup G) (h : G → ℂ) : Prop :=
  ∃ (ρ : Representation ℂ G (orbit h)) (v : orbit h), v.val = h ∧ v ≠ 0 ∧
    (∀ g y x, (ρ g y).val x = y.val (x*g)) ∧
    (∀ y : orbit h, IsLocallyConstant (fun g => ρ g y)) ∧
    (∀ y : orbit h, y ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g y)) = ⊤) ∧
    (∀ j ∈ J, ρ j v = v) ∧
    ∀ (n : ℕ) (a : Fin n → G) (c : Fin n → ℂ) (b : ℂ),
      (∀ x, ∑ i, c i * h (x*a i) = b * h x) ↔
        ∑ i, c i • ρ (a i) v = b • v

theorem Constituent.realize (D : Constituent Δ J f h) : Realized J h := by
  let v : orbit h := ⟨h,Submodule.subset_span ⟨1,by simp⟩⟩
  refine ⟨D.rep,v,rfl,fun e => D.1 (congrArg Subtype.val e),fun _ _ _ => rfl,?_,?_,?_,?_⟩
  · intro y
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [((D.2.2.2.2.2.2.1 _ y.property).1.eventually_eq g)] with u hu
    exact Subtype.ext hu
  · intro y hy
    have irr := D.2.2.2.2.1 _ y.property (fun e => hy (Subtype.ext e))
    apply eq_top_iff.mpr
    intro z _
    have hz : z.val ∈ orbit y.val := irr.symm ▸ z.property
    let C := Submodule.span ℂ (Set.range (fun g => D.rep g y))
    have inc : orbit y.val ≤ C.map (orbit h).subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact ⟨D.rep a y,Submodule.subset_span ⟨a,rfl⟩,rfl⟩
    obtain ⟨w,hw,e⟩ := inc hz
    exact (show w = z from Subtype.ext e) ▸ hw
  · exact fun j hj => Subtype.ext (funext (D.2.1 j hj))
  intro n a c b
  have eval (x : G) :
      (∑ i, c i • D.rep (a i) v : orbit h).val x = ∑ i, c i * h (x*a i) := by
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
#print axioms Constituent.realize
end V1Assembly.TraceRoute
