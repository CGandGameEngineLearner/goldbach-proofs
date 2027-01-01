import CenterTrace
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {J : Subgroup (End ℂ V)ˣ}

theorem split_tangent (ht : TangentTraceFaithful J) (X : End ℂ V) (hx : Tangent J X) :
    ∃ Y ∈ derivedSpace J, ∀ Z, Tangent J Z → Commute (X-Y) Z := by
  let L := derivedSpace J
  let f : L →ₗ[ℂ] Module.Dual ℂ L :=
    { toFun := fun Y => (trace ℂ V).comp ((mulLeft ℂ Y.val).comp L.subtype)
      map_add' := by intro Y Z;ext W;simp [add_mul]
      map_smul' := by intro c Y;ext Z;simp }
  have hi : Function.Injective f := by
    rw [← ker_eq_bot,eq_bot_iff]
    intro Y hy
    change f Y = 0 at hy
    change Y = 0
    apply Subtype.ext
    exact center_zero ht Y.property (fun _ hz =>
      tangent_center ht (derivedTangent _ _ Y.property)
        (fun W hw => DFunLike.congr_fun hy (⟨W,hw⟩ : L)) hz)
  have hs := (injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℂ L = finrank ℂ (Module.Dual ℂ L) by simp)).mp hi
  obtain ⟨Y,hy⟩ := hs ((trace ℂ V).comp ((mulLeft ℂ X).comp L.subtype))
  obtain ⟨K,hK⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
  refine ⟨Y.val,Y.property,fun _ hz => tangent_center ht ((hK _).mp
    (K.sub_mem ((hK _).mpr hx) ((hK _).mpr (derivedTangent J _ Y.property)))) ?_ hz⟩
  intro W hw
  rw [sub_mul,map_sub,sub_eq_zero]
  exact (DFunLike.congr_fun hy (⟨W,hw⟩ : L)).symm

theorem derived_center_zero (ht : TangentTraceFaithful J) {Z : End ℂ V}
    (hz : Z ∈ derivedSpace J) (hc : ∀ Y ∈ derivedSpace J, Commute Z Y) : Z = 0 := by
  apply center_zero ht hz
  intro X hx
  obtain ⟨Y,hy,he⟩ := split_tangent ht X hx
  simpa using ((he Z (derivedTangent _ _ hz)).symm.add_right (hc Y hy))
