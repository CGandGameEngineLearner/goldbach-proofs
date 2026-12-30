import BasedFaithful
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {J : Subgroup (End ℂ V)ˣ}

omit [FiniteDimensional ℂ V] in
theorem in_derived {X Y : End ℂ V} (hx : Tangent J X) (hy : Tangent J Y) :
    X*Y-Y*X ∈ derivedSpace J :=
  Submodule.subset_span ⟨X,Y,hx,hy,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem tangent_center (ht : TangentTraceFaithful J) {Z : End ℂ V} (hz : Tangent J Z)
    (he : ∀ Y ∈ derivedSpace J, trace ℂ V (Z * Y) = 0) {X : End ℂ V}
    (hx : Tangent J X) : Commute Z X := by
  apply sub_eq_zero.mp
  apply ht _ (derivedTangent _ _ (in_derived hz hx))
  intro Y hy
  have h := he _ (in_derived hx hy)
  rw [mul_sub,map_sub] at h
  rw [sub_mul,map_sub,mul_assoc X,trace_mul_comm ℂ X]
  simpa only [mul_assoc] using h

theorem nilpotent_in_derived (ht : TangentTraceFaithful J) {N : End ℂ V}
    (hn : Tangent J N) (he : IsNilpotent N) : N ∈ derivedSpace J := by
  let L := derivedSpace J
  apply (Submodule.Quotient.mk_eq_zero L).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨Z,hz,h⟩ := ht.represents (l.comp L.mkQ)
  have hc : ∀ Y ∈ derivedSpace J, trace ℂ V (Z * Y) = 0 := by
    intro Y hy
    rw [← h Y (derivedTangent J Y hy),comp_apply,show L.mkQ Y = 0 from
      (Submodule.Quotient.mk_eq_zero L).mpr hy,map_zero]
  have hzn := (tangent_center ht hz hc hn).isNilpotent_mul_left he
  change (l.comp L.mkQ) N = 0
  rw [h N hn]
  exact isNilpotent_iff_eq_zero.mp (isNilpotent_trace_of_isNilpotent hzn)
