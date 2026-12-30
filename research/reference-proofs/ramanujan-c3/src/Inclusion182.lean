import Frame182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open IsLocalRing
variable {R L E : Type} [CommRing R] [IsDomain R] [Field L] [Field E]
  [Algebra R L] [IsFractionRing R L] [Algebra L E] [Algebra R E] [IsScalarTower R L E]
  {F G : IntermediateField L E}

def move (R : Type) [CommRing R] [Algebra R L] [Algebra R E] [IsScalarTower R L E]
    (h : F ≤ G) : integralClosure R F →+* integralClosure R G :=
  ((IntermediateField.inclusion h).toRingHom.comp (integralClosure R F).val.toRingHom).codRestrict
    (integralClosure R G) (fun x => IsIntegral.map (IntermediateField.inclusion h)
      (show IsIntegral R (x : F) from x.property))

omit [IsDomain R] [IsFractionRing R L] in
theorem move_integral (h : F ≤ G) : (move R h).IsIntegral := by
  apply RingHom.IsIntegral.tower_top (algebraMap R (integralClosure R F))
  have he : (move R h).comp (algebraMap R (integralClosure R F)) =
      algebraMap R (integralClosure R G) := by
    ext x
    rfl
  rw [he]
  exact fun x => Algebra.IsIntegral.isIntegral x
#print axioms move_integral
