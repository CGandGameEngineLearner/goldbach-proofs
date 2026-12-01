import New.Congruences.BrumerStark.RibetTameComponents

/-! # Character orders under a common finite twist and pullback

A surjective quotient and simultaneous twist by a unit-valued character
preserve the entire integral image. This identifies the order of the odd
ray family with the split cyclic coefficient order in the determinant test.
-/

noncomputable section
namespace ERH.DKRibet

open New.BrumerStark

variable {A G O X : Type} [CommGroup A] [CommGroup G] [CommRing O]
  (q : A →* G) (u : A →* Oˣ) (family : X → G →* Oˣ)

/-- A common unit-valued twist of the pullbacks to the covering group. -/
abbrev twistedFamily := fun i ↦ u * (family i).comp q

private theorem eval_single {G : Type} [CommGroup G] (χ : X → G →* Oˣ) (g : G) (a : O) (i : X) :
    characterEvaluation χ (MonoidAlgebra.single g a) i = a * (χ i g : O) := by
  simp [characterEvaluation, MonoidAlgebra.lift_single, smul_eq_mul]

/-- The equality holds for a subroster as well as for the entire group dual. -/
theorem twistedFamily_range (onto : Function.Surjective q) :
    (characterEvaluation (twistedFamily q u family)).range = (characterEvaluation family).range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single t c =>
      refine ⟨MonoidAlgebra.single (q t) (c * ↑(u t)), funext fun i ↦ ?_⟩
      simp [eval_single, twistedFamily, mul_assoc]
  · rintro _ ⟨x,rfl⟩
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single t c =>
      obtain ⟨z,rfl⟩ := onto t
      refine ⟨MonoidAlgebra.single z (c * ↑(u z)⁻¹), funext fun i ↦ ?_⟩
      simp [eval_single, twistedFamily, mul_assoc]

/-- The canonical scalar homomorphism from the twisted T2 family to the
determinant coefficient order preserves every coordinate. -/
def twistedFamilyScalar (onto : Function.Surjective q) :
    (characterEvaluation (twistedFamily q u family)).range →+* (characterEvaluation family).range where
  toFun x := ⟨x.val, twistedFamily_range q u family onto ▸ x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem twistedFamilyScalar_apply (onto : Function.Surjective q)
    (z : (characterEvaluation (twistedFamily q u family)).range) (i : X) :
    (twistedFamilyScalar q u family onto z).val i = z.val i := rfl

end ERH.DKRibet
