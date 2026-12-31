import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedImage
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedShift


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open SixFunctors SixFunctors.Periodic
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]
open scoped LFInfra.StratifiedSixFunctors.Graded
variable {X Y Z : Space k Λ}
open scoped LFInfra.StratifiedSixFunctors.Graded

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev next (w : Z ⟶ X⟦(1 : ℤ)⟧) : Z.V ⟶ X.V := w.val
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev Triangle (f : X ⟶ Y) (u : Y ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧) :=
  Periodic.Cycle (arrow f) (arrow u) (next w)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The usual split cone, with the kernel shifted one degree.
The zero composites in the triangle are checked on the actual linear maps. -/
theorem cone (f : X ⟶ Y) :
    ∃ (Z : Space k Λ) (u : Y ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle f u w := by
  let p := 𝟙 Y - split f ≫ f
  let q := 𝟙 X - f ≫ split f
  let V := Im.obj p
  let W := Im.obj q
  have zero (y : Y.V) : arrow (Im.project p) y = 0 ↔ ∃ x, arrow f x = y := by
    rw [← (Im.inj p).eq_iff,Im.eval,map_zero]
    change y - arrow f (arrow (split f) y) = 0 ↔ _
    exact ⟨fun h => ⟨_,(sub_eq_zero.mp h).symm⟩,
      by rintro ⟨x,rfl⟩; rw [split_spec,sub_self]⟩
  have ker (x : X.V) : arrow f x = 0 ↔ ∃ z, arrow (Im.incl q) z = x := by
    constructor
    · intro h
      refine ⟨arrow (Im.project q) x,?_⟩
      change x - arrow (split f) (arrow f x) = _
      rw [h,map_zero,sub_zero]
    rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := Im.onto q z
    change arrow f (y - arrow (split f) (arrow f y)) = 0
    rw [map_sub,split_spec,sub_self]
  refine ⟨joint V (W⟦(1 : ℤ)⟧),Im.project p ≫ left _ _,right _ _ ≫ (Im.incl q)⟦(1 : ℤ)⟧',
    ?_,?_,?_⟩
  · intro y
    change (arrow (Im.project p) y, (0 : W.V)) = (0,0) ↔ _
    simp only [Prod.mk.injEq,and_true,zero]
  · rintro ⟨a,b⟩
    change (Im.obj q).V at b
    change arrow (Im.incl q) b = 0 ↔ ∃ y, (arrow (Im.project p) y,(0 : W.V)) = (a,b)
    rw [← show arrow (Im.incl q) 0 = 0 from map_zero _,(Im.inj q).eq_iff]
    obtain ⟨y,rfl⟩ := Im.onto p a
    exact ⟨fun h => ⟨y,Prod.ext rfl h.symm⟩,fun ⟨_,e⟩ => congrArg Prod.snd e.symm⟩
  intro x
  rw [ker]
  exact ⟨fun ⟨z,e⟩ => ⟨((0 : V.V),z),e⟩,fun ⟨z,e⟩ => ⟨z.2,e⟩⟩
end Graded

end LFInfra.StratifiedSixFunctors
end
