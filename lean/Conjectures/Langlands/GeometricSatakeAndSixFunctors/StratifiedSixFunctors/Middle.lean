import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.IntermediateExtension


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC
open scoped LFInfra.StratifiedSixFunctors.PerverseIC

open CategoryTheory CategoryTheory.Limits

open PerverseIC Triangulated SixFunctors

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Data on the abelian hearts for a single inclusion. -/
structure Step (P Q : Type 1) [Category.{0} P] [Category.{0} Q]
    [Abelian P] [Abelian Q] where
  restrict : Q ⥤ P
  lower : P ⥤ Q
  upper : P ⥤ Q
  left : lower ⊣ restrict
  right : restrict ⊣ upper
  unit : ∀ A, IsIso (left.unit.app A)
  counit : ∀ A, IsIso (right.counit.app A)
  zero : restrict.PreservesZeroMorphisms
  mono : restrict.PreservesMonomorphisms
  epi : restrict.PreservesEpimorphisms

namespace Step
variable {P Q W : Type 1} [Category.{0} P] [Category.{0} Q] [Category.{0} W]
  [Abelian P] [Abelian Q] [Abelian W]

local instance instStepUnit (j : Step P Q) (A : P) : IsIso (j.left.unit.app A) := j.unit A
local instance instStepCounit (j : Step P Q) (A : P) : IsIso (j.right.counit.app A) := j.counit A
local instance instStepZero (j : Step P Q) : j.restrict.PreservesZeroMorphisms := j.zero
local instance instStepMono (j : Step P Q) : j.restrict.PreservesMonomorphisms := j.mono
local instance instStepEpi (j : Step P Q) : j.restrict.PreservesEpimorphisms := j.epi

variable (j : Step P Q)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def extend (A : P) : Q := middle j.left j.right A

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def readBack (A : P) : j.restrict.obj (j.extend A) ≅ A :=
  restrictMiddle j.left j.right A

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem clean (A : P) :
    NoQuot j.restrict (j.extend A) ∧ NoSub j.restrict (j.extend A) :=
  ⟨middleQ j.left j.right A, middleS j.left j.right A⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def identify {A : P} {B : Q} (e : j.restrict.obj B ≅ A)
    (q : NoQuot j.restrict B) (s : NoSub j.restrict B) : B ≅ j.extend A :=
  Classical.choice ((middleIff j.left j.right A).mpr ⟨⟨e⟩, q, s⟩)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The composite step has the composite adjunctions, with no base-change assumption. -/
def comp (k : Step Q W) : Step P W where
  restrict := k.restrict ⋙ j.restrict
  lower := j.lower ⋙ k.lower
  upper := j.upper ⋙ k.upper
  left := j.left.comp k.left
  right := k.right.comp j.right
  unit A := by simp only [Adjunction.comp_unit_app]; infer_instance
  counit A := by simp only [Adjunction.comp_counit_app]; infer_instance
  zero := inferInstance
  mono := inferInstance
  epi := inferInstance

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Refining a finite flag of opens does not change the image of ! → *. -/
def transitivity (k : Step Q W) (A : P) :
    k.extend (j.extend A) ≅ (j.comp k).extend A :=
  (j.comp k).identify (j.restrict.mapIso (k.readBack _) ≪≫ j.readBack A)
    (fun _ f hf => (k.clean _).1 f
      (transportQ (k.readBack _) (j.clean A).1 (k.restrict.map f) hf))
    (fun _ f hf => (k.clean _).2 f
      (transportS (k.readBack _) (j.clean A).2 (k.restrict.map f) hf))

section Flag
variable {F : ℕ → Type 1} [∀ i, Category.{0} (F i)] [∀ i, Abelian (F i)]
  (l : ∀ i, Step (F i) (F (i+1)))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def chain : ∀ n : ℕ, Step (F 0) (F (n+1))
  | 0 => l 0
  | n+1 => (chain n).comp (l (n+1))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def along (A : F 0) : ∀ n : ℕ, F n
  | 0 => A
  | n+1 => (l n).extend (along A n)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def refineIso (A : F 0) : ∀ n : ℕ, along l A (n+1) ≅ (chain l n).extend A
  | 0 => Iso.refl _
  | n+1 =>
    let k := l (n+1)
    let e : k.extend (along l A (n+1)) ≅ k.extend ((chain l n).extend A) :=
      k.identify (k.readBack _ ≪≫ refineIso A n) (k.clean _).1 (k.clean _).2
    e ≪≫ (chain l n).transitivity k A
end Flag

section Derived
variable {U X Z : Type 1} [Category.{0} U] [Category.{0} X] [Category.{0} Z]
  [Preadditive U] [Preadditive X] [Preadditive Z]
  [HasZeroObject U] [HasZeroObject X] [HasZeroObject Z]
  [HasShift U ℤ] [HasShift X ℤ] [HasShift Z ℤ]
  [∀ n : ℤ, (shiftFunctor U n).Additive] [∀ n : ℤ, (shiftFunctor X n).Additive]
  [∀ n : ℤ, (shiftFunctor Z n).Additive]
  [Pretriangulated U] [Pretriangulated X] [Pretriangulated Z]
  [IsTriangulated U] [IsTriangulated X] [IsTriangulated Z]
  (r : Recollement U X Z) (u : TStructure U) (z : TStructure Z)
  [r.jStar.CommShift ℤ] [r.jStar.IsTriangulated] [r.iStar.CommShift ℤ]
  [r.iStar.IsTriangulated] [r.iBang.CommShift ℤ] [r.iBang.IsTriangulated]
  [r.iPush.CommShift ℤ] [r.iPush.IsTriangulated]
  [r.jBang.CommShift ℤ] [r.jBang.IsTriangulated] [r.jPush.CommShift ℤ] [r.jPush.IsTriangulated]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def ofRecollement : Step (Six.Perverse u) (Six.Perverse (glue r u z)) where
  restrict := J r u z
  lower := pLeft u (glue r u z) r.jl
  upper := pRight u (glue r u z) r.jr
  left := jl r u z
  right := jr r u z
  unit _ := inferInstance
  counit _ := inferInstance
  zero := inferInstance
  mono := inferInstance
  epi := inferInstance

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem boundary (M : Six.Perverse u) :
    z.IsLE (r.iStar.obj ((ofRecollement r u z).extend M).obj) (-1) ∧
    z.IsGE (r.iBang.obj ((ofRecollement r u z).extend M).obj) 1 :=
  ((ic_iff r u z (IC r u z M) M).mp ⟨Iso.refl _⟩).2
end Derived
end Step

end LFInfra.StratifiedSixFunctors
