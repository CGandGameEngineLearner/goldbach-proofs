import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.ClosedDerived


noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
namespace LFInfra.StratifiedSixFunctors.SixFunctors

open Pretriangulated ZeroObject
section Gluing
/-- The middle functor in each triple is shared definitionally. The boundary maps
are natural, and the first two arrows are exactly the counits and units. -/
structure Recollement (U X Z : Type*) [Category* U] [Category* X] [Category* Z]
    [Preadditive X] [HasZeroObject X] [HasShift X ℤ] [∀ n : ℤ, (shiftFunctor X n).Additive]
    [Pretriangulated X] [IsTriangulated X] where
  jBang : U ⥤ X
  jStar : X ⥤ U
  jPush : U ⥤ X
  iStar : X ⥤ Z
  iPush : Z ⥤ X
  iBang : X ⥤ Z
  jl : jBang ⊣ jStar
  jr : jStar ⊣ jPush
  il : iStar ⊣ iPush
  ir : iPush ⊣ iBang
  openUnit : IsIso jl.unit
  openCounit : IsIso jr.counit
  closedCounit : IsIso il.counit
  closedUnit : IsIso ir.unit
  ji : ∀ M, IsZero (jStar.obj (iPush.obj M))
  ij : ∀ M, IsZero (iStar.obj (jBang.obj M))
  ijRight : ∀ M, IsZero (iBang.obj (jPush.obj M))
  δ : iStar ⋙ iPush ⟶ (jStar ⋙ jBang) ⋙ shiftFunctor X (1 : ℤ)
  ε : jStar ⋙ jPush ⟶ (iBang ⋙ iPush) ⋙ shiftFunctor X (1 : ℤ)
  left : ∀ K, Triangle.mk (jl.counit.app K) (il.unit.app K) (δ.app K) ∈ distTriang X
  right : ∀ K, Triangle.mk (ir.counit.app K) (jr.unit.app K) (ε.app K) ∈ distTriang X

variable {U X Z : Type*} [Category* U] [Category* X] [Category* Z]
    [Preadditive X] [HasZeroObject X] [HasShift X ℤ] [∀ n : ℤ, (shiftFunctor X n).Additive]
    [Pretriangulated X] [IsTriangulated X] (r : Recollement U X Z)

def Recollement.j : Operations U X := ⟨r.jStar, r.jPush, r.jBang, r.jStar, r.jr, r.jl⟩
def Recollement.i : Operations Z X := ⟨r.iStar, r.iPush, r.iPush, r.iBang, r.il, r.ir⟩

def Recollement.jLeft : r.jBang ⋙ r.jStar ≅ 𝟭 U :=
  letI := r.openUnit
  (asIso r.jl.unit).symm
def Recollement.jRight : r.jPush ⋙ r.jStar ≅ 𝟭 U :=
  letI := r.openCounit
  asIso r.jr.counit
def Recollement.iLeft : r.iPush ⋙ r.iStar ≅ 𝟭 Z :=
  letI := r.closedCounit
  asIso r.il.counit
def Recollement.iRight : r.iPush ⋙ r.iBang ≅ 𝟭 Z :=
  letI := r.closedUnit
  (asIso r.ir.unit).symm
end Gluing
end LFInfra.StratifiedSixFunctors.SixFunctors
