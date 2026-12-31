import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Integral


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits

open EtaleOps Triangulated AlgebraicGeometry EtaleSheaves
open scoped LFInfra.StratifiedSixFunctors.PerverseIC

namespace Intersection
variable {D : Type 1} [Category.{0} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D] [IsTriangulated D]
  {t : TStructure D} {I : Type} {C : Coeff}
  {P Q : Type 1} [Category.{0} P] [Abelian P] [Category.{0} Q] [Abelian Q]
  (j : Step P Q) (k : Step Q (Six.Perverse t)) (A : I → P)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Intermediate extension along the composite inclusion. -/
def lift (i : I) := (j.comp k).extend (A i)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Any realization on the heart transports a comparison on a refined
stratification to one on the composite inclusion. -/
def realize {B : Type*} [Category* B] (F : Six.Perverse t ⥤ B) {V : I → B}
    (stalk : ∀ i, F.obj (k.extend (j.extend (A i))) ≅ V i) (i : I) :
    F.obj (lift j k A i) ≅ V i :=
  F.mapIso (j.transitivity k (A i)).symm ≪≫ stalk i

variable {n : ℕ} {Y : Scheme.{0}} (strata : Integral.Strata Y n)
  (R : ℤ → D ⥤ LAdic.AbSh Y)
  (charts : ∀ i a, Integral.adapted strata ((R a).obj (k.extend (j.extend (A i))).obj))
  (finite : ∀ i, ∃ s : Finset ℤ, ∀ a ∉ s, IsZero ((R a).obj (k.extend (j.extend (A i))).obj))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def model : Six.ICModel t (lift j k A) C Y (Integral.levels C R) where
  sheaf i := Integral.sheaf strata C R _ (charts i) (finite i)
  identify i := j.transitivity k (A i)

section Change
variable {B U V : Scheme.{0}} {g : Y ⟶ B} [IsProper g]
    {u : U ⟶ B} [Etale u] {u' : V ⟶ Y} [Etale u'] {g' : V ⟶ U}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- At every torsion level this is the actual proper/étale base-change
isomorphism on the very tower used by the refined intermediate extension. -/
def proper (sq : IsPullback g' u' u g) (i : I) (a : ℤ) (m : ℕ) :
    let M := model j k A strata R charts finite
    let Bm := ((M.sheaf i).cohom a).level m
    (pull (LAdic.coeff C.l m) u).obj ((push (LAdic.coeff C.l m) g).obj Bm) ≅
      (push (LAdic.coeff C.l m) g').obj ((pull (LAdic.coeff C.l m) u').obj Bm) :=
  Torsion.properBaseChange m sq
    (((model j k A strata R charts finite).sheaf i).cohom a)
end Change

end Intersection

end LFInfra.StratifiedSixFunctors
