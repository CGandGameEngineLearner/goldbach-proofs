import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Glue
open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry
namespace WRT
noncomputable section
variable {Y : Scheme.{0}} {R : Type} [CommRing R] (g : Spec (.of R) ⟶ Y)
def sp (A : Type) [CommRing A] [Algebra R A] : Over Y :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ g)
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C]

def sm (f : A →ₐ[R] B) : sp g B ⟶ sp g A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ ≫ g = Spec.map _ ≫ g
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact f.commutes x)

def pts (P : Ps Y) : CommAlgCat.{0} R ⥤ Type where
  obj A := P.obj (op (sp g A))
  map f := P.map (sm g f.hom).op
  map_id A := by
    have e : sm g (AlgHom.id R A) = 𝟙 (sp g A) := by
      ext1
      change Spec.map (𝟙 (CommRingCat.of A)) = 𝟙 _
      rw [Spec.map_id]
    change P.map (sm g (AlgHom.id R A)).op = _
    rw [e,op_id,P.map_id]
  map_comp {A B C} f k := by
    have e : sm g (k.hom.comp f.hom) = sm g k.hom ≫ sm g f.hom := by
      ext1
      exact Spec.map_comp (CommRingCat.ofHom f.hom.toRingHom) (CommRingCat.ofHom k.hom.toRingHom)
    change P.map (sm g (k.hom.comp f.hom)).op = _
    rw [e,op_comp,P.map_comp]
end
end WRT
