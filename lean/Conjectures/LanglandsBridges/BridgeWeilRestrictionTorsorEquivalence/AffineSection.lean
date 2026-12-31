import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Trivial
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Universal
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.DesPoint
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.DesSec

open CategoryTheory Opposite AlgebraicGeometry
namespace WRT
set_option maxHeartbeats 400000 in
theorem affineSection {Y : Scheme.{0}} (P : Ps Y) (G : Gr Y) (a : Act G P)
    (ha : Tor (J Y) G P a) (A : Over Y) [Smooth A.hom] [IsAffineHom A.hom]
    (e : (G ⋙ forget GrpCat.{0}) ≅ yoneda.obj A)
    (R : Type) [CommRing R] (g : Spec (.of R) ⟶ Y) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra R D) (_ : Algebra.Smooth R D)
      (_ : Module.FaithfullyFlat R D), Nonempty (P.obj (op (sp g D))) := by
  have hL := ha.2.2.2.2.2
  obtain ⟨B,bc,ba,hf,⟨b⟩⟩ := WRT.affSec P ha.1 hL R g
  obtain ⟨f₀,rfl⟩ : ∃ f₀ : R →+* B, f₀.toAlgebra = ba :=
    ⟨algebraMap R B, Algebra.algebra_ext _ _ (fun _ => rfl)⟩
  letI : Algebra R B := f₀.toAlgebra
  obtain ⟨C,cc,ca,hsm,hff,univ⟩ := WRT.universal g P G a ha A e B b
  letI : Algebra R C := Algebra.compHom C f₀
  letI : IsScalarTower R B C := IsScalarTower.of_compHom R B C
  obtain ⟨x,hx⟩ := univ
  obtain ⟨D,dc,da,ds,df,i,hi,he⟩ := WRT.desPoint (WRT.pts g P) (C := C) f₀ hf x hx
  exact ⟨D,dc,da,ds,df,WRT.desSec g P ha.1 i hi x he⟩


end WRT
