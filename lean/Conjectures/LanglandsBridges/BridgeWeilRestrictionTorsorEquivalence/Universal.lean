import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.UniversalChart
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.UniversalMove

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace WRT

set_option maxHeartbeats 400000 in
theorem universal {Y : Scheme.{0}} {R : Type} [CommRing R] (g : Spec (.of R) ⟶ Y)
    (P : Ps Y) (G : Gr Y) (a : Act G P) (ha : Tor (J Y) G P a)
    (A : Over Y) [Smooth A.hom] [IsAffineHom A.hom]
    (e : (G ⋙ forget GrpCat.{0}) ≅ yoneda.obj A)
    (B : Type) [CommRing B] [Algebra R B] (b : P.obj (op (sp g B))) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra B C) (_ : Algebra.Smooth B C)
      (_ : Module.FaithfullyFlat B C),
      let _ : Algebra R C := Algebra.compHom C (algebraMap R B)
      let _ : IsScalarTower R B C := IsScalarTower.of_compHom R B C
      ∃ x : P.obj (op (sp g C)), ∀ (D : Type) [CommRing D] [Algebra R D] (φ : B →ₐ[R] D)
        (y : P.obj (op (sp g D))), ∃! k : C →ₐ[R] D,
          (∀ b, k (algebraMap B C b) = φ b) ∧ P.map (sm g k).op x = y := by
  let s : sp g B ⟶ A := e.hom.app (op (sp g B)) (1 : G.obj (op (sp g B)))
  obtain ⟨C,hC,hA,hS,hF,z,hp⟩ := affinePull (B := B) (sp g B).hom A s.left (Over.w s)
  letI : Algebra R C := Algebra.compHom C (algebraMap R B)
  letI : IsScalarTower R B C := IsScalarTower.of_compHom R B C
  let t := sm g (IsScalarTower.toAlgHom R B C)
  let v : sp g C ⟶ A := Over.homMk z (hp.w.symm.trans (Over.w t))
  obtain ⟨x, hx⟩ := translate P G a ha A e t v b
  refine ⟨C,hC,hA,hS,hF,x,?_⟩
  intro D _ _ φ y
  obtain ⟨w,hw⟩ := hx (sp g D) (sm g φ) y
  have hc (k : C →ₐ[R] D) (hk : ∀ b, k (algebraMap B C b) = φ b) :
      sm g k ≫ t = sm g φ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom k.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B C)) = Spec.map (CommRingCat.ofHom φ.toRingHom)
    rw [← Spec.map_comp]
    congr 1
    ext b
    exact hk b
  obtain ⟨k, ⟨hk,hkw⟩, hu⟩ := liftPoint g A v hp φ w
  refine ⟨k, ⟨hk, (hw _ (hc k hk)).mpr hkw⟩, ?_⟩
  rintro k' ⟨hk',hy⟩
  exact hu k' ⟨hk', (hw _ (hc k' hk')).mp hy⟩

end WRT
