import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.AffineLocal
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.SmoothRing

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WRT

variable {X Y : Scheme.{0}} (u : Y ⟶ X) [IsFinite u] [Flat u] [LocallyOfFinitePresentation u]

set_option maxHeartbeats 400000 in
theorem smoothLocal (P : Ps Y)
    (h : ∀ (R : Type) [CommRing R] (g : Spec (.of R) ⟶ Y),
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Smooth R B)
        (_ : Module.FaithfullyFlat R B), Nonempty (P.obj (op
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ g))))) :
    Local (J X) (F u ⋙ P) := by
  apply affineLocal u P
  intro R _ g B _ _ _ _ s hs
  obtain ⟨C,cC,aC,sm,ff,hc⟩ := h B s
  obtain ⟨D,cD,aD,fd,⟨w⟩⟩ := smoothRing R B C
  let d := Spec.map (CommRingCat.ofHom (algebraMap R D))
  let c := Spec.map (CommRingCat.ofHom (algebraMap B C))
  let t := Spec.map (CommRingCat.ofHom (S := B ⊗[R] D) Algebra.TensorProduct.includeLeftRingHom)
  let v := Spec.map (CommRingCat.ofHom w.toRingHom)
  have hv : v ≫ c = t := by
    unfold v c t
    rw [← Spec.map_comp]
    congr 1
    ext b
    exact w.commutes b
  have hp := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R B D)).flip.paste_vert hs
  let a := pullback.fst (d ≫ g) u
  let b := pullback.snd (d ≫ g) u
  have he : a ≫ d ≫ g = b ≫ u := pullback.condition
  let l := hp.lift a b he
  have hl : l ≫ t ≫ s = b := hp.lift_snd a b he
  let k : Over.mk b ⟶ Over.mk (c ≫ s) :=
    Over.homMk (l ≫ v) (by
      change (l ≫ v) ≫ c ≫ s = b
      rw [Category.assoc,← Category.assoc v,hv,hl])
  have hn : Nonempty ((F u ⋙ P).obj (op (Over.mk (d ≫ g)))) := ⟨P.map k.op hc.some⟩
  let S : Sieve (Over.mk g) := {
    arrows V _ := Nonempty ((F u ⋙ P).obj (op V))
    downward_closed := fun h f => h.map ((F u ⋙ P).map f.op) }
  refine ⟨S,?_,fun _ _ hf => hf⟩
  rw [J,GrothendieckTopology.mem_over_iff]
  obtain ⟨hf,hj⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom
    (algebraMap R D))).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr fd)
  have hcov : Sieve.generate (Presieve.singleton d) ∈ Scheme.fpqcTopology (Spec (.of R)) :=
    Scheme.Hom.generate_singleton_mem_propQCTopology d hf
  refine Scheme.fpqcTopology.superset_covering ?_ hcov
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact (Sieve.overEquiv_iff S d).mpr hn

end WRT
