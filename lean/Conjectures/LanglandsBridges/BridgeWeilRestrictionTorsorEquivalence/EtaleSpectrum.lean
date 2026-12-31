import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WRT

set_option maxHeartbeats 400000 in
theorem splitSpec (R T S : Type) [CommRing R] [CommRing T] [CommRing S]
    [Algebra R T] [Algebra R S] [Algebra.IsFiniteSplit T (T ⊗[R] S)] :
    ∃ (n : ℕ)
      (p : (∐ fun _ : Fin n => Spec (.of T)) ⟶ Spec (.of T))
      (q : (∐ fun _ : Fin n => Spec (.of T)) ⟶ Spec (.of S)),
      IsPullback p q (Spec.map (CommRingCat.ofHom (algebraMap R T)))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
      ∀ i : Fin n, Sigma.ι _ i ≫ p = 𝟙 _ := by
  obtain ⟨n,⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun T (T ⊗[R] S)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let c := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let A : Fin n → CommRingCat := fun _ => CommRingCat.of T
  let m := e.toRingEquiv.toCommRingCatIso.hom
  let v : (∐ fun _ : Fin n => Spec (.of T)) ⟶ pullback b c :=
    sigmaSpec A ≫ Spec.map m ≫ (pullbackSpecIso R T S).inv
  haveI : IsIso m := Iso.isIso_hom _
  haveI : IsIso v := by unfold v; infer_instance
  refine ⟨n, v ≫ pullback.fst b c, v ≫ pullback.snd b c,
    IsPullback.of_iso_pullback ⟨by
      rw [Category.assoc v (pullback.fst b c), Category.assoc v (pullback.snd b c)]
      exact congrArg (fun z => v ≫ z) (pullback.condition (f := b) (g := c))⟩
      (asIso v) rfl rfl, ?_⟩
  intro i
  change Sigma.ι (fun i => Spec (A i)) i ≫
    (sigmaSpec A ≫ Spec.map m ≫ (pullbackSpecIso R T S).inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc (sigmaSpec A), Category.assoc (Spec.map m), pullbackSpecIso_inv_fst',
    ι_sigmaSpec_assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact congrFun (e.commutes x) i

theorem ff_cover (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    [Module.FaithfullyFlat R T] :
    Sieve.generate (Presieve.singleton (Spec.map (CommRingCat.ofHom (algebraMap R T)))) ∈
      Scheme.fpqcTopology (Spec (.of R)) := by
  obtain ⟨hf, hs⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom
    (algebraMap R T))).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact Scheme.Hom.generate_singleton_mem_propQCTopology _ hf

theorem ff_split {X Y : Scheme.{0}} (u : Y ⟶ X) [Etale u]
    (R : Type) [CommRing R] (g : Spec (.of R) ⟶ X)
    (S : Type) [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S]
    (s : Spec (.of S) ⟶ Y)
    (hs : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) s g u) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T)
      (_ : Module.FaithfullyFlat R T), Algebra.IsFiniteSplit T (T ⊗[R] S) := by
  have he : Etale (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    MorphismProperty.of_isPullback hs.flip inferInstance
  rw [HasRingHomProperty.Spec_iff (P := @Etale)] at he
  haveI : Algebra.Etale R S := RingHom.etale_algebraMap.mp he
  obtain ⟨T, hT, hA, hf, _, _, hsp⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale
    (R := R) (S := S) (n := Module.finrank R S)
    (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := S))
  exact ⟨T,hT,hA,hf,hsp⟩

end WRT
