import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Coordinates

open scoped TensorProduct

namespace WRT

theorem smooth {R B C D κ : Type} [CommRing R] [CommRing B] [CommRing C] [CommRing D]
    [Algebra R B] [Algebra B C] [Algebra R D] [Algebra.Smooth B C]
    [Algebra.FinitePresentation R D] [Fintype κ] (b : Module.Basis κ R B)
    (u : C →ₐ[B] B ⊗[R] D) (hu : ∀ (L : Type) [CommRing L] [Algebra R L],
      Function.Bijective (fun f : D →ₐ[R] L =>
        (Algebra.TensorProduct.map (AlgHom.id B B) f).comp u)) :
    Algebra.Smooth R D := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_, inferInstance⟩
  intro L _ _ I hi f
  let q := Ideal.Quotient.mkₐ R I
  let φ := Algebra.TensorProduct.map (AlgHom.id B B) q
  have hs : Function.Surjective φ :=
    Algebra.TensorProduct.map_surjective (AlgHom.id B B) q (fun x => ⟨x, rfl⟩) Ideal.Quotient.mk_surjective
  have hn : IsNilpotent (RingHom.ker φ.toRingHom) := tensor_nil b I hi
  let g := (Algebra.TensorProduct.map (AlgHom.id B B) f).comp u
  obtain ⟨l, hl⟩ := (hu L).2 (Algebra.FormallySmooth.liftOfSurjective g φ hs hn)
  dsimp only at hl
  refine ⟨l, (hu (L ⧸ I)).1 ?_⟩
  change (Algebra.TensorProduct.map (AlgHom.id B B) (q.comp l)).comp u = g
  rw [Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc, hl]
  exact Algebra.FormallySmooth.comp_liftOfSurjective g φ hs hn

end WRT
