import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.EvalPoint

open CategoryTheory Opposite AlgebraicGeometry
namespace WRT
set_option maxHeartbeats 400000 in
theorem desPoint {R : Type} [CommRing R] (U : CommAlgCat.{0} R ⥤ Type)
    {B C : Type} [CommRing B] [CommRing C] (f₀ : R →+* B) (hf₀ : f₀.FaithfullyFlat)
    [Algebra B C] [Algebra.Smooth B C] [Module.FaithfullyFlat B C] :
    let _ : Algebra R B := f₀.toAlgebra
    let _ : Algebra R C := Algebra.compHom C f₀
    let _ : IsScalarTower R B C := IsScalarTower.of_compHom R B C
    ∀ (x : U.obj (.of R C)), RepPoint U B (C := C) x →
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra R D) (_ : Algebra.Smooth R D)
      (_ : Module.FaithfullyFlat R D) (i : D →ₐ[R] C), i.toRingHom.FaithfullyFlat ∧
      ∀ (E : Type) [CommRing E] [Algebra R E] (v w : C →ₐ[R] E), v.comp i = w.comp i →
        ev U v x = ev U w x := by
  intro hRB hRC hT x hx
  obtain ⟨ρ,hρ⟩ := coact U (B := B) (C := C) x hx
  obtain ⟨D,dd,al,hs,hf,i,hi,he⟩ := recover R B C f₀ hf₀ ρ
    (counit U x hx ρ hρ) (coassoc U x hx ρ hρ)
  refine ⟨D,dd,al,hs,hf,i,hi,?_⟩
  intro E _ _ v w hw
  obtain ⟨l,hl,hl'⟩ := he E v w hw
  rw [← hl,← hl',ev_comp,ev_comp,hρ]
end WRT
