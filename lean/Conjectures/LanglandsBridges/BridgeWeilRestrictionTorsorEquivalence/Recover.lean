import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.AffineRing

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
Adapted the pointwise calculation from AlgebraCoaction to WRT. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct
universe u
namespace WRT
section
variable (R B C : Type u) [CommRing R] [CommRing B] [CommRing C]
variable [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C]

def tensorTargetDiagonal : B ⊗[R] C →ₐ[B] C :=
  Algebra.TensorProduct.lift (Algebra.ofId B C) (.id R C)
    (fun _ _ ↦ Commute.all _ _)

end

section Native

variable {R B : Type u} [CommRing R] [CommRing B]
variable (f : R →+* B) (C : Type u) [CommRing C] [Algebra B C]


theorem nativeCoactionAxioms_of_pointwise :
    let : Algebra R B := f.toAlgebra;
    let : Algebra R C := Algebra.compHom C f;
    let : IsScalarTower R B C := IsScalarTower.of_compHom R B C;
    ∀ (ρ : C →ₐ[B] B ⊗[R] C),
      (∀ c : C, tensorTargetDiagonal R B C (ρ c) = c) →
      (∀ c : C,
        Algebra.TensorProduct.map (.id R B) (ρ.restrictScalars R) (ρ c) =
          Algebra.TensorProduct.map (.id R B)
            (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C) (ρ c)) →
      (FaithfullyFlatDescent.coactionLinear f C ρ ≫
          (ModuleCat.extendRestrictScalarsAdj f).toComonad.ε.app (ModuleCat.of B C) =
        𝟙 (ModuleCat.of B C)) ∧
      (FaithfullyFlatDescent.coactionLinear f C ρ ≫
          (ModuleCat.extendRestrictScalarsAdj f).toComonad.δ.app (ModuleCat.of B C) =
        FaithfullyFlatDescent.coactionLinear f C ρ ≫
          (ModuleCat.extendRestrictScalarsAdj f).toComonad.map
            (FaithfullyFlatDescent.coactionLinear f C ρ)) := by
  intro hRB hRC hTower ρ hcounit hcoassoc
  have hε (z : B ⊗[R] C) :
      (ModuleCat.extendRestrictScalarsAdj f).toComonad.ε.app (ModuleCat.of B C) z =
        tensorTargetDiagonal R B C z := by
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      change b • c = algebraMap B C b * c
      exact Algebra.smul_def b c
    | add x y hx hy =>
      have hadd :=
        ((ModuleCat.extendRestrictScalarsAdj f).toComonad.ε.app (ModuleCat.of B C)).hom.map_add x y
      have hsum := hadd.trans (congrArg₂ (· + ·) hx hy)
      change ((ModuleCat.extendRestrictScalarsAdj f).toComonad.ε.app
        (ModuleCat.of B C)).hom (x + y) = _
      rw [map_add]
      exact hsum
  have hδ (z : B ⊗[R] C) :
      (ModuleCat.extendRestrictScalarsAdj f).toComonad.δ.app (ModuleCat.of B C) z =
        Algebra.TensorProduct.map (.id R B)
          (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C) z := by
    induction z using TensorProduct.inductionOn with
    | tmul b c => rfl
    | add x y hx hy =>
      have hadd :=
        ((ModuleCat.extendRestrictScalarsAdj f).toComonad.δ.app (ModuleCat.of B C)).hom.map_add x y
      have hsum := hadd.trans (congrArg₂ (· + ·) hx hy)
      change ((ModuleCat.extendRestrictScalarsAdj f).toComonad.δ.app
        (ModuleCat.of B C)).hom (x + y) = _
      rw [map_add]
      exact hsum
  have hmap (z : B ⊗[R] C) :
      (ModuleCat.extendRestrictScalarsAdj f).toComonad.map
          (FaithfullyFlatDescent.coactionLinear f C ρ) z =
        Algebra.TensorProduct.map (.id R B) (ρ.restrictScalars R) z := by
    induction z using TensorProduct.inductionOn with
    | tmul b c => rfl
    | add x y hx hy =>
      have hadd := ((ModuleCat.extendRestrictScalarsAdj f).toComonad.map
        (FaithfullyFlatDescent.coactionLinear f C ρ)).hom.map_add x y
      have hsum := hadd.trans (congrArg₂ (· + ·) hx hy)
      change ((ModuleCat.extendRestrictScalarsAdj f).toComonad.map
        (FaithfullyFlatDescent.coactionLinear f C ρ)).hom (x + y) = _
      rw [map_add]
      exact hsum
  constructor
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change (ModuleCat.extendRestrictScalarsAdj f).toComonad.ε.app
      (ModuleCat.of B C) (ρ c) = c
    rw [hε]
    exact hcounit c
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change (ModuleCat.extendRestrictScalarsAdj f).toComonad.δ.app
        (ModuleCat.of B C) (ρ c) =
      (ModuleCat.extendRestrictScalarsAdj f).toComonad.map
        (FaithfullyFlatDescent.coactionLinear f C ρ) (ρ c)
    rw [hδ, hmap]
    exact (hcoassoc c).symm


end Native
open FaithfullyFlatDescent

set_option maxHeartbeats 400000 in
theorem recover (R B C : Type) [CommRing R] [CommRing B] [CommRing C]
    (f₀ : R →+* B) (hf₀ : f₀.FaithfullyFlat) [Algebra B C] [Algebra.Smooth B C]
    [Module.FaithfullyFlat B C] :
    let _ : Algebra R B := f₀.toAlgebra
    let _ : Algebra R C := Algebra.compHom C f₀
    let _ : IsScalarTower R B C := IsScalarTower.of_compHom R B C
    ∀ (ρ : C →ₐ[B] B ⊗[R] C),
    (∀ c : C, tensorTargetDiagonal R B C (ρ c) = c) →
    (∀ c : C, Algebra.TensorProduct.map (.id R B) (ρ.restrictScalars R) (ρ c) =
      Algebra.TensorProduct.map (.id R B)
        (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C) (ρ c)) →
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra R D) (_ : Algebra.Smooth R D)
      (_ : Module.FaithfullyFlat R D) (i : D →ₐ[R] C), i.toRingHom.FaithfullyFlat ∧
      ∀ (E : Type) [CommRing E] [Algebra R E] (f g : C →ₐ[R] E), f.comp i = g.comp i →
      ∃ l : B ⊗[R] C →ₐ[R] E, l.comp (ρ.restrictScalars R) = f ∧
        l.comp Algebra.TensorProduct.includeRight = g := by
  intro hRB hRC hT ρ hc hd
  haveI : Module.FaithfullyFlat R B := hf₀
  obtain ⟨he,hδ⟩ := nativeCoactionAxioms_of_pointwise f₀ C ρ hc hd
  let D := invariants f₀ C ρ
  let e : B ⊗[R] D ≃ₐ[B] C := invariantsBaseChangeEquiv f₀ C
    hf₀ ρ he hδ
  have : Algebra.Smooth B (B ⊗[R] D) := Algebra.Smooth.of_equiv e.symm
  have : Algebra.Smooth R D := Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat B
  have : Module.FaithfullyFlat R C := Module.FaithfullyFlat.trans R B C
  have : Module.FaithfullyFlat R D := by
    apply Module.FaithfullyFlat.of_comap_surjective
    intro p
    obtain ⟨q,hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := C) p
    refine ⟨PrimeSpectrum.comap D.val.toRingHom q,?_⟩
    rw [← PrimeSpectrum.comap_comp_apply]
    exact hq
  refine ⟨D,_,_,inferInstance,inferInstance,D.val,?_,?_⟩
  · let t := (Algebra.TensorProduct.comm R D B).trans (e.restrictScalars R)
    have ht : D.val.toRingHom = t.toAlgHom.toRingHom.comp (algebraMap D (D ⊗[R] B)) := by
      ext d
      change _ = e (1 ⊗ₜ[R] d)
      change _ = algebraMap B C 1 * (d : C)
      simp
    rw [ht]
    exact RingHom.FaithfullyFlat.stableUnderComposition _ _
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
      (RingHom.FaithfullyFlat.of_bijective t.bijective)
  · intro E _ _ f g hfg
    let l := Algebra.TensorProduct.lift (f.comp (IsScalarTower.toAlgHom R B C)) g
      (fun _ _ => Commute.all _ _)
    refine ⟨l,?_,by ext c; simp [l]⟩
    have hl (c : C) : l (1 ⊗ₜ[R] c) = g c := by simp [l]
    ext c
    obtain ⟨z,rfl⟩ := e.surjective c
    change l (ρ (e z)) = f (e z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul b d =>
      change l (ρ (algebraMap B C b * (d : C))) = f (algebraMap B C b * (d : C))
      have hh : ρ (d : C) = 1 ⊗ₜ[R] (d : C) := d.property
      have hfd : f (d : C) = g (d : C) := DFunLike.congr_fun hfg d
      rw [map_mul,ρ.commutes,hh,map_mul,hl,map_mul,hfd]
      simp [l]
end WRT
