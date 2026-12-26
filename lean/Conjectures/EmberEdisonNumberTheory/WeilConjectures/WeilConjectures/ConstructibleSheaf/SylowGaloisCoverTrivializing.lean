/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Morphisms.Finite.GeometricFiber
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.Defs
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Morphisms.EtaleTorsor
public import Mathlib.GroupTheory.PGroup
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.LisseModuleTrivializingTorsor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.ConnectedTorsorSubgroupQuotient
import Mathlib.GroupTheory.Sylow

/-!
# A Sylow cover trivializing finitely many lisse sheaves up to an `ℓ`-group

Finitely many finite locally constant sheaves on a connected scheme become constant on a
connected torsor under an `ℓ`-group over a connected finite étale cover of degree prime to `ℓ`
(`AlgebraicGeometry.Scheme.exists_sylow_galoisCover_trivializing`).

## References

* Stacks Project, Tags 0A3R, 0DV5 and 0DV6
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false
universe u
open CategoryTheory Limits
namespace AlgebraicGeometry
open Etale

/-- Finitely many finite locally constant sheaves of modules over a finite ring on a
connected scheme `U` become constant, with finite values, on a connected `P`-torsor over a
connected finite étale `v : V ⟶ U` of degree prime to `ℓ`, where `P` is an `ℓ`-group. -/
theorem Scheme.exists_sylow_galoisCover_trivializing {U : Scheme.{u}} [ConnectedSpace U]
    (ℓ : ℕ) [Fact ℓ.Prime] {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {ι : Type} [Finite ι]
    (F : ι → Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    [∀ i, IsFiniteLocallyConstantSheaf (F i)] :
    ∃ (V : Scheme.{u}) (v : V ⟶ U) (_ : IsFinite v) (_ : Etale v) (_ : ConnectedSpace V)
      (d : ℕ), ¬ ℓ ∣ d ∧
      (∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ U),
        Nat.card (v.GeometricFiber s) = d) ∧
      ∃ (P : Type (u + 1)) (_ : Group P) (_ : Finite P) (_ : IsPGroup ℓ P)
        (c : Scheme.GaloisCover P V), ∀ i, ∃ (M : ModuleCat.{u + 1} Λ) (_ : Finite M),
          Nonempty ((c.π)^*[ModuleCat.{u + 1} Λ].obj ((v)^*[ModuleCat.{u + 1} Λ].obj (F i)) ≅
            (constantSheaf c.P.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj M) := by
  classical
  obtain ⟨Q, hQ, hQfin, c, hc, htriv⟩ :=
    IsFiniteLocallyConstantSheaf.exists_galoisCover_trivializing F
  let H : Sylow ℓ Q := Classical.choice inferInstance
  obtain ⟨V, v, hvfin, hvet, hV, hcard, cH, hcH, e, he⟩ :=
    c.exists_connected_subgroup_quotient Q H.toSubgroup
  let C := ModuleCat.{u + 1} Λ
  refine ⟨V, v, hvfin, hvet, hV, H.index, H.not_dvd_index, hcard, ULift.{u + 1} H.toSubgroup,
    inferInstance, inferInstance, H.isPGroup.of_equiv MulEquiv.ulift.symm, cH, fun i ↦ ?_⟩
  obtain ⟨M, hM, ⟨α⟩⟩ := htriv i
  exact ⟨M, hM, ⟨((upperStarComp C cH.π v).app (F i)).symm ≪≫
    (upperStarComp C e.hom c.π (cH.π ≫ v) he.symm).app (F i) ≪≫
    ((e.hom)^*[C]).mapIso α ≪≫ (Scheme.upperStarConstantSheafIso C e.hom).app M⟩⟩

end AlgebraicGeometry
