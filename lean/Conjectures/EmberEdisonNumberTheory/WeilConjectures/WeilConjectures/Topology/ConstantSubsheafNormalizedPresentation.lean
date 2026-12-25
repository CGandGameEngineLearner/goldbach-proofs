/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.Abelian
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Topology.AbelianOpenExtensionByZero
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Topology.AbelianOpenExtensionByZeroStalks
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Topology.ConstantSheafLocallyConstantComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Topology.PresheafModuleStalkFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Topology.ConstantSubsheafNormalizedCore

/-! # Normalized presentations of finitely generated constant subsheaves

## References

* Stacks Project, Tag 0A38.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace TopCat.Sheaf

/-- Shortcut instance: colimits in abelian sheaves on `X` come from sheafification. Without it,
instance search for `HasColimitsOfShape` diverges through the essentially-small-site instances. -/
local instance (priority := high) (X : TopCat.{u}) {K : Type*} [Category* K]
    [HasColimitsOfShape K AddCommGrpCat.{u}] :
    HasColimitsOfShape K (TopCat.Sheaf AddCommGrpCat.{u} X) :=
  CategoryTheory.Sheaf.instHasColimitsOfShape

/-- A finitely generated subsheaf `K` of the constant integer sheaf whose stalks are generated
by integers at most `b + 1` has a normalized presentation: finitely many compact opens with
positive labels at most `b + 1`, canonical sections with those constant values generating `K`,
and at each point an active label dividing all active labels. -/
theorem constantSubsheaf_normalized_presentation
    (X : TopCat.{u}) (K C : Sheaf AddCommGrpCat X) (ι : K ⟶ C) [Mono ι]
    (isoC : C ≅ (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))
    (hqc : ∀ U V : Opens X, IsCompact (U : Set X) → IsCompact (V : Set X) →
      IsCompact ((U ⊓ V : Opens X) : Set X))
    (hgen : ∃ (n : ℕ) (U : Fin n → Opens X)
      (_ : ∀ i, IsCompact ((U i : Opens X) : Set X)),
      ∃ g : (∐ fun i => (abelianOpenExtensionByZero (U i)).obj
        ((constantSheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj (U i)))
          AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) ⟶ K, Epi g)
    (e : ∀ x : X, TopCat.Presheaf.stalk C.obj x ≅ AddCommGrpCat.of (ULift.{u} ℤ))
    (b : ℕ)
    (hb : ∀ x : X, ∃ a : ℕ, a ≤ b + 1 ∧
      Set.range (fun t : ToType (TopCat.Presheaf.stalk K.obj x) ↦
        (e x).hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ι.hom t)) =
      Set.range (fun z : ULift.{u} ℤ ↦ (a : ℤ) • z)) :
    ∃ (n : ℕ) (A : Fin n → Opens X) (_ : ∀ i, IsCompact (A i : Set X))
      (c : Fin n → ℕ), (∀ i, 0 < c i ∧ c i ≤ b + 1) ∧
      ∃ (g : (∐ fun i => (abelianOpenExtensionByZero (A i)).obj
      ((constantSheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj (A i)))
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) ⟶ K), Epi g ∧
        ∃ s : ∀ i, K.obj.obj (op (A i)),
          ( ∀ i,
      (Sigma.ι (fun j => (abelianOpenExtensionByZero (A j)).obj
        ((constantSheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj (A j)))
          AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) i ≫ g).hom.app
        (op (A i))
        (abelianOpenExtensionSection (A i)
          ((constantSheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj (A i)))
            AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) (A i) le_rfl
          ((toSheafify (Opens.grothendieckTopology ((Opens.toTopCat X).obj (A i)))
            ((Functor.const (Opens ((Opens.toTopCat X).obj (A i)))ᵒᵖ).obj
              (AddCommGrpCat.of (ULift.{u} ℤ)))).app
            (op ((Opens.map (A i).inclusion').obj (A i))) (ULift.up 1))) = s i) ∧
          ( ∀ i, (ι ≫ isoC.hom).hom.app (op (A i)) (s i) =
      (toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app
          (op (A i)) (ULift.up (c i : ℤ))) ∧
          (∀ x : X, x ∈ iSup A →
            ∃ i, x ∈ A i ∧ ∀ j, x ∈ A j → c i ∣ c j) := by
  obtain ⟨d, _⟩ := constantSubsheaf_normalized_core X K C ι isoC hqc hgen e b hb
  exact constantSubsheaf_normalized_completion X K C ι isoC hqc hgen e b hb d

end TopCat.Sheaf
