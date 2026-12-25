/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.Grp.AB

import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Topology.EmptySpaceCohomologyVanishing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Topology.ClosedUnionCohomologyVanishing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Topology.WholeSpaceClosedSubtypeCohomologyVanishing

/-! # Vanishing over a finite closed cover

## References

* Stacks Project, Tag 02UZ.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace TopCat

/-- Vanishing in a fixed degree for every sheaf on each member of a finite closed
cover implies vanishing in that degree on the ambient Noetherian space. -/
theorem cohomology_vanishing_of_finite_closed_cover
    (X : Type u) [TopologicalSpace X] [NoetherianSpace X]
    (S : Finset (Closeds X)) (hcover : S.sup id = ⊤) (q : ℕ)
    (hvanish : ∀ Z ∈ S,
      ∀ G : Sheaf (Opens.grothendieckTopology (Z : Set X)) AddCommGrpCat.{u},
        IsZero (Sheaf.H' G q (⊤ : Opens (Z : Set X))))
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    IsZero (Sheaf.H' F q (⊤ : Opens X)) := by
  classical
  have hsup : ∀ G : Sheaf (Opens.grothendieckTopology ((S.sup id : Closeds X) : Set X))
      AddCommGrpCat.{u}, IsZero (Sheaf.H' G q (⊤ : Opens ((S.sup id : Closeds X) : Set X))) := by
    clear hcover F
    revert hvanish
    induction S using Finset.induction_on with
    | empty =>
        intro _ G
        let : IsEmpty ↥(⊥ : Closeds X) := ⟨fun x ↦ x.property⟩
        exact cohomology_vanishing_of_isEmpty (↑(⊥ : Closeds X)) q G
    | @insert Z S hZS ih =>
        intro hvanish
        rw [Finset.sup_insert]
        apply cohomology_vanishing_of_closed_union X Z (S.sup id) q
        · exact hvanish Z (Finset.mem_insert_self Z S)
        · exact ih (fun W hW ↦ hvanish W (Finset.mem_insert_of_mem hW))
  rw [hcover] at hsup
  exact cohomology_vanishing_of_whole_closed_subtype X q hsup F

end TopCat
