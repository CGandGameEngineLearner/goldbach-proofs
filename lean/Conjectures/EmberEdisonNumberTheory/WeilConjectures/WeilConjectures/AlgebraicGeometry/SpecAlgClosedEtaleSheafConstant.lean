/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpecAlgClosedEtaleSheafConstantCounit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpecAlgClosedEtaleSheafConstantStalk

/-!
# Etale sheaves on an algebraically closed spectrum are constant

Every set-valued sheaf on the small etale site of an algebraically closed field is canonically
constant, and its global sections identify with its identity geometric stalk.

## References

* [Stacks, Tag 03P5]
* [Stacks, Tag 0A3H]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

/-- Every set-valued sheaf on the small etale site of an algebraically closed field
is canonically constant, and its global sections identify with its identity geometric stalk. -/
theorem spec_algClosed_etale_sheaf_constant
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (G : Sheaf ((Spec (CommRingCat.of Ω)).smallEtaleTopology) (Type (u + 1))) :
    IsIso ((constantSheafAdj (Spec (CommRingCat.of Ω)).smallEtaleTopology
      (Type (u + 1)) terminalIsTerminal).counit.app G) ∧
      Function.Bijective
        ((pointSmallEtale (𝟙 (Spec (CommRingCat.of Ω)))).toPresheafFiber
          (Etale.mk (𝟙 (Spec (CommRingCat.of Ω))))
          (Over.homMk (𝟙 (Spec (CommRingCat.of Ω)))
            (Category.comp_id (𝟙 (Spec (CommRingCat.of Ω))))) G.obj) := by
  exact ⟨spec_algClosed_etale_sheaf_constant_counit Ω G,
    spec_algClosed_etale_sheaf_constant_stalk Ω G⟩

end AlgebraicGeometry.Scheme
