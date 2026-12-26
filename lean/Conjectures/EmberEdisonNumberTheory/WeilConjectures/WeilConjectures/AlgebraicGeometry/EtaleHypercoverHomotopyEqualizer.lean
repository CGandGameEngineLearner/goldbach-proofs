/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FiniteSplitEtaleHypercover
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleHypercover
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleOrdinalPathHypercover

/-! Intermediate construction for finite split hypercover refinement. -/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.FiniteSplitEtaleHypercover

/-- Two refinements of finite split étale hypercovers of a qcqs scheme are equalized up to
homotopy by a further étale hypercover (Stacks, Tags 0DAV, 094K and 01GS). -/
theorem exists_etale_hypercover_homotopy_equalizer
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (U V : FiniteSplitEtaleHypercover X) (a b : U.Refinement V) :
    ∃ (K : SimplicialObject X.Etale) (_hK : IsEtaleHypercover K)
      (c : K ⟶ U.simplicial), Nonempty (SimplicialObject.Homotopy (c ≫ a) (c ≫ b)) := by
  refine ⟨SimplicialObject.ordinalPathPullback a b, ?_,
    SimplicialObject.ordinalPathPullbackFst a b,
    ⟨SimplicialObject.ordinalPathPullbackHomotopy a b⟩⟩
  apply EtaleSimplicialMatching.isEtaleHypercover_ordinalPathPullback a b
  · intro n
    exact ⟨U.matching n, U.projection n, U.matchingMap n, U.projection_naturality n,
      U.matching_universal n, U.matchingMap_projection n, U.matching_cover n⟩
  · intro n
    exact ⟨V.matching n, V.projection n, V.matchingMap n, V.projection_naturality n,
      V.matching_universal n, V.matchingMap_projection n, V.matching_cover n⟩

end AlgebraicGeometry.FiniteSplitEtaleHypercover
