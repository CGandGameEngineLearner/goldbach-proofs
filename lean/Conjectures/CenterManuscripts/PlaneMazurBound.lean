import Conjectures.CenterManuscripts.PlaneMazurBound.Cardinality
import Conjectures.CenterManuscripts.PlaneMazurBound.PrimeBound
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB29
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01

/- A bound on rational torsion by prime orders and the finite group structure.
   For orders at least 41 we use the cyclic inequality of OpenAI,
   Beal and primes of order three, OpenAI/math d8a83e95, via the
   Goldbach Oai14Beal port. For the six remaining prime levels at
   least 17 we work directly with differences of x coordinates.
   The 11 and 13 models, the composite exclusions and the group
   argument use the Goldbach proof library, Apache 2.0. In particular
   we use the shared modules by hengbote, PlaneCubicCompactQuery,
   c2f5245c29, based on Vilin97/MazurTheorem and Michael Stoll.
   See the individual modules for the descent and certificate sources. -/

open OAI.NumberTheory.Beal
open Conjectures.CenterManuscripts.PlaneCubicCompactQuery

theorem Conjectures.CenterManuscripts.PlaneMazurBound : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let T := {P : E.toAffine.Point | ∃ n : ℕ, 0 < n ∧ n • P = 0}; T.Finite ∧ T.ncard ≤ 16) :=
  PlaneReduction.cardinality
    (PlaneReduction.below_seventeen
      (Cyclic.global_of_spectral @Spectral.inequality Cyclic.localBridge))
    mzThirteenRationalLocus mzCompositeExclusions mzRemainingOrders
    MazurTorsion.forbidsEmbedding_zmod_two_prod_ten
    MazurTorsion.forbidsEmbedding_zmod_two_prod_twelve
