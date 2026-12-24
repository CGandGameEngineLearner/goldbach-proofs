import Conjectures.Bsd.ClosureDotPort02.HwRowPriceCompat
import Conjectures.Bsd.ClosureDotPort02.HwScalarNumDen

-- Original Grid/Adelic 7b44ae27, OpenAI/math
-- 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
-- The actual finite scalar matrix has a clearing certificate at
-- normalized Weil height plus adelic cost. The accepted SeedPlace
-- numerator and denominator are used with the compatible row cost.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.RowCostCompat

open Conjectures.Bsd.SeedPlace
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux

theorem rowPrice_scalar_le (I : Type) [Finite I] [DecidableEq I]
    {K : Type} [Field K] [NumberField K] (x : K) :
    rowPrice (x • (1 : Matrix I I K)) ≤
      Conjectures.Bsd.SeedPlace.ht x+Conjectures.Bsd.SeedPlace.adelicCost K := by
  letI : Fintype I := Fintype.ofFinite I
  obtain ⟨b,hb,hI,hR,hent,harch,hrows⟩ := scalar_matrix_clear (I := I) x
  apply Clear.rowPrice_le (b := b)
  refine ⟨hb,hI,?_,house_le.mpr ⟨hR,harch⟩,rowHt_le.mpr ⟨hR,?_⟩⟩
  · intro i j
    simpa only [Matrix.smul_apply,smul_eq_mul] using hent i j
  · intro σ i
    simpa only [Matrix.smul_apply,smul_eq_mul] using (hrows σ i).1

end OAI.NumberTheory.RankCircuits.Square.RowCostCompat
