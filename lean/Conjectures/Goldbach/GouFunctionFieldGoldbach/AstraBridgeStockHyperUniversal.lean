import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFullCleanDerived
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperJac

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeStockHyperUniversal
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial AstraElim AstraQuarticPencil
namespace AstraHyper
noncomputable section


noncomputable local instance instAstraBridgeStockHyperUniversalGradedAlgebra (σg Rg : Type*) [CommSemiring Rg] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σg Rg) :=
  MvPolynomial.gradedAlgebra
variable {I k : Type} [DecidableEq I] [Fintype I] [Field k]


local instance : Algebra k (AstraClean.Ω k I) := AstraClean.alg k I
variable {Y Y' Z Z' O : Scheme.{0}}
set_option maxHeartbeats 1200000 in
theorem chartUniversal (hn : (2:k) ≠ 0) (j : O ⟶ sp (MvPolynomial (Fin 1) k))
    [IsOpenImmersion j] [QuasiCompact j] (hj : Set.range j = (oc k).carrier)
    (hprod : AstraClean.ProductBC j) (a : Y ⟶ D I k) [IsClosedImmersion a]
    (b : Y' ⟶ D I (AstraClean.Ω k I)) (c : Y' ⟶ Y) (sq : IsPullback c b a (pmap (algebraMap k (AstraClean.Ω k I)) I))
    (a' : Z ⟶ D I k) [IsClosedImmersion a'] (d : Z' ⟶ Y') (e : Z' ⟶ Z)
    (sq' : IsPullback e (d ≫ b) a' (pmap (algebraMap k (AstraClean.Ω k I)) I)) :
    AstraClean.Universal (patch (AstraClean.ξ k I) b).ι d := by
  choose f hf hw using fun i : I => chartBoundary (AstraClean.ξ k I) i k b d
  refine AstraClean.chartBC (AstraClean.ξ k I) j (AstraClean.stableFrom hn hprod)
    (fun i => step i (d ≫ b)) (covers (d ≫ b)) f (fun i => step i b)
    (fun i => (hf i).w) ?_
  intro i
  refine ⟨i,paramC (AstraClean.ξ k I) i k b,formAt (AstraClean.ξ k I) i a b c sq,?_,?_⟩
  · rw [hw i]
    exact formAt (AstraClean.ξ k I) i a' _ e sq'
  · rw [hj,Scheme.Opens.range_ι]
    exact congrArg (fun V : (pullback b (chart (AstraClean.Ω k I) i)).Opens => V.carrier) (cutParam (k:=k) (AstraClean.ξ k I) i b).symm

end
end AstraHyper


end
end
