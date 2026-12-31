import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.FamilyFunctor
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.DiscreteScheme


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open AlgebraicGeometry LAdic LAdicTower
open Six.IntegralHeart (reduceF zeroSystem vanishes)
open EtalePoint (direct skyscraper closedBranch direct_add)
open scoped LFInfra.StratifiedSixFunctors.EtalePoint
namespace Ray
variable (k) (W : Λ → Scheme.{0}) (C : Coeff)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev component (i : ℤ) (a : Λ) : Space k Λ ⥤ AbSh (∐ W) :=
  cycles k (i,a) ⋙ constantSheaf (W a).smallEtaleTopology _ ⋙ direct (Sigma.ι W a)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The functor is fixed on the entire category before picking a simple.
It uses the cycle lattice of the projective space of each homogeneous piece. -/
def integral (i : ℤ) : Space k Λ ⥤ AbSh (∐ W) :=
  Family.assemble (component k W i)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def realize (i : ℤ) (m : ℕ) : Space k Λ ⥤ AbSh (∐ W) :=
  integral k W i ⋙ reduceF C (∐ W) m

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem missing (i : ℤ) (a b : Λ) (h : (i,b) ≠ (0,a)) :
    IsZero ((component k W i b).obj (line k (0,a))) :=
  (direct (Sigma.ι W b)).map_isZero ((constantSheaf (W b).smallEtaleTopology _).map_isZero
    (absent k (i,b) (0,a) h))

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def at_zero (a : Λ) :
    (integral k W 0).obj (line k (0,a)) ≅ (direct (Sigma.ι W a)).obj (integers (W a)) :=
  Family.only (component k W 0) _ a (fun b h =>
    missing k W 0 a b fun e => h (congrArg Prod.snd e)) ≪≫
    (direct (Sigma.ι W a)).mapIso
      ((constantSheaf (W a).smallEtaleTopology _).mapIso (lineIso k (0,a)))

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem other_degree (a : Λ) (i : ℤ) (h : i ≠ 0) :
    IsZero ((integral k W i).obj (line k (0,a))) :=
  Family.none (component k W i) _ fun b =>
    missing k W i a b fun e => h (congrArg Prod.fst e)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev generator (a : Λ) : Heart k Λ :=
  Graded.heart (line _ (0,a)) (fun _ => rfl)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def sheaf (a : Λ) : Six.PerverseSheaf (Graded.t k Λ) C (∐ W) (realize k W C) where
  A := generator k a
  cohom i := if i = 0 then skyscraper W a C else zeroSystem C (∐ W)
  compare i m := by
    split
    · subst i
      exact (reduceF C _ m).mapIso (at_zero k W a)
    next h =>
      have z := other_degree k W a i h
      exact cokernelIsoOfEq (z.eq_of_src _ _) ≪≫ cokernelZeroIsoTarget ≪≫ z.iso (vanishes _)
  bounded := by
    refine ⟨{0},fun i hi m => ?_⟩
    rw [Finset.mem_singleton] at hi
    rw [ite_eq_right hi]
    exact vanishes _

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem support (a : Λ) : (sheaf k W C a).cohom 0 = skyscraper W a C := by
  change (if (0 : ℤ) = 0 then skyscraper W a C else zeroSystem C (∐ W)) = _
  rw [ite_eq_left rfl]

end Ray
end Graded

end LFInfra.StratifiedSixFunctors
end
