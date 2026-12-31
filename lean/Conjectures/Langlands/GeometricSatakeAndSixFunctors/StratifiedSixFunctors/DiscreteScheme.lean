import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.PointTower
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Limits


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open LAdic LAdicTower Six.IntegralHeart
open scoped Classical
namespace EtalePoint
open EtaleOps (site continuousSite)
open EtaleSheaves (etaleProperty siteContinuous)
open scoped LFInfra.StratifiedSixFunctors.EtaleOps LFInfra.StratifiedSixFunctors.EtaleSheaves
variable {X U Z : Scheme.{0}} (j : U ⟶ X)

variable {Λ : Type} (W : Λ → Scheme.{0}) (a : Λ)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance closedBranch : IsClosedImmersion (Sigma.ι W a) := by
  refine IsClosedImmersion.iff_isPreimmersion.mpr ⟨inferInstance,?_⟩
  have e : Set.range (Sigma.ι W a) =
      sigmaMk W '' Set.range (@Sigma.mk Λ (fun i => ↥(W i)) a) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun x => (sigmaMk_mk W a x).symm)
  rw [e]
  exact (sigmaMk W).isClosedMap _ isClosed_range_sigmaMk

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem separate (b : Λ) (h : a ≠ b) :
    Disjoint (Set.range (Sigma.ι W a)) (Set.range (Sigma.ι W b)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  exact h (Sigma.mk.inj ((sigmaι_eq_iff W _ _ _ _).mp e.symm)).1

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem atlas (x : ↥(∐ W)) : ∃! a, x ∈ Set.range (Sigma.ι W a) := by
  obtain ⟨⟨b,y⟩,rfl⟩ := (sigmaMk W).surjective x
  rw [sigmaMk_mk]
  refine ⟨b,⟨y,rfl⟩,?_⟩
  rintro d ⟨w,e⟩
  exact (Sigma.mk.inj ((sigmaι_eq_iff W _ _ _ _).mp e)).1

open scoped LFInfra.StratifiedSixFunctors.EtalePoint

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Each label has one clopen component, with the actual open complement as
the other stratum. The coproduct may be infinite. Each IC has finite support. -/
abbrev skyscraper (C : Coeff) : Constructible C (∐ W) := sky (Sigma.ι W a) C

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev fibre {Y : Scheme.{0}} (s : GrothendieckTopology.Point.{0} Y.smallEtaleTopology) :=
  s.sheafFiber (A := AddCommGrpCat.{0})
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance additiveFibre {Y : Scheme.{0}} (s : GrothendieckTopology.Point.{0} Y.smallEtaleTopology) :
    (fibre s).Additive := Functor.additive_of_preserves_binary_products _

variable (C : Coeff) (m : ℕ)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def stalk (s : GrothendieckTopology.Point.{0} (W a).smallEtaleTopology) :
    (fibre s).obj ((restrict (Sigma.ι W a)).obj ((skyscraper W a C).F m)) ≅
      AddCommGrpCat.of (ZMod (C.l^(m+1))) :=
  let N := AddCommGrpCat.of (ZMod (C.l^(m+1)))
  (fibre s).mapIso (rank _ C m) ≪≫
    (s.presheafToSheafCompSheafFiberIso AddCommGrpCat.{0}).app
      ((Functor.const (W a).Etaleᵒᵖ).obj N) ≪≫
    (colimit.isColimit ((Functor.const s.fiber.Elementsᵒᵖ).obj N)).coconePointUniqueUpToIso
      (isColimitConstCocone _ N)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nonzero (s : GrothendieckTopology.Point.{0} (W a).smallEtaleTopology) :
    ¬ IsZero ((skyscraper W a C).F m) := by
  intro z
  have q := (fibre s).map_isZero ((restrict (Sigma.ι W a)).map_isZero z)
  have h := q.of_iso (stalk W a C m s).symm
  have e := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (h.eq_of_src (𝟙 _) 0)) (1 : ZMod (C.l^(m+1)))
  have : Fact (1 < C.l^(m+1)) := ⟨one_lt_pow₀ (Fact.out (p := C.l.Prime)).one_lt
    (Nat.succ_ne_zero m)⟩
  exact one_ne_zero (α := ZMod (C.l^(m+1))) e

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem other (b : Λ) (h : b ≠ a) :
    IsZero ((restrict (Sigma.ι W b)).obj ((skyscraper W a C).F m)) :=
  off _ C _ (separate W b a h) m

end EtalePoint

end LFInfra.StratifiedSixFunctors
end
