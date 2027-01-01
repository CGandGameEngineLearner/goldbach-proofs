import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.RaySheaf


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
theorem divide [CharZero k] (X : Space k Λ) {n : ℕ} (h : n ≠ 0) :
    ∃ u : X ⟶ X, u ≫ (n • 𝟙 X) = 𝟙 X := by
  let f : X ⟶ X :=
    ⟨ModuleCat.ofHom ((n : k)⁻¹ • (LinearMap.id : Module.End k X.V)),fun c z =>
      map_smul (X.pr c) _ _⟩
  refine ⟨f,eval_ext fun z => ?_⟩
  have e (r : ℕ) (x : X.V) : arrow (r • 𝟙 X) x = r • x := by
    induction r with
    | zero =>
      rw [zero_smul,zero_smul]
      rfl
    | succ r ih =>
      rw [succ_nsmul,succ_nsmul]
      exact congrArg (· + x) ih
  change arrow (n • 𝟙 X) (arrow f z) = z
  rw [e,← Nat.cast_smul_eq_nsmul k]
  exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr h) z

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- No additive functor from this rational category can carry a nonzero
bounded-exponent value. The integral comparison on simples must record
additional data, here the integral cycle of the projective point. -/
theorem torsion_zero [CharZero k] {B : Type 1} [Category.{1} B] [Preadditive B]
    (F : Space k Λ ⥤ B) [F.Additive] (X : Space k Λ) {n : ℕ} (h : n ≠ 0)
    (killed : n • 𝟙 (F.obj X) = 0) : IsZero (F.obj X) := by
  obtain ⟨u,hu⟩ := divide k X h
  rw [IsZero.iff_id_eq_zero,← F.map_id,← hu,F.map_comp,F.map_nsmul,F.map_id,killed,comp_zero]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem necessary [CharZero k] (a : Λ) (m : ℕ)
    (s : GrothendieckTopology.Point.{0} (W a).smallEtaleTopology)
    (F : Space k Λ ⥤ AbSh (∐ W))
    (e : F.obj (line k (0,a)) ≅ (skyscraper W a C).F m) : ¬ F.Additive := by
  intro h
  refine EtalePoint.nonzero W a C m s (IsZero.of_iso ?_ e.symm)
  have hp : C.l.Prime := Fact.out
  apply torsion_zero k F _ (pow_ne_zero (m+1) hp.ne_zero)
  rw [← cancel_mono e.hom,Preadditive.nsmul_comp,Category.id_comp,zero_comp]
  have z := levelKilled (skyscraper W a C) m
  simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using
    congrArg (e.hom ≫ ·) z

end Ray
end Graded

end LFInfra.StratifiedSixFunctors
end
