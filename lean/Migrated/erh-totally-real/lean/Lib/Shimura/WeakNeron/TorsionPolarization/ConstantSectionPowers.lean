import Lib.General.Geometry.SerreTheorem
import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantSectionCharts
import Lib.Shimura.WeakNeron.TorsionPolarization.ProjectiveCoordinates

/-! # Uniform bases for the sections of high powers of a projective embedding -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Filter

namespace New.WeakNeron.TorsionPolarization
open CubePerf PointFn Variety SectionCharts

variable {k ι : Type} [Field k]

private def pointSection (X : Over (Spec (.of k))) (L : LineBundle X.left ι)
    (s : Sec L) : L.H0 k := by
  refine ⟨fun i ↦ ofSection (s.f i), ⟨fun i ↦ isRegularOn_ofSection _, fun i j A t hi hj ↦ ?_⟩,
    fun i A t ht ↦ ofSection_eq_zero ht _⟩
  have ht := landsIn_inf.2 ⟨hi, hj⟩
  have e := congrArg (fun r ↦ ofSection r A t) (s.compat i j)
  simpa only [rs, ofSection_map _ _ ht, map_mul, Pi.mul_apply, ofSection_transUnit L i j ht] using e

private def toPoints (X : Over (Spec (.of k))) (L : LineBundle X.left ι) :
    LinearMap.ker (diff X.hom L) →ₗ[k] L.H0 k where
  toFun x := pointSection X L (kerEquivSec X.hom L x)
  map_add' x y := by
    exact Subtype.ext <| funext fun i ↦ map_add ofSection _ _
  map_smul' r x := by
    refine H0_ext fun {i} _ _ A t hi ↦ ?_
    change ofSection (cst X.hom _ r * _) A t = (Spec.preimage (t ≫ X.hom)).hom r * _
    rw [map_mul, Pi.mul_apply, Pi.mul_apply, ofSection_cst hi]
    rfl

private theorem toPoints_injective (X : Over (Spec (.of k))) (L : LineBundle X.left ι) :
    Function.Injective (toPoints X L) := by
  intro x y h
  exact Subtype.ext <| funext fun i ↦ eq_of_ofSection_eq fun A t _ ↦
    congrArg (fun s : L.H0 k ↦ s.val i A t) h

/-- For every sufficiently large power of the actual projective embedding there is a single
finite basis whose pullbacks are bases on every marked affine change of base. -/
theorem eventually_universalSectionBasis_pow [Finite ι] {Y : Scheme} [IsIntegral Y]
    {f : Y ⟶ Spec (.of k)} {H : LineBundle Y ι} (hH : H.IsProjEmbedding f) :
    ∀ᶠ n : ℕ in atTop, Nonempty (UniversalSectionBasis f (H.pow n)) := by
  let X := Over.mk f
  have : IsProper f := hH.isProper
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have : IsIntegral X.left := inferInstanceAs (IsIntegral Y)
  have : X.left.IsSeparated := inferInstanceAs Y.IsSeparated
  filter_upwards [eventually_span_coordSection (A := X) X hH (IsPullback.id_horiz f),
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  let N : LineBundle X.left (Fin n → ι) := H.pow n
  have he : N.IsProjEmbedding X.hom := hH.pow hn0.ne'
  have sp : Submodule.span k (Set.range (coordSection (X := X) he.isLinearSystem)) = ⊤ := hn _
  have : Module.Finite k (N.H0 k) := Module.finite_def.2 <|
    Submodule.fg_def.2 ⟨_, Set.finite_range _, sp⟩
  have : Module.Finite k (LinearMap.ker (diff X.hom N)) :=
    Module.Finite.of_injective (toPoints X N) (toPoints_injective X N)
  exact ⟨SectionCharts.universalSectionBasis_of_basis X.hom N (Module.finBasis k _)
    (fun i ↦ (he.exists_affine_chart i).choose)⟩

end New.WeakNeron.TorsionPolarization
