
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Descent
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-! # Extension to the product of profinite completions
We use abstract finite quotients. For a Weil group carrying a pre-existing
topology one must select the quotients continuous for that topology.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open CategoryTheory ProfiniteGrp ProfiniteCompletion
variable {ι M : Type*} {W : ι → Type*} [∀ i, Group (W i)] [Monoid M]
  {D : ∀ i, Weil (W i)}

abbrev hat (H : Type*) [Group H] := completion (GrpCat.of H)

def completeMap (W : ι → Type*) [∀ i, Group (W i)] :
    (∀ i, W i) →* (∀ i, hat (W i)) where
  toFun w i := etaFn (GrpCat.of (W i)) (w i)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem dense_completeMap : DenseRange (completeMap W) :=
  DenseRange.piMap (fun i => denseRange (GrpCat.of (W i)))

namespace Legs
variable (A : Legs D M)

def kernel (i : ι) : FiniteIndexNormalSubgroup (W i) :=
  have : Finite (W i ⧸ (A.data i).extend.ker) :=
    (finite_quotient _ (A.finite_leg i)).1
  have : (A.data i).extend.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  FiniteIndexNormalSubgroup.ofSubgroup (A.data i).extend.ker

abbrev stage (i : ι) := (diagram (GrpCat.of (W i))).obj (A.kernel i)

def proj (i : ι) : hat (W i) →ₜ* A.stage i :=
  ((limitCone (diagram (GrpCat.of (W i)))).π.app (A.kernel i)).hom

def stageAction (i : ι) : A.stage i →* M :=
  QuotientGroup.lift _ (A.data i).extend le_rfl

theorem stage_pairwise : Pairwise fun i j => ∀ x y,
    Commute (A.stageAction i x) (A.stageAction j y) := by
  intro i j hij x y
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective (s := (A.kernel i).toSubgroup) x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective (s := (A.kernel j).toSubgroup) y
  exact A.independent hij u v

variable [Fintype ι]

def projectAll : (∀ i, hat (W i)) →* (∀ i, A.stage i) where
  toFun x i := A.proj i (x i)
  map_one' := by ext i; exact map_one (A.proj i)
  map_mul' x y := by funext i; exact map_mul (A.proj i) _ _

def completedAction : (∀ i, hat (W i)) →* M :=
  (MonoidHom.noncommPiCoprod A.stageAction A.stage_pairwise).comp A.projectAll

theorem recovers : A.completedAction.comp (completeMap W) = A.action := by
  ext x
  unfold completedAction action
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.noncommPiCoprod_apply,
    MonoidHom.noncommPiCoprod_apply]
  rfl

theorem continuous_completed [TopologicalSpace M] : Continuous A.completedAction := by
  have hs (i : ι) : DiscreteTopology (A.stage i) := by
    change DiscreteTopology (ProfiniteGrp.ofFiniteGrp
      ((finiteGrpDiagram (GrpCat.of (W i))).obj (A.kernel i)))
    exact ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := MonoidHom.noncommPiCoprod A.stageAction
    A.stage_pairwise)).comp (continuous_pi (fun i => (A.proj i).continuous.comp
      (continuous_apply i)))

theorem unique_continuous [TopologicalSpace M] [T2Space M] :
    ∃! r : (∀ i, hat (W i)) →* M, Continuous r ∧ r.comp (completeMap W) = A.action := by
  refine ⟨A.completedAction, ⟨A.continuous_completed, A.recovers⟩, ?_⟩
  rintro r ⟨hc, hr⟩
  exact DFunLike.coe_injective (dense_completeMap.equalizer hc A.continuous_completed
    (congrArg DFunLike.coe (hr.trans A.recovers.symm)))

end Legs
end LanglandsGaloisGeo.GOSDrinfeld
