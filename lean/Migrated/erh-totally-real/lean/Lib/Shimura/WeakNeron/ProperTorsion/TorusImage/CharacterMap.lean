import Lib.Shimura.WeakNeron.ProperTorsion.TorusImage.Weights
import Lib.Shimura.WeakNeron.ProperTorsion.TorusImage.GroupRingInclusion

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion
universe u
namespace SplitTorus
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {T T' : Over S}
def val (g : T ⟶ splitTorus S X) (a : X) : Γ(T.left, ⊤) :=
  (coord g).hom (AddMonoidAlgebra.single a 1)

theorem val_eq (g : T ⟶ splitTorus S X) (a : X) :
    val g a = g.left.appTop.hom (charUnit S X a).val :=
  splitTorusPointsEquiv_val S X T g a

theorem val_comp (h : T' ⟶ T) (g : T ⟶ splitTorus S X) (a : X) :
    val (h ≫ g) a = h.left.appTop.hom (val g a) := by
  rw [val_eq, val_eq, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

theorem val_zero (g : T ⟶ splitTorus S X) : val g 0 = 1 := by
  rw [val, ← AddMonoidAlgebra.one_def, map_one]

theorem val_add (g : T ⟶ splitTorus S X) (a b : X) : val g (a+b) = val g a * val g b := by
  rw [val, val, val, ← map_mul, AddMonoidAlgebra.single_mul_single, _root_.mul_one]

theorem val_one (a : X) : val (1 : T ⟶ splitTorus S X) a = 1 := by
  change ((splitTorusPointsEquiv S X T) 1 (Multiplicative.ofAdd a)).val = 1
  rw [map_one]; rfl

end SplitTorus

namespace Diag
open TorOpen
variable (S : Scheme.{u}) {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

def ringMap (u : Y →+ X) : torusRing ZU Y ⟶ torusRing ZU X :=
  CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ZU.{u} u)

theorem ringMap_single (u : Y →+ X) (y : Y) (r : ZU.{u}) :
    (ringMap u).hom (AddMonoidAlgebra.single y r) = AddMonoidAlgebra.single (u y) r :=
  AddMonoidAlgebra.mapDomain_single

def affMap (u : Y →+ X) : splitTorusAff ZU X ⟶ splitTorusAff ZU Y :=
  Spec.mapMulEquiv (R := ZU.{u}) (S := AddMonoidAlgebra ZU.{u} Y) (T := AddMonoidAlgebra ZU.{u} X)
    (WithConv.toConv (AddMonoidAlgebra.mapDomainAlgHom ZU.{u} ZU.{u} u))

instance (u : Y →+ X) : IsMonHom (affMap u) :=
  ((bialgSpec ZU.{u}).map (CommBialgCat.ofHom
    (AddMonoidAlgebra.mapDomainBialgHom ZU.{u} u)).op).isMonHom_hom

def diagMap (u : Y →+ X) : splitTorus S X ⟶ splitTorus S Y :=
  (Over.pullback (toZ S)).map (affMap u)

instance diagMap_isMonHom (u : Y →+ X) : IsMonHom (diagMap S u) :=
  Functor.map.instIsMonHom (F := Over.pullback (toZ S)) (f := affMap u)

theorem diagMap_left_torusFst (u : Y →+ X) :
    (diagMap S u).left ≫ torusFst S Y = torusFst S X ≫ Spec.map (ringMap u) :=
  pullback.lift_fst _ _ _

theorem isPullback_diagMap (u : Y →+ X) :
    IsPullback (torusFst S X) (diagMap S u).left (Spec.map (ringMap u)) (torusFst S Y) := by
  refine IsPullback.of_bot ?_ (diagMap_left_torusFst S u).symm (isPullback_torusFst S Y)
  have e : Spec.map (ringMap u) ≫ (splitTorusAff ZU Y).hom = (splitTorusAff ZU X).hom :=
    specULiftZIsTerminal.hom_ext _ _
  rw [Over.w, e]
  exact isPullback_torusFst S X

variable {S} in
theorem coord_comp_diagMap {T : Over S} (t : T ⟶ splitTorus S X) (u : Y →+ X) :
    coord (t ≫ diagMap S u) = ringMap u ≫ coord t := by
  simp only [coord, Over.comp_left, Category.assoc, diagMap_left_torusFst, Scheme.Hom.comp_appTop]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

variable {S} in
theorem coord_comp_diagMap_single {T : Over S} (t : T ⟶ splitTorus S X) (u : Y →+ X) (y : Y) :
    (coord (t ≫ diagMap S u)).hom (AddMonoidAlgebra.single y 1) =
      (coord t).hom (AddMonoidAlgebra.single (u y) 1) := by rw [coord_comp_diagMap, CommRingCat.hom_comp, RingHom.comp_apply, ringMap_single]

theorem diagMap_chi (S : Scheme.{0}) {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (u : Y →+ X) (y : Y) : (diagMap S u).left.appTop.hom (charUnit S Y y).val = (charUnit S X (u y)).val := by
  rw [← SplitTorus.val_eq]
  change (coord (diagMap S u)).hom (AddMonoidAlgebra.single y 1) =
    (coord (𝟙 (splitTorus S X))).hom (AddMonoidAlgebra.single (u y) 1)
  simpa only [Category.id_comp] using coord_comp_diagMap_single (𝟙 (splitTorus S X)) u y

theorem of_ringMap (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] (u : Y →+ X)
    (h : P (Spec.map (ringMap u))) : P (diagMap S u).left :=
  P.of_isPullback (isPullback_diagMap S u) h

theorem flat_ringMap {u : Y →+ X} (hu : Function.Injective u) : Flat (Spec.map (ringMap u)) :=
  Flat.SpecMap_iff.2 (GroupAlg.faithfullyFlat_of_injective _ u hu).flat

theorem flat_diagMap {u : Y →+ X} (hu : Function.Injective u) : Flat (diagMap S u).left :=
  of_ringMap S @Flat u (flat_ringMap hu)

theorem surjective_diagMap {u : Y →+ X} (hu : Function.Injective u) : Surjective (diagMap S u).left :=
  of_ringMap S @Surjective u
    ⟨(RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1
      (GroupAlg.faithfullyFlat_of_injective _ u hu)).2⟩

end Diag
end New.WeakNeron.ProperTorsion
