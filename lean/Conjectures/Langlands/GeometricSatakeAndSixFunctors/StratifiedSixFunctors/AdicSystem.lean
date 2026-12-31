import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.SmallEtale
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Data.ZMod.Basic


noncomputable section
namespace LFInfra.StratifiedSixFunctors.LAdic
open Function

open CategoryTheory AlgebraicGeometry EtaleSheaves
variable (p : ℕ) [Fact p.Prime] (X : Scheme.{0})

set_option maxHeartbeats 900000 in
abbrev AbSh := Sheaf X.smallEtaleTopology AddCommGrpCat.{0}
set_option maxHeartbeats 900000 in
abbrev coeff (m : ℕ) := ZMod (p^(m+1))
open Limits
set_option maxHeartbeats 900000 in
def etaleLevel (m : ℕ) (F : AbSh X)
    (h : ∀ U (x : F.obj.obj U), p^(m+1) • x = 0) : EtSh (coeff p m) X := by
  letI : ∀ U, Module (coeff p m) (F.obj.obj U) := fun U => AddCommGroup.zmodModule (h U)
  let P : X.Etaleᵒᵖ ⥤ ModuleCat.{0} (coeff p m) :=
    { obj := fun U => ModuleCat.of _ (F.obj.obj U)
      map := fun f => ModuleCat.ofHom ((F.obj.map f).hom.toZModLinearMap _)
      map_id := by intro U; ext x; exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (F.obj.map_id U)) x
      map_comp := by
        intro U V W a b
        ext x
        exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (F.obj.map_comp a b)) x }
  exact ⟨P, Presheaf.isSheaf_of_isSheaf_comp _ P
    (forget₂ _ AddCommGrpCat.{0}) F.property⟩

set_option maxHeartbeats 900000 in
def finiteConstant (F : AbSh X) : Prop :=
  ∃ G : AddCommGrpCat.{0}, Finite G ∧ Nonempty (F ≅ (constantSheaf X.smallEtaleTopology _).obj G)

set_option maxHeartbeats 900000 in
def trivialOn {U : Scheme.{0}} (f : U ⟶ X) (F : AbSh X) : Prop :=
  let b : X.Etale ⥤ U.Etale := MorphismProperty.Over.pullback etaleProperty ⊤ f
  ∃ _ : b.IsContinuous X.smallEtaleTopology U.smallEtaleTopology,
  ∃ L : AbSh X ⥤ AbSh U, Nonempty (L ⊣ b.sheafPushforwardContinuous AddCommGrpCat.{0}
    X.smallEtaleTopology U.smallEtaleTopology) ∧ finiteConstant U (L.obj F)

set_option maxHeartbeats 900000 in
def constructible (F : AbSh X) : Prop :=
  finiteConstant X F ∨
  ∃ (r : ℕ) (Y : Fin r → Scheme.{0}) (j : ∀ a, Y a ⟶ X),
    (∀ a, IsImmersion (j a)) ∧ (∀ x : X, ∃! a, x ∈ Set.range (j a)) ∧
    ∀ a (y : Y a), ∃ (U : Scheme.{0}) (e : U ⟶ Y a), Etale e ∧
      y ∈ Set.range e ∧ trivialOn X (e ≫ j a) F

set_option maxHeartbeats 900000 in
/-- Tensor reduction along the cyclic quotient, computed in abelian sheaves. -/
abbrev reduce (m : ℕ) (F : AbSh X) := cokernel (p^(m+1) • 𝟙 F)

set_option maxHeartbeats 900000 in
structure AdicSystem where
  F : ℕ → AbSh X
  killed : ∀ m U (x : (F m).obj.obj U), p^(m+1) • x = 0
  constr : ∀ m, constructible X (F m)
  iso : ∀ m, reduce p X m (F (m+1)) ≅ F m

variable {p X}
namespace AdicSystem
variable (A : AdicSystem p X)
set_option maxHeartbeats 900000 in
def level (m : ℕ) : EtSh (coeff p m) X := etaleLevel p X m (A.F m) (A.killed m)

set_option maxHeartbeats 900000 in
def trans (m : ℕ) : A.F (m+1) ⟶ A.F m :=
  cokernel.π _ ≫ (A.iso m).hom

end AdicSystem

variable (p X)
set_option maxHeartbeats 900000 in
abbrev residue := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj
  (AddCommGrpCat.of (ZMod p))

omit [Fact p.Prime] in
set_option maxHeartbeats 900000 in
theorem residueKilled : p • 𝟙 (residue p X) = 0 := by
  let G := AddCommGrpCat.of (ZMod p)
  have h : p • 𝟙 G = 0 := by
    ext x
    change p • (x : ZMod p) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let L := constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}
  change p • 𝟙 (L.obj G) = 0
  rw [← L.map_id, ← L.map_nsmul, h, L.map_zero]

omit [Fact p.Prime] in
set_option maxHeartbeats 900000 in
theorem residuePower (m : ℕ) : p^(m+1) • 𝟙 (residue p X) = 0 := by
  rw [pow_succ, mul_smul, residueKilled, smul_zero]

set_option maxHeartbeats 900000 in
theorem sectionKilled {F : AbSh X} {a : ℕ} (h : a • 𝟙 F = 0)
    (U : X.Etaleᵒᵖ) (x : F.obj.obj U) : a • x = 0 := by
  exact DFunLike.congr_fun (congrArg (fun f : F ⟶ F => (f.hom.app U).hom) h) x

variable {p X}
omit [Fact p.Prime] in
set_option maxHeartbeats 900000 in
theorem levelKilled (A : AdicSystem p X) (m : ℕ) : p^(m+1) • 𝟙 (A.F m) = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext x
  exact A.killed m U x

end LFInfra.StratifiedSixFunctors.LAdic
