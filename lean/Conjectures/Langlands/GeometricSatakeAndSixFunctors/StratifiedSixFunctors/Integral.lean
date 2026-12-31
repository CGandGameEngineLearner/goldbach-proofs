import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.LAdicSixFunctors
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Middle
import Mathlib.GroupTheory.FiniteAbelian.Basic


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits

open LAdic AlgebraicGeometry EtaleSheaves LAdicTower
open CategoryTheory.Preadditive

namespace Integral
variable {Y U : Scheme.{0}} {C : Coeff}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The whole integral sheaf has one local chart, before the level m is chosen. -/
def chart (f : U ⟶ Y) (F : AbSh Y) : Prop :=
  let b : Y.Etale ⥤ U.Etale := MorphismProperty.Over.pullback etaleProperty ⊤ f
  ∃ _ : b.IsContinuous Y.smallEtaleTopology U.smallEtaleTopology,
  ∃ L : AbSh Y ⥤ AbSh U, Nonempty (L ⊣ b.sheafPushforwardContinuous AddCommGrpCat.{0}
    Y.smallEtaleTopology U.smallEtaleTopology) ∧ L.Additive ∧
    ∃ M : AddCommGrpCat.{0}, Module.Finite ℤ M ∧
      Nonempty (L.obj F ≅ (constantSheaf U.smallEtaleTopology _).obj M)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Strata are ordered by a filtration by opens. Different strata may use
different integral modules, including torsion and zero. -/
structure Strata (Y : Scheme.{0}) (n : ℕ) where
  X : Fin n → Scheme.{0}
  i : ∀ a, X a ⟶ Y
  immersed : ∀ a, IsImmersion (i a)
  covers : ∀ y : Y, ∃! a, y ∈ Set.range (i a)
  opens : ∀ k : ℕ, IsOpen {y : Y | ∃ a, a.val < k ∧ y ∈ Set.range (i a)}

variable {n : ℕ} (S : Strata Y n)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def adapted (F : AbSh Y) : Prop :=
  ∀ a (y : S.X a), ∃ (V : Scheme.{0}) (e : V ⟶ S.X a),
    Etale e ∧ y ∈ Set.range e ∧ chart (e ≫ S.i a) F

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem finiteQuotient (M : AddCommGrpCat.{0}) [Module.Finite ℤ M]
    (a : ℕ) (ha : a ≠ 0) : Finite (cokernel (a • 𝟙 M) : AddCommGrpCat.{0}) := by
  let f := a • 𝟙 M
  let p := cokernel.π f
  have hs := (AddCommGrpCat.epi_iff_surjective p).mp inferInstance
  have : Module.Finite ℤ (cokernel f : AddCommGrpCat.{0}) := Module.Finite.of_surjective p.hom.toIntLinearMap hs
  apply Module.finite_of_fg_torsion
  intro y
  obtain ⟨x, rfl⟩ := hs y
  refine ⟨⟨(a : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr ha)⟩, ?_⟩
  have e : a • p = 0 := by
    simpa only [f, nsmul_comp, Category.id_comp] using cokernel.condition f
  change (a : ℤ) • (p x) = 0
  rw [natCast_zsmul]
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) x

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem level {F : AbSh Y} {f : U ⟶ Y} (h : chart f F) (p : ℕ) [Fact p.Prime]
    (m : ℕ) : trivialOn Y f (reduce p Y m F) := by
  obtain ⟨cont, L, ⟨adj⟩, add, M, fg, ⟨e⟩⟩ := h
  let G := constantSheaf U.smallEtaleTopology AddCommGrpCat.{0}
  let a := p^(m+1)
  let : PreservesColimitsOfSize.{0,0} G :=
    (constantSheafAdj _ _ terminalIsTerminal).leftAdjoint_preservesColimits
  let : PreservesColimitsOfSize.{0,0} L := adj.leftAdjoint_preservesColimits
  have pos : a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  refine ⟨cont, L, ⟨adj⟩, cokernel (a • 𝟙 M), finiteQuotient M a pos, ⟨?_⟩⟩
  refine PreservesCokernel.iso L (a • 𝟙 F) ≪≫
    cokernel.mapIso _ (G.map (a • 𝟙 M)) e e ?_ ≪≫ (PreservesCokernel.iso G _).symm
  rw [L.map_nsmul, G.map_nsmul, L.map_id, G.map_id, nsmul_comp, comp_nsmul,
    Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem construct {F : AbSh Y} (h : adapted S F) (p : ℕ) [Fact p.Prime] (m : ℕ) :
    constructible Y (reduce p Y m F) := by
  refine Or.inr ⟨n, S.X, S.i, S.immersed, S.covers, ?_⟩
  intro a y
  obtain ⟨V, e, et, he, hc⟩ := h a y
  exact ⟨V, e, et, he, level hc p m⟩

section Heart
open Triangulated
variable {D : Type 1} [Category.{0} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D] {t : TStructure D}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev levels (C : Coeff) (R : ℤ → D ⥤ AbSh Y) (i : ℤ) (m : ℕ) :=
  R i ⋙ Six.IntegralHeart.reduceF C Y m

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def sheaf (C : Coeff) (R : ℤ → D ⥤ AbSh Y) (A : Six.Perverse t)
    (h : ∀ i, adapted S ((R i).obj A.obj))
    (b : ∃ s : Finset ℤ, ∀ i ∉ s, IsZero ((R i).obj A.obj)) :
    Six.PerverseSheaf t C Y (levels C R) where
  A := A
  cohom i := completion C.l _ (construct S (h i) C.l)
  compare _ _ := Iso.refl _
  bounded := by
    obtain ⟨s, hs⟩ := b
    refine ⟨s, fun i hi m => ?_⟩
    have z := hs i hi
    exact z.of_iso (cokernelIsoOfEq (z.eq_of_src _ _) ≪≫ cokernelZeroIsoTarget)

end Heart
end Integral

end LFInfra.StratifiedSixFunctors
