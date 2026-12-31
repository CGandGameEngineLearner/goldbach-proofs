import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.AdicSystem


noncomputable section
namespace LFInfra.StratifiedSixFunctors.LAdicTower

open LAdic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

/-! A genuine unbounded constant system with cyclic reductions. -/

variable {X : Scheme.{0}} {p : ℕ}

section Reduction
open Preadditive

set_option maxHeartbeats 1200000 in
def modMap (p : ℕ) (F : AbSh X) (m : ℕ) :
    reduce p X (m+1) F ⟶ reduce p X m F :=
  cokernel.desc _ (cokernel.π _) (by
    rw [pow_succ p (m+1), mul_comm, mul_smul, nsmul_comp, cokernel.condition, smul_zero])

set_option maxHeartbeats 1200000 in
/-- Reduction twice is reduction to the smaller exponent, even with torsion. -/
def iterated (p : ℕ) (F : AbSh X) (m : ℕ) :
    reduce p X m (reduce p X (m+1) F) ≅ reduce p X m F := by
  let a := p^(m+1) • 𝟙 F
  let b := p^(m+1+1) • 𝟙 F
  let c := p^(m+1) • 𝟙 (cokernel b)
  have h : cokernel.π b ≫ modMap p F m = cokernel.π a := cokernel.π_desc _ _ _
  have hc : cokernel.π b ≫ c = a ≫ cokernel.π b := by
    simp only [a, c, comp_nsmul, nsmul_comp, Category.comp_id, Category.id_comp]
  have h₁ : c ≫ modMap p F m = 0 := by
    rw [← cancel_epi (cokernel.π b), ← Category.assoc, hc, Category.assoc, h,
      cokernel.condition, comp_zero]
  have h₂ : a ≫ cokernel.π b ≫ cokernel.π c = 0 := by
    rw [← Category.assoc, ← hc, Category.assoc, cokernel.condition, comp_zero]
  refine ⟨cokernel.desc c _ h₁, cokernel.desc a _ h₂, ?_, ?_⟩
  · rw [← cancel_epi (cokernel.π c), ← Category.assoc, cokernel.π_desc,
      ← cancel_epi (cokernel.π b), ← Category.assoc, h, cokernel.π_desc, Category.comp_id]
  · rw [← cancel_epi (cokernel.π a), ← Category.assoc, cokernel.π_desc,
      Category.assoc, cokernel.π_desc, h, Category.comp_id]

set_option maxHeartbeats 1200000 in
def completion (p : ℕ) (F : AbSh X) (h : ∀ m, constructible X (reduce p X m F)) :
    AdicSystem p X where
  F := fun m => reduce p X m F
  constr := h
  killed m := sectionKilled X (by
    rw [← cancel_epi (cokernel.π (p^(m+1) • 𝟙 F)), comp_nsmul, Category.comp_id,
      comp_zero]
    simpa only [nsmul_comp, Category.id_comp] using cokernel.condition (p^(m+1) • 𝟙 F))
  iso := iterated p F

set_option maxHeartbeats 1200000 in
theorem completion_trans (F : AbSh X) (h : ∀ m, constructible X (reduce p X m F)) (m : ℕ) :
    (completion p F h).trans m = modMap p F m := cokernel.π_desc _ _ _

set_option maxHeartbeats 1200000 in
abbrev integers (X : Scheme.{0}) :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)

set_option maxHeartbeats 1200000 in
def cyclic (a : ℕ) :
    cokernel (a • 𝟙 (AddCommGrpCat.of ℤ)) ≅ AddCommGrpCat.of (ZMod a) := by
  let f := a • 𝟙 (AddCommGrpCat.of ℤ)
  have e : f.hom.range = AddSubgroup.zmultiples (a : ℤ) := by
    ext x
    change (∃ z : ℤ, a • z = x) ↔ _
    rw [AddSubgroup.mem_zmultiples_iff]
    simp only [nsmul_eq_mul, zsmul_eq_mul, Int.cast_id, mul_comm (a : ℤ)]
  exact AddCommGrpCat.cokernelIsoQuotient f ≪≫
    AddEquiv.toAddCommGrpIso ((QuotientAddGroup.quotientAddEquivOfEq e).trans
      (Int.quotientZMultiplesNatEquivZMod a))

set_option maxHeartbeats 1200000 in
def constantIso (p : ℕ) (X : Scheme.{0}) (m : ℕ) :
    reduce p X m (integers X) ≅ residue (p^(m+1)) X := by
  let L := constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}
  letI : PreservesColimitsOfSize.{0,0} L :=
    (constantSheafAdj _ _ terminalIsTerminal).leftAdjoint_preservesColimits
  let f := p^(m+1) • 𝟙 (AddCommGrpCat.of ℤ)
  have e : p^(m+1) • 𝟙 (integers X) = L.map f := by
    rw [show f = p^(m+1) • 𝟙 (AddCommGrpCat.of ℤ) from rfl, L.map_nsmul, L.map_id]
  exact cokernelIsoOfEq e ≪≫ (PreservesCokernel.iso L f).symm ≪≫ L.mapIso (cyclic _)

set_option maxHeartbeats 1200000 in
def constant (p : ℕ) [Fact p.Prime] (X : Scheme.{0}) : AdicSystem p X :=
  completion p (integers X) fun m => Or.inl
    ⟨AddCommGrpCat.of (ZMod (p^(m+1))), inferInstanceAs (Finite (ZMod (p^(m+1)))),
      ⟨constantIso p X m⟩⟩

end Reduction

end LFInfra.StratifiedSixFunctors.LAdicTower
