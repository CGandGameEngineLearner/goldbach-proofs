import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.Shift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps

open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3

namespace PrimeNeZeroCondition_48
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ}

theorem polynomialIdentity_2 (h : IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ IsCenteredEquivariant (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := LiftingModel.Lift.box (O := O) h hG hG' (O.liftInProof_2 h hG)
  exact ⟨(O.liftInProof_2 h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.isCenteredEquivariant,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end PrimeNeZeroCondition_48

theorem submoduleHj : PrimeNeZeroCondition_48 := by
  intro p _ _ submoduleInProof_29 n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, eqvRefl, flat⟩ := PrimeNeZeroCondition_48.polynomialIdentity_2 h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (addIdentity_22 j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨xLePow_3 hj' le, ?_, ?_⟩
  · exact eqvTop (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' eqvRefl
  · exact xLePow_3 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end Arithmetic.E.WidthExponentTheory
