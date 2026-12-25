import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.CardCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.Subfield
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.Subfield2

noncomputable section
namespace ExplicitBounds.AtomDepTheory_2
open Arithmetic Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)

private theorem submoduleSubmoduleIff_10 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N} (x₀ : submoduleInProof_6 (IhCases ι V)) (l : List (submoduleInProof_6
        (IhCases ι V))) :
    q ∈ submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) ↔ q ∈ submoduleSubmodule_3 p dep N y x₀ ∧ ∀ w ∈ l, q ∈ submoduleSubmodule_3 p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ submoduleSubmodule_3 p dep N y a ⊓ submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [CardNatAbsCondition]

private theorem submoduleSubmoduleBound_2 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k) → DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℤ}
    (i : Fin s) :
    submoduleSubmodule_3 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y (DepZMODTheory.submoduleArithmetic κ n i) ≤
        submoduleSubmodule_3 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y (submoduleArithmetic κ n i) := by
  intro q hq
  unfold DepZMODTheory.submoduleArithmetic at hq
  unfold submoduleArithmetic
  rw [submoduleSubmoduleIff_10] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨castLESuccLeSucc g, by simp, rfl⟩)

theorem supLeSupRight_2 : CardMvPolynomialCondition_15 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p _ N
      y' hρ hy i B A DA h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := DepZMODTheory.supLeSupRight_2 h ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg
      z ρ u p N
      y' hρ hy i B A DA h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (submoduleSubmoduleBound_2 i) _ hA⟩

theorem supLeSupRight : CardMvPolynomialCondition_13 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p _ N
      y' hu hy i f gg E A DA h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := DepZMODTheory.supLeSupRight h ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u
      p N y'
      hu hy i f gg E A DA h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (submoduleSubmoduleBound_2 i) _ hA⟩

theorem explicitBounds_66 : CardMvPolynomialCondition_12 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p _ N
      y' hy i C A ElimCardValuationSubringCondition DA h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ :=
      DepZMODTheory.explicitBounds_66 h ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p N
          y' hy i C A ElimCardValuationSubringCondition DA
      h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, submoduleSubmoduleBound_2 i hA⟩

end ExplicitBounds.AtomDepTheory_2
