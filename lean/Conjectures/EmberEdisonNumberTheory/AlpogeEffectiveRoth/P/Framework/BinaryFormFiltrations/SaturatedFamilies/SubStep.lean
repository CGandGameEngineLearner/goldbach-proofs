module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.FixSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.CeilLow

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

structure TopIntSmulSubData (M : FiniteMassSubmoduleSystem.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  topInProof : L2Filtration.IsOpposite z z'
  int : IsIntegerStepWithin z R
namespace TopIntSmulSubData
variable (c : TopIntSmulSubData M)
theorem isIntegralIff : IsIntegerStepWithin c.z' c.R := LeISupIdemTheory.ceilIntCastAnti c.topInProof c.int
theorem valueEqZero_12 (n : ℕ) : L2Filtration.IsOpposite ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.topInProof.smul n
def smul (n : ℕ) : TopIntSmulSubData M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.valueEqZero_12 n, c.int.smul n⟩
def subInProof_27 (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ piSubspace fun _ => c.z.step m) ⊔ piSubspace fun _ => c.z.step (m + 1)) ⊓ piSubspace fun _ => c.z'.step (-m)
private theorem topInt_2 : LeISupIdemTheory.SubalgebraEndTopIntIdemData c.z c.z' c.R (LeISupIdemTheory.existsIdemEvalDistinct c.topInProof c.int).choose :=
  (LeISupIdemTheory.existsIdemEvalDistinct c.topInProof c.int).choose_spec
theorem monotoneInProof_13 (ι : Type) [Fintype ι] : Monotone (c.subInProof_27 ι) := LeISupIdemTheory.monotoneSub
theorem topIntMatrixEq (ι : Type) [Fintype ι] (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (c.subInProof_27 ι S) = FiniteMassSubmoduleSystem.rank S := c.topInt_2.intLeRflEq S
theorem topIdentity_13 (ι : Type) [Fintype ι] : c.subInProof_27 ι ⊤ = ⊤ := c.topInt_2.topEqFinrankIdentity
theorem botIdentity_8 (ι : Type) [Fintype ι] : c.subInProof_27 ι ⊥ = ⊥ := c.topInt_2.subEqBot_9
theorem topIntMatrixLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.subInProof_27 ι A).map t ≤ c.subInProof_27 κ (A.map t) := c.topInt_2.fixLe t A
theorem comapSubmoduleBound_9 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.subInProof_27 ι (B.comap t) ≤ (c.subInProof_27 κ B).comap t := c.topInt_2.comapSubmoduleBound_6 t B
theorem directSumSubmodulesIdentity_14 {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.subInProof_27 (ι ⊕ κ) (A.directSum B) = (c.subInProof_27 ι A).directSum (c.subInProof_27 κ B) := c.topInt_2.directSumSubmodulesIdentity_4 A B
def valueNonnegPolynomialLe : FiniteMassSubmoduleSystem.LaxHom M M where
  app ι _ := ⟨c.subInProof_27 ι, c.monotoneInProof_13 ι⟩
  rank_app ι _ := c.topIntMatrixEq ι
  app_top ι _ := c.topIdentity_13 ι
  map_le := c.topIntMatrixLe
  le_comap := c.comapSubmoduleBound_9
  app_directSum := c.directSumSubmodulesIdentity_14
theorem topIntSub (S : M.Sub Unit) : L2Filtration.PairingsCancelAt c.z c.z' (c.subInProof_27 Unit S) := c.topInt_2.iffSub_3 S
theorem sIdentity_8 {S : M.Sub Unit} (h : L2Filtration.PairingsCancelAt c.z c.z' S) : c.subInProof_27 Unit S = S := c.topInt_2.sIdentity_35 h
theorem lawEq (x : M.F) : conePairing (c.valueNonnegPolynomialLe.mapFiltration x) c.z = conePairing x c.z := by
  have law : L2Filtration.jointRankMeasure (c.valueNonnegPolynomialLe.mapFiltration x) c.z = L2Filtration.jointRankMeasure x c.z := L2Filtration.measureIdentity _ _ fun a b =>
    (L2Filtration.jointRankMeasure_Ici_prod_Ici x c.z a b).trans (c.topInt_2.stepUIdentity (x.step a) b).symm
  rw [L2Filtration.lowIdentity, L2Filtration.lowIdentity, law]
end TopIntSmulSubData

theorem TopIntSmulSubData.iccIff (c : TopIntSmulSubData M) : ∃ π : ℤ → M.toSubmoduleSystem.subalgebraEnd, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, SubmoduleSystem.Sub.subInProof_3 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, SubmoduleSystem.Sub.subInProof_3 (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, SubmoduleSystem.Sub.subInProof_3 (π i) ⊤) ∧
    ∀ S : M.Sub Unit, L2Filtration.PairingsCancelAt c.z c.z' S ↔ ∀ m, S.subInProof_3 (π m) ≤ S :=
  have h := c.topInt_2
  ⟨LeISupIdemTheory.oneLeValuation _, h.mulIdentity_187, fun _ _ => h.mulEqZero_12, h.iccEqOne, h.topEqStep_2, h.stepEqSub_3, h.stepEqSub_2,
    h.sEqStep_2⟩
theorem stepIdentity_85 {n n' : M.F} (h : L2Filtration.IsOpposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : TopIntSmulSubData M, c.R = R ∧ c.z = roundedTruncation R ((δ⁻¹ • n).shift θ) ∧
      (∀ S, L2Filtration.PairingsCancelAt n n' S → L2Filtration.PairingsCancelAt c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have pos : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ.bot_lt
  have eq := LeISupIdemTheory.monotoneRBoundEqZIdentity (θ := θ) (R := R) pos n
  exact ⟨⟨_, _, R, h.comp _ (LeISupIdemTheory.monotoneRBound pos) (LeISupIdemTheory.negLeNegMonotoneGt pos), eq ▸ rangeStepIdentity R _⟩, rfl, eq,
    fun _ => h.shiftConst _ (LeISupIdemTheory.monotoneRBound pos) (LeISupIdemTheory.negLeNegMonotoneGt pos), fun _ => LeISupIdemTheory.stepCut pos n'⟩
theorem cellIff {n n' : M.F} (h : L2Filtration.IsOpposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : TopIntSmulSubData M, c.R = R ∧ c.z = roundedTruncation R ((δ⁻¹ • n).shift θ) ∧
      ∀ S, L2Filtration.PairingsCancelAt n n' S → L2Filtration.PairingsCancelAt c.z c.z' S :=
  (stepIdentity_85 h hδ θ R).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
end BinaryForms
namespace ResidueGeometry
export BinaryForms (TopIntSmulSubData)
end ResidueGeometry
end ArithmeticProofFramework
