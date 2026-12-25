import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.TightDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.MulPosIffOfPosLeft

open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (CardSubMembershipCondition SubringGenEvalCanData IdealIndRenameBindData distLeAdd PrimeDepDepData fIff aevalEqZero_3 aevalIdentity_3 forAllDataGtPair volumeIdentity atTopInProof_4
  depSurj subalgebraMvPolynomial_2)

structure DepPrimeNeZeroDepData : Prop where
  depInProof_25 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
    {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)} (d : CardSubMembershipCondition ζ κ (fIff dep) E) {σ : ℝ} {s : UltrafilterTendstoAtTopRepData}
    {P : IdealIndRenameBindData}, Nonempty (FamElimInrDepNilData dep) → P.A = s.A * σ →
      (UltrafilterTendstoAtTopRepData.M dep s (V := ι → ZMod (p ^ n))).eval (prodGt_2 ζ E σ) = d.aMemIntermediateField.M P
  depInProof_24 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
    {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)} (d : CardSubMembershipCondition ζ κ (fIff dep) E) {σ : ℝ} {s : UltrafilterTendstoAtTopRepData}
    {P : IdealIndRenameBindData}, Nonempty (FamElimInrDepNilData dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
      (UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → ZMod (p ^ n))).eval (prodGt_2 ζ E σ) = d.aMemIntermediateField.idealMvPowerSeries P
  depIdentity_7 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
    {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)} (d : CardSubMembershipCondition ζ κ (fIff dep) E) {σ : ℝ} {s : UltrafilterTendstoAtTopRepData}
    {P : IdealIndRenameBindData}, Nonempty (FamElimInrDepNilData dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (UltrafilterTendstoAtTopRepData.S dep s (.t z T θ)).eval (prodGt_2 ζ E σ) =
        d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y (fun β => ((z β.1.1).val : ℤ)) (aevalIdentity_3 (aevalEqZero_3 dep T)) 0
          ((aevalEqZero_3 dep T).card * P.A - θ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P
  valAlgebraMap : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
    {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)} (d : CardSubMembershipCondition ζ κ (fIff dep) E) {σ : ℝ} {s : UltrafilterTendstoAtTopRepData}
    {P : IdealIndRenameBindData}, Nonempty (FamElimInrDepNilData dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (UltrafilterTendstoAtTopRepData.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (prodGt_2 ζ E σ) =
        d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P
  depIdentity_15 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      PrimePowerModules.WittCoordinatePolynomials.submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p)
          (PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y) w θ =
        PrimePowerModules.WittCoordinatePolynomials.submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p)
          (PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p (ResidueGeometry.PrimeFieldClosure p)
            fun l => ((y l : ZMod (p ^ n)).val : ℤ)) w θ

end Arithmetic.G
