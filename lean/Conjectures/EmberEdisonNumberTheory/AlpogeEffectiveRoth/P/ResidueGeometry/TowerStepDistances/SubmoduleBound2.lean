import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.DistLeAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SymDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.AevalIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SubmoduleLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SubmoduleBound3

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction ENNRealIsDenseTheory
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.Arithmetic.ScaleRegime.submoduleBound_5 (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] (hAddLeArithmetic : 4 * c + 5 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (x x' : (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : MixedSampleSpace → ℤ) (Q : ℤ) (E' : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)),
    IsCenteredEquivariant x → IsCenteredEquivariant x' → Le x (entropyFiltration W) → Le x' (entropyFiltration W) → Loc X → Loc Y → MatrixPosCardBitsData s n C₀ (fun ω => X ω + Q * Y ω) →
    IsUniformLocal E' → Indep E' (fun ω => X ω + Q * Y ω) → eventProbability (fun ω => E' ω ≠ submoduleInProof_2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) ∧ eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 _ X ω ∨ E₂ ω ≠ submoduleInProof_2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimesCondition s E (fun ω => X ω + Q * Y ω) →
        dist (projFixedByStabilizer (fun ω => X ω + Q * Y ω) (x (isHomogeneousMemAlgebraMap E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.tiImpl c := by
  filter_upwards [Arithmetic.ScaleRegime.subIff_12 n h₀,
    Arithmetic.ScaleRegime.lamBound_11 (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_4 8 0 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ mulEqCard eInProof hi hSubmoduleDistinct_2
  clear hAddLeArithmetic
  obtain ⟨L₀, eInProof_2, hSubmoduleDistinct_3⟩ := mulEqCard.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := Arithmetic.ScaleRegime.submoduleLeDist (num p) hx hx' le eInProof_2 hSubmoduleDistinct_3 eInProof hi hSubmoduleDistinct_2
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (valueNonneg_23 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end ArithmeticProofFramework.ResidueGeometry
