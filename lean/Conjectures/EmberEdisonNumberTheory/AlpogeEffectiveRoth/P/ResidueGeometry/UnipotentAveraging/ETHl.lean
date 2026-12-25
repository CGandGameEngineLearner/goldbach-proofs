import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.MatrixDerivationCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SumLeData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.KLtPow2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.IncLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SubmoduleBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.Arithmetic2

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.ScaleRegime
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

section CoeffCondition
variable [K : subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

theorem monotoneLift {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff_2,
    (Arithmetic.ScaleRegime.erImpl s) a ≤ (Arithmetic.ScaleRegime.erImpl s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneStrictBound, lamBound_2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem SubIffFamCondition_3.mono {j a a' c c' : ℕ} (h : SubIffFamCondition_3 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    SubIffFamCondition_3 d n C₀ j a' c' := by
  filter_upwards [h, monotoneLift ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem SubIffFamCondition_4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFamCondition_4 d n C₀ C₁ j a c) (hc : c ≤ c') :
    SubIffFamCondition_4 d n C₀ C₁ j a c' := by
  filter_upwards [h, monotoneLift (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

variable [Bd (n : ℝ)] [Bd (C₀ : ℝ)] [Bd C]

end CoeffCondition

open Classical in
def resLog {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SubmoduleZModCondition_2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MixedSampleSpace → ℤ), C * t ≤ z → z ≤ C₁ * J → MeasureUniformOnCondition J z L →
        ∃ (y : A.M.F) (supportLeLog : Finset ℕ), A.IsFiniteStepGenerated y ∧ y.firstMoment = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * windowMass (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (supportLeLog.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ supportLeLog → ∀ (E : MixedSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset MixedAlphabetIndex), IsUniformLocal E →
            SamplePartition.IsSupportedOn (Setoid.ker E) I → SamplePartition.IsSupportedOn (Setoid.ker L) I →
            sizeInProof_3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

end Arithmetic.ScaleRegime
