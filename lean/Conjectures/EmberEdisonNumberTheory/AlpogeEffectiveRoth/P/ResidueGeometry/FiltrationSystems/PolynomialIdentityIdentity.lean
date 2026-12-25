module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.LiftingModels.Submodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeDigits.PolynomialIdentityBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace PrimePowerFiltrationSystem

private theorem submoduleZMod_85 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => exact S.sh γ n j j' 0 hγ hj hj' h
  | succ i ih =>
    rw [pow_succ]
    rcases le_or_gt j (j' + i) with le | lt
    · exact (ih hj' le).mul p
    · have mid : j' + 1 ≤ n := by omega
      have step : IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ 1) (S.G γ n (j' + 1)) (S.G γ n j') :=
        S.sh γ n (j' + 1) j' 1 hγ mid hj' le_rfl
      rw [pow_one] at step
      exact TripleIndATheory.submoduleInProof_185 (S.eqvReflSubmoduleMatrix hγ hj) (S.eqvReflSubmoduleMatrix hγ mid) (S.eqvReflSubmoduleMatrix hγ hj').eqv (ih mid (by omega)) step

theorem submoduleZMod_25 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') := (S.submoduleZMod_85 hγ hj hj' h).mul χ

theorem polynomialIdentityIdentity_13 (hγ : IsWindowRangeWeight p γ) (hj : j + 1 ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    projFixedByStabilizer (lowDigits p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hMulLeAdd : j ≤ n := j.le_succ.trans hj
  have hL : IsUniformLocal (lowDigits p (j + 1) ∘ E) := hE.comp (polynomialIdentityZMod hj)
  have low : lowDigits p j ∘ lowDigits p (j + 1) ∘ E = lowDigits p j ∘ E := funext fun ω => polynomialIdentityIdentity_5 j.le_succ hj _
  have upper := TripleIndATheory.polynomialIdentityBound_2 (D := D) (fun _ => hγ.1) hL ((S.isCenteredEquivariant γ (j + 1) hγ).eqv.aevalEqU hL) (S.isAsymptotic_digitFiltration γ _ _ hγ hL)
  rw [low, ← (S.isAsymptotic_digitFiltration γ j _ hγ (hE.comp (polynomialIdentityZMod hMulLeAdd))).castGtNeSec.2.1] at upper
  have lower := (projIdentity (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 (S.G γ n (j + 1) E)).2.2.1 _ (S.submoduleMatrixPolynomialIdentity hγ hMulLeAdd hE)
  have sq := S.gram γ γ n _ _ E hγ hγ hMulLeAdd hMulLeAdd hE
  rw [min_self, matrixEqPow] at sq
  rw [S.gram γ γ n _ _ E hγ hγ hj hMulLeAdd hE, min_eq_right j.le_succ, ← sq] at lower
  exact IsDenseEqvTheory_2.xEqY upper lower

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
