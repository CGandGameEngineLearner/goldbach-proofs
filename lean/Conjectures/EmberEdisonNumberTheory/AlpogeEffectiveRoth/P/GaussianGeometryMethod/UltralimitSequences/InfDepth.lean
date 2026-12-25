module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.CleanHw

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

def elimInProof_7 {n : ℕ} (o : Fin n) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if j = o then t else 0

def infInProof {n : ℕ} (o : Fin n) (i : ℕ) (j : Fin n) : ℝ≥0 := if j = o then i else if j < o then 1 else 0

def elimInProof_19 {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 := elimInProof_7 (o p.1) (t p.1) p.2

namespace UltrafilterFilterAtTopUniformOnData
variable (R : UltrafilterFilterAtTopUniformOnData)

def MatrixDerivationCondition (Y : submoduleProjectiveVarieties) : Prop := ∀ ε > 0, R.BelowInProof Y fun i => Real.exp (ε * R.J i)

end UltrafilterFilterAtTopUniformOnData

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)

def elimInProof_26 (o : Fin R.n) (t : ℝ≥0) (Z : submoduleProjectiveVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => elimInProof_7 o t p.2

def UltrafilterTendstoAtTopRepData : Prop := ∀ (u u' : ℕ → ℕ) (ξ finiteIndexInProof : ℝ≥0) (x z : W.X), (valuationSubringInProof.inf u).SubringLamCondition R → (valuationSubringInProof.inf u').SubringLamCondition R →
  ξ * (valuationSubringInProof.inf u).depth R = finiteIndexInProof * (valuationSubringInProof.inf u').depth R →
  (valuationSubringInProof.inf u).depth R * W.limUnderAtTop _ x (W.ν (.inf u) (ξ • z)) = (valuationSubringInProof.inf u').depth R * W.limUnderAtTop _ x (W.ν (.inf u') (finiteIndexInProof • z))

def Top (𝔭 : valuationSubringInProof) (w : W.X) : Prop := ∀ x, W.limUnderAtTop 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def SubmoduleMatrixCondition_3 (𝔭 : valuationSubringInProof) (w Θ : W.X) : Prop := ∀ x, W.limUnderAtTop 𝔭 x (W.ν 𝔭 w) + matrixInProof x Θ ≤ W.limUnderAtTop 𝔭 x (W.ν 𝔭 (w ⊞ Θ))

end ConeActMulActionDepthData
end ArithmeticProofFramework.Ultralimits
