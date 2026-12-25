module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.FlatProdSum

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace GridTensorNetworks
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem algPolynomialGt {ι : Type} [Fintype ι] [DecidableEq ι] (B : LamDenseIsDenseLamData g → ι → (weierstrassCurveSubmodule → Q) → ℚ) :
    algebraMapIdentity_15 (fun s => ∑ i, B s i) = ∑ i : LamDenseIsDenseLamData g → ι, algebraMapIdentity_15 fun s => B s (i s) :=
  AlgImpl.algPolynomialGt B
theorem sumBound_25 (B : LamDenseIsDenseLamData g → (weierstrassCurveSubmodule → Q) → ℚ) (x) : |(algebraMapIdentity_15 B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  AlgImpl.sumBound_25 B x
theorem polynomialBound_5 {P : Type} (F : TensorValuation P) (B : LamDenseIsDenseLamData g → (weierstrassCurveSubmodule → Q) → ℚ) (Φ : MeasureProdCondition g → P) :
    F.val (labelledTensor (algebraMapIdentity_15 B) (Φ ∘ lastInProof)) ≤ ∑ s, F.val (labelledTensor (B s) (Φ ∘ succCastSucc s)) :=
  AlgImpl.polynomialBound_5 F B Φ

variable (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ)

theorem powersetCardIdentity (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    expIntegral L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * sumMemSubmodule_2 L k τ M z :=
  AlgImpl.powersetCardIdentity L τ hμ z
theorem algEq (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : weierstrassCurveSubmodule → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : sumMemSubmodule_2 L k τ M z = sumMemSubmodule_2 L k τ M z' :=
  AlgImpl.algEq L τ M h

theorem powerSeriesExpand {e b : ℝ} (h : ArithmeticCondition L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (mvPolynomialMatrix g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * tensorPower j (evalIdentity_9 g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ comapBoundZeroLeOneLe g k j A A', (integralInProof (X := fun _ _ => Fin k → Q) (fun i => elimEqMatrix L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  AlgImpl.powerSeriesExpand h g k j A A' θ

theorem existsTopGt [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : mvPolynomialMatrix (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : mvPolynomialMatrix a → Fin n → Q,
      tensorPower n (evalIdentity_9 a Q) x = tensorPower j (evalIdentity_9 (a * h) (Fin k → Q)) fun e => r e (x (existsTop e)) :=
  AlgImpl.existsTopGt hn

end GridTensorNetworks

end ArithmeticProofFramework
