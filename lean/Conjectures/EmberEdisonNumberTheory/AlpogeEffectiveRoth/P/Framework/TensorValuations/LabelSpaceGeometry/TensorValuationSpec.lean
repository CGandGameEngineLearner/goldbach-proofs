module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.CommIcc

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    valuationSubringInProof.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.valueNonneg_17 y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.expInProof_40 y (F.g y + 1), F.g y + 1, id,
    F.expInProof_38 y (by linarith) h0, h0, ?_⟩
  ext u v
  rw [id, id, F.expIdentity_50 y h0, mul_div_cancel₀ _ h0.ne']

theorem distBound_5 {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 :=
  CatIsMaxOnIffTheory.MatrixMvPolynomialMatrixZeroLocus.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr ⟨h₁, h₂⟩ 3

theorem distBound_4 (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  have := valuationSubringInProof.powBoundInProof_300 (F.spec ![a, b, c, e]) 0 1 2 3
  rw [F.orCommEq b c, F.orCommEq e a]
  exact this

end TensorValuation

end ArithmeticProofFramework
