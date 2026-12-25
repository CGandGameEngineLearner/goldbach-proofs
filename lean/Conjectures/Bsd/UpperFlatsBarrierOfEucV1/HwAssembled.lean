import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.ArithGeometry
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPriceMask
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorDiagonal2
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorDiagonal3
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorDiagonal5
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorDiagonal6
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorDiagonal7
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorDiagonal8
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorDiagonalHostSimulate
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorDiagonalHostVerify
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorDiagonalPhaseBOutput
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorDiagonalSeparatorMeso
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorRobust
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorWireGeometry

/-!
Assembly of `ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws`
from the 19 already-merged `assemblyStep` theorems in `ShaAvInitP269ErhDedekindZeta`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/HeckeWeil/T/Exact/Laws.lean
-/

open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Tensor

theorem Conjectures.Bsd.UpperFlatsBarrierOfEucV1.hwAssembled :
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws := by
  have transfer := @Arith.TransferLaws.assemblyStep
  have geometry := @WireGeometry.PriceGeometry.assemblyStep
  have metric := @WireGeometry.MetricResults.assemblyStep
  have host := @Diagonal.Host.assemblyStep
  have patch := @Diagonal.CrossingImpliesPatch.assemblyStep
  have names := @Diagonal.HasNames.assemblyStep
  have panel := @Diagonal.HasPanelCert.assemblyStep names
  have lift := @Diagonal.HasOpenLift.assemblyStep
  have sparse := @Diagonal.SparseGenus.assemblyStep
  have sep := @Diagonal.HasSeparator.assemblyStep
  have compress := @Diagonal.PatchImpliesCompression.assemblyStep panel lift sparse sep
  have numeric := @Diagonal.Graded.Numeric.assemblyStep
  have meso := @Diagonal.HasMeso.assemblyStep numeric
  have phaseA := @Diagonal.CompressionImpliesPhaseA.assemblyStep sparse meso
  have phaseB := @Diagonal.Recut.assemblyStep
  have cross := @Diagonal.NoCrossing.assemblyStep host patch compress phaseA phaseB
  have obstruct := @Tropical.assemblyStepBlock geometry metric cross
  have robust := @RobustPrice.assemblyStep obstruct
  exact @ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates transfer robust geometry
