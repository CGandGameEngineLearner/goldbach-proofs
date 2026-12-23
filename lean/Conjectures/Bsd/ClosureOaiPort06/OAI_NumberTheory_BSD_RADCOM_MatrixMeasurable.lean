import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.MetricSpace.Polish

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/MatrixMeasurable.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.MatrixMeasurable -/
section

open TopologicalSpace

instance Matrix.instPolishSpace {ι κ α : Type*} [Countable ι] [Countable κ] [TopologicalSpace α] [PolishSpace α] :
    PolishSpace (Matrix ι κ α) := inferInstanceAs (PolishSpace (ι → κ → α))
