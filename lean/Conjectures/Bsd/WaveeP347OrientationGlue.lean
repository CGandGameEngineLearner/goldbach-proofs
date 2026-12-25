import Mathlib
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.LowerWaveEV1

theorem Conjectures.Bsd.WaveeP347OrientationGlue :
    (Conjectures.Bsd.LowerWaveEV1.GlueOrientationFromAlignAndSynthesis) := by
  intro _ _
  constructor
  intro _ T _ C _ _ _ _ _ _ _ _ _ _ h
  exact OrientationSynthesisTheory.tests T C (OrientationAlignTheory.anchors T C h)
