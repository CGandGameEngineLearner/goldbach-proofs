import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvTorusV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw
import Conjectures.Bsd.ShaAvCoarseApproximation.M01BgBridge
import Conjectures.Bsd.ShaAvMxP281M1PathAdm
import Conjectures.Bsd.ShaAvMxV2P383Eval
import Conjectures.Bsd.ShaAvMxV2P383Word
import Conjectures.Bsd.ShaAvMxV2P383WordLocal
import Conjectures.Bsd.ShaAvMxV2P383GridRi
import Conjectures.Bsd.ShaAvMxV2P383Ri
import Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc
import Conjectures.Bsd.ShaAvMxP281M7RealizeCosts
import Conjectures.Bsd.ShaAvMxP281GlueMxTheory
import Conjectures.Bsd.ShaAvArenaV2MxTheory.M05RawBridge

theorem Conjectures.Bsd.ShaAvArenaV2MxTheory :
    (Conjectures.Bsd.ShaAvArenaV2.BlockMxTheory) := by
  obtain ⟨hNNData, hNNTheory⟩ :=
    Conjectures.Bsd.ShaAvCoarseApproximation.BgBridge.exists_nnTheory_p257
  let _ : Conjectures.Bsd.ShaAvApproxBaseV1.NNData := hNNData
  have _ : Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory := hNNTheory
  have hMetric : Conjectures.Bsd.ShaAvCoarseV1.SAV.MetricKit :=
    Conjectures.Bsd.ShaAvCoarseShiftLaw.MetricBuild.metricKit_uncond
  have hShift : Conjectures.Bsd.ShaAvCoarseV1.SAV.ShiftLaw :=
    Conjectures.Bsd.ShaAvCoarseShiftLaw
  have _ : Conjectures.Bsd.ShaAvCoarseV1.SAV.TorusKit :=
    Conjectures.Bsd.ShaAvTorusV1.torusKit_uncond
  have hSmooth : Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit :=
    Conjectures.Bsd.ShaAvCoarseApproximation.BgBridge.smoothKit_p257
  have hDisc : Conjectures.Bsd.ShaAvApproxBaseV1.DiscKit :=
    Conjectures.Bsd.ShaAvCoarseApproximation.BgBridge.discKit_p257
  have hPath : Conjectures.Bsd.ShaAvMxBaseV1.PathKit :=
    Conjectures.Bsd.ShaAvMxP281M1PathAdm.2
  have hEval : Conjectures.Bsd.ShaAvMxBaseV1.EvalKit :=
    Conjectures.Bsd.ShaAvMxV2P383Eval
  have _ : Conjectures.Bsd.ShaAvMxBaseV1.WordKit :=
    Conjectures.Bsd.ShaAvMxV2P383Word
  have _ : Conjectures.Bsd.ShaAvMxBaseV1.WordLocalKit :=
    Conjectures.Bsd.ShaAvMxV2P383WordLocal
  have _ : Conjectures.Bsd.ShaAvMxBaseV1.GridRIKit :=
    Conjectures.Bsd.ShaAvMxV2P383GridRi
  have hRI : Conjectures.Bsd.ShaAvMxBaseV1.RIKit :=
    Conjectures.Bsd.ShaAvMxV2P383Ri
  have hTransfers :
      ∀ [Conjectures.Bsd.ShaAvCoarseV1.SAV.ArchTorusKit],
        Conjectures.Bsd.ShaAvMxBaseV1.WalkKit ∧
        Conjectures.Bsd.ShaAvMxBaseV1.BridgeKit ∧
        Conjectures.Bsd.ShaAvMxBaseV1.LocalizationKit ∧
        ∀ (X : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV) [X.Algebraic] [X.Standard]
          [NeZero (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)]
          (F : Conjectures.Bsd.ShaAvCoarseV1.Amb) [NumberField F],
          X.Defined F →
          ∀ᶠ A in Conjectures.Bsd.ShaAvMxBaseV1.large X, F ≤ A.K →
            @Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Theory A.u A.K A.num A.gal A.arena := by
    intro hArch
    obtain ⟨hWalk, hBridge, hLoc⟩ := @Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc
      hNNData hNNTheory hMetric hShift hArch hPath hSmooth hDisc hEval
    have hReal := @Conjectures.Bsd.ShaAvMxP281M7RealizeCosts
      hNNData hNNTheory hArch hPath hWalk hBridge hLoc hRI
    exact ⟨hWalk, hBridge, hLoc, hReal⟩
  exact @Conjectures.Bsd.ShaAvMxP281GlueMxTheory
    hMetric hNNData hNNTheory hPath hRI
    Conjectures.Bsd.ShaAvArenaV2MxTheory.RawBridge.buildMatrixKitV_uncond
    hTransfers
