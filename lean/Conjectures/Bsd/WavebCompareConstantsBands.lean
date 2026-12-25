import Mathlib
import Conjectures.Bsd.ClosureLowerAccelV1

theorem Conjectures.Bsd.WavebCompareConstantsBands : (Conjectures.Bsd.LowerAccelV1.WaveBSplit.CompareConstantsBands) := by
  simp only [Conjectures.Bsd.LowerAccelV1.WaveBSplit.CompareConstantsBands,
    Conjectures.Bsd.LowerAccelV1.WaveBSplit.cmpPack,
    Conjectures.Bsd.LowerAccelV1.WaveBSplit.cmpSigma,
    Conjectures.Bsd.LowerAccelV1.WaveBSplit.cmpDelta,
    Conjectures.Bsd.LowerAccelV1.WaveBSplit.cmpTau,
    Conjectures.Bsd.LowerAccelV1.WaveBSplit.cmpTol]
  norm_num
