import Mathlib
import Conjectures.Bsd.ClosureUpperWaveBV1

theorem Conjectures.Bsd.UpperWbMScanTail : (Conjectures.Bsd.UpperWaveBV1.WaveBMScanTail) := by
  intro ι J _ S Y u hvar
  have : MeasureTheory.IsProbabilityMeasure S.P := S.prob
  have h1 : S.P.real (Conjectures.Bsd.HwCoreMega.M.scan Y u) ≤
      ∑ i : J, S.P.real (Conjectures.Bsd.HwCoreMega.M.spike (Y i) u) := by
    simpa [Conjectures.Bsd.HwCoreMega.M.scan] using
      (MeasureTheory.measureReal_biUnion_finset_le (μ := S.P) (Finset.univ : Finset J)
        (fun i : J => Conjectures.Bsd.HwCoreMega.M.spike (Y i) u))
  refine h1.trans_eq ?_
  calc
    ∑ i : J, S.P.real (Conjectures.Bsd.HwCoreMega.M.spike (Y i) u)
        = ∑ _i : J, (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici u) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hlaw : S.P.map (Y i).eval = ProbabilityTheory.gaussianReal 0 1 := by
            simpa [hvar i] using (S.law (Y i)).isGauss
          have hpre : Conjectures.Bsd.HwCoreMega.M.spike (Y i) u = (Y i).eval ⁻¹' Set.Ici u := rfl
          rw [hpre, MeasureTheory.measureReal_def,
            ← MeasureTheory.Measure.map_apply (Y i).measurable measurableSet_Ici, hlaw,
            ← MeasureTheory.measureReal_def]
    _ = (Fintype.card J : ℝ) * (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici u) := by
          simp
