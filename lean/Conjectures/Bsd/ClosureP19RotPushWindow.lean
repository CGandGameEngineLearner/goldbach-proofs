import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C15Sig

theorem Conjectures.Bsd.ClosureP19RotPushWindow : (∀ [Conjectures.Bsd.SeedC04.EvalTheory] {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {P : Conjectures.Bsd.SeedC04.GoodSet} {G : Conjectures.Bsd.SeedC07.QGroup} (R : Conjectures.Bsd.SeedC07.Rotation (W.evalBase P) G) (f : W.Strong V) [f.toMap.Here], (R.push f).window = R.window) := by
  intro inst W V hw hv P G R f hf
  funext n
  have mt {B : Conjectures.Bsd.SeedC07.EvalBase}
      (S : Conjectures.Bsd.SeedC07.Rotation B G) : Measurable (S.θ n) := by
    intro s hs
    rw [MeasurableSpace.measurableSet_iInf]
    intro p
    exact ((Conjectures.Bsd.SeedC07.Z.equivProd (G := G)).symm.continuous.measurable.comp
      ((measurable_const (a := Conjectures.Bsd.SeedC07.logPrime p.val - n)).prodMk
        (S.measurable p))) hs
  have mk {B : Conjectures.Bsd.SeedC07.EvalBase} (p : B.good) :
      Measurable (Sigma.mk p : B.Ω p → B.Site) := by
    intro s hs
    exact (MeasurableSpace.measurableSet_iInf.mp hs) p
  unfold Conjectures.Bsd.SeedC07.Rotation.window Conjectures.Bsd.SeedC07.EvalBase.β
  rw [MeasureTheory.Measure.map_sum (mt (R.push f)).aemeasurable,
    MeasureTheory.Measure.map_sum (mt R).aemeasurable]
  congr 1
  funext p
  rw [MeasureTheory.Measure.map_smul _ (mt (R.push f)).aemeasurable,
    MeasureTheory.Measure.map_smul _ (mt R).aemeasurable,
    MeasureTheory.Measure.map_map (mt (R.push f)) (mk (B := V.evalBase P) p),
    MeasureTheory.Measure.map_map (mt R) (mk (B := W.evalBase P) p)]
  congr 1
  have h := MeasureTheory.Measure.map_map
    ((mt R).comp (mk (B := W.evalBase P) p)) (f.toMap.measurable_eval (some p.val))
    (μ := (V.place (some p.val)).law)
  rw [f.toMap.map_eval] at h
  exact h.symm
