import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C15Sig

theorem Conjectures.Bsd.ClosureP19RotPushHaar : (∀ [Conjectures.Bsd.SeedC04.EvalTheory] {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {P : Conjectures.Bsd.SeedC04.GoodSet} {G : Conjectures.Bsd.SeedC07.QGroup} (R : Conjectures.Bsd.SeedC07.Rotation (W.evalBase P) G) (f : W.Strong V) [f.toMap.Here], R.Haar → (R.push f).Haar) := by
  intro _ W V _ _ P G R f _ hR
  have hwin : ∀ n : ℝ, (R.push f).window n = R.window n := by
    intro n
    unfold Conjectures.Bsd.SeedC07.Rotation.window Conjectures.Bsd.SeedC07.EvalBase.β
    have hθ_meas : ∀ {EB : Conjectures.Bsd.SeedC07.EvalBase}
        (R' : Conjectures.Bsd.SeedC07.Rotation EB G),
        Measurable (R'.θ n) := by
      intro EB R' s hs
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro p
      have hm : Measurable (fun ω : EB.Ω p => R'.θ n ⟨p, ω⟩) :=
        (Conjectures.Bsd.SeedC07.Z.equivProd (G := G)).symm.continuous.measurable.comp
          ((measurable_const (a := Conjectures.Bsd.SeedC07.logPrime p.val - n)).prodMk
            (R'.measurable p))
      exact hm hs
    rw [MeasureTheory.Measure.map_sum (hθ_meas (R.push f)).aemeasurable,
      MeasureTheory.Measure.map_sum (hθ_meas R).aemeasurable]
    congr 1
    funext p
    rw [MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_smul]
    · congr 1
      have hmk : ∀ (EB : Conjectures.Bsd.SeedC07.EvalBase) (q : EB.good),
          Measurable (Sigma.mk q : EB.Ω q → EB.Site) := fun _ q _ hs =>
        MeasurableSpace.measurableSet_iInf.mp hs q
      rw [MeasureTheory.Measure.map_map (hθ_meas (R.push f)) (hmk (V.evalBase P) p),
        MeasureTheory.Measure.map_map (hθ_meas R) (hmk (W.evalBase P) p)]
      have hcomp : (R.push f).θ n ∘ Sigma.mk p =
          (R.θ n ∘ Sigma.mk p) ∘ f.toMap.eval (some p.val) := by
        funext ω
        rfl
      have hm_R : Measurable (R.θ n ∘ Sigma.mk p) :=
        (hθ_meas R).comp (hmk (W.evalBase P) p)
      rw [hcomp, ← MeasureTheory.Measure.map_map hm_R (f.toMap.measurable_eval (some p.val)),
        f.toMap.map_eval]
    · exact (hθ_meas _).aemeasurable
    · exact (hθ_meas _).aemeasurable
  unfold Conjectures.Bsd.SeedC07.Rotation.Haar at hR ⊢
  rw [funext hwin]
  exact hR
