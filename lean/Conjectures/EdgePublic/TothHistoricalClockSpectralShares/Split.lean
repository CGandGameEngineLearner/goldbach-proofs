import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SplitLaw

noncomputable section
namespace HC10
open MeasureTheory ProbabilityTheory Air495 SplitCount
open scoped ENNReal Classical

variable {A : Type} [MeasurableSpace A] {m : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] (D : ℝ) (q : A → Fin m)

private lemma rect_fixed (hD : 0 < D) (hq : Measurable q) (K : Fin m → ℕ)
    (B : Fin m → Set (List A)) (hB : ∀ i, MeasurableSet (B i))
    (hk : ∀ i, ∀ w ∈ B i, w.length = K i) :
    (law μ D).map (block q) (Set.pi Set.univ B) =
      Measure.pi (cells μ D q) (Set.pi Set.univ B) := by
  let _ := law_prob_all μ D
  have hr : rect q B = (block q) ⁻¹' Set.pi Set.univ B := by
    ext w
    simp [rect, Set.mem_pi]
  rw [Measure.map_apply (block_meas q hq) (MeasurableSet.univ_pi hB), ← hr]
  apply (measureReal_eq_measureReal_iff).mp
  rw [formula_all μ D q hD hq _ K B rfl hB hk]
  simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]

theorem split_law (hD : 0 < D) (hq : Measurable q) :
    (law μ D).map (block q) = Measure.pi (cells μ D q) := by
  symm
  apply Measure.pi_eq
  intro B hB
  let E (K : Fin m → ℕ) (j : Fin m) := B j ∩ {w | w.length = K j}
  let S (K : Fin m → ℕ) := Set.pi Set.univ (E K)
  have hE (K : Fin m → ℕ) (j : Fin m) : MeasurableSet (E K j) :=
    (hB j).inter (lawLengthM (measurableSet_singleton _))
  have hS (K : Fin m → ℕ) : MeasurableSet (S K) := MeasurableSet.univ_pi (hE K)
  have hd : Pairwise (fun K L => Disjoint (S K) (S L)) := by
    intro K L hne
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact hne (funext fun i =>
      (show (w i).length = K i from (hw i (Set.mem_univ i)).2).symm.trans
        (hw' i (Set.mem_univ i)).2)
  have hu : Set.pi Set.univ B = ⋃ K, S K := by
    apply Set.Subset.antisymm
    · intro w hw
      exact Set.mem_iUnion.mpr ⟨fun i => (w i).length, fun i hi => ⟨hw i hi, rfl⟩⟩
    · refine Set.iUnion_subset fun K w hw i hi => (hw i hi).1
  rw [← Measure.pi_pi (cells μ D q) B, hu, measure_iUnion hd hS, measure_iUnion hd hS]
  exact tsum_congr fun K => rect_fixed μ D q hD hq K (E K) (hE K) fun _ _ hw => hw.2

end HC10
end
