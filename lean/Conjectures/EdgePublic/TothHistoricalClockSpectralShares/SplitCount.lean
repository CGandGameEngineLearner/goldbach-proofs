import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SplitBase

noncomputable section
namespace HC10.SplitCount
open MeasureTheory ProbabilityTheory Air495
open scoped ENNReal Classical

variable {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]

def chunk (n : ℕ) (s : Set (List A)) : ℝ :=
  (Measure.pi (fun _ : Fin n => μ)).real {v | List.ofFn v ∈ s}

omit [IsProbabilityMeasure μ] in
lemma layer (D : ℝ) (hD : 0 ≤ D) {s : Set (List A)} (hs : MeasurableSet s)
    {n : ℕ} (hn : ∀ w ∈ s, w.length = n) :
    (law μ D).real s = (Real.exp (-D) * D ^ n / (n.factorial : ℝ)) * chunk μ n s := by
  have hzero : ∀ k : ℕ, k ≠ n → iid μ k s = 0 := by
    intro k hk
    rw [iid, Measure.map_apply ofFnM hs]
    have he : (List.ofFn : (Fin k → A) → List A) ⁻¹' s = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun v hv => hk ?_
      simpa only [List.length_ofFn] using hn (List.ofFn v) hv
    rw [he, measure_empty]
  rw [lawSum, measureReal_def, Measure.sum_apply _ hs, tsum_eq_single n]
  · rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      poissonMeasure_real_singleton, Real.coe_toNNReal _ hD,
      iid, Measure.map_apply ofFnM hs]
    rfl
  · intro k hk
    rw [smul_apply, hzero k hk, smul_zero]

lemma layer_zero (D : ℝ) (hD : 0 ≤ D) {s : Set (List A)} (hs : MeasurableSet s)
    (hn : ∀ w ∈ s, w.length = 0) :
    (law μ D).real s = if [] ∈ s then Real.exp (-D) else 0 := by
  rw [layer μ D hD hs hn]
  by_cases h : [] ∈ s <;> simp [chunk, h]

def tailEvent (s : Set (List A)) (a : A) : Set (List A) := {w | a :: w ∈ s}

lemma tail_meas {s : Set (List A)} (hs : MeasurableSet s) (a : A) :
    MeasurableSet (tailEvent s a) :=
  (consMeas.comp (measurable_const (a := a) |>.prodMk measurable_id)) hs

lemma tail_int (ν : Measure (List A)) [IsProbabilityMeasure ν] {s : Set (List A)}
    (hs : MeasurableSet s) :
    Integrable (fun a => ν.real (tailEvent s a)) μ := by
  have hm : Measurable fun a => ν.real (tailEvent s a) :=
    (measurable_measure_prodMk_left (ν := ν) (consMeas hs)).ennreal_toReal
  exact Integrable.of_bound hm.aestronglyMeasurable 1 <| ae_of_all _ fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

lemma chunk_succ (n : ℕ) {s : Set (List A)} (hs : MeasurableSet s) :
    chunk μ (n+1) s = ∫ x, chunk μ n (tailEvent s x) ∂μ := by
  let f : A × (Fin n → A) → List A := fun p => p.1 :: List.ofFn p.2
  have hm : Measurable f := consMeas.comp (measurable_fst.prodMk (ofFnM.comp measurable_snd))
  let T := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0
  have hp : MeasurePreserving T
      (Measure.pi (fun _ : Fin (n+1) => μ)) (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    measurePreserving_piFinSuccAbove (α := fun _ => A) (fun _ => μ) 0
  have hpre : {v : Fin (n+1) → A | List.ofFn v ∈ s} = T ⁻¹' (f ⁻¹' s) := by
    ext v
    change List.ofFn v ∈ s ↔ v 0 :: List.ofFn (fun i => v (Fin.succAbove 0 i)) ∈ s
    simp only [Fin.succAbove_zero, List.ofFn_succ]
  rw [chunk, hpre, ← map_measureReal_apply hp.measurable (hm hs), hp.map_eq,
    measureReal_def, Measure.prod_apply (hm hs), ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_left (hm hs)).aemeasurable
  · exact ae_of_all _ fun _ => measure_lt_top _ _

lemma poisson_tail (D : ℝ) (hD : 0 ≤ D) {s : Set (List A)} (hs : MeasurableSet s)
    {n : ℕ} (hn : ∀ w ∈ s, w.length = n) :
    (n : ℝ) * (law μ D).real s = D * ∫ a, (law μ D).real (tailEvent s a) ∂μ := by
  cases n with
  | zero =>
    have he (a : A) : tailEvent s a = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      exact Nat.succ_ne_zero _ (hn (a::w) hw)
    simp [he]
  | succ n =>
    have he (a : A) := layer μ D hD (tail_meas hs a) (n := n)
      (fun w hw => Nat.succ.inj (hn (a :: w) hw))
    rw [layer μ D hD hs hn, chunk_succ μ n hs]
    simp_rw [he]
    rw [integral_const_mul, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp

end HC10.SplitCount
end
