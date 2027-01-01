import Mathlib

open MeasureTheory

theorem Conjectures.EdgePublic.TypeiiTreeTailSum : (by
  classical
  exact (∀ (k : ℕ) (d : Fin k → ℝ) (H g M : ℝ → ℝ) (E : ℝ),
  (∀ i, 0 ≤ d i) → Continuous H → (∀ t, 0 ≤ g t) →
  MeasureTheory.IntegrableOn g (Set.Ioi 0) →
  MeasureTheory.IntegrableOn (fun t => g t * M t) (Set.Ioi 0) →
  (∀ t : ℝ, 0 < t →
    (((Finset.univ : Finset (Fin k)).filter (fun i => d i < 2 * H t)).card : ℝ) ≤ M t) →
  2*Real.pi*(∫ t in Set.Ioi (0:ℝ), g t*M t) ≤ E →
  2*Real.pi*(∑ i, ∫ t in {t : ℝ | 0 < t ∧ d i < 2 * H t}, g t) ≤ E ∧
  ∀ D : ℝ, 0 ≤ D →
    2*Real.pi*(((Finset.univ : Finset (Fin k)).filter (fun i => d i ≤ D)).card : ℝ)*
      (∫ t in {t : ℝ | 0 < t ∧ D < 2 * H t}, g t) ≤ E)) := by
  classical
  intro k d H g M E hd hH hg hig hiM hcount hE
  let A : Fin k → Set ℝ := fun i => {t | d i < 2 * H t}
  have hA (i : Fin k) : MeasurableSet (A i) :=
    (isOpen_lt continuous_const (continuous_const.mul hH)).measurableSet
  let f : Fin k → ℝ → ℝ := fun i => (A i).indicator g
  have hif (i : Fin k) : IntegrableOn (f i) (Set.Ioi 0) := hig.indicator (hA i)
  have hsum (t : ℝ) : (∑ i, f i t) =
      (((Finset.univ : Finset (Fin k)).filter (fun i => d i < 2 * H t)).card : ℝ) * g t := by
    simp only [f, A, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter]
    simp
  have heq : (∑ i, ∫ t in {t : ℝ | 0 < t ∧ d i < 2 * H t}, g t) =
      ∫ t in Set.Ioi (0 : ℝ), ∑ i, f i t := by
    rw [integral_finsetSum Finset.univ (fun i _ => hif i)]
    apply Finset.sum_congr rfl
    intro i _
    symm
    exact setIntegral_indicator (hA i)
  have hle : (∑ i, ∫ t in {t : ℝ | 0 < t ∧ d i < 2 * H t}, g t) ≤
      ∫ t in Set.Ioi (0 : ℝ), g t * M t := by
    rw [heq]
    apply setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hif i)) hiM measurableSet_Ioi
    intro t ht
    rw [hsum, mul_comm (g t)]
    exact mul_le_mul_of_nonneg_right (hcount t ht) (hg t)
  have henergy : 2 * Real.pi *
      (∑ i, ∫ t in {t : ℝ | 0 < t ∧ d i < 2 * H t}, g t) ≤ E :=
    (mul_le_mul_of_nonneg_left hle (by positivity)).trans hE
  refine ⟨henergy, ?_⟩
  intro D hD
  let J := (Finset.univ : Finset (Fin k)).filter (fun i => d i ≤ D)
  let v := ∫ t in {t : ℝ | 0 < t ∧ D < 2 * H t}, g t
  have hpoint (i : Fin k) : (if i ∈ J then v else 0) ≤
      ∫ t in {t : ℝ | 0 < t ∧ d i < 2 * H t}, g t := by
    split_ifs with hi
    · have higi : IntegrableOn g {t : ℝ | 0 < t ∧ d i < 2 * H t} :=
        hig.mono_set (fun t ht => ht.1)
      apply setIntegral_mono_set higi
        (Filter.Eventually.of_forall hg)
      apply Filter.Eventually.of_forall
      intro t ht
      exact ⟨ht.1, lt_of_le_of_lt (Finset.mem_filter.mp hi).2 ht.2⟩
    · exact integral_nonneg hg
  have hv : (J.card : ℝ) * v ≤
      ∑ i, ∫ t in {t : ℝ | 0 < t ∧ d i < 2 * H t}, g t := by
    calc
      (J.card : ℝ) * v = ∑ i : Fin k, if i ∈ J then v else 0 := by
        rw [← Finset.sum_filter]
        simp [J]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hpoint i)
  change 2 * Real.pi * (J.card : ℝ) * v ≤ E
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans henergy
