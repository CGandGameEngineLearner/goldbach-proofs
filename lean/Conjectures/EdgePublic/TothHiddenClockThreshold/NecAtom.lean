import Mathlib

namespace Hide801
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section

variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}

lemma graph_null {Z : Type} [MeasurableSpace Z] (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (κ : Measure Z) [SigmaFinite κ] (g : Z → ℝ) (hg : Measurable g) :
    (μ.prod κ) {p | p.1 = g p.2} = 0 := by
  have hS : MeasurableSet {p : ℝ × Z | p.1 = g p.2} := measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  rw [Measure.prod_apply_symm hS]
  have he (z : Z) : (fun x : ℝ => (x,z)) ⁻¹' {p : ℝ × Z | p.1 = g p.2} = {g z} := rfl
  simp [he]

lemma last_graph (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {U : Θ → ℕ → ℝ} (hU : Measurable U)
    (hl : ∀ n, ν.map (fun θ (i : Fin n) => U θ i.val) = Measure.pi (fun _ => μ))
    (n : ℕ) (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) :
    ν {θ | U θ n = g (fun i => U θ i.val)} = 0 := by
  have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)
  have hnull := graph_null μ (Measure.pi (fun _ : Fin n => μ)) g hg
  have hu : Measurable (fun θ (i : Fin (n+1)) => U θ i.val) :=
    measurable_pi_iff.mpr (fun i => (measurable_pi_apply i.val).comp hU)
  have hms : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 = g p.2} :=
    measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  rw [← hsplit.map_eq, Measure.map_apply hsplit.measurable hms, ← hl (n+1),
      Measure.map_apply hu (hsplit.measurable hms)] at hnull
  change ν {θ | U θ (Fin.last n).val = g (fun i => U θ ((Fin.last n).succAbove i).val)} = 0 at hnull
  simpa only [Fin.succAbove_last, Fin.val_last, Fin.val_castSucc] using hnull

lemma no_atom_max {U P : Θ → ℕ → ℝ} (hU : Measurable U)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hl : ∀ n, ν.map (fun θ (i : Fin n) => U θ i.val) = Measure.pi (fun _ => μ))
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {η : ℝ} (hη : 0 < η) (z : ℝ) :
    ν {θ | η*P θ 0 = z} = 0 := by
  let g (n : ℕ) (x : Fin n → ℝ) := z / (η * ∏ i, (1-x i))
  have hm (n : ℕ) : Measurable (g n) := by unfold g; fun_prop
  have h := measure_iUnion_null (fun n => last_graph μ hU hl n (g n) (hm n))
  apply measure_mono_null _ h
  intro θ hθ
  obtain ⟨e,he⟩ := (hp θ).2
  refine Set.mem_iUnion.mpr ⟨e 0, ?_⟩
  change U θ (e 0) = z / (η * ∏ i : Fin (e 0), (1-U θ i.val))
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 - U θ i) (e 0)]
  have hz : 0 < ∏ i ∈ range (e 0), (1-U θ i) :=
    prod_pos (fun i _ => sub_pos.mpr (hu θ i).2)
  rw [eq_div_iff (mul_pos hη hz).ne']
  change η*P θ 0 = z at hθ
  rw [he] at hθ
  linarith

variable [IsProbabilityMeasure ν]

lemma tiny_test {X : Θ → ℝ} (hX : Measurable X) (hatom : ∀ z, ν {θ | X θ = z} = 0)
    {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, f t ∈ Set.Icc (0:ℝ) 1) ∧ f z = 1 ∧
      (∫ θ, f (X θ) ∂ν) ≤ δ := by
  let F (n : ℕ) (t : ℝ) := (1 / (1+|t-z|))^n
  have hc (n) : Continuous (F n) := by
    unfold F
    fun_prop (disch := intro x; positivity)
  have hu (n) (t) : F n t ∈ Set.Icc (0:ℝ) 1 := by
    unfold F
    exact ⟨by positivity, pow_le_one₀ (by positivity)
      ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right (abs_nonneg _)))⟩
  have hlim : Tendsto (fun n => ∫ θ, F n (X θ) ∂ν) atTop (𝓝 (∫ _ : Θ, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n θ => F n (X θ)) (f := fun _ => 0)
      (fun _ => (1:ℝ)) (fun n => ((hc n).measurable.comp hX).aestronglyMeasurable)
      (integrable_const 1) (fun n => ae_of_all _ fun θ => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (hu n _).1]
      exact (hu n _).2
    · have hn : ∀ᵐ θ ∂ν, X θ ≠ z := by simpa [ae_iff] using hatom z
      filter_upwards [hn] with θ hθ
      apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (abs_sub_pos.mpr hθ))
  rw [integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  exact ⟨F n, hc n, hu n, by simp [F], hn.le⟩

lemma tests {X : Θ → ℝ} (hX : Measurable X) (hatom : ∀ z, ν {θ | X θ = z} = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset ℝ) (f : ℝ → ℝ → ℝ), (∀ z, Continuous (f z)) ∧
      (∀ z t, f z t ∈ Set.Icc (0:ℝ) 1) ∧ (∀ z, (∫ θ, f z (X θ) ∂ν) ≤ δ) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ z ∈ s, 1/2 < f z t := by
  choose f hf hu hz hi using tiny_test hX hatom hδ
  have hcov : Set.Icc (0:ℝ) 1 ⊆ ⋃ z, {t | 1/2 < f z t} := fun t _ =>
    Set.mem_iUnion.mpr ⟨t,show 1/2 < f t t by rw [hz]; norm_num⟩
  obtain ⟨s,h⟩ := isCompact_Icc.elim_finite_subcover _ (fun z => isOpen_lt continuous_const (hf z)) hcov
  refine ⟨s,f,hf,hu,hi,fun t ht => ?_⟩
  simpa using h ht

end
end Hide801
