import Conjectures.EdgePublic.TothHiddenClockThreshold.InsBase

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open MeasureTheory Filter Topology Finset Usha409
open scoped Classical
noncomputable section

variable {d l : ℕ} {β : ℝ} {W : Type} [MeasurableSpace W]

lemma approx_event {ρ : Measure W} [IsProbabilityMeasure ρ] {Q : Set W}
    (hQ : MeasurableSet Q) {Y : W → ℝ} (hY : Measurable Y) (Z : ℕ → W → ℝ)
    (hZ : ∀ K, Measurable (Z K))
    (h : ∀ w ∈ Q, ∀ᶠ K in atTop, Z K w = Y w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K, ρ.real Q ≤ ρ.real {w | Y w = Z K w} + δ := by
  let A (K : ℕ) := Q ∩ {w | Y w = Z K w}
  have hm (K : ℕ) : MeasurableSet (A K) := hQ.inter (measurableSet_eq_fun hY (hZ K))
  have ht : Tendsto (fun K => ∫ w, (A K).indicator (1 : W → ℝ) w ∂ρ) atTop
      (𝓝 (∫ w, Q.indicator (1 : W → ℝ) w ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun K => (A K).indicator (1 : W → ℝ)) (f := Q.indicator (1 : W → ℝ))
      (fun _ => (1:ℝ)) (fun K => (measurable_one.indicator (hm K)).aestronglyMeasurable)
      (integrable_const _) (fun K => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · by_cases hw : w ∈ A K <;> simp [hw]
    · apply tendsto_const_nhds.congr'
      by_cases hw : w ∈ Q
      · filter_upwards [h w hw] with K he
        simp [A, hw, he]
      exact Eventually.of_forall fun K => by simp [A,hw]
  simp only [integral_indicator_one hQ,integral_indicator_one (hm _)] at ht
  obtain ⟨K,hK⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self _ hδ))).exists
  exact ⟨K, (sub_le_iff_le_add.mp hK.le).trans
    (add_le_add (measureReal_mono Set.inter_subset_right) le_rfl)⟩

def grid (β : ℝ) (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ)
    (B : E d l → Set ℝ) (K : ℕ) (w : W) (u : E d l) (i : Fin K) :=
  num N e t w u (slot β K i \ B u)

lemma grid_meas (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ)
    (hm : ∀ u A, MeasurableSet A → Measurable (fun w => num N e t w u A))
    (B : E d l → Set ℝ) (hB : ∀ u, MeasurableSet (B u)) (β : ℝ) (K : ℕ) :
    Measurable (grid β N e t B K) :=
  Measurable.of_eval fun u => Measurable.of_eval fun _ =>
    hm u _ (measurableSet_Ioc.diff (hB u))

lemma endp_meas (hd : 0 < d) (hβ : 0 < β) (N : W → ℕ) (e : W → ℕ → E d l)
    (t : W → ℕ → ℝ) (ht : Sorted β N t)
    (hm : ∀ u A, MeasurableSet A → Measurable (fun w => num N e t w u A))
    (g : Equiv.Perm (X d l) → ℝ) : Measurable (fun w => g (endp N e w)) := by
  let C (K : ℕ) (w : W) (u : E d l) (i : Fin K) := num N e t w u (slot β K i)
  have mc (K : ℕ) : Measurable (C K) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => hm _ _ measurableSet_Ioc
  refine measurable_eventual _ (fun K w => g (decode hd K (C K w)))
    (fun K => (measurable_of_countable (fun c => g (decode hd K c))).comp (mc K)) ?_
  exact fun w => (eventual_decode hd hβ (N w) (e w) (t w) (ht w)).mono
    fun _ h => congrArg g h

omit [MeasurableSpace W] in
lemma zero_cells (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ)
    {B : E d l → Set ℝ} {w : W} (hw : ∀ u, num N e t w u (B u) = 0)
    (u : E d l) (A : Set ℝ) :
    num N e t w u (A \ B u) = num N e t w u A := by
  unfold num
  have he := card_eq_zero.mp (hw u)
  congr 1
  ext k
  simp only [mem_filter, Set.mem_sdiff]
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.1,h.2.1,h.2.2,fun hb => ?_⟩⟩
  exact notMem_empty k (he ▸ mem_filter.mpr ⟨h.1,h.2.1,hb⟩)

lemma rank_cube (σ : Equiv.Perm (X d l)) (i : ℕ) :
    ranks d l σ i ∈ Set.Icc (0:ℝ) 1 := by
  unfold ranks
  refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (V_pos _ _))).mpr ?_⟩
  exact_mod_cast (show ((range (V d l + 1)).filter (fun j => (i:ℝ) < above d l σ j)).sup id
    ≤ V d l from Finset.sup_le fun a ha => Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1))

lemma grid_choice (hd : 0 < d) (hβ : 0 < β) (ρ : Measure W) [IsProbabilityMeasure ρ]
    (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ) (ht : Sorted β N t)
    (hm : ∀ u A, MeasurableSet A → Measurable (fun w => num N e t w u A))
    (hl : countLaw β ρ (num N e t))
    (B : E d l → Set ℝ) (hB : ∀ u, MeasurableSet (B u) ∧ B u ⊆ Set.Ioc 0 β)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K, Real.exp (-(∑ u, (volume (B u)).toReal)) ≤
      ρ.real {w | ranks d l (endp N e w) 0 =
        ranks d l (decode hd K (grid β N e t B K w)) 0} + δ := by
  let Q := {w | ∀ u, num N e t w u (B u) = 0}
  have hQ : MeasurableSet Q := by
    simp only [Q,Set.ofPred_forall]
    exact MeasurableSet.iInter fun u => measurableSet_eq_fun (hm _ _ (hB u).1) measurable_const
  have hprob : ρ.real Q = Real.exp (-(∑ u, (volume (B u)).toReal)) := by
    have h0 := clockAtom hl id B (fun _ => 0) hB (fun i j hij h => (hij h).elim)
    simpa [Q,poisMass,measureReal_def, ← Real.exp_sum, ← sum_neg_distrib] using h0
  rw [← hprob]
  refine approx_event hQ (endp_meas hd hβ N e t ht hm (fun σ => ranks d l σ 0))
    (fun K w => ranks d l (decode hd K (grid β N e t B K w)) 0)
    (fun K => (measurable_of_countable (fun c => ranks d l (decode hd K c) 0)).comp
      (grid_meas N e t hm B (fun u => (hB u).1) β K)) ?_ hδ
  intro w hw
  filter_upwards [eventual_decode hd hβ (N w) (e w) (t w) (ht w)] with K hK
  have he : grid β N e t B K w = (fun u i => num N e t w u (slot β K i)) :=
    funext fun u => funext fun i => zero_cells N e t hw u _
  rw [he]
  exact congrArg (fun σ => ranks d l σ 0) hK

end
end Hide801
