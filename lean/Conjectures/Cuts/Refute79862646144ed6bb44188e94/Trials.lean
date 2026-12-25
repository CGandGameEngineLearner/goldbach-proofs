import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Amplifying the success probability of independent excursion pairs

The retained excursions may be coupled to initial segments of independent
sequences. Success of trial `i` refers to the full sequence, even on samples
where fewer than `i + 1` pairs are retained. We use only a shortage bound
and independence among trials. No independence of shortage and success is
required. The transfer from a successful retained pair to the target event
is an explicit hypothesis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace Peres.Trials

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite bound separates the two possible reasons for failure. -/
theorem failure_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (success : ℕ → Set Ω) (available : Ω → ℕ) (common : Set Ω) {c : ℝ}
    (hi : iIndepSet success μ)
    (hm : ∀ i, MeasurableSet (success i))
    (hp : ∀ i, c ≤ μ.real (success i))
    (hsub : ∀ i ω, i < available ω → ω ∈ success i → ω ∈ common)
    (N : ℕ) :
    μ.real commonᶜ ≤ μ.real {ω | available ω < N} + (1 - c) ^ N := by
  let miss := ⋂ i ∈ Finset.range N, (success i)ᶜ
  have hinc : commonᶜ ⊆ {ω | available ω < N} ∪ miss := by
    intro ω hω
    by_cases h : available ω < N
    · exact Or.inl h
    refine Or.inr (Set.mem_iInter₂.mpr fun i hi' hω' => hω (hsub i ω ?_ hω'))
    exact (Finset.mem_range.mp hi').trans_le (le_of_not_gt h)
  refine (measureReal_mono hinc).trans ((measureReal_union_le _ _).trans
    (add_le_add (le_refl _) ?_))
  have hprod : μ miss = ∏ i ∈ Finset.range N, μ (success i)ᶜ := by
    apply (iIndepSet_iff _ _).mp hi (Finset.range N) (f := fun i => (success i)ᶜ)
    intro i _
    exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl
  calc
    μ.real miss = ∏ i ∈ Finset.range N, μ.real (success i)ᶜ := by
      simp only [measureReal_def, hprod, ENNReal.toReal_prod]
    _ ≤ ∏ _i ∈ Finset.range N, (1 - c) := by
      refine Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) ?_
      intro i _
      rw [probReal_compl_eq_one_sub (hm i)]
      exact sub_le_sub_left (hp i) _
    _ = _ := by simp

/-- High probability of a common pattern as the available count diverges
in probability. The underlying law can vary with the intensity parameter. -/
theorem amplify (ν : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (ν k)]
    (success : ℕ → ℕ → Set Ω) (available : ℕ → Ω → ℕ) (common : ℕ → Set Ω)
    {c : ℝ} (hc : 0 < c)
    (hshort : ∀ N : ℕ, Tendsto (fun k => (ν k).real {ω | available k ω < N}) atTop (𝓝 0))
    (hi : ∀ k, iIndepSet (success k) (ν k))
    (hm : ∀ k i, MeasurableSet (success k i))
    (hp : ∀ k i, c ≤ (ν k).real (success k i))
    (hsub : ∀ k i ω, i < available k ω → ω ∈ success k i → ω ∈ common k) :
    Tendsto (fun k => (ν k).real (common k)ᶜ) atTop (𝓝 0) := by
  have hc' : c ≤ 1 := (hp 0 0).trans measureReal_le_one
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hc') (sub_lt_self 1 hc)
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := (hpow.eventually_lt_const (half_pos hε)).exists
  filter_upwards [(hshort N).eventually_lt_const (half_pos hε)] with k hk
  exact (failure_le (ν k) (success k) (available k) (common k) (hi k)
    (hm k) (hp k) (hsub k) N).trans_lt ((add_lt_add hk hN).trans_eq (add_halves ε))


/-- For every fixed count, its mass under a Poisson distribution vanishes
as the mean goes to infinity. -/
theorem poisson_singleton {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun k => (r k : ℝ)) atTop atTop) (n : ℕ) :
    Tendsto (fun k => (poissonMeasure (r k)).real {n}) atTop (𝓝 0) := by
  simpa only [Function.comp_def, poissonMeasure_real_singleton, zero_div,
    mul_comm (Real.exp _) _] using
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hr).div_const (n.factorial : ℝ)

/-- A diverging Poisson mean makes a fixed shortage negligible. -/
theorem poisson_shortage (ν : ℕ → Measure Ω)
    (count : ℕ → Ω → ℕ) {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun k => (r k : ℝ)) atTop atTop)
    (hl : ∀ k, HasLaw (count k) (poissonMeasure (r k)) (ν k)) (N : ℕ) :
    Tendsto (fun k => (ν k).real {ω | count k ω < N}) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => ∑ n ∈ Finset.range N, (poissonMeasure (r k)).real {n})
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (a := fun _ => (0 : ℝ)) (Finset.range N) fun n _ =>
        poisson_singleton hr n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) ?_
  intro k
  dsimp only
  rw [(hl k).measureReal_eq (p := fun n => n < N) (Set.to_countable _).measurableSet]
  have he : {n : ℕ | n < N} = ⋃ n ∈ Finset.range N, ({n} : Set ℕ) := by
    ext i
    simp
  rw [he]
  exact measureReal_biUnion_finset_le _ _

/-- The number of pairs is the smaller of the two counts. This step requires
no independence of the counts. -/
theorem poisson_pair_shortage (ν : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (ν k)]
    (left right : ℕ → Ω → ℕ) {r s : ℕ → ℝ≥0}
    (hr : Tendsto (fun k => (r k : ℝ)) atTop atTop)
    (hs : Tendsto (fun k => (s k : ℝ)) atTop atTop)
    (hl : ∀ k, HasLaw (left k) (poissonMeasure (r k)) (ν k))
    (hu : ∀ k, HasLaw (right k) (poissonMeasure (s k)) (ν k)) (N : ℕ) :
    Tendsto (fun k => (ν k).real {ω | min (left k ω) (right k ω) < N}) atTop (𝓝 0) := by
  have ht := (poisson_shortage ν left hr hl N).add (poisson_shortage ν right hs hu N)
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) ?_
  intro k
  dsimp only
  have he : {ω | min (left k ω) (right k ω) < N} =
      {ω | left k ω < N} ∪ {ω | right k ω < N} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, min_lt_iff]
  rw [he]
  exact measureReal_union_le _ _

end Peres.Trials
end
