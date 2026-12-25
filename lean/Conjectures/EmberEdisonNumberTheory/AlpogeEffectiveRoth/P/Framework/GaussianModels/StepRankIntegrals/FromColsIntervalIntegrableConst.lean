module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.BotLtStep

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.FromColsISupSumTheory
universe u

theorem tendstoGt_15 {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  have low : ∀ {f : ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → (b - a) * f b ≤ ∫ t in a..b, f t := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const hf.intervalIntegrable
      fun t ht => hf ht.2
  have high : ∀ {f : ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → ∫ t in a..b, f t ≤ (b - a) * f a := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab hf.intervalIntegrable intervalIntegrable_const
      fun t ht => hf ht.1
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hLe_2 : 0 < δ - 0 := sub_pos.2 hδ
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hc' hLe_2).trans_le (low hG hδ.le)))]
      with i hi using lt_of_mul_lt_mul_left (hi.trans_le (high (hg i) hδ.le)) hLe_2.le
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have hLe_2 : 0 < 0 - δ := sub_pos.2 hδ
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((high hG hδ.le).trans_lt (mul_lt_mul_of_pos_left hc' hLe_2)))]
      with i hi using lt_of_mul_lt_mul_left ((low (hg i) hδ.le).trans_lt hi) hLe_2.le

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def stepInProof_6 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (y i).step (b - β i))

omit [Fintype κ] in
theorem antitoneStep (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (stepInProof_6 v y β) :=
  fun _ _ h => powLePowLeftSuccLeSuccLe (monotoneInProof_11 v fun i => (y i).anti (sub_le_sub_right h _))

theorem continuousAtStep (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b - β i)) : ContinuousAt (stepInProof_6 v y β) b := by
  have bound : ∀ c c', c ≤ c' → stepInProof_6 v y β c - stepInProof_6 v y β c' ≤
      ∑ i, |val ((y i).step (c - β i)) - val ((y i).step (c' - β i))| := fun c c' hc =>
    (subLeSum_2 v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
      (Finset.sum_le_sum fun i _ => le_abs_self _)
  have lim := tendsto_finsetSum Finset.univ fun i _ => (((h i).tendsto.comp
    ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b - β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun c => ?_) lim)
  rw [Real.dist_eq]
  rcases le_total c b with hc | hc
  · rw [abs_of_nonneg (sub_nonneg.2 (antitoneStep v y β hc))]
    exact bound c b hc
  · rw [abs_of_nonpos (sub_nonpos.2 (antitoneStep v y β hc)), neg_sub]
    exact (bound b c hc).trans_eq (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _)

variable [DecidableEq ρ]

omit [Fintype ρ] [Fintype κ] in
theorem matrixFromCols_2 (v : Matrix ρ κ ℤ) : GaussianRealCondition (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) :=
  fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩

omit [Fintype κ] in
theorem stepEqCard_2 (hm : M.mass = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (φ b : ℝ) : stepInProof_6 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ : ℝ) else stepInProof_6 v (fun i => y (.inl i)) β b := by
  simp only [stepInProof_6, matrixEqInl_2, hy, Sum.elim_inl, Sum.elim_inr, L2Filtration.stepEqBot, sub_nonpos]
  split_ifs
  · rw [show columnSpan (1 : Matrix ρ ρ ℤ) (fun _ => ⊤) = ⊤ from topIdentityImp fun j => ⟨j, fun _ => Matrix.one_apply⟩,
      sup_top_eq, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hm, mul_one]
  · rw [show columnSpan (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from leBotIffSBound _, sup_bot_eq]

theorem stepEqCard (hm : M.mass = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (a b : ℝ) : ∫ t in a..b, stepInProof_6 v (fun i => y (.inl i)) β t = (b - a) * Fintype.card ρ -
      (jd (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        jd (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (not_le.1 hab).le]
    ring
  have int : ∀ φ : ℝ, Integrable (stepCard (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ)) := fun φ =>
    stepIdentity_12 hm (matrixFromCols_2 v) y _ ▸ L2Filtration.integrableGtStep_5 _
  have diff : ∀ t, stepCard (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) t -
      stepCard (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a) t =
      (Ioc a b).indicator (fun t => Fintype.card ρ - stepInProof_6 v (fun i => y (.inl i)) β t) t := fun t => by
    refine (sub_sub_sub_cancel_right _ _ _).trans ?_
    change stepInProof_6 _ _ _ t - stepInProof_6 _ _ _ t = _
    rw [stepEqCard_2 hm v hy, stepEqCard_2 hm v hy]
    rcases le_or_gt t a with h₁ | h₁
    · simp [h₁, h₁.trans hab, h₁.not_gt]
    · by_cases h₂ : t ≤ b <;> simp [h₁, h₁.not_ge, h₂]
  rw [jd, jd, ← integral_sub (int b) (int a)]
  simp only [diff]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub intervalIntegrable_const (antitoneStep _ _ _).intervalIntegrable]
  simp

end ArithmeticProofFramework.FromColsISupSumTheory
