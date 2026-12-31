import Conjectures.EdgePublic.TothConditionalHistoryPath.Base

namespace Path765
open RefreshPath Finset Filter
noncomputable section

def remp (a : ℝ) (x : Y) (i : ℕ) := max 0 (a-∑ j ∈ range i, x j)

lemma remp_step {a : ℝ} {x : Y} (hx : State x) (i : ℕ) :
    remp a x (i+1) = max 0 (remp a x i - x i) := by
  unfold remp
  rw [sum_range_succ]
  have := hx.2.1 i
  grind

lemma prob_sum {a : ℝ} {x : Y} (ha : 0 < a) (hx : State x) (n : ℕ) :
    ∑ i ∈ range n, prob a x i = (a - remp a x n)/a := by
  induction n with
  | zero => simp [remp,ha.le]
  | succ n ih =>
    rw [sum_range_succ, ih, remp_step hx]
    change _ + min (x n) (remp a x n)/a = _
    rw [← add_div]
    congr 1
    grind

lemma prob_state {a : ℝ} {x : Y} (ha : 0 < a) (ha' : a ≤ 1) (hx : State x) :
    State (prob a x) := by
  have hn : ∀ i, 0 ≤ prob a x i := fun i =>
    div_nonneg (le_min (hx.2.1 i) (le_max_left _ _)) ha.le
  refine ⟨?_,hn,(hasSum_iff_tendsto_nat_of_nonneg hn _).2 ?_⟩
  · intro i j hij
    exact div_le_div_of_nonneg_right
      (min_le_min (hx.1 hij) (max_le_max le_rfl (sub_le_sub_left
        (sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun t _ _ => hx.2.1 t)) _))) ha.le
  · simp_rw [prob_sum ha hx]
    have h : Tendsto (remp a x) atTop (nhds 0) := by
      have h' := (tendsto_const_nhds (x := (0:ℝ))).max
        ((tendsto_const_nhds (x := a)).sub hx.2.2.tendsto_sum_nat)
      rw [max_eq_left (sub_nonpos.mpr ha')] at h'
      exact h'
    simpa [ha.ne'] using ((tendsto_const_nhds (x := a)).sub h).div_const a

lemma kernel_mix {a : ℝ} {x : Y} (ha : 0 < a) (ha' : a ≤ 1) (hx : State x)
    (p : ℝ) {f : Y → ℝ} (hf : ∀ y, State y → |f y| ≤ 1) :
    Path765.kernel a p f x =
      (1-p) * f x + p * pairAvg (prob a x) (payoff f x) := by
  have hu := prob_state ha ha' hx
  have h := pair_sub (state_mem hu) (TothMixing.payoff_bound_state hf hx)
    (u := payoff f x) (v := fun _ _ => f x) (fun _ _ => hf x hx)
  rw [pair_const hu] at h
  have e : Path765.kernel a p f x = f x + p * pairAvg (prob a x)
      (fun i j => payoff f x i j - f x) := by
    simp only [Path765.kernel,pairAvg,avg,mul_assoc,tsum_mul_left]
  rw [e,h]
  ring

def ip (a p : ℝ) (F : List Y → ℝ) (n : ℕ) : List Y → Y → ℝ :=
  (fun (h : List Y → Y → ℝ) (w : List Y) z =>
    Path765.kernel a p (h (w ++ [z])) z)^[n] (fun w z => F (w ++ [z]))

lemma ip_step (a p : ℝ) (F : List Y → ℝ) (n : ℕ) (w : List Y) (x : Y) :
    ip a p F (n+1) w x = Path765.kernel a p (ip a p F n (w ++ [x])) x := by
  unfold ip
  rw [Function.iterate_succ_apply']

lemma ip_bound {a p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {F : List Y → ℝ} (hf : observable F) (n : ℕ) (w : List Y) (x : Y)
    (hx : State x) : |ip a p F n w x| ≤ 1 := by
  induction n generalizing x w with
  | zero => exact hf.1 _
  | succ n ih =>
    rw [ip_step]
    rcases ha.eq_or_lt with e|ha
    · subst a
      simpa [Path765.kernel,prob] using ih (w ++ [x]) x hx
    · rw [kernel_mix ha ha' hx p (ih _)]
      exact Usha411.prefixMix hp hp' (ih _ x hx) (pair_bound
        (state_mem (prob_state ha ha' hx)) (TothMixing.payoff_bound_state (ih _) hx))

lemma ideal_bound (η lam : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F) (n : ℕ) (x : ℕ → ℝ)
    (hx : RefreshPath.State x) : |ideal η lam F n x| ≤ 1 :=
  ip_bound hη hη' hl hl' hf n [] x hx

end
end Path765
