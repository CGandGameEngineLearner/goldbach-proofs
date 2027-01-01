import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology Finset

set_option maxHeartbeats 900000 in

theorem Conjectures.EdgePublic.TypeiiContactEntropySelection : (by
  classical
  exact (∀ (n : ℕ) (K : Set (Fin n → ℝ)) (w : Fin n → ℝ) (a : ℕ → Fin n → ℝ),
  w ∈ K → (∀ μ ∈ K, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = ∑ i, w i) →
  (∀ k i, 0 < a k i) →
  (∀ i, Filter.Tendsto (fun k => a k i) Filter.atTop (nhds (w i))) →
  (∀ μ ∈ K, Filter.Tendsto (fun k => ∑ i, (μ i - w i) * Real.log (a k i))
    Filter.atTop (nhds 0)) →
  ∀ μ ∈ K, (∀ i, 0 < μ i → 0 < w i) ∧
    (μ ≠ w → (∑ i, w i * Real.log (w i)) < ∑ i, μ i * Real.log (μ i)))) := by

  intro n K w a hw totals pos lim sel μ hμ
  obtain ⟨wm,_⟩ := totals w hw
  obtain ⟨pm,sm⟩ := totals μ hμ
  let f (i : Fin n) := (μ i - w i) * Real.log (w i)
  let t (i : Fin n) := if w i = 0 then μ i else 0
  have tt (i : Fin n) : 0 ≤ t i := by unfold t; split; exact pm i; exact le_rfl
  have cap (u : ℝ) : 0 ≤ (∑ i, f i) + (∑ i, t i)*u := by
    let g k (i : Fin n) := if w i = 0 then μ i*u else (μ i-w i)*Real.log (a k i)
    have hlim (i : Fin n) : Tendsto (fun k => g k i) atTop (𝓝 (f i+t i*u)) := by
      by_cases e : w i = 0
      · simp [g,f,t,e]
      simpa [g,f,t,e] using ((lim i).log e).const_mul (μ i-w i)
    have ev : ∀ᶠ k in atTop, ∀ i, w i = 0 → a k i < Real.exp u := by
      apply eventually_all.mpr
      intro i
      by_cases e : w i = 0
      · exact ((lim i).eventually_lt_const (by rw [e]; exact Real.exp_pos u)).mono (fun _ h _ => h)
      exact Eventually.of_forall (fun _ h => (e h).elim)
    rw [sum_mul,← sum_add_distrib]
    apply le_of_tendsto_of_tendsto (sel μ hμ) (tendsto_finsetSum _ (fun i _ => hlim i))
    filter_upwards [ev] with k hk
    apply sum_le_sum
    intro i _
    by_cases e : w i = 0
    · simp only [g,e,ite_true,sub_zero]
      exact mul_le_mul_of_nonneg_left ((Real.log_lt_iff_lt_exp (pos _ _)).mpr (hk i e)).le (pm i)
    simp [g,e]
  have ht : ∑ i, t i = 0 := by
    by_contra h
    have hu := cap ((-1 - ∑ i, f i)/(∑ i, t i))
    rw [mul_div_cancel₀ _ h] at hu
    linarith
  have supp (i : Fin n) (m : 0 < μ i) : 0 < w i := by
    apply lt_of_le_of_ne (wm i)
    intro e
    have x := (sum_eq_zero_iff_of_nonneg (fun j _ => tt j)).mp ht i (mem_univ _)
    exact m.ne' (by simpa [t,e.symm] using x)
  refine ⟨supp,?_⟩
  intro neq
  have strict (i) (h : μ i ≠ w i) :
      w i * Real.log (w i) + f i + (μ i - w i) < μ i * Real.log (μ i) := by
    rcases (pm i).eq_or_lt with e|e
    · have j : 0 < w i := lt_of_le_of_ne (wm i) (by rw [e]; exact h)
      simp [f,← e]
      linarith
    have j := supp i e
    have v := Real.log_lt_sub_one_of_pos (div_pos j e) (fun q => h ((div_eq_one_iff_eq e.ne').mp q).symm)
    rw [Real.log_div j.ne' e.ne'] at v
    have z := mul_lt_mul_of_pos_right v e
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ e.ne'] at z
    unfold f
    linarith
  have h : (∑ i, (w i * Real.log (w i) + f i + (μ i - w i))) < ∑ i, μ i * Real.log (μ i) := by
    apply sum_lt_sum
    · intro i _
      by_cases e : μ i = w i
      · simp [f,e]
      exact (strict i e).le
    obtain ⟨i,hi⟩ := Function.ne_iff.mp neq
    exact ⟨i,mem_univ _,strict _ hi⟩
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sm,sub_self,add_zero] at h
  linarith [cap 0]
