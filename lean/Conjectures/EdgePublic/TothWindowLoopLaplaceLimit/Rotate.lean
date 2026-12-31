import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Base
import Conjectures.EdgePublic.TothPoissonTableOfLoops.FactorialTV

noncomputable section
namespace Loop8

open TothPTL

variable {d : ℕ}

def score (F : ℕ → Paths d → ℝ) (k : ℕ) (p : Paths d) : ℝ :=
  (∑ j ∈ Finset.range k, F k (fun q =>
    let v := min (k : ℚ) (max 0 q) + j
    p (v - (⌊v/(k : ℚ)⌋₊ : ℚ)*k))) / (k : ℝ)

def label (F : ℕ → Paths d → ℝ) (β : ℝ) (a : ℕ × (ℚ → Lat d)) : ℝ :=
  score F a.1 (fun q i => (a.2 q i : ℝ) / Real.sqrt β)

theorem score_meas (F : ℕ → Paths d → ℝ) (k : ℕ) (hF : Measurable (F k)) :
    Measurable (score F k) := by
  unfold score
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
  exact hF.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

theorem label_meas (F : ℕ → Paths d → ℝ) (hF : ∀ k, Measurable (F k)) (β : ℝ) :
    Measurable (label F β) := by
  refine measurable_from_prod_countable_right fun k => ?_
  exact (score_meas F k (hF k)).comp
    (show Measurable (fun p : ℚ → Lat d => fun q i => (p q i : ℝ)/Real.sqrt β) by fun_prop)

theorem score_mem (F : ℕ → Paths d → ℝ) (k : ℕ)
    (hF : ∀ p, F k p ∈ Set.Icc (0 : ℝ) 1) (p : Paths d) :
    score F k p ∈ Set.Icc (0 : ℝ) 1 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [score]
  unfold score
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hF _).1) (by positivity),
    (div_le_one (by positivity : (0 : ℝ) < k)).mpr ?_⟩
  refine (Finset.sum_le_sum (s := Finset.range k) (g := fun _ => (1 : ℝ))
    (fun i _ => (hF _).2)).trans ?_
  simp

private def wrap (k : ℕ) (x : ℚ) := x - (⌊x / (k : ℚ)⌋₊ : ℚ) * k

private def rot (k i : ℕ) (q : ℚ) := wrap k (min (k : ℚ) (max 0 q) + i)

private theorem wrap_bounds (k : ℕ) (hk : 0 < k) (x : ℚ) (hx : 0 ≤ x) :
    0 ≤ wrap k x ∧ wrap k x < k := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hlo := (le_div_iff₀ hk').mp (Nat.floor_le (div_nonneg hx hk'.le))
  have hhi := (div_lt_iff₀ hk').mp (Nat.lt_floor_add_one (x / k))
  unfold wrap
  exact ⟨sub_nonneg.mpr hlo, by linarith⟩

private theorem rot_clip (k i : ℕ) (hk : 0 < k) (q : ℚ) :
    min (k : ℚ) (max 0 (rot k i q)) = rot k i q := by
  have h : 0 ≤ min (k : ℚ) (max 0 q) + i :=
    by exact add_nonneg (le_min (by positivity) (le_max_left _ _)) (by positivity)
  obtain ⟨h₁,h₂⟩ := wrap_bounds k hk _ h
  exact (congrArg (min (k : ℚ)) (max_eq_right h₁)).trans (min_eq_right h₂.le)

private theorem wrap_period (k : ℕ) (hk : 0 < k) (x : ℚ) (hx : 0 ≤ x) (i : ℕ) :
    wrap k (x + (i : ℚ) * k) = wrap k x := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  unfold wrap
  rw [add_div, mul_div_cancel_right₀ _ hk'.ne', Nat.floor_add_natCast (div_nonneg hx hk'.le)]
  push_cast
  ring

private theorem rot_add (k i j : ℕ) (hk : 0 < k) (q : ℚ) :
    rot k j (rot k i q) = rot k (i+j) q := by
  let x := min (k : ℚ) (max 0 q) + i
  have hx : 0 ≤ x :=
    by exact add_nonneg (le_min (by positivity) (le_max_left _ _)) (by positivity)
  have hr : 0 ≤ rot k i q := (wrap_bounds k hk x hx).1
  change wrap k (min (k : ℚ) (max 0 (rot k i q)) + j) = _
  rw [rot_clip k i hk, ← wrap_period k hk _ (add_nonneg hr (Nat.cast_nonneg j)) ⌊x / k⌋₊]
  congr 1
  unfold rot wrap x
  push_cast
  ring

private theorem rot_period (k i : ℕ) (hk : 0 < k) (q : ℚ) :
    rot k (i+k) q = rot k i q := by
  let x := min (k : ℚ) (max 0 q) + i
  have hx : 0 ≤ x :=
    by exact add_nonneg (le_min (by positivity) (le_max_left _ _)) (by positivity)
  simpa only [rot, Nat.cast_add, Nat.cast_one, one_mul, x, add_assoc] using
    wrap_period k hk x hx 1

private theorem range_periodic (k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, f (i+k) = f i) (j : ℕ) :
    (∑ i ∈ Finset.range k, f (i+j)) = ∑ i ∈ Finset.range k, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Finset.sum_range_succ' (fun i => f (i+j)) k
    rw [Finset.sum_range_succ, Nat.zero_add, Nat.add_comm k j, hf] at h
    simp only [show ∀ i, i+1+j = i+(j+1) from fun i => by omega] at h
    exact (add_right_cancel h).symm.trans ih

theorem score_clip (F : ℕ → Paths d → ℝ) (k : ℕ) (p : Paths d) :
    score F k (fun q => p (min (k : ℚ) (max 0 q))) = score F k p := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [score]
  unfold score
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg (F k) ?_
  exact funext fun q => congrArg p (rot_clip k i hk q)

theorem label_shift (F : ℕ → Paths d → ℝ) (β : ℝ) (a : ℕ × (ℚ → Lat d)) (j : ℕ)
    (ha : 0 < a.1) : label F β (shiftA a j) = label F β a := by
  let p := fun q i => (a.2 q i : ℝ) / Real.sqrt β
  let f := fun i => F a.1 (fun q => p (rot a.1 i q))
  have hf (i) : f (i + a.1) = f i :=
    congrArg (F a.1) (funext fun q => congrArg p (rot_period a.1 i ha q))
  change (∑ i ∈ Finset.range a.1, F a.1 (fun q => p (rot a.1 j (rot a.1 i q)))) /
      (a.1 : ℝ) = (∑ i ∈ Finset.range a.1, f i) / (a.1 : ℝ)
  simp_rw [rot_add a.1 _ j ha]
  exact congrArg (fun x : ℝ => x / a.1) (range_periodic a.1 f hf j)

end Loop8
