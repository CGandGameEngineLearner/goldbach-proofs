import Conjectures.EdgePublic.TothConditionalHistoryPath.KClip

namespace Path765
open RefreshPath
open TothMixing (d1)
noncomputable section

def Seen (r : ℝ) (v w : List Y) := ∃ (n : ℕ) (x y : Fin n → Y),
    v = List.ofFn x ∧ w = List.ofFn y ∧ ∀ i j, |x i j - y i j| ≤ r

lemma Seen.refl (w : List Y) {r : ℝ} (hr : 0 ≤ r) : Seen r w w :=
  ⟨w.length, w.get, w.get, (List.ofFn_get w).symm, (List.ofFn_get w).symm, by intro i j; simpa using hr⟩

lemma Seen.push {r : ℝ} {v w : List Y} (h : Seen r v w)
    {x y : Y} (hh : ∀ i, |x i-y i| ≤ r) : Seen r (v ++ [x]) (w ++ [y]) := by
  obtain ⟨n,a,b,rfl,rfl,hab⟩ := h
  refine ⟨n+1, Fin.append a (fun _ : Fin 1 => x), Fin.append b (fun _ : Fin 1 => y),
    by rw [List.ofFn_fin_append]; simp,by rw [List.ofFn_fin_append]; simp,?_⟩
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro l
    simpa using hab l j
  · intro l
    simpa using hh j

lemma Seen.test {r : ℝ} {v w : List Y} (h : Seen r v w)
    (hr : 0 ≤ r) {F : List Y → ℝ} (hf : observable F) : |F v-F w| ≤ r := by
  obtain ⟨n,x,y,rfl,rfl,h⟩ := h
  exact hf.2.2 n x y r hr h

lemma d_nn (x y : Y) : 0 ≤ d1 x y := tsum_nonneg fun _ => abs_nonneg _

lemma avg_gap {x y f g : Y} {B : ℝ} (hx : State x) (hy : State y)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (he : ∀ i, y i ≠ 0 → |f i - g i| ≤ B) :
    |avg x f - avg y g| ≤ d1 x y + B := by
  have hs := (hx.2.2.summable.sub hy.2.2.summable).abs
  have h := (avg_control (state_mem hx) hf).1
  have h' := (avg_control (state_mem hy) hg).1
  rw [avg,avg,← h.tsum_sub h', ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (h.sub h').norm).trans
    (((h.sub h').norm.tsum_le_tsum ?_ (hs.add (hy.2.2.summable.mul_right B))).trans_eq ?_)
  · intro i
    rw [Real.norm_eq_abs,show x i*f i - y i*g i =
      (x i-y i)*f i+y i*(f i-g i) by ring]
    apply (abs_add_le ..).trans
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf i)
    · by_cases h0 : y i = 0
      · simp [h0]
      rw [abs_mul,abs_of_nonneg (hy.2.1 i)]
      exact mul_le_mul_of_nonneg_left (he i h0) (hy.2.1 i)
  · rw [hs.tsum_add (hy.2.2.summable.mul_right B),tsum_mul_right,hy.2.2.tsum_eq,one_mul]
    rfl

lemma pair_gap {p q : Y} {x y : Y} {f g : Y → ℝ} {B : ℝ} (hp : State p) (hq : State q)
    (hx : State x) (hy : State y)
    (hf : ∀ z, State z → |f z| ≤ 1) (hg : ∀ z, State z → |g z| ≤ 1)
    (he : ∀ i j, q i ≠ 0 → q j ≠ 0 → |payoff f x i j - payoff g y i j| ≤ B) :
    |pairAvg p (payoff f x) - pairAvg q (payoff g y)| ≤ B + 2*d1 p q := by
  have h := TothMixing.payoff_bound_state hf hx
  have h' := TothMixing.payoff_bound_state hg hy
  rw [show B+2*d1 p q = d1 p q+(d1 p q+B) by ring]
  exact avg_gap hp hq (fun i => (avg_control (state_mem hp) (h i)).2)
    (fun i => (avg_control (state_mem hq) (h' i)).2) fun i hi =>
      avg_gap hp hq (h i) (h' i) (fun j hj => he i j hi hj)

def Lips (L : ℝ) (g : Y → ℝ) := ∀ x y, State x → State y → |g x - g y| ≤ L*d1 x y

lemma pay_gap {f g : Y → ℝ} {x y : Y} {L M B : ℝ} (hx : State x) (hy : State y)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hf : Lips L f) (hg : Lips M g)
    (i j : ℕ)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1,
      |f (rank (cut x i t))-g (rank (cut y i t))| ≤ B)
    (hj : i ≠ j →
      |f (rank (RefreshPath.join x i j))-g (rank (RefreshPath.join y i j))| ≤ B) :
    |payoff f x i j - payoff g y i j| ≤ B := by
  unfold payoff
  split_ifs with h
  · rw [← intervalIntegral.integral_sub
      ((TothMixing.payoff_cut_cont hL hf hx i).intervalIntegrable_of_Icc zero_le_one)
      ((TothMixing.payoff_cut_cont hM hg hy i).intervalIntegrable_of_Icc zero_le_one),
      ← Real.norm_eq_abs]
    simpa only [sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (C:=B)
        (f := fun t => f (rank (cut x i t))-g (rank (cut y i t))) (fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs]
          exact hc t ⟨ht.1.le,ht.2⟩)
  · exact hj h

lemma mix_gap {p q : Y} {x y : Y} {f g : Y → ℝ} {B u v : ℝ} (hp : State p) (hq : State q)
    (hx : State x) (hy : State y) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hf : ∀ z, State z → |f z| ≤ 1) (hg : ∀ z, State z → |g z| ≤ 1)
    (he0 : |f x-g y| ≤ B)
    (he : ∀ i j, q i ≠ 0 → q j ≠ 0 → |payoff f x i j - payoff g y i j| ≤ B) :
    |((1-u)*f x + u*pairAvg p (payoff f x)) -
      ((1-v)*g y + v*pairAvg q (payoff g y))| ≤ B + 2*d1 p q + 2*|u-v| := by
  refine (abs_sub_le _ ((1-u)*g y + u*pairAvg q (payoff g y)) _).trans (add_le_add
    (Usha411.prefixMixDiff hu hu' (he0.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (d_nn p q)))) (pair_gap hp hq hx hy hf hg he)) ?_)
  generalize h : pairAvg q (payoff g y) = A
  have hA : |A| ≤ 1 := h ▸ pair_bound (state_mem hq) (TothMixing.payoff_bound_state hg hy)
  rw [show (1-u)*g y+u*A-((1-v)*g y+v*A)=(A-g y)*(u-v) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_sub ..).trans
    ((add_le_add hA (hg y hy)).trans_eq (by norm_num))) (abs_nonneg _)

end
end Path765
