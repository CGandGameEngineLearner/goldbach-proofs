import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SpecSemi

noncomputable section
namespace HC10.Sp
open Finset Filter Topology

def wt (a : ℝ) (k : ℕ) (z : ℝ) :=
  Real.exp (-(a * (1-z))) * ((a * (1-z))^k / (k.factorial : ℝ))

lemma wt_der_0 (a z : ℝ) : HasDerivAt (wt a 0) (a * wt a 0 z) z := by
  simp only [wt, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  convert ((((hasDerivAt_id' z).const_sub 1).const_mul a).neg.exp) using 1
  · funext s; simp [wt]
  simp only [Pi.neg_apply]
  ring

lemma wt_der (a : ℝ) (k : ℕ) (z : ℝ) :
    HasDerivAt (wt a (k+1)) (a * wt a (k+1) z - a * wt a k z) z := by
  have h := ((hasDerivAt_id' z).const_sub 1).const_mul a
  convert h.neg.exp.mul ((h.pow (k+1)).div_const (((k+1).factorial : ℕ) : ℝ)) using 1
  · rfl
  simp only [Pi.neg_apply, Pi.pow_apply]
  unfold wt
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  have hf : 0 < (k.factorial : ℝ) := by positivity
  field_simp
  ring

lemma wt_zero (a : ℝ) : wt a 0 1 = 1 := by simp [wt]
lemma wt_one (a : ℝ) (k : ℕ) : wt a (k+1) 1 = 0 := by simp [wt]

lemma wt_bound {a z : ℝ} (ha : 0 ≤ a) (hz : z ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |wt a k z| ≤ a^k / (k.factorial : ℝ) := by
  have h0 := mul_nonneg ha (sub_nonneg.mpr hz.2)
  have h1 := mul_le_of_le_one_right ha (sub_le_self (1:ℝ) hz.1)
  unfold wt
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr h0))).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h1 k) (by positivity)

def agg (a : ℝ) (K : ℕ) (Y : ℕ → ℝ → ℝ) (z : ℝ) :=
  ∑ n ∈ range (K+1), wt a n z * Y n z

def jitter (a : ℝ) (Y : ℕ → ℝ → ℝ) (n : ℕ) (z : ℝ) :=
  deriv (Y n) z + a * (Y n z - Y (n+1) z)

lemma agg_one (a : ℝ) (K : ℕ) (Y : ℕ → ℝ → ℝ) : agg a K Y 1 = Y 0 1 := by
  unfold agg
  rw [sum_range_succ']
  simp [wt_one,wt_zero]

lemma agg_der (a : ℝ) (K : ℕ) (Y : ℕ → ℝ → ℝ) (z : ℝ)
    (hY : ∀ n, HasDerivAt (Y n) (deriv (Y n) z) z) :
    HasDerivAt (agg a K Y)
      ((∑ n ∈ range (K+1), wt a n z * jitter a Y n z) +
        a * wt a K z * Y (K+1) z) z := by
  induction K with
  | zero =>
    simp only [Nat.zero_add, sum_range_one, jitter]
    convert (wt_der_0 a z).mul (hY 0) using 1
    · funext s; simp [agg]
    ring
  | succ K ih =>
    have h : agg a (K+1) Y = fun t => agg a K Y t + wt a (K+1) t * Y (K+1) t := by
      funext t
      exact sum_range_succ _ _
    rw [h, sum_range_succ]
    convert ih.add ((wt_der a K z).mul (hY (K+1))) using 1
    unfold jitter
    ring

lemma agg_error {a : ℝ} (ha : 0 ≤ a) (K : ℕ) (Y : ℕ → ℝ → ℝ) (δ : ℕ → ℝ)
    (hb : ∀ n z, z ∈ Set.Icc (0:ℝ) 1 → |Y n z| ≤ 2)
    (hd : ∀ n z, z ∈ Set.Icc (0:ℝ) 1 →
      HasDerivAt (Y n) (deriv (Y n) z) z ∧ |jitter a Y n z| ≤ δ n) :
    |Y 0 1 - ∑ n ∈ range (K+1), wt a n 0 * Y n 0| ≤
      (∑ n ∈ range (K+1), (a^n / (n.factorial:ℝ)) * δ n) + a * (a^K / (K.factorial:ℝ)) * 2 := by
  let g z := (∑ n ∈ range (K+1), wt a n z * jitter a Y n z) +
    a * wt a K z * Y (K+1) z
  have hm (z) (hz : z ∈ Set.Icc (0:ℝ) 1) : HasDerivWithinAt (agg a K Y) (g z)
      (Set.Icc (0:ℝ) 1) z :=
    (agg_der a K Y z (fun n => (hd n z hz).1)).hasDerivWithinAt
  have hg (z) (hz : z ∈ Set.Icc (0:ℝ) 1) :
      ‖g z‖ ≤ (∑ n ∈ range (K+1), (a^n / (n.factorial:ℝ)) * δ n) +
        a * (a^K / (K.factorial:ℝ)) * 2 := by
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (wt_bound ha hz n) (hd n z hz).2 (abs_nonneg _) (by positivity)
    · rw [abs_mul,abs_mul,abs_of_nonneg ha]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (wt_bound ha hz K) ha) (hb _ _ hz)
        (abs_nonneg _) (by positivity)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hm hg (convex_Icc (0:ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rw [agg_one, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hh
  exact hh

lemma taylor_limit {a : ℝ} (ha : 0 ≤ a) (Y : ℕ → ℕ → ℝ → ℝ) (δ : ℕ → ℕ → ℝ)
    (hb : ∀ l n z, z ∈ Set.Icc (0:ℝ) 1 → |Y l n z| ≤ 2)
    (hd : ∀ l n z, z ∈ Set.Icc (0:ℝ) 1 →
      HasDerivAt (Y l n) (deriv (Y l n) z) z ∧ |jitter a (Y l) n z| ≤ δ l n)
    (he : ∀ n, Tendsto (fun l => δ l n) atTop (𝓝 0))
    {v : ℕ → ℝ} (hv : ∀ n, Tendsto (fun l => Y l n 0) atTop (𝓝 (v n)))
    {W : ℝ} (hW : HasSum (fun n => wt a n 0 * v n) W) :
    Tendsto (fun l => Y l 0 1) atTop (𝓝 W) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h4 : 0 < ε / 4 := by positivity
  have htail : Tendsto (fun K : ℕ => a * (a^K / (K.factorial : ℝ)) * 2) atTop (𝓝 0) := by
    simpa using (((Real.summable_pow_div_factorial a).tendsto_atTop_zero.const_mul a).mul_const 2)
  obtain ⟨K,hK,hW'⟩ := ((htail.eventually (gt_mem_nhds h4)).and
    ((tendsto_add_atTop_nat 1).eventually
      (Metric.tendsto_nhds.mp hW.tendsto_sum_nat (ε/4) h4))).exists
  have hE : Tendsto (fun l => ∑ n ∈ range (K+1), (a^n / (n.factorial : ℝ)) * δ l n)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range (K+1))
      (fun n _ => (he n).const_mul (a^n / (n.factorial : ℝ)))
  have hV := tendsto_finsetSum (range (K+1)) (fun n _ => (hv n).const_mul (wt a n 0))
  filter_upwards [hE.eventually (gt_mem_nhds h4), Metric.tendsto_nhds.mp hV (ε/4) h4]
    with l hEl hVl
  have hh := agg_error ha K (Y l) (δ l) (hb l) (hd l)
  simp only [Real.dist_eq] at hK hW' hEl hVl ⊢
  have h := abs_lt.mp hW'
  have h' := abs_lt.mp hVl
  have h'' := abs_le.mp hh
  apply abs_lt.mpr
  constructor <;> linarith

end HC10.Sp
end
