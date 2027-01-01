import Mathlib

open Set Filter Topology

theorem Conjectures.EdgePublic.TypeiiVirialScatteringRay : (by
  classical
  exact (∀ (X : Type) [MetricSpace X] [CompleteSpace X]
    (δ : ℝ → X → X) (γ : ℝ → X) (K V A D : ℝ → ℝ) (e : ℝ) (n : ℕ),
  0 < n → 0 ≤ e → Continuous A → Continuous D →
  (∀ x, δ 1 x = x) → (∀ r : ℝ, 0 < r → Continuous (δ r)) →
  (∀ r s : ℝ, 0 < r → 0 < s → ∀ x, δ r (δ s x) = δ (r*s) x) →
  (∀ t : ℝ, 0 ≤ t → HasDerivAt K (V t) t ∧ HasDerivAt V (2*e+2*A t) t ∧
    0 ≤ A t ∧ 0 ≤ D t ∧ D t ^ 2 + 6*Real.pi*n ≤ K t - t*V t + e*t^2) →
  (∀ r a b : ℝ, 0 < r → r ≤ a → a ≤ b →
    dist (δ (r/a) (γ a)) (δ (r/b) (γ b)) ≤ ∫ t in a..b, r*D t/t^2) →
  let B := Real.sqrt (K 0 - 6*Real.pi*n)
  (∀ T : ℝ, 0 ≤ T → D T ^ 2 + 2 * (∫ t in (0:ℝ)..T, t*A t) ≤ B^2) ∧
  ∃ q : X, Filter.Tendsto (fun t : ℝ => δ (1/t) (γ t)) Filter.atTop (nhds q) ∧
    ∀ r : ℝ, 0 < r → dist (γ r) (δ r q) ≤ B)) := by
  intro X _ _ δ γ K V A D e n _ _ hA hD h1 hcont hmul hdata hdist B
  let U := fun t => K t - t * V t + e * t^2
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hU (t : ℝ) (ht : 0 ≤ t) : HasDerivAt U (-2 * (t * A t)) t := by
    obtain ⟨hk, hv, _⟩ := hdata t ht
    convert (hk.sub ((hasDerivAt_id' t).mul hv)).add
      ((hasDerivAt_pow 2 t).const_mul e) using 1
    norm_num
    ring
  have henergy (T : ℝ) (hT : 0 ≤ T) :
      D T ^ 2 + 2 * (∫ t in (0:ℝ)..T, t*A t) ≤ B^2 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := U) (f' := fun t => -2 * (t * A t)) (a := 0) (b := T)
      (fun t ht => hU t (by rw [uIcc_of_le hT] at ht; exact ht.1))
      ((continuous_const.mul (continuous_id.mul hA)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hint
    have h0 := (hdata 0 le_rfl).2.2.2.2
    simp at h0
    have hb2 : B ^ 2 = K 0 - 6 * Real.pi * n :=
      Real.sq_sqrt (by nlinarith [sq_nonneg (D 0)])
    simp [U] at hint
    linarith [(hdata T hT).2.2.2.2]
  have hbound (t : ℝ) (ht : 0 ≤ t) : D t ≤ B := by
    have hnon : 0 ≤ ∫ x in (0:ℝ)..t, x * A x :=
      intervalIntegral.integral_nonneg ht (fun x hx => mul_nonneg hx.1 (hdata x hx.1).2.2.1)
    nlinarith [henergy t ht]
  have hpair (r a b : ℝ) (hr : 0 < r) (ha : r ≤ a) (hab : a ≤ b) :
      dist (δ (r/a) (γ a)) (δ (r/b) (γ b)) ≤ r * B / a := by
    have ha0 := hr.trans_le ha
    have hb0 := ha0.trans_le hab
    have hn (x : ℝ) (hx : x ∈ Icc a b) : x ^ 2 ≠ 0 :=
      pow_ne_zero _ (ha0.trans_le hx.1).ne'
    have hi : IntervalIntegrable (fun t => r * D t / t^2) MeasureTheory.volume a b :=
      (((continuous_const.mul hD).continuousOn).div (continuousOn_id.pow 2) hn).intervalIntegrable_of_Icc hab
    have hj : IntervalIntegrable (fun t : ℝ => r * B / t^2) MeasureTheory.volume a b :=
      (continuousOn_const.div (continuousOn_id.pow 2) hn).intervalIntegrable_of_Icc hab
    refine (hdist r a b hr ha hab).trans ((intervalIntegral.integral_mono_on hab hi hj
      (fun t ht => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound t (ha0.le.trans ht.1)) hr.le) (sq_nonneg t))).trans ?_)
    have hder (x : ℝ) (hx : x ∈ uIcc a b) :
        HasDerivAt (fun y => -(r * B) / y) (r * B / x^2) x := by
      rw [uIcc_of_le hab] at hx
      convert (hasDerivAt_const x (-(r * B))).fun_div (hasDerivAt_id' x)
        (ha0.trans_le hx.1).ne' using 1
      simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hj, neg_div, neg_div]
    linarith [show 0 ≤ r * B / b by positivity]
  let u := fun t : ℝ => δ (1/t) (γ t)
  have hu : CauchySeq u := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have ht : Tendsto (fun t : ℝ => B / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    obtain ⟨a, ha, hsmall⟩ := ((eventually_ge_atTop 1).and
      (ht.eventually (gt_mem_nhds hε))).exists
    refine ⟨a, fun b hb => ?_⟩
    rw [dist_comm]
    have h := hpair 1 a b one_pos ha hb
    rw [one_mul] at h
    exact h.trans_lt hsmall
  obtain ⟨q, hq⟩ := cauchy_map_iff_exists_tendsto.mp hu
  refine ⟨henergy, q, hq, ?_⟩
  intro r hr
  have hlim : Tendsto (fun t => dist (γ r) (δ r (u t))) atTop (𝓝 (dist (γ r) (δ r q))) :=
    tendsto_const_nhds.dist (((hcont r hr).tendsto q).comp hq)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop r] with t ht
  have h := hpair r r t hr le_rfl ht
  have heq : r * B / r = B := by field_simp
  rw [div_self hr.ne', h1, heq] at h
  dsimp [u]
  rw [hmul r _ hr (one_div_pos.mpr (hr.trans_le ht)), mul_one_div]
  exact h
