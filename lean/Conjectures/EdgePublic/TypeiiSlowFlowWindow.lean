import Mathlib

open Set Filter Real
open scoped Topology

private theorem slowComparison {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M : ℝ} {f g : ℝ → E} {A e : ℝ → ℝ}
    (hM : 0 ≤ M) (h0 : f a = 0)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (ha : ∀ x, HasDerivAt A (-e x) x)
    (hn : ∀ x ∈ Icc a b, 0 ≤ A x)
    (hg : ∀ x ∈ Icc a b, ‖g x‖ ≤ e x + M * ‖f x‖)
    (t : ℝ) (ht : t ∈ Icc a b) : ‖f t‖ ≤ A a * exp (M * (t - a)) := by
  let u (x : ℝ) := ‖f x‖ + A x
  have hc : ContinuousOn u (Icc a b) := fun x hx =>
    (((hf x hx).continuousAt.norm).add (ha x).continuousAt).continuousWithinAt
  have hs (x : ℝ) (hx : x ∈ Ico a b) (r : ℝ) (hr : ‖g x‖ - e x < r) :
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (u z - u x) < r := by
    obtain ⟨m, hm, hmr⟩ := exists_between (show ‖g x‖ < r + e x by linarith)
    have h₁ := (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt.liminf_right_slope_norm_le hm
    have h₂ : ∀ᶠ z in 𝓝[>] x, slope A x z < r - m :=
      (ha x).hasDerivWithinAt.limsup_slope_le' (lt_irrefl x) (by linarith)
    refine h₁.mp (h₂.mono fun z hz hz' => ?_)
    rw [slope_def_field, div_eq_inv_mul] at hz
    unfold u
    linarith only [hz, hz']
  have bound (x : ℝ) (hx : x ∈ Ico a b) : ‖g x‖ - e x ≤ M * u x + 0 := by
    have hi := Ico_subset_Icc_self hx
    unfold u
    linarith only [hg x hi, mul_nonneg hM (hn x hi)]
  have h := le_gronwallBound_of_liminf_deriv_right_le hc hs
    (show u a ≤ A a by simp [u, h0]) bound t ht
  rw [gronwallBound_ε0] at h
  exact (le_add_of_nonneg_right (hn t ht)).trans h

theorem Conjectures.EdgePublic.TypeiiSlowFlowWindow : (by
  classical
  exact (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F : E → E) (q p v : ℝ → E) (ε K κ C Δ L t₀ : ℝ),
  0 < ε → 0 ≤ K → 0 < κ → 0 ≤ C → 0 ≤ Δ → 0 < L → 0 ≤ t₀ →
  (∀ x y, ‖F x - F y‖ ≤ K * ‖x - y‖) → q t₀ = p t₀ →
  (∀ t ∈ Set.Icc t₀ (t₀ + L / ε), HasDerivAt q (v t) t ∧
    HasDerivAt p (ε • F (p t)) t ∧
    ‖v t - ε • F (q t)‖ ≤ C * (Δ * Real.exp (-(κ * t)) + ε ^ 2)) →
  ∀ t ∈ Set.Icc t₀ (t₀ + L / ε),
    ‖q t - p t‖ ≤ C * Real.exp (K * L) *
      (Δ * Real.exp (-(κ * t₀)) / κ + ε * L))) := by
  intro E _ _ F q p v ε K κ C Δ L t₀ hε hK hκ hC hΔ _ _ hF h0 h t ht
  let e (s : ℝ) := C * (Δ * exp (-(κ * s)) + ε ^ 2)
  let A (s : ℝ) := C * (Δ * exp (-(κ * s)) / κ + ε * (L - ε * (s - t₀)))
  have ha (s : ℝ) : HasDerivAt A (-e s) s := by
    have h₁ := (((hasDerivAt_id' s).const_mul κ).neg.exp.const_mul Δ).div_const κ
    have h₂ := ((((hasDerivAt_id' s).sub_const t₀).const_mul ε).const_sub L).const_mul ε
    convert ((h₁.add h₂).const_mul C) using 1
    dsimp [e]
    field_simp
    ring
  have hL (s : ℝ) (hs : s ∈ Icc t₀ (t₀ + L / ε)) : ε * (s - t₀) ≤ L := by
    rw [mul_comm]
    exact (le_div_iff₀ hε).mp (by linarith [hs.2])
  have hn (s : ℝ) (hs : s ∈ Icc t₀ (t₀ + L / ε)) : 0 ≤ A s := by
    have := sub_nonneg.mpr (hL s hs)
    unfold A
    positivity
  have hg (s : ℝ) (hs : s ∈ Icc t₀ (t₀ + L / ε)) :
      ‖v s - ε • F (p s)‖ ≤ e s + K * ε * ‖q s - p s‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub (v s) (ε • F (q s)) (ε • F (p s))).trans
    refine add_le_add (h s hs).2.2 ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hF (q s) (p s)) hε.le).trans_eq (by ring)
  have H := slowComparison (f := fun s => q s - p s)
    (g := fun s => v s - ε • F (p s)) (mul_nonneg hK hε.le) (sub_eq_zero.mpr h0)
    (fun s hs => ((h s hs).1.sub (h s hs).2.1)) ha hn hg t ht
  have hb : K * ε * (t - t₀) ≤ K * L := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL t ht) hK
  refine H.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb)
    (hn t₀ ⟨le_rfl, ht.1.trans ht.2⟩)).trans_eq ?_)
  unfold A
  ring
