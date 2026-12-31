import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.RadialSolution

namespace SingleWellRefute

open Set MeasureTheory Filter Topology

/-- Helper: if g is C^1 on ℝ and g'(r) ≥ c for all r ∈ [a, b], then g(b) - g(a) ≥ c * (b - a). -/
private lemma sub_ge_of_deriv_ge {g : ℝ → ℝ} {a b c : ℝ}
    (hg : ∀ x : ℝ, DifferentiableAt ℝ g x) (hgc : Continuous g)
    (hab : a ≤ b) (hd : ∀ x ∈ Icc a b, c ≤ deriv g x) :
    c * (b - a) ≤ g b - g a := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (f := fun y => g y - c * (y - a))
    (hgc.sub (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    (fun x _ => ((hg x).sub ((differentiableAt_id.sub (differentiableAt_const a)).const_mul c)).differentiableWithinAt)
    (fun x hx => by
      have hx' : x ∈ Icc a b := interior_subset hx
      have h1 : HasDerivAt (fun y => g y - c * (y - a)) (deriv g x - c) x :=
        ((hg x).hasDerivAt.sub (((hasDerivAt_id x).sub (hasDerivAt_const x a)).const_mul c)).congr_deriv (by ring)
      rw [h1.deriv]
      linarith [hd x hx'])
  have hval : g a - c * (a - a) ≤ g b - c * (b - a) := hm ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  simp only [sub_self, mul_zero, sub_zero] at hval
  linarith

private lemma superquad_reach {u : ℝ → ℝ} {A t₀ : ℝ}
    (hA : 0 < A) (hu_d : ∀ t, DifferentiableAt ℝ u t) (hdu_d : ∀ t, DifferentiableAt ℝ (deriv u) t)
    (hu_c : Continuous u) (hdu_c : Continuous (deriv u))
    (hu_mono : MonotoneOn u (Ici t₀)) (_hdu_mono : MonotoneOn (deriv u) (Ici t₀))
    (h0 : 2 ≤ u t₀) (hd0 : 0 ≤ deriv u t₀)
    (hineq : ∀ t : ℝ, t₀ ≤ t → A * u t ^ 2 ≤ deriv (deriv u) t) :
    ∃ t₁ : ℝ, t₀ ≤ t₁ ∧ 2 * u t₀ ≤ u t₁ := by
  set c := A * u t₀ ^ 2
  have hc_pos : 0 < c := by positivity
  have hdu_lb : ∀ t : ℝ, t₀ ≤ t → c * (t - t₀) ≤ deriv u t := fun t ht => by
    have hsub := sub_ge_of_deriv_ge hdu_d hdu_c ht (c := c) fun x hx => by
      have hux : u t₀ ≤ u x := hu_mono (le_refl t₀) hx.1 hx.1
      have : c ≤ A * u x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hux 2) hA.le
      exact this.trans (hineq x hx.1)
    linarith
  set s₁ := t₀ + 1 + u t₀ / c
  have hs₁_ge : t₀ + 1 ≤ s₁ := by
    have : 0 ≤ u t₀ / c := div_nonneg (by linarith) hc_pos.le
    unfold s₁; linarith
  have hsub := sub_ge_of_deriv_ge hu_d hu_c hs₁_ge (c := c) fun x hx => by
    have h1 := hdu_lb x (by linarith [hx.1])
    nlinarith [hx.1]
  have hc_eq : c * (s₁ - (t₀ + 1)) = u t₀ := by
    have : s₁ - (t₀ + 1) = u t₀ / c := by unfold s₁; ring
    rw [this, mul_div_cancel₀ _ hc_pos.ne']
  have hge_t0 : u t₀ ≤ u (t₀ + 1) := hu_mono (show t₀ ∈ Ici t₀ from le_refl t₀)
    (show t₀ + 1 ∈ Ici t₀ by change t₀ ≤ t₀ + 1; linarith) (by linarith)
  exact ⟨s₁, by linarith, by linarith⟩

private lemma superquad_energy {u : ℝ → ℝ} {A t₀ t : ℝ}
    (hu_d : ∀ x, DifferentiableAt ℝ u x) (hdu_d : ∀ x, DifferentiableAt ℝ (deriv u) x)
    (hu_c : Continuous u) (hdu_c : Continuous (deriv u))
    (hdu_nn : ∀ x : ℝ, t₀ ≤ x → 0 ≤ deriv u x)
    (hineq : ∀ x : ℝ, t₀ ≤ x → A * u x ^ 2 ≤ deriv (deriv u) x)
    (ht : t₀ ≤ t) :
    (2 * A / 3) * (u t ^ 3 - u t₀ ^ 3) ≤ deriv u t ^ 2 := by
  set F : ℝ → ℝ := fun y => deriv u y ^ 2 - (2 * A / 3) * (u y ^ 3 - u t₀ ^ 3)
  have hF_d : ∀ x : ℝ, HasDerivAt F (2 * deriv u x * (deriv (deriv u) x - A * u x ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun y => deriv u y ^ 2) (2 * deriv u x * deriv (deriv u) x) x :=
      ((hdu_d x).hasDerivAt.pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => (2 * A / 3) * (u y ^ 3 - u t₀ ^ 3)) (2 * A * u x ^ 2 * deriv u x) x :=
      ((((hu_d x).hasDerivAt.pow 3).sub (hasDerivAt_const x (u t₀ ^ 3))).const_mul (2 * A / 3)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hsub := sub_ge_of_deriv_ge (g := F) (fun x => (hF_d x).differentiableAt)
    ((hdu_c.pow 2).sub (continuous_const.mul ((hu_c.pow 3).sub continuous_const))) ht (c := 0)
    fun x hx => by
      rw [(hF_d x).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (hdu_nn x hx.1)) (sub_nonneg.2 (hineq x hx.1))
  have hF0 : 0 ≤ F t₀ := by show 0 ≤ deriv u t₀ ^ 2 - (2 * A / 3) * (u t₀ ^ 3 - u t₀ ^ 3); simp [sq_nonneg]
  have hFt : 0 ≤ F t := by linarith
  change 0 ≤ deriv u t ^ 2 - (2 * A / 3) * (u t ^ 3 - u t₀ ^ 3) at hFt
  linarith

private lemma superquad_blowup_step {u : ℝ → ℝ} {A t₀ t₁ : ℝ}
    (hA : 0 < A) (hu_d : ∀ x, DifferentiableAt ℝ u x) (hu_c : Continuous u)
    (hu_mono : MonotoneOn u (Ici t₀))
    (hdu_nn : ∀ x : ℝ, t₀ ≤ x → 0 ≤ deriv u x)
    (hu_pos : ∀ x : ℝ, t₀ ≤ x → 0 < u x)
    (hE : ∀ t : ℝ, t₀ ≤ t → (2 * A / 3) * (u t ^ 3 - u t₀ ^ 3) ≤ deriv u t ^ 2)
    (ht₁ : t₀ ≤ t₁) (h0 : 2 ≤ u t₀) (hu1 : 2 * u t₀ ≤ u t₁) : False := by
  set c := Real.sqrt (A / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hdu_pow : ∀ t : ℝ, t₁ ≤ t → c * (u t * Real.sqrt (u t)) ≤ deriv u t := fun t ht => by
    have htu : t₀ ≤ t := ht₁.trans ht
    have h2 : 2 * u t₀ ≤ u t := hu1.trans (hu_mono ht₁ htu ht)
    have hcube : u t₀ ^ 3 ≤ (1 / 8 : ℝ) * u t ^ 3 := by
      have h3 : (2 * u t₀) ^ 3 ≤ u t ^ 3 := pow_le_pow_left₀ (by linarith) h2 3
      linarith
    have hsq : (A / 2) * u t ^ 3 ≤ deriv u t ^ 2 := by
      have h1 := hE t htu
      have hsub : (7 / 8 : ℝ) * u t ^ 3 ≤ u t ^ 3 - u t₀ ^ 3 := by linarith
      have h2' := mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ 2 * A / 3 by positivity)
      nlinarith [pow_nonneg (hu_pos t htu).le 3, hA]
    have hlhs_sq : (c * (u t * Real.sqrt (u t))) ^ 2 = (A / 2) * u t ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (hu_pos t htu).le]; ring
    nlinarith [hlhs_sq, hsq, hdu_nn t htu,
      mul_nonneg hc_pos.le (mul_nonneg (hu_pos t htu).le (Real.sqrt_nonneg (u t)))]
  set t₂ := t₁ + 2 / (c * Real.sqrt (u t₁)) + 1
  have hsqrt1 : 0 < Real.sqrt (u t₁) := Real.sqrt_pos.2 (hu_pos t₁ ht₁)
  have ht₂_ge : t₁ ≤ t₂ := by
    have hpos : 0 < 2 / (c * Real.sqrt (u t₁)) := by positivity
    change t₁ ≤ t₁ + 2 / (c * Real.sqrt (u t₁)) + 1; linarith
  have hphi_d : ∀ t : ℝ, t₁ ≤ t →
      HasDerivAt (fun x => -2 / Real.sqrt (u x)) (deriv u t / (u t * Real.sqrt (u t))) t := fun t ht => by
    have hp : 0 < u t := hu_pos t (ht₁.trans ht)
    have hsp : 0 < Real.sqrt (u t) := Real.sqrt_pos.2 hp
    have hsqd := (hu_d t).hasDerivAt.sqrt hp.ne'
    exact ((hasDerivAt_const t (-2 : ℝ)).div hsqd hsp.ne').congr_deriv <| by
      have hs2 : Real.sqrt (u t) ^ 2 = u t := Real.sq_sqrt hp.le
      field_simp [hsp.ne', hp.ne']; rw [hs2]; ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
    (f := fun y => -2 / Real.sqrt (u y) - c * (y - t₁))
    (ContinuousOn.sub
      (continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hu_c.continuousOn)
        (fun x hx => (Real.sqrt_pos.2 (hu_pos x (ht₁.trans hx.1))).ne'))
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
    (fun x hx =>
      ((hphi_d x (interior_subset hx).1).sub
        (((hasDerivAt_id x).sub (hasDerivAt_const x t₁)).const_mul c)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' : t₁ ≤ x := (interior_subset hx).1
      have hd : HasDerivAt (fun y => -2 / Real.sqrt (u y) - c * (y - t₁))
          (deriv u x / (u x * Real.sqrt (u x)) - c) x :=
        ((hphi_d x hx').sub (((hasDerivAt_id x).sub (hasDerivAt_const x t₁)).const_mul c)).congr_deriv (by simp [sub_zero, mul_one])
      rw [hd.deriv]
      have hp : 0 < u x * Real.sqrt (u x) := mul_pos (hu_pos x (ht₁.trans hx')) (Real.sqrt_pos.2 (hu_pos x (ht₁.trans hx')))
      linarith [(le_div_iff₀ hp).2 (hdu_pow x hx')])
  have hfin : -2 / Real.sqrt (u t₁) - c * (t₁ - t₁) ≤ -2 / Real.sqrt (u t₂) - c * (t₂ - t₁) :=
    hm ⟨le_refl t₁, ht₂_ge⟩ ⟨ht₂_ge, le_refl t₂⟩ ht₂_ge
  simp only [sub_self, mul_zero, sub_zero] at hfin
  have hneg : -2 / Real.sqrt (u t₂) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 (hu_pos t₂ (ht₁.trans ht₂_ge)))
  have hbig : 2 / Real.sqrt (u t₁) < c * (t₂ - t₁) := by
    unfold t₂
    have heq : c * (t₁ + 2 / (c * Real.sqrt (u t₁)) + 1 - t₁) = 2 / Real.sqrt (u t₁) + c := by
      field_simp [hc_pos.ne', hsqrt1.ne']; ring
    rw [heq]; linarith
  have hrew : -2 / Real.sqrt (u t₁) = -(2 / Real.sqrt (u t₁)) := neg_div _ _
  linarith

/-- No globally defined C^2 function u : ℝ → ℝ can satisfy u''(t) ≥ A * u(t)^2
for all t ≥ t₀ when A > 0, u(t₀) ≥ 2, and u'(t₀) ≥ 0. -/
lemma no_global_superquad {u : ℝ → ℝ} {A t₀ : ℝ}
    (hA : 0 < A) (hu_diff : ContDiff ℝ 2 u)
    (h0 : 2 ≤ u t₀) (hd0 : 0 ≤ deriv u t₀)
    (hineq : ∀ t : ℝ, t₀ ≤ t → A * u t ^ 2 ≤ deriv (deriv u) t) : False := by
  have hu_d : ∀ t : ℝ, DifferentiableAt ℝ u t := fun t => (hu_diff.differentiable (by norm_num)).differentiableAt
  have hdu_diff : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).1 hu_diff).2.2
  have hdu_d : ∀ t : ℝ, DifferentiableAt ℝ (deriv u) t := fun t => (hdu_diff.differentiable (by norm_num)).differentiableAt
  have hu_c : Continuous u := hu_diff.continuous
  have hdu_c : Continuous (deriv u) := hdu_diff.continuous
  have hdu_mono : MonotoneOn (deriv u) (Ici t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici t₀) hdu_c.continuousOn
      (fun x _ => (hdu_d x).differentiableWithinAt)
      (fun x hx => (mul_nonneg hA.le (sq_nonneg _)).trans (hineq x (le_of_lt (by simpa [interior_Ici] using hx))))
  have hdu_nn : ∀ t : ℝ, t₀ ≤ t → 0 ≤ deriv u t := fun t ht => hd0.trans (hdu_mono (le_refl t₀) ht ht)
  have hu_mono : MonotoneOn u (Ici t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici t₀) hu_c.continuousOn
      (fun x _ => (hu_d x).differentiableWithinAt)
      (fun x hx => hdu_nn x (le_of_lt (by simpa [interior_Ici] using hx)))
  have hu_pos : ∀ t : ℝ, t₀ ≤ t → 0 < u t := fun t ht => by linarith [h0.trans (hu_mono (le_refl t₀) ht ht)]
  obtain ⟨t₁, ht₁, hu1⟩ := superquad_reach hA hu_d hdu_d hu_c hdu_c hu_mono hdu_mono h0 hd0 hineq
  exact superquad_blowup_step hA hu_d hu_c hu_mono hdu_nn hu_pos
    (fun t ht => superquad_energy hu_d hdu_d hu_c hdu_c hdu_nn hineq ht) ht₁ h0 hu1

/-- Local extension step for the invariant region of no_global_radial_ext. -/
private lemma radial_ext_local_step {K h r₀ : ℝ} {s a b : ℝ → ℝ}
    (hr₀_ge1 : 1 ≤ r₀) (hs1_lo : 1 / 2 < s 1) (ha1 : 0 < a 1) (hq1 : 0 ≤ a 1 ^ 2 + K ^ 2 / 2 * (s 1 - 1))
    (hs_d : ∀ r, DifferentiableAt ℝ s r) (hds_d : ∀ r, DifferentiableAt ℝ (deriv s) r)
    (ha_d : ∀ r, DifferentiableAt ℝ a r) (hb_d : ∀ r, DifferentiableAt ℝ b r)
    (hs_c : Continuous s) (hds_c : Continuous (deriv s))
    (ha_c : Continuous a) (hb_c : Continuous b)
    (hrs_hd : ∀ r : ℝ, HasDerivAt (fun x => x * deriv s x) (deriv s r + r * deriv (deriv s) r) r)
    (hra_hd : ∀ r : ℝ, 1 ≤ r → 1 / 2 < s r → HasDerivAt (fun x => x * (a x - a 1)) (r * b r - a 1) r)
    (hs_ode : ∀ r : ℝ, 1 ≤ r → 1 / 2 < s r →
      2 * s r * (a r ^ 2 + K ^ 2 / 2 * (s r - 1)) ≤ deriv (deriv s) r + deriv s r / r)
    (hb_ode : ∀ r : ℝ, 1 ≤ r → 1 / 2 < s r → deriv b r = s r * a r)
    (ha1_lt : a 1 < h)
    (hcont_r₀ : s 1 ≤ s r₀ ∧ 0 ≤ deriv s r₀ ∧ a 1 ≤ a r₀ ∧ h ≤ b r₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc r₀ (r₀ + ε), s 1 ≤ s r ∧ 0 ≤ deriv s r ∧ a 1 ≤ a r ∧ h ≤ b r := by
  have hs_pos0 : 1 / 2 < s r₀ := by linarith [hcont_r₀.1, hs1_lo]
  have ha_pos0 : 0 < a r₀ := by linarith [hcont_r₀.2.2.1, ha1]
  have hs_hi0 : s r₀ < s r₀ + 1 := by linarith
  have h1m : s ⁻¹' Ioi (1 / 2) ∈ 𝓝 r₀ := hs_c.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs_pos0)
  have h2m : s ⁻¹' Iio (s r₀ + 1) ∈ 𝓝 r₀ := hs_c.continuousAt.preimage_mem_nhds (Iio_mem_nhds hs_hi0)
  have h3m : a ⁻¹' Ioi 0 ∈ 𝓝 r₀ := ha_c.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ha_pos0)
  have hnhd : ∀ᶠ r in 𝓝 r₀, 1 / 2 < s r ∧ s r < s r₀ + 1 ∧ 0 < a r :=
    Filter.inter_mem h1m (Filter.inter_mem h2m h3m)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.1 hnhd
  set B₀ := (r₀ + 1) * (s r₀ + 1) * K ^ 2 + 1
  have hB₀_pos : 0 < B₀ := by positivity
  set ε := min (δ₀ / 2) (min 1 (1 / (B₀ + 1)))
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_ltδ : ε < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hBε : B₀ * ε ^ 2 < 2 := by
    have hε_bd : ε ≤ 1 / (B₀ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hsq_le : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right hε_pos.le hε_le1
    have h1 : B₀ * ε ^ 2 ≤ B₀ * ε := mul_le_mul_of_nonneg_left hsq_le hB₀_pos.le
    have h2 : B₀ * ε ≤ B₀ * (1 / (B₀ + 1)) := mul_le_mul_of_nonneg_left hε_bd hB₀_pos.le
    have h3 : B₀ * (1 / (B₀ + 1)) < 1 := by rw [mul_one_div, div_lt_one (by linarith)]; linarith
    linarith
  have hloc : ∀ r ∈ Icc r₀ (r₀ + ε), 1 / 2 < s r ∧ s r < s r₀ + 1 ∧ 0 < a r := fun r hr =>
    hδ₀ (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2])
  have hb_ge : ∀ r ∈ Icc r₀ (r₀ + ε), h ≤ b r := fun r hr => by
    have hsub := sub_ge_of_deriv_ge hb_d hb_c hr.1 (c := 0) fun x hx => by
      have hl := hloc x ⟨hx.1, hx.2.trans hr.2⟩
      rw [hb_ode x (hr₀_ge1.trans hx.1) hl.1]
      exact (mul_pos (by linarith [hl.1]) hl.2.2).le
    linarith [hcont_r₀.2.2.2]
  have ha_ge : ∀ r ∈ Icc r₀ (r₀ + ε), a 1 ≤ a r := fun r hr => by
    have hsub := sub_ge_of_deriv_ge (g := fun x => x * (a x - a 1))
      (fun x => differentiableAt_id.mul ((ha_d x).sub (differentiableAt_const (a 1))))
      (continuous_id.mul (ha_c.sub continuous_const)) hr.1 (c := 0) fun x hx => by
        have hx1 : 1 ≤ x := hr₀_ge1.trans hx.1
        rw [(hra_hd x hx1 (hloc x ⟨hx.1, hx.2.trans hr.2⟩).1).deriv]
        have hbx := hb_ge x ⟨hx.1, hx.2.trans hr.2⟩
        nlinarith
    have h0 : 0 ≤ r₀ * (a r₀ - a 1) := mul_nonneg (by linarith) (by linarith [hcont_r₀.2.2.1])
    nlinarith [hr.1]
  obtain ⟨x₀, hx₀, hxmax⟩ := (isCompact_Icc (a := r₀) (b := r₀ + ε)).exists_isMaxOn
    (⟨r₀, le_refl _, by linarith⟩ : (Icc r₀ (r₀ + ε)).Nonempty)
    (f := fun x => s r₀ - s x) (continuous_const.sub hs_c).continuousOn
  set M := s r₀ - s x₀
  have hM_nn : 0 ≤ M := by
    have h0 : s r₀ - s r₀ ≤ s r₀ - s x₀ := hxmax ⟨le_refl r₀, by linarith⟩
    linarith
  have hM_bound : ∀ x ∈ Icc r₀ (r₀ + ε), s r₀ - s x ≤ M := fun x hx => hxmax hx
  have hrs_lb : ∀ x ∈ Icc r₀ (r₀ + ε), -B₀ * M ≤ deriv (fun y => y * deriv s y) x := fun x hx => by
    have hx1 : 1 ≤ x := hr₀_ge1.trans hx.1
    rw [(hrs_hd x).deriv]
    have hl := hloc x hx
    have hmul := mul_le_mul_of_nonneg_left (hs_ode x hx1 hl.1) (by linarith : 0 ≤ x)
    have hlhs_eq : x * (deriv (deriv s) x + deriv s x / x) = deriv s x + x * deriv (deriv s) x := by
      rw [mul_add, mul_div_cancel₀ _ (by linarith : x ≠ 0)]; ring
    rw [hlhs_eq] at hmul
    have hax : a 1 ^ 2 ≤ a x ^ 2 := pow_le_pow_left₀ ha1.le (ha_ge x hx) 2
    have hq_lb : -(K ^ 2 / 2 * M) ≤ a x ^ 2 + K ^ 2 / 2 * (s x - 1) := by
      have h1 : s 1 - M ≤ s x := by linarith [hM_bound x hx, hcont_r₀.1]
      have h2 := mul_le_mul_of_nonneg_left (show s 1 - 1 - M ≤ s x - 1 by linarith) (show (0 : ℝ) ≤ K ^ 2 / 2 by positivity)
      linarith
    have h2x : -B₀ * M ≤ 2 * x * s x * (-(K ^ 2 / 2 * M)) := by
      have hxs : x * s x ≤ (r₀ + 1) * (s r₀ + 1) := mul_le_mul (by linarith [hx.2]) hl.2.1.le (by linarith [hl.1]) (by linarith)
      have hstep := mul_le_mul_of_nonneg_right hxs (mul_nonneg (sq_nonneg K) hM_nn)
      have heq : 2 * x * s x * (-(K ^ 2 / 2 * M)) = -(x * s x * (K ^ 2 * M)) := by ring
      have hB : B₀ * M = (r₀ + 1) * (s r₀ + 1) * (K ^ 2 * M) + M := by unfold B₀; ring
      linarith
    have hst := mul_le_mul_of_nonneg_left hq_lb (mul_nonneg (by linarith : 0 ≤ 2 * x) (show 0 ≤ s x by linarith [hl.1]))
    linarith
  have hds_lb : ∀ x ∈ Icc r₀ (r₀ + ε), -B₀ * M * (x - r₀) ≤ deriv s x := fun x hx => by
    have hsub := sub_ge_of_deriv_ge (g := fun y => y * deriv s y)
      (fun y => differentiableAt_id.mul (hds_d y)) (continuous_id.mul hds_c) hx.1
      (fun y hy => hrs_lb y ⟨hy.1, hy.2.trans hx.2⟩)
    have h0 : 0 ≤ r₀ * deriv s r₀ := mul_nonneg (by linarith) hcont_r₀.2.1
    have hx_lb : -B₀ * M * (x - r₀) ≤ x * deriv s x := by linarith
    have hx1 : 1 ≤ x := hr₀_ge1.trans hx.1
    by_cases hdn : 0 ≤ deriv s x
    · have hnp : -B₀ * M * (x - r₀) ≤ 0 := by
        have hp : 0 ≤ B₀ * M * (x - r₀) := mul_nonneg (mul_nonneg hB₀_pos.le hM_nn) (sub_nonneg.2 hx.1)
        linarith
      exact hnp.trans hdn
    · push Not at hdn; nlinarith [mul_le_mul_of_nonpos_right hx1 hdn.le]
  have hM_le : M ≤ (B₀ * M / 2) * (x₀ - r₀) ^ 2 := by
    have hsub := sub_ge_of_deriv_ge (g := fun y => s y + (B₀ * M / 2) * (y - r₀) ^ 2)
      (fun y => (hs_d y).add (((differentiableAt_id.sub (differentiableAt_const r₀)).pow 2).const_mul _))
      (hs_c.add (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))) hx₀.1 (c := 0)
      fun x hx => by
        have hp := (((hasDerivAt_id x).sub (hasDerivAt_const x r₀)).pow 2).const_mul (B₀ * M / 2)
        have hd : HasDerivAt (fun y => s y + (B₀ * M / 2) * (y - r₀) ^ 2)
            (deriv s x + B₀ * M * (x - r₀)) x := ((hs_d x).hasDerivAt.add hp).congr_deriv (by simp; ring)
        rw [hd.deriv]; linarith [hds_lb x ⟨hx.1, hx.2.trans hx₀.2⟩]
    unfold M; rw [sq]; simp only [sub_self, sq, mul_zero, add_zero] at hsub; linarith
  have hM_zero : M = 0 := by
    have hsq_le : (x₀ - r₀) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by linarith [hx₀.1]) (by linarith [hx₀.2]) 2
    have h1 := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ B₀ * M / 2 by positivity)
    by_contra hne
    have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hne)
    nlinarith
  have hs_ge : ∀ r ∈ Icc r₀ (r₀ + ε), s 1 ≤ s r := fun r hr => by linarith [hM_bound r hr, hcont_r₀.1]
  have hds_ge : ∀ r ∈ Icc r₀ (r₀ + ε), 0 ≤ deriv s r := fun r hr => by
    have hsub : (0 : ℝ) * (r - r₀) ≤ r * deriv s r - r₀ * deriv s r₀ :=
      sub_ge_of_deriv_ge (g := fun y => y * deriv s y)
        (fun y => (hrs_hd y).differentiableAt) (continuous_id.mul hds_c) hr.1
        fun y hy => by
          have hy' : y ∈ Icc r₀ (r₀ + ε) := ⟨hy.1, hy.2.trans hr.2⟩
          have hy1 : 1 ≤ y := hr₀_ge1.trans hy'.1
          rw [(hrs_hd y).deriv]
          have hl := hloc y hy'
          have hmul := mul_le_mul_of_nonneg_left (hs_ode y hy1 hl.1) (by linarith : 0 ≤ y)
          have hlhs_eq : y * (deriv (deriv s) y + deriv s y / y) = deriv s y + y * deriv (deriv s) y := by
            rw [mul_add, mul_div_cancel₀ _ (by linarith : y ≠ 0)]; ring
          rw [hlhs_eq] at hmul
          have hq_nn : 0 ≤ a y ^ 2 + K ^ 2 / 2 * (s y - 1) := by
            nlinarith [ha_ge y hy', ha1, hs_ge y hy', hq1, sq_nonneg K]
          have h2y_nn : 0 ≤ 2 * y * s y := mul_nonneg (by linarith) (by linarith [hl.1])
          have := mul_nonneg h2y_nn hq_nn
          linarith
    have h0 : 0 ≤ r₀ * deriv s r₀ := mul_nonneg (by linarith) hcont_r₀.2.1
    have hmul_nn : 0 ≤ r * deriv s r := by linarith
    have hrp : 0 < r := by linarith [hr.1]
    exact nonneg_of_mul_nonneg_right hmul_nn hrp
  exact ⟨ε, hε_pos, fun r hr => ⟨hs_ge r hr, hds_ge r hr, ha_ge r hr, hb_ge r hr⟩⟩

private lemma radial_ext_stay {K h : ℝ} {s a b : ℝ → ℝ}
    (hs1_lo : 1 / 2 < s 1) (hds1 : deriv s 1 = 0)
    (ha1 : 0 < a 1) (ha1_lt : a 1 < h) (hb1 : b 1 = h)
    (hq1 : 0 ≤ a 1 ^ 2 + K ^ 2 / 2 * (s 1 - 1))
    (hs_d : ∀ r, DifferentiableAt ℝ s r) (hds_d : ∀ r, DifferentiableAt ℝ (deriv s) r)
    (ha_d : ∀ r, DifferentiableAt ℝ a r) (hb_d : ∀ r, DifferentiableAt ℝ b r)
    (hs_c : Continuous s) (hds_c : Continuous (deriv s))
    (ha_c : Continuous a) (hb_c : Continuous b)
    (hrs_hd : ∀ r : ℝ, HasDerivAt (fun x => x * deriv s x) (deriv s r + r * deriv (deriv s) r) r)
    (hra_hd : ∀ r : ℝ, 1 ≤ r → 1 / 2 < s r → HasDerivAt (fun x => x * (a x - a 1)) (r * b r - a 1) r)
    (hs_ode : ∀ r : ℝ, 1 ≤ r → 1 / 2 < s r →
      2 * s r * (a r ^ 2 + K ^ 2 / 2 * (s r - 1)) ≤ deriv (deriv s) r + deriv s r / r)
    (hb_ode : ∀ r : ℝ, 1 ≤ r → 1 / 2 < s r → deriv b r = s r * a r) :
    ∀ r : ℝ, 1 ≤ r → s 1 ≤ s r ∧ 0 ≤ deriv s r ∧ a 1 ≤ a r ∧ h ≤ b r := by
  by_contra hbad; push Not at hbad
  set B : Set ℝ := {r : ℝ | 1 ≤ r ∧ ¬ (s 1 ≤ s r ∧ 0 ≤ deriv s r ∧ a 1 ≤ a r ∧ h ≤ b r)}
  have hB_ne : B.Nonempty := by
    obtain ⟨r, hr, hn⟩ := hbad
    exact ⟨r, hr, fun h' => not_le_of_gt (hn h'.1 h'.2.1 h'.2.2.1) h'.2.2.2⟩
  set r₀ := sInf B
  have hB_bdd : BddBelow B := ⟨1, fun (_ : ℝ) hr => hr.1⟩
  have hr₀_ge1 : 1 ≤ r₀ := le_csInf hB_ne fun (_ : ℝ) hr => hr.1
  have hgood : ∀ r : ℝ, 1 ≤ r → r < r₀ → s 1 ≤ s r ∧ 0 ≤ deriv s r ∧ a 1 ≤ a r ∧ h ≤ b r := fun r hr hlt => by
    by_contra hno
    linarith [csInf_le hB_bdd (show r ∈ B from ⟨hr, hno⟩)]
  have hcont_r₀ : s 1 ≤ s r₀ ∧ 0 ≤ deriv s r₀ ∧ a 1 ≤ a r₀ ∧ h ≤ b r₀ := by
    by_cases heq : r₀ = 1
    · rw [heq]; exact ⟨le_refl _, by rw [hds1], le_refl _, by rw [hb1]⟩
    · have hgt : 1 < r₀ := lt_of_le_of_ne hr₀_ge1 (Ne.symm heq)
      have hlim : Tendsto (fun n : ℕ => r₀ - (r₀ - 1) / ((n : ℝ) + 2)) atTop (𝓝 r₀) := by
        simpa using (tendsto_const_nhds (x := r₀)).sub ((tendsto_const_nhds (x := r₀ - 1)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      have hmem_n : ∀ n : ℕ, 1 ≤ r₀ - (r₀ - 1) / ((n : ℝ) + 2) ∧ r₀ - (r₀ - 1) / ((n : ℝ) + 2) < r₀ := fun n => by
        have hp : 0 < (r₀ - 1) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        have hl : (r₀ - 1) / ((n : ℝ) + 2) < r₀ - 1 := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by linarith, by linarith⟩
      exact ⟨ge_of_tendsto' (hs_c.continuousAt.tendsto.comp hlim) fun n => (hgood _ (hmem_n n).1 (hmem_n n).2).1,
        ge_of_tendsto' (hds_c.continuousAt.tendsto.comp hlim) fun n => (hgood _ (hmem_n n).1 (hmem_n n).2).2.1,
        ge_of_tendsto' (ha_c.continuousAt.tendsto.comp hlim) fun n => (hgood _ (hmem_n n).1 (hmem_n n).2).2.2.1,
        ge_of_tendsto' (hb_c.continuousAt.tendsto.comp hlim) fun n => (hgood _ (hmem_n n).1 (hmem_n n).2).2.2.2⟩
  obtain ⟨ε, hε_pos, hstep⟩ := radial_ext_local_step hr₀_ge1 hs1_lo ha1 hq1
    hs_d hds_d ha_d hb_d hs_c hds_c ha_c hb_c hrs_hd hra_hd hs_ode hb_ode ha1_lt hcont_r₀
  have hlb : r₀ + ε ≤ r₀ := le_csInf hB_ne fun r hr => by
    by_contra hlt; push Not at hlt
    by_cases h1 : r < r₀
    · exact hr.2 (hgood r hr.1 h1)
    · exact hr.2 (hstep r ⟨by linarith, hlt.le⟩)
  linarith

/-- Finite-time blowup for a radial C^2 solution (s, a, b) on [1, ∞) satisfying:
  s''(r) + s'(r)/r ≥ 2 * s(r) * (a(r)^2 + (K^2/2) * (s(r) - 1))  whenever s(r) > 0,
  a'(r) + a(r)/r = b(r),
  b'(r) = s(r) * a(r),
with s(1) ∈ (1/2, 1], s'(1) = 0, 0 < a(1) < h, b(1) = h > 0, and a(1)^2 + (K^2/2)*(s(1) - 1) ≥ 0. -/
lemma no_global_radial_ext {K h : ℝ} {s a b : ℝ → ℝ}
    (hK : 1 ≤ K) (hh : 0 < h)
    (hs_diff : ContDiff ℝ 2 s) (ha_diff : ContDiff ℝ 1 a) (hb_diff : ContDiff ℝ 1 b)
    (hs1_lo : 1 / 2 < s 1) (_hs1_hi : s 1 ≤ 1)
    (hds1 : deriv s 1 = 0)
    (ha1 : 0 < a 1) (ha1_lt : a 1 < h) (hb1 : b 1 = h)
    (hq1 : 0 ≤ a 1 ^ 2 + K ^ 2 / 2 * (s 1 - 1))
    (hs_ode : ∀ r : ℝ, 1 ≤ r → 1 / 2 < s r →
      2 * s r * (a r ^ 2 + K ^ 2 / 2 * (s r - 1)) ≤ deriv (deriv s) r + deriv s r / r)
    (ha_ode : ∀ r : ℝ, 1 ≤ r → 1 / 2 < s r → deriv a r + a r / r = b r)
    (hb_ode : ∀ r : ℝ, 1 ≤ r → 1 / 2 < s r → deriv b r = s r * a r) : False := by
  have hs_d : ∀ r : ℝ, DifferentiableAt ℝ s r := fun r => (hs_diff.differentiable (by norm_num)).differentiableAt
  have hds_diff : ContDiff ℝ 1 (deriv s) := ((contDiff_succ_iff_deriv (n := 1)).1 hs_diff).2.2
  have hds_d : ∀ r : ℝ, DifferentiableAt ℝ (deriv s) r := fun r => (hds_diff.differentiable (by norm_num)).differentiableAt
  have ha_d : ∀ r : ℝ, DifferentiableAt ℝ a r := fun r => (ha_diff.differentiable (by norm_num)).differentiableAt
  have hb_d : ∀ r : ℝ, DifferentiableAt ℝ b r := fun r => (hb_diff.differentiable (by norm_num)).differentiableAt
  have hs_c : Continuous s := hs_diff.continuous
  have hds_c : Continuous (deriv s) := hds_diff.continuous
  have ha_c : Continuous a := ha_diff.continuous
  have hb_c : Continuous b := hb_diff.continuous
  have hrs_hd : ∀ r : ℝ, HasDerivAt (fun x => x * deriv s x) (deriv s r + r * deriv (deriv s) r) r := fun r =>
    ((hasDerivAt_id r).mul (hds_d r).hasDerivAt).congr_deriv (by simp)
  have hra_hd : ∀ r : ℝ, 1 ≤ r → 1 / 2 < s r → HasDerivAt (fun x => x * (a x - a 1)) (r * b r - a 1) r := fun r hr hsr => by
    refine ((hasDerivAt_id r).mul ((ha_d r).hasDerivAt.sub (hasDerivAt_const r (a 1)))).congr_deriv ?_
    have hmul : r * (deriv a r + a r / r) = r * b r := congrArg (r * ·) (ha_ode r hr hsr)
    rw [mul_add, mul_div_cancel₀ _ (by linarith : r ≠ 0)] at hmul
    change 1 * (a r - a 1) + r * (deriv a r - 0) = r * b r - a 1
    linarith
  have hstay := radial_ext_stay hs1_lo hds1 ha1 ha1_lt hb1 hq1
    hs_d hds_d ha_d hb_d hs_c hds_c ha_c hb_c hrs_hd hra_hd hs_ode hb_ode
  have hra_quad : ∀ r : ℝ, 1 ≤ r → h / 2 * (r ^ 2 - 1) ≤ r * a r := fun r hr => by
    set G1 : ℝ → ℝ := fun y => y * a y - h / 2 * (y ^ 2 - 1)
    have hG1_d : ∀ x : ℝ, DifferentiableAt ℝ G1 x := fun x =>
      ((hasDerivAt_id x).mul (ha_d x).hasDerivAt).differentiableAt.sub
        ((((hasDerivAt_id x).pow 2).sub (hasDerivAt_const x (1 : ℝ))).const_mul (h / 2)).differentiableAt
    have hsub : (0 : ℝ) * (r - 1) ≤ G1 r - G1 1 :=
      sub_ge_of_deriv_ge (g := G1) hG1_d
        ((continuous_id.mul ha_c).sub (continuous_const.mul ((continuous_id.pow 2).sub continuous_const))) hr
        fun x hx => by
          have ha' : HasDerivAt (fun y => y * a y) (x * b x) x := by
            refine ((hasDerivAt_id x).mul (ha_d x).hasDerivAt).congr_deriv ?_
            have hmul := congrArg (x * ·) (ha_ode x hx.1 (hs1_lo.trans_le (hstay x hx.1).1))
            rw [mul_add, mul_div_cancel₀ _ (by linarith [hx.1] : x ≠ 0)] at hmul
            change 1 * a x + x * deriv a x = x * b x; linarith
          have hd : HasDerivAt G1 (x * b x - h * x) x :=
            (ha'.sub ((((hasDerivAt_id x).pow 2).sub (hasDerivAt_const x (1 : ℝ))).const_mul (h / 2))).congr_deriv (by simp; ring)
          rw [hd.deriv]; nlinarith [(hstay x hx.1).2.2.2, hx.1]
    have hG1_1 : 0 ≤ G1 1 := by change 0 ≤ 1 * a 1 - h / 2 * (1 ^ 2 - 1); linarith
    change (0 : ℝ) * (r - 1) ≤ (r * a r - h / 2 * (r ^ 2 - 1)) - (1 * a 1 - h / 2 * (1 ^ 2 - 1)) at hsub
    linarith
  have ha_lin : ∀ r : ℝ, 2 ≤ r → h / 4 * r ≤ a r := fun r hr => by
    have hq := hra_quad r (by linarith)
    have h1 : 1 / 2 * r ^ 2 ≤ r ^ 2 - 1 := by nlinarith
    have h2 : h / 2 * (1 / 2 * r ^ 2) ≤ h / 2 * (r ^ 2 - 1) := mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith
  set R₁ := max 2 (4 * K / h)
  have hR₁_ge2 : 2 ≤ R₁ := le_max_left _ _
  have hR₁_K : 4 * K / h ≤ R₁ := le_max_right _ _
  have hrs_grow : ∀ r : ℝ, R₁ ≤ r → K ^ 2 / 4 * (r ^ 2 - R₁ ^ 2) ≤ r * deriv s r := fun r hr => by
    set G2 : ℝ → ℝ := fun y => y * deriv s y - K ^ 2 / 4 * (y ^ 2 - R₁ ^ 2)
    have hG2_d : ∀ x : ℝ, DifferentiableAt ℝ G2 x := fun x =>
      (hrs_hd x).differentiableAt.sub
        ((((hasDerivAt_id x).pow 2).sub (hasDerivAt_const x (R₁ ^ 2))).const_mul (K ^ 2 / 4)).differentiableAt
    have hsub : (0 : ℝ) * (r - R₁) ≤ G2 r - G2 R₁ :=
      sub_ge_of_deriv_ge (g := G2) hG2_d
        ((continuous_id.mul hds_c).sub (continuous_const.mul ((continuous_id.pow 2).sub continuous_const))) hr
        fun x hx => by
          have hx2 : 2 ≤ x := hR₁_ge2.trans hx.1
          have hx1 : 1 ≤ x := by linarith
          have hd : HasDerivAt G2 ((deriv s x + x * deriv (deriv s) x) - K ^ 2 / 2 * x) x :=
            ((hrs_hd x).sub ((((hasDerivAt_id x).pow 2).sub (hasDerivAt_const x (R₁ ^ 2))).const_mul (K ^ 2 / 4))).congr_deriv (by simp; ring)
          rw [hd.deriv]
          have hsx : 1 / 2 < s x := hs1_lo.trans_le (hstay x hx1).1
          have hax : K ≤ a x := by
            have h1 : 4 * K ≤ R₁ * h := (div_le_iff₀ hh).1 hR₁_K
            have h2 : h / 4 * R₁ ≤ h / 4 * x := mul_le_mul_of_nonneg_left hx.1 (by linarith)
            linarith [ha_lin x hx2]
          have hmul := mul_le_mul_of_nonneg_left (hs_ode x hx1 (by linarith)) (by linarith : 0 ≤ x)
          have hlhs_eq : x * (deriv (deriv s) x + deriv s x / x) = deriv s x + x * deriv (deriv s) x := by
            rw [mul_add, mul_div_cancel₀ _ (by linarith : x ≠ 0)]; ring
          rw [hlhs_eq] at hmul
          have hq_lb : 3 / 4 * K ^ 2 ≤ a x ^ 2 + K ^ 2 / 2 * (s x - 1) := by
            have ha2 : K ^ 2 ≤ a x ^ 2 := by nlinarith [hax, hK]
            have hs2 : -(K ^ 2 / 4) ≤ K ^ 2 / 2 * (s x - 1) := by nlinarith [hsx, sq_nonneg K]
            linarith
          have h2s : K ^ 2 / 2 ≤ 2 * s x * (a x ^ 2 + K ^ 2 / 2 * (s x - 1)) := by
            have := mul_le_mul_of_nonneg_left hq_lb (by linarith : 0 ≤ 2 * s x)
            nlinarith [hsx, sq_nonneg K]
          nlinarith [mul_le_mul_of_nonneg_left h2s (by linarith : 0 ≤ x)]
    have h0 : 0 ≤ R₁ * deriv s R₁ := mul_nonneg (by linarith) (hstay R₁ (by linarith)).2.1
    change (0 : ℝ) * (r - R₁) ≤ (r * deriv s r - K ^ 2 / 4 * (r ^ 2 - R₁ ^ 2)) - (R₁ * deriv s R₁ - K ^ 2 / 4 * (R₁ ^ 2 - R₁ ^ 2)) at hsub
    linarith
  set R₂ := 2 * R₁ + 16 / K ^ 2
  have hR₂_ge : 2 * R₁ ≤ R₂ := by
    have : 0 < 16 / K ^ 2 := div_pos (by norm_num) (sq_pos_of_pos (by linarith)); linarith
  have hs_R₂ : 2 ≤ s R₂ := by
    have hsub := sub_ge_of_deriv_ge hs_d hs_c hR₂_ge (c := K ^ 2 / 8) fun x hx => by
      have hg := hrs_grow x (by linarith [hx.1])
      have h1 : 3 / 4 * x ^ 2 ≤ x ^ 2 - R₁ ^ 2 := by nlinarith [hx.1]
      have h2 : K ^ 2 / 4 * (3 / 4 * x ^ 2) ≤ K ^ 2 / 4 * (x ^ 2 - R₁ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hx_pos : 0 < x := by linarith [hx.1, hR₁_ge2]
      have hx_ge1 : 1 ≤ x := by linarith [hx.1, hR₁_ge2]
      have hd1 : K ^ 2 / 8 * x ≤ deriv s x := by nlinarith [sq_nonneg K]
      nlinarith [sq_nonneg K]
    have hmul : K ^ 2 / 8 * (R₂ - 2 * R₁) = 2 := by
      unfold R₂; field_simp [show K ≠ 0 by linarith]; ring
    linarith [(hstay (2 * R₁) (by linarith)).1, hs1_lo]
  have hR₂_pos : 0 < R₂ := by linarith
  have hR₂_ge1 : 1 ≤ R₂ := by linarith
  set u : ℝ → ℝ := fun t => s (Real.exp t)
  have hu_diff : ContDiff ℝ 2 u := hs_diff.comp Real.contDiff_exp
  have hdu_eq : ∀ t : ℝ, deriv u t = Real.exp t * deriv s (Real.exp t) := fun t => by
    change deriv (s ∘ Real.exp) t = _
    rw [((hs_d (Real.exp t)).hasDerivAt.comp t (Real.hasDerivAt_exp t)).deriv]; ring
  have hd2u_eq : ∀ t : ℝ, deriv (deriv u) t = Real.exp t ^ 2 * (deriv (deriv s) (Real.exp t) + deriv s (Real.exp t) / Real.exp t) := fun t => by
    rw [show deriv u = fun x => Real.exp x * deriv s (Real.exp x) from funext hdu_eq]
    have hd : HasDerivAt (fun x => Real.exp x * deriv s (Real.exp x))
        (Real.exp t * deriv s (Real.exp t) + Real.exp t * (deriv (deriv s) (Real.exp t) * Real.exp t)) t :=
      (Real.hasDerivAt_exp t).mul ((hds_d (Real.exp t)).hasDerivAt.comp t (Real.hasDerivAt_exp t))
    exact hd.deriv.trans (by field_simp [(Real.exp_pos t).ne']; ring)
  refine no_global_superquad (u := u) (A := K ^ 2 / 4) (t₀ := Real.log R₂) (by positivity) hu_diff ?_ ?_ ?_
  · show 2 ≤ s (Real.exp (Real.log R₂)); rw [Real.exp_log hR₂_pos]; exact hs_R₂
  · rw [hdu_eq, Real.exp_log hR₂_pos]; exact mul_nonneg hR₂_pos.le (hstay R₂ hR₂_ge1).2.1
  · intro t ht
    have hrt : R₂ ≤ Real.exp t := by rw [← Real.exp_log hR₂_pos]; exact Real.exp_le_exp.2 ht
    have hr1 : 1 ≤ Real.exp t := hR₂_ge1.trans hrt
    have hs_ge2 : 2 ≤ s (Real.exp t) := by
      have hsub := sub_ge_of_deriv_ge hs_d hs_c hrt (c := 0) fun x hx => (hstay x (hR₂_ge1.trans hx.1)).2.1
      linarith [hs_R₂]
    rw [hd2u_eq]
    have hode := hs_ode (Real.exp t) hr1 (by linarith)
    have hbase : K ^ 2 / 4 * s (Real.exp t) ^ 2 ≤ 2 * s (Real.exp t) * (a (Real.exp t) ^ 2 + K ^ 2 / 2 * (s (Real.exp t) - 1)) := by
      have h2 := mul_le_mul_of_nonneg_left (show s (Real.exp t) / 2 ≤ s (Real.exp t) - 1 by linarith) (show (0 : ℝ) ≤ K ^ 2 / 2 by positivity)
      nlinarith [sq_nonneg (a (Real.exp t))]
    nlinarith [hbase.trans hode, show (1 : ℝ) ≤ Real.exp t ^ 2 by nlinarith,
      mul_nonneg (by positivity : 0 ≤ K ^ 2 / 4) (sq_nonneg (s (Real.exp t)))]

end SingleWellRefute
