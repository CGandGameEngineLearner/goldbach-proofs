import Conjectures.EdgePublic.GeoDesignCodeProduct.Legendre

namespace GeoDCP

open MeasureTheory Complex Filter Topology Set
open scoped FourierTransform RealInnerProductSpace ContDiff

/-! ### Part 2: Discrete Legendre Laplacian, smooth even lift, and Schwartz radial bump -/

noncomputable def lapL (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  g m - (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) * g (m + 1) -
    if m = 0 then 0 else ((m : ℝ) / (2 * (m : ℝ) + 1)) * g (m - 1)

lemma lapL_sum_id {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (g : ℕ → ℝ) (M : ℕ) (hsupp : ∀ m > M, g m = 0) (u : ℝ) :
    (1 - u) * ∑ m ∈ Finset.range (M + 1), (2 * (m : ℝ) + 1) * g m * P m u =
    ∑ m ∈ Finset.range (M + 2), (2 * (m : ℝ) + 1) * lapL g m * P m u := by
  have huP : ∀ m : ℕ, (2 * (m : ℝ) + 1) * u * P m u =
      ((m : ℝ) + 1) * P (m + 1) u + (if m = 0 then 0 else (m : ℝ) * P (m - 1) u) := by
    intro m; cases m with
    | zero => simp [h0 u, h1 u]
    | succ r =>
      have := hrec r u
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; linarith
  have hLHS : (1 - u) * ∑ m ∈ Finset.range (M + 1), (2 * (m : ℝ) + 1) * g m * P m u =
      (∑ m ∈ Finset.range (M + 2), (2 * (m : ℝ) + 1) * g m * P m u) -
      (∑ m ∈ Finset.range (M + 1), ((m : ℝ) + 1) * g m * P (m + 1) u) -
      (∑ m ∈ Finset.range (M + 1), (if m = 0 then 0 else (m : ℝ) * g m * P (m - 1) u)) := by
    rw [sub_mul, one_mul, Finset.mul_sum, show ∑ m ∈ Finset.range (M + 1), (2 * (m : ℝ) + 1) * g m * P m u =
      ∑ m ∈ Finset.range (M + 2), (2 * (m : ℝ) + 1) * g m * P m u by
        symm; rw [Finset.sum_range_succ, hsupp (M + 1) (by omega), mul_zero, zero_mul, add_zero]]
    have hsplit : ∑ m ∈ Finset.range (M + 1), u * ((2 * (m : ℝ) + 1) * g m * P m u) =
        (∑ m ∈ Finset.range (M + 1), ((m : ℝ) + 1) * g m * P (m + 1) u) +
        (∑ m ∈ Finset.range (M + 1), (if m = 0 then 0 else (m : ℝ) * g m * P (m - 1) u)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have := huP m
      split_ifs at this ⊢ <;> linear_combination g m * this
    linarith
  have hs1 : ∑ m ∈ Finset.range (M + 1), ((m : ℝ) + 1) * g m * P (m + 1) u =
      ∑ m ∈ Finset.range (M + 2), (if m = 0 then 0 else (m : ℝ) * g (m - 1) * P m u) := by
    symm; rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m _ => by push_cast; ring
  have hs2 : ∑ m ∈ Finset.range (M + 1), (if m = 0 then 0 else (m : ℝ) * g m * P (m - 1) u) =
      ∑ m ∈ Finset.range (M + 2), ((m : ℝ) + 1) * g (m + 1) * P m u := by
    have hdrop : ∑ m ∈ Finset.range (M + 1), (if m = 0 then 0 else (m : ℝ) * g m * P (m - 1) u) =
        ∑ m ∈ Finset.range M, ((m : ℝ) + 1) * g (m + 1) * P m u := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun m _ => by push_cast; ring
    rw [hdrop, Finset.sum_range_succ, Finset.sum_range_succ,
      hsupp (M + 1) (by omega), hsupp (M + 2) (by omega)]
    ring
  rw [hLHS, hs1, hs2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp [lapL]
  have hne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  split_ifs <;> field_simp <;> ring

lemma lapL_iter_sum_id {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (R : ℕ) (g : ℕ → ℝ) (M : ℕ) (hsupp : ∀ m > M, g m = 0) (u : ℝ) :
    (1 - u) ^ R * ∑ m ∈ Finset.range (M + 1), (2 * (m : ℝ) + 1) * g m * P m u =
    ∑ m ∈ Finset.range (M + R + 1), (2 * (m : ℝ) + 1) * (lapL^[R] g) m * P m u := by
  induction R generalizing g M with
  | zero => simp
  | succ r ih =>
    have hsupp1 : ∀ m > M + 1, lapL g m = 0 := fun m hm => by
      dsimp [lapL]
      rw [hsupp m (by omega), hsupp (m + 1) (by omega)]
      split_ifs with h
      · ring
      · rw [hsupp (m - 1) (by omega)]; ring
    have hstep := lapL_sum_id h0 h1 hrec g M hsupp u
    have hih := ih (lapL g) (M + 1) hsupp1
    rw [Function.iterate_succ_apply]
    calc (1 - u) ^ (r + 1) * ∑ m ∈ Finset.range (M + 1), (2 * (m : ℝ) + 1) * g m * P m u
        = (1 - u) ^ r * ((1 - u) * ∑ m ∈ Finset.range (M + 1), (2 * (m : ℝ) + 1) * g m * P m u) := by ring
      _ = (1 - u) ^ r * ∑ m ∈ Finset.range (M + 1 + 1), (2 * (m : ℝ) + 1) * lapL g m * P m u := by rw [hstep]
      _ = ∑ m ∈ Finset.range (M + 1 + r + 1), (2 * (m : ℝ) + 1) * (lapL^[r] (lapL g)) m * P m u := hih
      _ = ∑ m ∈ Finset.range (M + (r + 1) + 1), (2 * (m : ℝ) + 1) * (lapL^[r] (lapL g)) m * P m u := by
          rw [show M + 1 + r + 1 = M + (r + 1) + 1 by omega]

/-- Smooth even integral lift of `lapL` on shifted points `t = m + 1/2`. -/
noncomputable def lapLFn (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2) * (∫ s in (0 : ℝ)..1, (1 - s) * (deriv (deriv h) (t + s) + deriv (deriv h) (t - s))) -
  (1 / 4) * (∫ s in (0 : ℝ)..1, ∫ v in (-1 : ℝ)..1, deriv (deriv h) (s + v * t))

lemma lapLFn_eq_lapL {h : ℝ → ℝ} (heven : ∀ x, h (-x) = h x) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) h) (m : ℕ) :
    lapLFn h ((m : ℝ) + 1 / 2) = lapL (fun k => h ((k : ℝ) + 1 / 2)) m := by
  have hd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := (contDiff_infty_iff_deriv.1 hsmooth).2
  have hd2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv h)) := (contDiff_infty_iff_deriv.1 hd1).2
  have hc1 : Continuous (deriv h) := hd1.continuous
  have hc2 : Continuous (deriv (deriv h)) := hd2.continuous
  have hdiff_h : ∀ x, HasDerivAt h (deriv h x) x := fun x =>
    (hsmooth.differentiable (by simp) x).hasDerivAt
  have hdiff_d1 : ∀ x, HasDerivAt (deriv h) (deriv (deriv h) x) x := fun x =>
    (hd1.differentiable (by simp) x).hasDerivAt
  have hodd : ∀ x, deriv h (-x) = -deriv h x := fun x => by
    have h1 := (hdiff_h (-x)).comp x (hasDerivAt_neg x)
    have heq : (h ∘ Neg.neg) = h := funext heven
    rw [heq] at h1
    have := h1.unique (hdiff_h x)
    linarith
  have hI1 : ∀ t : ℝ, ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv h) (t + s) =
      h (t + 1) - h t - deriv h t := by
    intro t
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => (1 - x) * deriv h (t + x) + h (t + x))
          ((1 - s) * deriv (deriv h) (t + s)) s := by
      intro s _
      have ha : HasDerivAt (fun x => 1 - x) (-1) s := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      have hb : HasDerivAt (fun x => deriv h (t + x)) (deriv (deriv h) (t + s)) s :=
        ((hdiff_d1 (t + s)).comp s ((hasDerivAt_id s).const_add t)).congr_deriv (by ring)
      have hc : HasDerivAt (fun x => h (t + x)) (deriv h (t + s)) s :=
        ((hdiff_h (t + s)).comp s ((hasDerivAt_id s).const_add t)).congr_deriv (by ring)
      exact ((ha.mul hb).add hc).congr_deriv (by ring)
    have hci : Continuous (fun s => (1 - s) * deriv (deriv h) (t + s)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable (μ := volume) 0 1)]
    simp; ring
  have hI2 : ∀ t : ℝ, ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv h) (t - s) =
      h (t - 1) - h t + deriv h t := by
    intro t
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => -(1 - x) * deriv h (t - x) + h (t - x))
          ((1 - s) * deriv (deriv h) (t - s)) s := by
      intro s _
      have ha : HasDerivAt (fun x => -(1 - x)) 1 s :=
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).neg).congr_deriv (by ring)
      have hb : HasDerivAt (fun x => deriv h (t - x)) (-deriv (deriv h) (t - s)) s :=
        ((hdiff_d1 (t - s)).comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))).congr_deriv (by ring)
      have hc : HasDerivAt (fun x => h (t - x)) (-deriv h (t - s)) s :=
        ((hdiff_h (t - s)).comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))).congr_deriv (by ring)
      exact ((ha.mul hb).add hc).congr_deriv (by ring)
    have hci : Continuous (fun s => (1 - s) * deriv (deriv h) (t - s)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable (μ := volume) 0 1)]
    simp; ring
  have hI3 : ∀ t : ℝ, t * ∫ s in (0 : ℝ)..1, ∫ v in (-1 : ℝ)..1, deriv (deriv h) (s + v * t) =
      h (t + 1) - h (t - 1) := by
    intro t
    have hinner : ∀ s : ℝ, t * ∫ v in (-1 : ℝ)..1, deriv (deriv h) (s + v * t) =
        deriv h (s + t) - deriv h (s - t) := fun s => by
      have hd : ∀ v ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun x => deriv h (s + x * t)) (t * deriv (deriv h) (s + v * t)) v := by
        intro v _
        have hx : HasDerivAt (fun x => s + x * t) t v :=
          (((hasDerivAt_id v).mul_const t).const_add s).congr_deriv (one_mul t)
        have hcomp := (hdiff_d1 (s + v * t)).comp v hx
        exact hcomp.congr_deriv (mul_comm _ _)
      have hci : Continuous (fun v => t * deriv (deriv h) (s + v * t)) := by fun_prop
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable (μ := volume) (-1) 1)]
      simp [sub_eq_add_neg]
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => h (x + t) - h (x - t)) (deriv h (s + t) - deriv h (s - t)) s := by
      intro s _
      have ha : HasDerivAt (fun x => h (x + t)) (deriv h (s + t)) s :=
        ((hdiff_h (s + t)).comp s ((hasDerivAt_id s).add_const t)).congr_deriv (by ring)
      have hb : HasDerivAt (fun x => h (x - t)) (deriv h (s - t)) s :=
        ((hdiff_h (s - t)).comp s ((hasDerivAt_id s).sub_const t)).congr_deriv (by ring)
      exact ha.sub hb
    have hci : Continuous (fun s => deriv h (s + t) - deriv h (s - t)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable (μ := volume) 0 1)]
    have he1 : h (0 - t) = h t := by rw [zero_sub, heven t]
    have he2 : h (1 - t) = h (t - 1) := by rw [← heven (t - 1)]; ring_nf
    rw [zero_add, he1, he2, add_comm (1 : ℝ) t]; ring
  set t : ℝ := (m : ℝ) + 1 / 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_ne : t ≠ 0 := ht_pos.ne'
  dsimp [lapLFn]
  have h1c : Continuous (fun s => (1 - s) * deriv (deriv h) (t + s)) := by fun_prop
  have h2c : Continuous (fun s => (1 - s) * deriv (deriv h) (t - s)) := by fun_prop
  have hsp : ∫ s in (0 : ℝ)..1, (1 - s) * (deriv (deriv h) (t + s) + deriv (deriv h) (t - s)) =
      (∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv h) (t + s)) +
      (∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv h) (t - s)) := by
    have hfn : (fun s => (1 - s) * (deriv (deriv h) (t + s) + deriv (deriv h) (t - s))) =
        fun s => (1 - s) * deriv (deriv h) (t + s) + (1 - s) * deriv (deriv h) (t - s) := by ext s; ring
    rw [hfn, intervalIntegral.integral_add (h1c.intervalIntegrable (μ := volume) 0 1) (h2c.intervalIntegrable (μ := volume) 0 1)]
  rw [hsp, hI1 t, hI2 t]
  have h3 := eq_div_of_mul_eq ht_ne (by linarith [hI3 t] :
    (∫ s in (0 : ℝ)..1, ∫ v in (-1 : ℝ)..1, deriv (deriv h) (s + v * t)) * t = h (t + 1) - h (t - 1))
  rw [h3]
  dsimp [lapL]
  have htp : t + 1 = ((m + 1 : ℕ) : ℝ) + 1 / 2 := by dsimp [t]; push_cast; ring
  rw [htp]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, ↓reduceIte, sub_zero]
    have ht0 : t = 1 / 2 := by dsimp [t]; ring
    have ht1 : t - 1 = -(1 / 2) := by dsimp [t]; ring
    have hev : h (t - 1) = h (1 / 2) := by rw [ht1, heven]
    rw [hev, ht0]; ring
  | succ r =>
    have htm : t - 1 = (r : ℝ) + 1 / 2 := by dsimp [t]; push_cast; ring
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [htm]
    have hden : 2 * ((r + 1 : ℕ) : ℝ) + 1 = 2 * t := by dsimp [t]; push_cast; ring
    rw [hden]
    have ht1 : ((r + 1 : ℕ) : ℝ) + 1 / 2 = t := rfl
    have ht2 : ((r + 1 : ℕ) : ℝ) + 1 = t + 1 / 2 := by dsimp [t]; ring
    have ht3 : ((r + 1 : ℕ) : ℝ) = t - 1 / 2 := by dsimp [t]; ring
    rw [ht1, ht2, ht3]
    field_simp; ring

private noncomputable def lapT1 (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) * (g (t + s) + g (t - s))

private noncomputable def lapT2 (k : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ v in (-1 : ℝ)..1, v ^ k * g (s + v * t)

private lemma hasDerivAt_lapT1 {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a : ℝ) :
    HasDerivAt (lapT1 g) (lapT1 (deriv g) a) a := by
  have hcg : Continuous (deriv g) := (contDiff_infty_iff_deriv.1 hg).2.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a - 2) (b := a + 2)).exists_bound_of_continuousOn hcg.continuousOn
  have hbound : ∀ x ∈ Metric.ball a 1, ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - s) * (deriv g (x + s) + deriv g (x - s))‖ ≤ 2 * max M 0 := by
    intro x hx s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h1s : |1 - s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hxp : x + s ∈ Set.Icc (a - 2) (a + 2) :=
      ⟨by linarith [(abs_lt.1 hx).1, hs.1], by linarith [(abs_lt.1 hx).2, hs.2]⟩
    have hxm : x - s ∈ Set.Icc (a - 2) (a + 2) :=
      ⟨by linarith [(abs_lt.1 hx).1, hs.2], by linarith [(abs_lt.1 hx).2, hs.1]⟩
    have hb1 : ‖deriv g (x + s)‖ ≤ max M 0 := (hM _ hxp).trans (le_max_left _ _)
    have hb2 : ‖deriv g (x - s)‖ ≤ max M 0 := (hM _ hxm).trans (le_max_left _ _)
    rw [norm_mul, Real.norm_eq_abs]
    calc |1 - s| * ‖deriv g (x + s) + deriv g (x - s)‖
        ≤ 1 * (‖deriv g (x + s)‖ + ‖deriv g (x - s)‖) :=
          mul_le_mul h1s (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 2 * max M 0 := by linarith
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s => (1 - s) * (g (x + s) + g (x - s)))
    (F' := fun x s => (1 - s) * (deriv g (x + s) + deriv g (x - s)))
    (bound := fun _ => 2 * max M 0)
    (s := Metric.ball a 1) (Metric.ball_mem_nhds a one_pos)
    (Eventually.of_forall fun x => (by have := hg.continuous; fun_prop : Continuous _).aestronglyMeasurable)
    ((by have := hg.continuous; fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 1)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun s hs x hx => hbound x hx s hs)
    intervalIntegrable_const
    (ae_of_all _ fun s _ x _ => by
      have hda := ((hg.differentiable (by simp) (x + s)).hasDerivAt.comp x
        ((hasDerivAt_id x).add_const s)).congr_deriv (by ring)
      have hdb := ((hg.differentiable (by simp) (x - s)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const s)).congr_deriv (by ring)
      exact (hda.add hdb).const_mul (1 - s))).2

private lemma contDiff_nat_lapT1 (n : ℕ) : ∀ {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ n (lapT1 g) := by
  induction n with
  | zero =>
    intro g hg
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun a => (hasDerivAt_lapT1 hg a).differentiableAt.continuousAt)
  | succ m ih =>
    intro g hg
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun a => (hasDerivAt_lapT1 hg a).differentiableAt, by simp, ?_⟩
    have hdeq : deriv (lapT1 g) = lapT1 (deriv g) := funext fun a => (hasDerivAt_lapT1 hg a).deriv
    rw [hdeq]
    exact ih (contDiff_infty_iff_deriv.1 hg).2

private lemma contDiff_lapT1 {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (lapT1 g) :=
  contDiff_infty.2 fun n => contDiff_nat_lapT1 n hg

private lemma iteratedDeriv_lapT1 (j : ℕ) : ∀ {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
    iteratedDeriv j (lapT1 g) = lapT1 (iteratedDeriv j g) := by
  induction j with
  | zero => intro g _; simp
  | succ r ih =>
    intro g hg
    rw [iteratedDeriv_succ', show deriv (lapT1 g) = lapT1 (deriv g) from
      funext fun a => (hasDerivAt_lapT1 hg a).deriv, ih (contDiff_infty_iff_deriv.1 hg).2, ← iteratedDeriv_succ']

private lemma continuous_lapT2_inner (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ => ∫ v in (-1 : ℝ)..1, v ^ k * g (p.1 + v * p.2)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨s₀, t₀⟩
  let K : Set ℝ := Set.Icc (-(|s₀| + |t₀| + 3)) (|s₀| + |t₀| + 3)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn (s := K)
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => max M 0)
    (Eventually.of_forall fun p => (by fun_prop : Continuous _).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (s₀, t₀) one_pos) fun p hp =>
      ae_of_all _ fun v hv => by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
        have habv : |v| ≤ 1 := abs_le.2 ⟨hv.1.le, hv.2⟩
        have hs1 : |p.1| ≤ |s₀| + 1 := by linarith [abs_sub_abs_le_abs_sub p.1 s₀, abs_lt.1 hp.1]
        have ht1 : |p.2| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub p.2 t₀, abs_lt.1 hp.2]
        have hmem : p.1 + v * p.2 ∈ K := abs_le.1 <| by
          calc |p.1 + v * p.2| ≤ |p.1| + |v * p.2| := abs_add_le _ _
            _ = |p.1| + |v| * |p.2| := by rw [abs_mul]
            _ ≤ (|s₀| + 1) + 1 * (|t₀| + 1) := by
              linarith [mul_le_mul habv ht1 (abs_nonneg _) zero_le_one]
            _ ≤ |s₀| + |t₀| + 3 := by linarith
        rw [norm_mul, norm_pow, Real.norm_eq_abs]
        exact (mul_le_mul (pow_le_one₀ (abs_nonneg v) habv) ((hM _ hmem).trans (le_max_left _ _))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    intervalIntegrable_const
    (ae_of_all _ fun v _ => (by fun_prop : Continuous (fun p : ℝ × ℝ => v ^ k * g (p.1 + v * p.2))).continuousAt)

private lemma hasDerivAt_lapT2_inner (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (a M s : ℝ) (hM : ∀ z ∈ Set.Icc (-(|a| + 2)) (|a| + 2), ‖deriv g z‖ ≤ M)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {y : ℝ} (hy : y ∈ Metric.ball a 1) :
    HasDerivAt (fun x => ∫ v in (-1 : ℝ)..1, v ^ k * g (s + v * x))
      (∫ v in (-1 : ℝ)..1, v ^ (k + 1) * deriv g (s + v * y)) y := by
  have hcg : Continuous (deriv g) := (contDiff_infty_iff_deriv.1 hg).2.continuous
  have hcont_g : Continuous g := hg.continuous
  have hr : 0 < 1 - |y - a| := by rw [Metric.mem_ball, Real.dist_eq] at hy; linarith
  have hsub : Metric.ball y (1 - |y - a|) ⊆ Metric.ball a 1 := fun z hz => by
    rw [Metric.mem_ball, Real.dist_eq] at hz ⊢
    have := abs_sub_le z y a; linarith
  have hF_m : ∀ x, AEStronglyMeasurable (fun v => v ^ k * g (s + v * x)) (volume.restrict (Set.uIoc (-1 : ℝ) 1)) :=
    fun x => ((continuous_id.pow k).mul (hcont_g.comp (continuous_const.add (continuous_id.mul continuous_const)))).aestronglyMeasurable
  have hF_i : IntervalIntegrable (fun v => v ^ k * g (s + v * y)) volume (-1) 1 :=
    ((continuous_id.pow k).mul (hcont_g.comp (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable _ _
  have hF'_m : AEStronglyMeasurable (fun v => v ^ (k + 1) * deriv g (s + v * y)) (volume.restrict (Set.uIoc (-1 : ℝ) 1)) :=
    ((continuous_id.pow (k + 1)).mul (hcg.comp (continuous_const.add (continuous_id.mul continuous_const)))).aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x v => v ^ k * g (s + v * x))
    (F' := fun x v => v ^ (k + 1) * deriv g (s + v * x))
    (bound := fun _ => max M 0)
    (s := Metric.ball y (1 - |y - a|)) (Metric.ball_mem_nhds y hr)
    (Eventually.of_forall hF_m) hF_i hF'_m
    (ae_of_all _ fun v hv x hx => by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      have hx' := hsub hx
      rw [Metric.mem_ball, Real.dist_eq] at hx'
      have habv : |v| ≤ 1 := abs_le.2 ⟨hv.1.le, hv.2⟩
      have hyb : |x| ≤ |a| + 1 := by linarith [abs_sub_abs_le_abs_sub x a, abs_lt.1 hx']
      have hvy : |v * x| ≤ |a| + 1 := by
        rw [abs_mul]; exact (mul_le_mul habv hyb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hmem : s + v * x ∈ Set.Icc (-(|a| + 2)) (|a| + 2) :=
        ⟨by linarith [hs.1, (abs_le.1 hvy).1], by linarith [hs.2, (abs_le.1 hvy).2]⟩
      rw [norm_mul, norm_pow, Real.norm_eq_abs]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg v) habv) ((hM _ hmem).trans (le_max_left _ _))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    intervalIntegrable_const
    (ae_of_all _ fun v _ x _ => by
      have hdg := ((hg.differentiable (by simp) (s + v * x)).hasDerivAt.comp x
        ((((hasDerivAt_id x).const_mul v).const_add s).congr_deriv (mul_one v))).congr_deriv (mul_comm _ _)
      exact (hdg.const_mul (v ^ k)).congr_deriv (by rw [pow_succ]; ring))).2

private lemma hasDerivAt_lapT2_norm_bd (k : ℕ) {g : ℝ → ℝ} (a M : ℝ)
    (hM : ∀ z ∈ Set.Icc (-(|a| + 2)) (|a| + 2), ‖deriv g z‖ ≤ M) :
    ∀ s ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Metric.ball a 1,
      ‖∫ v in (-1 : ℝ)..1, v ^ (k + 1) * deriv g (s + v * y)‖ ≤ 2 * max M 0 := by
  intro s hs y hy
  rw [Set.uIoc_of_le zero_le_one] at hs
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hyb : |y| ≤ |a| + 1 := by linarith [abs_sub_abs_le_abs_sub y a, abs_lt.1 hy]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (C := max M 0) (f := fun v => v ^ (k + 1) * deriv g (s + v * y)) (fun v hv => by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      have habv : |v| ≤ 1 := abs_le.2 ⟨hv.1.le, hv.2⟩
      have hvy : |v * y| ≤ |a| + 1 := by
        rw [abs_mul]; exact (mul_le_mul habv hyb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hmem : s + v * y ∈ Set.Icc (-(|a| + 2)) (|a| + 2) :=
        ⟨by linarith [hs.1, (abs_le.1 hvy).1], by linarith [hs.2, (abs_le.1 hvy).2]⟩
      rw [norm_mul, norm_pow, Real.norm_eq_abs]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg v) habv) ((hM _ hmem).trans (le_max_left _ _))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at hb; linarith

private lemma hasDerivAt_lapT2 (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a : ℝ) :
    HasDerivAt (lapT2 k g) (lapT2 (k + 1) (deriv g) a) a := by
  have hcg : Continuous (deriv g) := (contDiff_infty_iff_deriv.1 hg).2.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcg.continuousOn
    (s := Set.Icc (-(|a| + 2)) (|a| + 2))
  let F : ℝ → ℝ → ℝ := fun y s => ∫ v in (-1 : ℝ)..1, v ^ k * g (s + v * y)
  let F' : ℝ → ℝ → ℝ := fun y s => ∫ v in (-1 : ℝ)..1, v ^ (k + 1) * deriv g (s + v * y)
  have hF_c : ∀ y, Continuous (F y) := fun y =>
    Continuous.comp (g := fun p : ℝ × ℝ => ∫ v in (-1 : ℝ)..1, v ^ k * g (p.1 + v * p.2))
      (f := fun s : ℝ => (s, y))
      (continuous_lapT2_inner k hg.continuous) (continuous_id.prodMk continuous_const)
  have hF'_c : ∀ y, Continuous (F' y) := fun y =>
    Continuous.comp (g := fun p : ℝ × ℝ => ∫ v in (-1 : ℝ)..1, v ^ (k + 1) * deriv g (p.1 + v * p.2))
      (f := fun s : ℝ => (s, y))
      (continuous_lapT2_inner (k + 1) hcg) (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := a) (a := (0 : ℝ)) (b := 1) (s := Metric.ball a 1)
    (bound := fun _ => 2 * max M 0)
    (Metric.ball_mem_nhds a one_pos)
    (Eventually.of_forall fun y => (hF_c y).aestronglyMeasurable)
    ((hF_c a).intervalIntegrable 0 1)
    (hF'_c a).aestronglyMeasurable
    (ae_of_all _ (hasDerivAt_lapT2_norm_bd k a M hM))
    intervalIntegrable_const
    (ae_of_all _ fun s hs y hy => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact hasDerivAt_lapT2_inner k hg a M s hM ⟨hs.1.le, hs.2⟩ hy)).2

private lemma contDiff_nat_lapT2 (n : ℕ) : ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ n (lapT2 k g) := by
  induction n with
  | zero =>
    intro k g hg
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun a => (hasDerivAt_lapT2 k hg a).differentiableAt.continuousAt)
  | succ m ih =>
    intro k g hg
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun a => (hasDerivAt_lapT2 k hg a).differentiableAt, by simp, ?_⟩
    have hdeq : deriv (lapT2 k g) = lapT2 (k + 1) (deriv g) := funext fun a => (hasDerivAt_lapT2 k hg a).deriv
    rw [hdeq]
    exact ih (k + 1) (contDiff_infty_iff_deriv.1 hg).2

private lemma contDiff_lapT2 (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (lapT2 k g) :=
  contDiff_infty.2 fun n => contDiff_nat_lapT2 n k hg

private lemma iteratedDeriv_lapT2 (j : ℕ) : ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
    iteratedDeriv j (lapT2 k g) = lapT2 (k + j) (iteratedDeriv j g) := by
  induction j with
  | zero => intro k g _; simp
  | succ r ih =>
    intro k g hg
    rw [iteratedDeriv_succ', show deriv (lapT2 k g) = lapT2 (k + 1) (deriv g) from
      funext fun a => (hasDerivAt_lapT2 k hg a).deriv, ih (k + 1) (contDiff_infty_iff_deriv.1 hg).2,
      show k + 1 + r = k + (r + 1) by omega, ← iteratedDeriv_succ']

/-- Properties preserved by `lapLFn`: even, smooth, and uniform derivative bound with constant `1`! -/
lemma lapLFn_even_smooth_bound {h : ℝ → ℝ} (heven : ∀ x, h (-x) = h x) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) h) :
    (∀ t, lapLFn h (-t) = lapLFn h t) ∧
    ContDiff ℝ (⊤ : ℕ∞) (lapLFn h) ∧
    (∀ j : ℕ, ∀ B : ℝ, 0 ≤ B → (∀ x, |iteratedDeriv (j + 2) h x| ≤ B) →
      ∀ t, |iteratedDeriv j (lapLFn h) t| ≤ B) := by
  have hd1_s : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := (contDiff_infty_iff_deriv.1 hsmooth).2
  have hd2_s : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv h)) := (contDiff_infty_iff_deriv.1 hd1_s).2
  have hd2_even : ∀ x, deriv (deriv h) (-x) = deriv (deriv h) x := by
    have hodd : ∀ x, deriv h (-x) = -deriv h x := fun x => by
      have hd := (hsmooth.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
      rw [show (h ∘ Neg.neg) = h from funext heven] at hd
      linarith [hd.unique (hsmooth.differentiable (by simp) x).hasDerivAt]
    intro x
    have hd := (hd1_s.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    rw [show (deriv h ∘ Neg.neg) = fun y => -deriv h y from funext hodd] at hd
    have h2 := ((hd1_s.differentiable (by simp) x).hasDerivAt.neg).unique hd
    linarith
  have hdef : lapLFn h = fun t => -(1 / 2) * lapT1 (deriv (deriv h)) t - (1 / 4) * lapT2 0 (deriv (deriv h)) t := by
    ext t; simp [lapLFn, lapT1, lapT2]
  have h1_even : ∀ t, lapLFn h (-t) = lapLFn h t := fun t => by
    dsimp [lapLFn]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [show -t + s = -(t - s) by ring, show -t - s = -(t + s) by ring, hd2_even, hd2_even, add_comm]
    · congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hneg := intervalIntegral.integral_comp_neg (fun v : ℝ => deriv (deriv h) (s + v * t)) (a := (-1 : ℝ)) (b := 1)
      simp only [neg_neg] at hneg
      have hrew : (fun v : ℝ => deriv (deriv h) (s + v * -t)) = fun v => deriv (deriv h) (s + -v * t) := by
        ext v; ring_nf
      rw [hrew, hneg]
  have h1_smooth : ContDiff ℝ (⊤ : ℕ∞) (lapLFn h) := by
    rw [hdef]
    exact (contDiff_const.mul (contDiff_lapT1 hd2_s)).sub (contDiff_const.mul (contDiff_lapT2 0 hd2_s))
  refine ⟨h1_even, h1_smooth, fun j B hB hbd t => ?_⟩
  have hit_eq : iteratedDeriv j (deriv (deriv h)) = iteratedDeriv (j + 2) h := by
    rw [show iteratedDeriv (j + 2) h = iteratedDeriv (j + 1) (deriv h) from iteratedDeriv_succ' ..,
      show iteratedDeriv (j + 1) (deriv h) = iteratedDeriv j (deriv (deriv h)) from iteratedDeriv_succ' ..]
  have hbd' : ∀ x, |iteratedDeriv j (deriv (deriv h)) x| ≤ B := fun x => by
    rw [hit_eq]; exact hbd x
  have hc_it : Continuous (iteratedDeriv j (deriv (deriv h))) :=
    (hd2_s.continuous_iteratedDeriv j (by simp))
  have hderiv_sum : iteratedDeriv j (lapLFn h) t =
      -(1 / 2) * lapT1 (iteratedDeriv j (deriv (deriv h))) t -
      (1 / 4) * lapT2 j (iteratedDeriv j (deriv (deriv h))) t := by
    have h1 := ((contDiff_lapT1 hd2_s).contDiffAt (x := t)).of_le (by simp : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    have h2 := ((contDiff_lapT2 0 hd2_s).contDiffAt (x := t)).of_le (by simp : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    rw [hdef]
    change iteratedDeriv j ((fun x => -(1 / 2) * lapT1 (deriv (deriv h)) x) -
      (fun x => (1 / 4) * lapT2 0 (deriv (deriv h)) x)) t = _
    rw [iteratedDeriv_sub (contDiffAt_const.mul h1) (contDiffAt_const.mul h2),
      iteratedDeriv_const_mul (-(1 / 2) : ℝ) h1, iteratedDeriv_const_mul (1 / 4 : ℝ) h2,
      iteratedDeriv_lapT1 j hd2_s, iteratedDeriv_lapT2 j 0 hd2_s, zero_add]
  rw [hderiv_sum]
  have hb1 : |lapT1 (iteratedDeriv j (deriv (deriv h))) t| ≤ B := by
    dsimp [lapT1]
    have hnorm : ‖∫ s in (0 : ℝ)..1, (1 - s) * (iteratedDeriv j (deriv (deriv h)) (t + s) +
        iteratedDeriv j (deriv (deriv h)) (t - s))‖ ≤
        ∫ s in (0 : ℝ)..1, 2 * B * (1 - s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (ae_of_all _ fun s hs => ?_) ((by fun_prop : Continuous fun s : ℝ => 2 * B * (1 - s)).intervalIntegrable 0 1)
      have h1s : 0 ≤ 1 - s := by linarith [hs.2]
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h1s]
      have hadd : ‖iteratedDeriv j (deriv (deriv h)) (t + s) + iteratedDeriv j (deriv (deriv h)) (t - s)‖ ≤ 2 * B :=
        (norm_add_le _ _).trans (by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [hbd' (t + s), hbd' (t - s)])
      nlinarith
    have hint : ∫ s in (0 : ℝ)..1, 2 * B * (1 - s) = B := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x => -(B * (1 - x) ^ 2)) (2 * B * (1 - s)) s := fun s _ => by
        have hx : HasDerivAt (fun x => 1 - x) (-1) s :=
          ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
        exact (((hx.pow 2).const_mul B).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
      ring
    rw [Real.norm_eq_abs] at hnorm; linarith
  have hb2 : |lapT2 j (iteratedDeriv j (deriv (deriv h))) t| ≤ 2 * B := by
    dsimp [lapT2]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2 * B)
      (f := fun s => ∫ v in (-1 : ℝ)..1, v ^ j * iteratedDeriv j (deriv (deriv h)) (s + v * t))
      (fun s _ => by
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1) (C := B)
          (f := fun v => v ^ j * iteratedDeriv j (deriv (deriv h)) (s + v * t))
          (fun v hv => by
            rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
            have habv : |v| ≤ 1 := abs_le.2 ⟨hv.1.le, hv.2⟩
            rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
            exact (mul_le_mul (pow_le_one₀ (abs_nonneg v) habv) (hbd' (s + v * t))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at hi; linarith)
    rw [Real.norm_eq_abs, show |(1 : ℝ) - 0| = 1 by norm_num] at hnorm; linarith
  have htri := abs_sub (-(1 / 2) * lapT1 (iteratedDeriv j (deriv (deriv h))) t)
    ((1 / 4) * lapT2 j (iteratedDeriv j (deriv (deriv h))) t)
  rw [abs_mul, abs_mul, abs_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at htri
  linarith

lemma lapL_iter_bound (R : ℕ) : ∀ {h : ℝ → ℝ}, (∀ x, h (-x) = h x) → ContDiff ℝ (⊤ : ℕ∞) h →
    ∀ B : ℝ, 0 ≤ B → (∀ x, |iteratedDeriv (2 * R) h x| ≤ B) →
    ∀ m : ℕ, |(lapL^[R] (fun k => h ((k : ℝ) + 1 / 2))) m| ≤ B := by
  induction R with
  | zero =>
    intro h _ _ B _ hbd m
    simpa using hbd ((m : ℝ) + 1 / 2)
  | succ r ih =>
    intro h heven hsmooth B hB hbd m
    obtain ⟨hev1, hsm1, hb1⟩ := lapLFn_even_smooth_bound heven hsmooth
    have heq_fn : lapL (fun (k : ℕ) => h ((k : ℝ) + 1 / 2)) = fun (k : ℕ) => lapLFn h ((k : ℝ) + 1 / 2) :=
      funext fun k => (lapLFn_eq_lapL heven hsmooth k).symm
    rw [Function.iterate_succ_apply, heq_fn]
    exact ih hev1 hsm1 B hB (hb1 (2 * r) B hB (fun x => by
      rw [show 2 * r + 2 = 2 * (r + 1) by omega]; exact hbd x)) m

end GeoDCP
