module
public import Mathlib

public section

noncomputable section
open scoped Classical
open Finset Filter Metric Set
namespace BH26

private theorem peel_point {f : ℂ → ℂ} {A : Set ℂ}
    (hf : AnalyticOnNhd ℂ f A) {a : ℂ} (ha : a ∈ A)
    (ht : analyticOrderAt f a ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g A ∧ g a ≠ 0 ∧
      ∀ z, f z = (z-a)^analyticOrderNatAt f a * g z := by
  obtain ⟨u, hu, hun, he⟩ := (hf a ha).analyticOrderAt_ne_top.mp ht
  let m := analyticOrderNatAt f a
  let g := fun z : ℂ => if z = a then u z else f z / (z-a)^m
  refine ⟨g, ?_, by simpa [g] using hun, ?_⟩
  · intro z hz
    by_cases h : z = a
    · subst z
      apply hu.congr
      filter_upwards [he] with x hx
      by_cases e : x = a
      · simp [g,e]
      simp only [g, ite_eq_right e, hx, smul_eq_mul, m]
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr e))]
    · have d : AnalyticAt ℂ (fun x => f x / (x-a)^m) z :=
        (hf z hz).div ((analyticAt_id.sub analyticAt_const).pow m)
          (pow_ne_zero _ (sub_ne_zero.mpr h))
      apply d.congr
      filter_upwards [eventually_ne_nhds h] with x hx
      simp [g,hx]
  · intro z
    by_cases h : z = a
    · subst z
      simpa [g] using he.self_of_nhds
    simp only [g, ite_eq_right h, m]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]

private theorem peel_zeros {A : Set ℂ} {s : Finset ℂ} (hs : ∀ a ∈ s, a ∈ A)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f A)
    (ht : ∀ a ∈ s, analyticOrderAt f a ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g A ∧ (∀ a ∈ s, g a ≠ 0) ∧
      f = fun z => g z * ∏ a ∈ s, (z-a)^analyticOrderNatAt f a := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hs ht
    obtain ⟨u, hu, hun, he⟩ := peel_point hf hs.1 ht.1
    let p := fun z : ℂ => (z-a)^analyticOrderNatAt f a
    have ord : ∀ b ∈ s, analyticOrderAt f b = analyticOrderAt u b := by
      intro b hb
      have hn : b ≠ a := by rintro rfl; exact ha hb
      have hp : AnalyticAt ℂ p b := by unfold p; fun_prop
      have hp0 : p b ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hn)
      have hh : f = p * u := funext he
      rw [hh, analyticOrderAt_mul hp (hu b (hs.2 b hb)), hp.analyticOrderAt_eq_zero.mpr hp0,
        zero_add]
    obtain ⟨g, hg, hg0, hge⟩ := ih hs.2 hu (fun b hb => (ord b hb) ▸ ht.2 b hb)
    refine ⟨g, hg, ?_, ?_⟩
    · rw [Finset.forall_mem_insert]
      refine ⟨?_, hg0⟩
      intro h
      apply hun
      rw [hge]
      simp [h]
    · funext z
      rw [he z, Finset.prod_insert ha]
      have hprod : (∏ b ∈ s, (z-b)^analyticOrderNatAt f b) =
          ∏ b ∈ s, (z-b)^analyticOrderNatAt u b := by
        apply Finset.prod_congr rfl
        intro b hb
        simp only [analyticOrderNatAt, ord b hb]
      rw [hprod, congrFun hge z]
      ring

open MeromorphicOn

private theorem disk_zeros {f : ℂ → ℂ} {c : ℂ} {q R M : ℝ} (hq : 0 < q) (hR : q < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : 1 ≤ ‖f c‖)
    (hb : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) :
    ∃ s : Finset ℂ, (∀ a, a ∈ s ↔ a ∈ closedBall c q ∧ f a = 0) ∧
      (∀ a ∈ closedBall c q, analyticOrderAt f a ≠ ⊤) ∧
      (∑ a ∈ s, (analyticOrderNatAt f a : ℝ)) ≤ Real.log M / Real.log (R / q) := by
  have hnc : f c ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one hc))
  have hqa := hf.mono (closedBall_subset_closedBall hR.le)
  have hcq : c ∈ closedBall c q := mem_closedBall_self hq.le
  have ht : ∀ z ∈ closedBall c q, analyticOrderAt f z ≠ ⊤ := by
    intro z hz
    apply hqa.analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall c q).isPreconnected hcq hz
    rw [(hqa c hcq).analyticOrderAt_eq_zero.mpr hnc]
    exact ENat.zero_ne_top
  let D := divisor f (closedBall c q)
  have hd : ∀ a ∈ closedBall c q, D a = (analyticOrderNatAt f a : ℤ) := by
    intro a ha
    dsimp [D]
    rw [hqa.divisor_apply ha, ← Nat.cast_analyticOrderNatAt (ht a ha)]
    simp
  have hfin := D.finiteSupport (isCompact_closedBall ..)
  let s := hfin.toFinset
  have hs (a : ℂ) : a ∈ s ↔ D a ≠ 0 := by simp [s, Function.mem_support]
  have hmem (a : ℂ) (ha : a ∈ s) := D.supportWithinDomain ((hs a).mp ha)
  refine ⟨s, ?_, ht, ?_⟩
  · intro a
    by_cases ha : a ∈ closedBall c q
    · rw [hs, hd a ha, and_iff_right ha, Int.natCast_ne_zero, ← (hqa a ha).analyticOrderAt_ne_zero,
        ← Nat.cast_analyticOrderNatAt (ht a ha), Nat.cast_ne_zero]
    exact iff_of_false (fun h => ha (hmem a h)) (fun h => ha h.1)
  have hj := AnalyticOnNhd.sum_divisor_le (c := c) (f := f) (r := q) (R := R)
    (by rwa [abs_of_pos hq]) (by rwa [abs_of_pos hq, abs_of_pos (hq.trans hR)]) hM
    (by rwa [abs_of_pos (hq.trans hR)]) hnc (by
      rw [abs_of_pos (hq.trans hR)]
      exact fun z hz => hb z (sphere_subset_closedBall hz))
  rw [abs_of_pos hq] at hj
  have hsum : (∑ᶠ a, D a) = ∑ a ∈ s, (analyticOrderNatAt f a : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun a ha => (hs a).mpr ha)]
    exact Finset.sum_congr rfl fun a ha => hd a (hmem a ha)
  change (↑(∑ᶠ a, D a) : ℝ) ≤ _ at hj
  rw [hsum, Int.cast_sum] at hj
  simp only [Int.cast_natCast] at hj
  refine hj.trans (div_le_div_of_nonneg_right ?_ (Real.log_nonneg ((one_le_div hq).mpr hR.le)))
  exact Real.log_le_log (div_pos (by linarith) (by linarith)) (div_le_self (by linarith) hc)


private theorem peel_estimate {c : ℂ} {s : Finset ℂ} {q R M : ℝ}
    (hq : 0 < q) (hR : q < R) (hs : ∀ a ∈ s, a ∈ closedBall c q)
    {f g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hc : 1 ≤ ‖f c‖) (hb : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M)
    (he : f = fun z => g z * ∏ a ∈ s, (z-a)^analyticOrderNatAt f a) :
    1 ≤ ‖g c‖ * q^(∑ a ∈ s, analyticOrderNatAt f a) ∧
    ∀ z ∈ closedBall c R, ‖g z‖ * (R-q)^(∑ a ∈ s, analyticOrderNatAt f a) ≤ M := by
  have hqR : 0 < R-q := sub_pos.mpr hR
  have hid (z : ℂ) : ‖f z‖ = ‖g z‖ * ∏ a ∈ s, ‖z-a‖^analyticOrderNatAt f a := by
    calc
      ‖f z‖ = ‖g z * ∏ a ∈ s, (z-a)^analyticOrderNatAt f a‖ :=
        congrArg (fun x : ℂ => ‖x‖) (congrFun he z)
      _ = _ := by simp [norm_prod]
  constructor
  · refine hc.trans ?_
    rw [hid, ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ => by positivity) (fun a ha => pow_le_pow_left₀ (norm_nonneg _) ?_ _)) (norm_nonneg _)
    rw [← dist_eq_norm, dist_comm]
    exact mem_closedBall.mp (hs a ha)
  intro z hz
  rw [← le_div_iff₀ (pow_pos hqR _)]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.differentiableOn.diffContOnCl_ball (c := c) (R := R) (Set.Subset.refl _))
  · rw [frontier_ball c (hq.trans hR).ne']
    intro w hw
    rw [le_div_iff₀ (pow_pos hqR _)]
    refine le_trans ?_ (hb w (sphere_subset_closedBall hw))
    rw [hid, ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ => by positivity) (fun a ha => pow_le_pow_left₀ hqR.le ?_ _)) (norm_nonneg _)
    rw [← dist_eq_norm]
    linarith only [mem_sphere.mp hw, mem_closedBall.mp (hs a ha), dist_triangle w a c]
  · rwa [closure_ball c (hq.trans hR).ne']

private theorem peel_log_bound {q R M x y : ℝ} {n : ℕ}
    (hq : 0 < q) (hR : q < R) (hM : 1 ≤ M) (hx : 0 < x) (hy : 0 < y)
    (h₁ : 1 ≤ x*q^n) (h₂ : y*(R-q)^n ≤ M)
    (hn : (n : ℝ) ≤ Real.log M / Real.log (R / q)) :
    Real.log y - Real.log x ≤ (1+|Real.log q - Real.log (R-q)| / Real.log (R/q)) *
      (1 + Real.log M) := by
  have hd := sub_pos.mpr hR
  have h0 := Real.log_nonneg hM
  have hR' : 0 < Real.log (R/q) := Real.log_pos ((one_lt_div hq).mpr hR)
  have h₃ := Real.log_nonneg h₁
  have h₄ := Real.log_le_log (mul_pos hy (pow_pos hd n)) h₂
  rw [Real.log_mul hx.ne' (pow_pos hq n).ne', Real.log_pow] at h₃
  rw [Real.log_mul hy.ne' (pow_pos hd n).ne', Real.log_pow] at h₄
  calc
    _ ≤ Real.log M + (n:ℝ) * (Real.log q - Real.log (R-q)) := by linarith
    _ ≤ Real.log M + (Real.log M / Real.log (R / q)) * |Real.log q - Real.log (R-q)| := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right hn (abs_nonneg _)
        |>.trans' (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n))) _
    _ = (1+|Real.log q - Real.log (R-q)| / Real.log (R/q)) * Real.log M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)


private theorem log_primitive {c : ℂ} {q : ℝ} {g : ℂ → ℂ} (hq : 0 < q)
    (hg : AnalyticOnNhd ℂ g (ball c q)) (hg0 : ∀ z ∈ ball c q, g z ≠ 0) :
    ∃ l : ℂ → ℂ, l c = 0 ∧ (∀ z ∈ ball c q, HasDerivAt l (logDeriv g z) z) ∧
      ∀ z ∈ ball c q, (l z).re = Real.log ‖g z‖ - Real.log ‖g c‖ := by
  have hlog : AnalyticOnNhd ℂ (logDeriv g) (ball c q) := by
    intro z hz
    exact (hg z hz).deriv.div (hg z hz) (hg0 z hz)
  obtain ⟨l, hl0, hd⟩ := hlog.differentiableOn.isExactOn_ball.with_val_at c 0
  refine ⟨l,hl0,hd,?_⟩
  let r := fun z : ℂ => g z * Complex.exp (-l z)
  have hdr (z : ℂ) (hz : z ∈ ball c q) : HasDerivAt r 0 z := by
    have e := (hg z hz).differentiableAt.hasDerivAt.mul ((hd z hz).neg.cexp)
    convert e using 1
    rw [logDeriv_apply]
    field_simp [hg0 z hz]
    ring
  have hcc : c ∈ ball c q := mem_ball_self hq
  intro z hz
  have hr : r z = r c := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball c q).isPreconnected (fun x hx => (hdr x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hdr x hx).deriv) hz hcc
  have he := congrArg (fun v : ℂ => Real.log ‖v‖) hr
  simp only [r, hl0, neg_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_exp,
    Complex.neg_re] at he
  rw [Real.log_mul (norm_ne_zero_iff.mpr (hg0 z hz)) (Real.exp_pos _).ne', Real.log_exp] at he
  linarith


private theorem logDeriv_bound {r q : ℝ} (hr : 0 < r) (hrq : r < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ (c : ℂ) (g : ℂ → ℂ) (A : ℝ), 0 < A →
      AnalyticOnNhd ℂ g (ball c q) → (∀ z ∈ ball c q, g z ≠ 0) →
      (∀ z ∈ ball c q, Real.log ‖g z‖ - Real.log ‖g c‖ ≤ A) →
      ∀ z ∈ closedBall c r, ‖logDeriv g z‖ ≤ D * A := by
  obtain ⟨s, hs, hsq⟩ := exists_between hrq
  have hs0 := hr.trans hs
  have hq := hr.trans hrq
  have hsr := sub_pos.mpr hs
  have hqs := sub_pos.mpr hsq
  refine ⟨2*s / (q-s) / (s-r), by positivity, ?_⟩
  intro c g A ha hg hn hB z hz
  obtain ⟨l, hl, hd, hre⟩ := log_primitive hq hg hn
  let v := fun x : ℂ => l (x + c)
  have hm (x : ℂ) (hx : x ∈ ball (0:ℂ) q) : x + c ∈ ball c q := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hx
  have hdv : DifferentiableOn ℂ v (ball 0 q) := fun x hx =>
    ((hd _ (hm x hx)).differentiableAt.comp x
      (differentiableAt_id.add_const c)).differentiableWithinAt
  have hmv : Set.MapsTo v (ball 0 q) {x | x.re ≤ A} := by
    intro x hx
    change (l (x+c)).re ≤ A
    rw [hre _ (hm x hx)]
    exact hB _ (hm x hx)
  have hv0 : v 0 = 0 := by simpa [v] using hl
  have hnorm (w : ℂ) (hw : w ∈ closedBall c s) : ‖l w‖ ≤ 2 * A * s / (q-s) := by
    have ha' : ‖w-c‖ ≤ s := by rwa [← dist_eq_norm, ← mem_closedBall]
    have hx : w-c ∈ ball (0:ℂ) q := mem_ball_zero_iff.mpr (ha'.trans_lt hsq)
    have he := Complex.borelCaratheodory_zero ha hdv hmv hq hx hv0
    rw [show v (w-c) = l w by simp [v]] at he
    refine he.trans ?_
    gcongr
  have hsub : closedBall z (s-r) ⊆ closedBall c s := by
    intro w hw
    rw [mem_closedBall]
    linarith only [dist_triangle w z c, mem_closedBall.mp hw, mem_closedBall.mp hz]
  have hsub' := hsub.trans (closedBall_subset_ball hsq)
  have hdl : DifferentiableOn ℂ l (ball c q) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  rw [← (hd z (closedBall_subset_ball hrq hz)).deriv]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hsr (hdl.diffContOnCl_ball hsub')
    (fun w hw => hnorm w (hsub (sphere_subset_closedBall hw)))).trans_eq ?_
  ring

private theorem logDeriv_peel {s : Finset ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (he : f = fun w => g w * ∏ a ∈ s, (w-a)^analyticOrderNatAt f a)
    (hg : AnalyticAt ℂ g z) (hg0 : g z ≠ 0) (hz : z ∉ s) :
    deriv f z / f z = logDeriv g z + ∑ a ∈ s, (analyticOrderNatAt f a : ℂ) / (z-a) := by
  let p := fun a w : ℂ => (w-a)^analyticOrderNatAt f a
  have hp (a : ℂ) (ha : a ∈ s) : p a z ≠ 0 := by
    refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
    rintro rfl
    exact hz ha
  have hd (a : ℂ) (_ha : a ∈ s) : DifferentiableAt ℂ (p a) z := by
    unfold p
    fun_prop
  calc
    _ = logDeriv (fun w => g w * ∏ a ∈ s, p a w) z := congrArg (fun f => logDeriv f z) he
    _ = _ := by
      rw [logDeriv_fun_mul _ hg0 (Finset.prod_ne_zero_iff.mpr hp)
        hg.differentiableAt (DifferentiableAt.fun_finsetProd hd), logDeriv_fun_prod hp hd]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      change logDeriv (fun w : ℂ => (w-a)^analyticOrderNatAt f a) z = _
      rw [logDeriv_fun_pow (f := fun w => w-a) (by fun_prop), logDeriv_apply,
        deriv_sub_const, deriv_id'', mul_one_div]

theorem disk_single {r q R : ℝ} (hr : 0 < r) (hrq : r < q) (hqR : q < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : ℂ) (M : ℝ) (f : ℂ → ℂ),
      1 ≤ M → AnalyticOnNhd ℂ f (closedBall c R) → 1 ≤ ‖f c‖ →
      (∀ z ∈ closedBall c R, ‖f z‖ ≤ M) →
      ∃ (s : Finset ℂ) (H : ℂ → ℂ),
        (∀ z, z ∈ s ↔ z ∈ closedBall c q ∧ f z = 0) ∧
        (∀ z ∈ closedBall c q, analyticOrderAt f z ≠ ⊤) ∧
        AnalyticOnNhd ℂ H (closedBall c r) ∧
        (∑ z ∈ s, (analyticOrderNatAt f z : ℝ)) ≤ K * (1 + Real.log M) ∧
        (∀ z ∈ closedBall c r, ‖H z‖ ≤ K * (1 + Real.log M)) ∧
        (∀ z ∈ closedBall c r, f z ≠ 0 →
          deriv f z / f z = H z + ∑ a ∈ s, (analyticOrderNatAt f a : ℂ) / (z - a)) := by
  obtain ⟨D, hD0, hD⟩ := logDeriv_bound hr hrq
  have hq := hr.trans hrq
  have hd := Real.log_pos ((one_lt_div hq).mpr hqR)
  let A := 1 + |Real.log q - Real.log (R-q)| / Real.log (R/q)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨max (1 / Real.log (R/q)) (D * A), by positivity, ?_⟩
  intro c M f hM hf hc hb
  have hm := Real.log_nonneg hM
  have hp : 0 < 1 + Real.log M := by positivity
  obtain ⟨s, hs, ht, hn⟩ := disk_zeros hq hqR hM hf hc hb
  have hs' (a : ℂ) (ha : a ∈ s) := ((hs a).mp ha).1
  have hsub : closedBall c q ⊆ closedBall c R := closedBall_subset_closedBall hqR.le
  obtain ⟨g, hg, hng, he⟩ := peel_zeros (fun a h => hsub (hs' a h)) hf
    (fun a h => ht a (hs' a h))
  have hnz (z : ℂ) (hz : z ∈ closedBall c q) : g z ≠ 0 := by
    intro h
    apply hng z _ h
    apply (hs z).mpr
    exact ⟨hz, (congrFun he z).trans (by simp [h])⟩
  have hsr : closedBall c r ⊆ closedBall c q := closedBall_subset_closedBall hrq.le
  refine ⟨s, logDeriv g, hs, ht, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h := hg z (hsub (hsr hz))
    exact h.deriv.div h (hnz z (hsr hz))
  · calc
      _ ≤ 1 / Real.log (R/q) * Real.log M := by rw [one_div, inv_mul_eq_div]; exact hn
      _ ≤ _ := by
        gcongr
        · exact le_max_left _ _
        · exact le_add_of_nonneg_left zero_le_one
  · intro z hz
    have hb' := peel_estimate hq hqR hs' hg hc hb he
    have hbound (w : ℂ) (hw : w ∈ ball c q) :
        Real.log ‖g w‖ - Real.log ‖g c‖ ≤ A * (1 + Real.log M) := by
      refine peel_log_bound hq hqR hM (norm_pos_iff.mpr (hnz _ (mem_closedBall_self hq.le)))
        (norm_pos_iff.mpr (hnz _ (ball_subset_closedBall hw))) hb'.1
        (hb'.2 w (hsub (ball_subset_closedBall hw))) ?_
      rw [Nat.cast_sum]
      exact hn
    have hv := hD c g _ (mul_pos ha hp) (hg.mono (ball_subset_closedBall.trans hsub))
      (fun w hw => hnz w (ball_subset_closedBall hw)) hbound z hz
    rw [← mul_assoc] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
  · intro z hz hne
    exact logDeriv_peel he (hg z (hsub (hsr hz))) (hnz _ (hsr hz))
      (fun h => hne ((hs z).mp h).2)

end BH26
