import Conjectures.TriangleLogSaving.Bh03.Common

noncomputable section
open scoped Classical
open Finset Metric
namespace BH26

/- Each linear exponential factor is normalized to be 1 at zero.  A single
step size works for the entire compact set of allowed translated poles. -/
private theorem mask_step {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) :
    ∃ h B : ℝ, 0 < h ∧ 1 ≤ B ∧ ∀ z : ℂ, ‖z‖ ≤ D → ε ≤ |z.im| →
      ∃ c : ℂ, ‖1+c‖ + ‖c‖ ≤ B ∧ 1+c - c * Complex.exp ((h:ℂ)*z) = 0 := by
  let h := D⁻¹
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hh : 0 < h := inv_pos.mpr hD0
  let S := closedBall (0 : ℂ) D ∩ {z : ℂ | ε ≤ |z.im|}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im.abs)
  have hn (z : ℂ) (hz : z ∈ S) : Complex.exp ((h:ℂ)*z) - 1 ≠ 0 := by
    have hzD : ‖z‖ ≤ D := by simpa using hz.1
    have hzε : ε ≤ |z.im| := hz.2
    have him : |((h:ℂ)*z).im| ≤ 1 := by
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
        abs_mul, abs_of_pos hh]
      exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hzD) hh.le).trans_eq
        (inv_mul_cancel₀ hD0.ne')
    obtain ⟨hl, hr⟩ := abs_le.mp him
    intro he
    have he' : Complex.exp ((h:ℂ)*z) = Complex.exp 0 := by
      rw [Complex.exp_zero]
      exact sub_eq_zero.mp he
    have h0 := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
      (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) he'
    have hz0 := (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hh.ne')
    simp [hz0, not_le.mpr hε] at hzε
  have hc : ContinuousOn (fun z : ℂ => (Complex.exp ((h:ℂ)*z)-1)⁻¹) S :=
    (((continuous_const.mul continuous_id).cexp.sub continuous_const).continuousOn).inv₀ hn
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨h, 1 + 2 * |B|, hh, by linarith [abs_nonneg B], fun z hz hzi => ?_⟩
  have hs : z ∈ S := ⟨by simpa using hz, hzi⟩
  let c := (Complex.exp ((h:ℂ)*z)-1)⁻¹
  refine ⟨c, ?_, ?_⟩
  · have hcb : ‖c‖ ≤ |B| := (hB z hs).trans (le_abs_self B)
    have ha := norm_add_le (1 : ℂ) c
    rw [norm_one] at ha
    linarith
  · have he : c * (Complex.exp ((h:ℂ)*z) - 1) = 1 := inv_mul_cancel₀ (hn z hs)
    linear_combination -he

private def maskPad (q : ℕ → ℂ) (n j : ℕ) : ℂ :=
  if j = n + 1 then 0 else q j

private def maskShift (q : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j = 0 then 0 else q (j-1)

private theorem mask_pad_sum {A : Type*} [AddCommMonoid A] (q : ℕ → ℂ) (n : ℕ)
    (f : ℕ → ℂ → A) (hf : f (n+1) 0 = 0) :
    ∑ j ∈ range (n+1+1), f j (maskPad q n j) = ∑ j ∈ range (n+1), f j (q j) := by
  rw [sum_range_succ, show maskPad q n (n+1) = 0 by simp [maskPad], hf, add_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [maskPad, ite_eq_right (mem_range.mp hj).ne]

private theorem mask_shift_sum {A : Type*} [AddCommMonoid A] (q : ℕ → ℂ) (n : ℕ)
    (f : ℕ → ℂ → A) (hf : f 0 0 = 0) :
    ∑ j ∈ range (n+1+1), f j (maskShift q j) = ∑ j ∈ range (n+1), f (j+1) (q j) := by
  rw [sum_range_succ', show maskShift q 0 = 0 by simp [maskShift], hf, add_zero]
  simp [maskShift]

private def maskNext (q : ℕ → ℂ) (n : ℕ) (c : ℂ) (j : ℕ) : ℂ :=
  (1+c)*maskPad q n j - c*maskShift q j

private theorem mask_next_norm (q : ℕ → ℂ) (n : ℕ) (c : ℂ) :
    ∑ j ∈ range (n+1+1), ‖maskNext q n c j‖ ≤
      (‖1+c‖ + ‖c‖) * ∑ j ∈ range (n+1), ‖q j‖ := by
  calc
    _ ≤ ∑ j ∈ range (n+1+1), (‖1+c‖ * ‖maskPad q n j‖ + ‖c‖ * ‖maskShift q j‖) := by
      refine sum_le_sum fun j hj => ?_
      rw [← norm_mul, ← norm_mul]
      exact norm_sub_le _ _
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_mul,
        mask_pad_sum q n (fun _ x => ‖x‖) (norm_zero),
        mask_shift_sum q n (fun _ x => ‖x‖) (norm_zero)]

private theorem mask_next_poly (q : ℕ → ℂ) (n : ℕ) (c : ℂ) (h : ℝ) (w : ℂ) :
    qpoly (maskNext q n c) (n+1) h w =
      (1+c - c*Complex.exp ((h:ℂ) * w)) * qpoly q n h w := by
  let f := fun (j : ℕ) (x : ℂ) => x * Complex.exp ((((j:ℝ)*h:ℝ):ℂ) * w)
  have hs : ∑ j ∈ range (n+1+1), f j (maskShift q j) =
      Complex.exp ((h:ℂ) * w) * qpoly q n h w := by
    rw [mask_shift_sum q n f (by simp [f]), qpoly, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    simp only [f, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Complex.ofReal_add, Complex.exp_add]
    ring
  have hp : ∑ j ∈ range (n+1+1), f j (maskPad q n j) = qpoly q n h w :=
    mask_pad_sum q n f (by simp [f])
  calc
    _ = ∑ j ∈ range (n+1+1), ((1+c)*f j (maskPad q n j) - c*f j (maskShift q j)) := by
      unfold qpoly
      exact sum_congr rfl fun j hj => by simp only [maskNext, f, sub_mul, mul_assoc]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hp, hs, sub_mul, mul_assoc]

private theorem mask_coeff {D ε h B : ℝ} (hB : 1 ≤ B)
    (hs : ∀ z : ℂ, ‖z‖ ≤ D → ε ≤ |z.im| →
      ∃ c : ℂ, ‖1+c‖ + ‖c‖ ≤ B ∧ 1+c - c * Complex.exp ((h:ℂ)*z) = 0)
    (m : ℕ) (E : Finset ℂ) (ξ : ℂ → ℂ) (hm : E.card ≤ m)
    (hE : ∀ a ∈ E, ‖ξ a‖ ≤ D ∧ ε ≤ |(ξ a).im|) :
    ∃ q : ℕ → ℂ, qpoly q m h 0 = 1 ∧ (∑ j ∈ range (m+1), ‖q j‖) ≤ B^m ∧
      ∀ a ∈ E, qpoly q m h (ξ a) = 0 := by
  induction E using Finset.induction_on generalizing m with
  | empty =>
    refine ⟨fun j => if j = 0 then 1 else 0, by simp [qpoly], ?_, by simp⟩
    simpa [apply_ite (norm : ℂ → ℝ)] using (one_le_pow₀ hB (n := m))
  | @insert a E ha ih =>
    rw [card_insert_of_notMem ha] at hm
    cases m with
    | zero => omega
    | succ n =>
      obtain ⟨q, hq, hn, hz⟩ := ih n (Nat.le_of_succ_le_succ hm)
        (fun b hb => hE b (mem_insert_of_mem hb))
      obtain ⟨hd, hi⟩ := hE a (mem_insert_self _ _)
      obtain ⟨c, hc, he⟩ := hs (ξ a) hd hi
      refine ⟨maskNext q n c, ?_, ?_, ?_⟩
      · simp [mask_next_poly, hq]
      · rw [pow_succ']
        exact (mask_next_norm _ _ _).trans
          (mul_le_mul hc hn (by positivity) (zero_le_one.trans hB))
      · intro b hb
        rw [mask_next_poly]
        rcases mem_insert.mp hb with rfl | hb
        · rw [he, zero_mul]
        · rw [hz b hb, mul_zero]

theorem qpoly_analytic (q : ℕ → ℂ) (m : ℕ) (h : ℝ) (w : ℂ) :
    AnalyticAt ℂ (qpoly q m h) w := by
  unfold qpoly
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp'

private theorem mask_qbound {q : ℕ → ℂ} {m : ℕ} {h B D : ℝ}
    (hh : 0 < h) (hn : (∑ j ∈ range (m+1), ‖q j‖) ≤ B)
    (w : ℂ) (hw : ‖w‖ ≤ D) :
    ‖qpoly q m h w‖ ≤ B * Real.exp ((m:ℝ)*h*D) := by
  have hD := (norm_nonneg w).trans hw
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hjm hh.le) hw (norm_nonneg _) (by positivity)

/- After cancellation the divided difference is entire.  Its bound on the
larger circle uses only that the radius was enlarged by one. -/
private theorem mask_dslope {Q : ℂ → ℂ} {D K : ℝ}
    (hq : ∀ z, AnalyticAt ℂ Q z) (hK : ∀ z, ‖z‖ ≤ D+1 → ‖Q z‖ ≤ K)
    {a w : ℂ} (ha : ‖a‖ ≤ D) (hza : Q a = 0) (hw : ‖w‖ ≤ D) :
    ‖dslope Q a w‖ ≤ K := by
  have hd : Differentiable ℂ (dslope Q a) := fun z => ((hq z).dslope a).differentiableAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := D+1)) hd.diffContOnCl ?_ ?_
  · intro z hz
    have hs : ‖z‖ = D+1 := by simpa [mem_sphere] using frontier_ball_subset_sphere hz
    have hza' : 1 ≤ ‖z - a‖ := by linarith [norm_sub_norm_le z a]
    have hne : z ≠ a := by rintro rfl; linarith
    rw [dslope_of_ne _ hne, slope_def_field, hza, sub_zero, norm_div]
    exact (div_le_self (norm_nonneg _) hza').trans (hK z hs.le)
  · apply subset_closure
    simpa using (show ‖w‖ < D+1 by linarith)

theorem high_mask {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) (m : ℕ) :
    ∃ h K : ℝ, 0 < h ∧ 0 < K ∧
      ∀ (E : Finset ℂ) (ξ : ℂ → ℂ), E.card ≤ m →
        (∀ a ∈ E, ‖ξ a‖ ≤ D ∧ ε ≤ |(ξ a).im|) →
        ∃ q : ℕ → ℂ, (∑ j ∈ range (m+1), q j) = 1 ∧
          (∑ j ∈ range (m+1), ‖q j‖) ≤ K ∧
          (∀ w, ‖w‖ ≤ D → ‖qpoly q m h w‖ ≤ K) ∧
          ∀ a ∈ E, qpoly q m h (ξ a) = 0 ∧
            ∀ w, ‖w‖ ≤ D → ‖dslope (qpoly q m h) (ξ a) w‖ ≤ K := by
  obtain ⟨h, B, hh, hB, hs⟩ := mask_step hD hε
  have hB0 := zero_lt_one.trans_le hB
  let K := B^m * Real.exp ((m:ℝ)*h*(D+1))
  refine ⟨h, K, hh, by unfold K; positivity, fun E ξ hm hE => ?_⟩
  obtain ⟨q, hq, hn, hz⟩ := mask_coeff hB hs m E ξ hm hE
  have hbound : ∀ w, ‖w‖ ≤ D+1 → ‖qpoly q m h w‖ ≤ K := mask_qbound hh hn
  refine ⟨q, by simpa [qpoly] using hq, ?_, ?_, fun a ha => ⟨hz a ha, fun w hw => ?_⟩⟩
  · have hD0 := zero_le_one.trans hD
    exact hn.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  · exact fun w hw => hbound w (hw.trans (le_add_of_nonneg_right zero_le_one))
  · exact mask_dslope (qpoly_analytic q m h) hbound (hE a ha).1 (hz a ha) hw

end BH26
