import Mathlib

/-
Double density on the curve of Bhargava and Burungale,
A Diophantine definition of ℤ in ℚ, arXiv:2611.16130v2, §4, Lemmas 4.1–4.2.
The curve, point, comparison of the conjugate embeddings and qualitative
strategy come from that source. The proof below does not require the rank.

We use s = y/x on the identity branch of the normalized curve. Integrating
the differential in this chart gives an additive angle modulo one. We prove
the required two-dimensional density directly by taking a line in the closure
of a subgroup of the plane. At the finite places we use the reciprocal chord
formula near the diagonal, including the points at infinity.
-/

noncomputable section
namespace Conjectures.CenterManuscripts.DoubleDensity
open Set Filter Topology

private def w (s : ℝ) := Real.sqrt (s^4 + 4)
private def a (s : ℝ) := (s^2 + w s) / 2
private def q (s : ℝ) := a s - s^2
private def lam (s t : ℝ) := s + (a t + q s) / (s + t)
private def X (s t : ℝ) := lam s t ^ 2 - a s - a t
private def Y (s t : ℝ) := lam s t * (a s - X s t) - s * a s
private def F (s t : ℝ) := Y s t / X s t

private theorem wp (s : ℝ) : 0 < w s := by unfold w; positivity
private theorem ap (s : ℝ) : 0 < a s := by have := wp s; unfold a; positivity
private theorem w_eq (s : ℝ) : w s = a s + q s := by unfold q a; ring
private theorem aq (s : ℝ) : a s * q s = 1 := by
  unfold q a w
  linear_combination (1/4 : ℝ) * Real.sq_sqrt (by positivity : 0 ≤ s^4+4)
private theorem qp (s : ℝ) : 0 < q s := pos_of_mul_pos_right (by rw [aq]; norm_num) (ap s).le
private theorem a_eq {s x : ℝ} (hx : 0 < x) (he : x * (x-s^2) = 1) : a s = x := by
  have h : (a s - x) * (x + q s) = 0 := by
    have ha := aq s
    unfold q at ha ⊢
    linear_combination ha - he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (add_pos hx (qp s)).ne')
private theorem a_zero : a 0 = 1 := a_eq one_pos (by norm_num)
private theorem a_neg (s : ℝ) : a (-s) = a s := by simp [a, w, (by ring : (-s)^4 = s^4)]
private theorem eq_a (s : ℝ) : (s * a s)^2 = a s ^ 3 - a s := by
  have h := aq s
  unfold q at h
  linear_combination -a s * h

private theorem aux (s t : ℝ) :
    a t * (s^2 - t^2) + (a t - a s) * (a t + q s) = 0 := by
  have h := aq s
  have h' := aq t
  unfold q at *
  linear_combination h' - h

private theorem lm (s t : ℝ) (h : s + t ≠ 0) :
    (lam s t - s) * (s + t) = a t + q s := by
  rw [lam, add_sub_cancel_left, div_mul_cancel₀ _ h]

private theorem lam_sym {s t : ℝ} (h : s + t ≠ 0) : lam s t = lam t s := by
  unfold lam q
  rw [add_comm t s]
  field_simp
  ring

private theorem line {s t : ℝ} (h : s + t ≠ 0) :
    lam s t * (a s - a t) = s*a s - t*a t := by
  unfold lam
  field_simp
  linear_combination -aux s t

private theorem X_prod {s t : ℝ} (h : s + t ≠ 0) :
    a t * X s t = a s * (lam s t - s)^2 := by
  have h0 := aux s t
  unfold X lam q
  unfold q at h0
  field_simp
  linear_combination (a t + a s - s^2) * h0

private theorem Xp {s t : ℝ} (h : s + t ≠ 0) : 0 < X s t := by
  have hn : lam s t - s ≠ 0 := by
    intro h'
    have he := lm s t h
    rw [h', zero_mul] at he
    exact (add_pos (ap t) (qp s)).ne he
  have hx := (X_prod h).symm
  exact pos_of_mul_pos_right (hx ▸ mul_pos (ap s) (sq_pos_of_ne_zero hn)) (ap t).le

private theorem tangent {s t : ℝ} (h : s + t ≠ 0) :
    2 * lam s t * (s * a s) = 3 * a s^2 - 1 - (a s-a t) * (a s-X s t) := by
  have h1 := X_prod h
  have h2 := aq s
  unfold X at h1 ⊢
  unfold q at h2
  linear_combination h1 - h2

private theorem Y_eq {s t : ℝ} (h : s+t ≠ 0) : Y s t ^ 2 = X s t ^ 3 - X s t := by
  have hx : lam s t ^ 2 = X s t + a s + a t := by unfold X; ring
  unfold Y
  linear_combination eq_a s - (a s - X s t) * tangent h +
    (a s - X s t)^2 * hx

private theorem aF {s t : ℝ} (h : s+t ≠ 0) : a (F s t) = X s t := by
  apply a_eq (Xp h)
  unfold F
  have hn := (Xp h).ne'
  field_simp
  linear_combination -Y_eq h

private theorem F_sym {s t : ℝ} (h : s+t ≠ 0) : F s t = F t s := by
  have hx : X s t = X t s := by unfold X; rw [lam_sym h]; ring
  have hy : Y s t = Y t s := by
    unfold Y
    rw [← hx, ← lam_sym h]
    linear_combination line h
  rw [F, F, hx, hy]

private theorem F_neg (s t : ℝ) : F (-s) (-t) = -F s t := by
  have h : lam (-s) (-t) = -lam s t := by
    rw [lam, lam, q, q, a_neg, a_neg, neg_sq, ← neg_add, div_neg]
    ring
  simp only [F, Y, X, h, neg_sq, a_neg]
  ring

private theorem F_zero {s : ℝ} (hs : s ≠ 0) : F s 0 = -2/s := by
  have h : s + 0 ≠ 0 := by simpa
  have hl : s * lam s 0 = a s + 1 := by
    have ht := lm s 0 h
    rw [a_zero, q] at ht
    linear_combination ht
  have hx : (a s - 1) * X s 0 = a s + 1 := by
    have ha := aq s
    unfold q at ha
    apply mul_left_cancel₀ (add_pos (ap s) zero_lt_one).ne'
    have he : a s * s^2 = (a s + 1)*(a s - 1) := by linear_combination -ha
    rw [← mul_assoc, ← he]
    unfold X
    rw [a_zero]
    linear_combination a s * (s * lam s 0 + a s + 1) * hl -
      (a s + 1) * he
  rw [F, div_eq_div_iff (Xp h).ne' hs]
  unfold Y
  have ha := aq s
  unfold q at ha
  linear_combination (a s - X s 0) * hl - hx + ha

private theorem da (s : ℝ) : HasDerivAt a (2*s*a s / w s) s := by
  have h := hasDerivAt_id' s
  have hw := ((h.fun_pow 4).add_const (4:ℝ)).sqrt (by dsimp; positivity)
  refine (((h.fun_pow 2).add hw).div_const 2).congr_deriv ?_
  change ((2:ℝ) * s^(2-1) * 1 + 4 * s^(4-1) * 1 / (2*w s))/2 = _
  have hn := (wp s).ne'
  unfold a
  field_simp
  ring

private theorem dq (s : ℝ) : HasDerivAt q (-2*s*q s / w s) s := by
  refine ((da s).sub ((hasDerivAt_id' s).fun_pow 2)).congr_deriv ?_
  have hn := (wp s).ne'
  change 2*s*a s / w s - (2:ℝ)*s^(2-1)*1 = _
  field_simp
  rw [w_eq]
  ring

private theorem dy (s : ℝ) : HasDerivAt (fun u => u*a u) ((3*a s^2-1)/w s) s := by
  refine ((hasDerivAt_id' s).mul (da s)).congr_deriv ?_
  have hn := (wp s).ne'
  change 1*a s + s*(2*s*a s / w s) = _
  field_simp
  rw [w_eq]
  have h := aq s
  unfold q at *
  linear_combination -h

private theorem dl {s t : ℝ} (h : s+t ≠ 0) :
    HasDerivAt (fun u => lam u t) ((a s-X s t)/w s) s := by
  have hs := hasDerivAt_id' s
  refine (hs.add (((dq s).const_add (a t)).fun_div (hs.add_const t) h)).congr_deriv ?_
  have hn := (wp s).ne'
  change 1 + ((-2*s*q s/w s)*(s+t) - (a t + q s)*1)/(s+t)^2 = _
  unfold X lam
  field_simp
  rw [w_eq]
  have h0 := aux s t
  unfold q at *
  linear_combination h0

private theorem dX {s t : ℝ} (h : s+t ≠ 0) :
    HasDerivAt (fun u => X u t) (2*Y s t / w s) s := by
  refine ((((dl h).fun_pow 2).sub (da s)).sub_const (a t)).congr_deriv ?_
  have hn := (wp s).ne'
  unfold Y
  dsimp
  field_simp

private theorem dY {s t : ℝ} (h : s+t ≠ 0) :
    HasDerivAt (fun u => Y u t) ((3*X s t^2-1) / w s) s := by
  refine (((dl h).mul ((da s).sub (dX h))).sub (dy s)).congr_deriv ?_
  have hn := (wp s).ne'
  have hx : lam s t ^ 2 = X s t + a s + a t := by unfold X; ring
  simp only [Pi.sub_apply]
  unfold Y
  field_simp
  linear_combination 2 * tangent h - 2 * (a s-X s t) * hx

private theorem dF {s t : ℝ} (h : s+t ≠ 0) :
    HasDerivAt (fun u => F u t) (w (F s t) / w s) s := by
  have hn := (wp s).ne'
  have hx := (Xp h).ne'
  refine ((dY h).fun_div (dX h) hx).congr_deriv ?_
  rw [w_eq (F s t), q, aF h, F]
  field_simp
  linear_combination -Y_eq h

private def H (s : ℝ) := ∫ t in (0:ℝ)..s, (w t)⁻¹

private theorem dH (s : ℝ) : HasDerivAt H (w s)⁻¹ s := by
  have h : Continuous (fun t => (w t)⁻¹) :=
    (show Continuous w by unfold w; fun_prop).inv₀ (fun t => (wp t).ne')
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

private theorem H_mono : StrictMono H := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(dH x).deriv]
  exact inv_pos.mpr (wp x)

private theorem H_zero : H 0 = 0 := by simp [H]

private theorem H_neg (s : ℝ) : H (-s) = -H s := by
  have hd (t : ℝ) : HasDerivAt (fun x => H (-x) + H x) 0 t := by
    refine (((dH (-t)).comp t (hasDerivAt_id' t).neg).add (dH t)).congr_deriv ?_
    rw [show w (-t) = w t by unfold w; ring_nf]
    ring
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) s 0
  simpa [H_zero, eq_neg_iff_add_eq_zero] using h

private theorem H_translate {s z t : ℝ} (hs : 0 < s+t) (hz : 0 < z+t) :
    H (F s t) - H s = H (F z t) - H z := by
  have hd (r : ℝ) (hr : r ∈ Ioi (-t)) : HasDerivAt (fun x => H (F x t) - H x) 0 r := by
    have hn : r + t ≠ 0 := (neg_lt_iff_pos_add.mp hr).ne'
    refine (((dH (F r t)).comp (h := fun u => F u t) r (dF hn)).sub (dH r)).congr_deriv ?_
    have := (wp (F r t)).ne'
    field_simp
    ring
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) (neg_lt_iff_pos_add.mpr hs) (neg_lt_iff_pos_add.mpr hz)

private def B := H 1 - H (F 1 0)
private theorem Bp : 0 < B := by
  apply sub_pos.mpr
  apply H_mono
  rw [F_zero one_ne_zero]
  norm_num

private theorem H_lt (s : ℝ) : H s < B := by
  by_cases hs : 0 < s
  · have he := H_translate (t := 0) (s := s) (z := 1) (by simpa) (by norm_num)
    have h : H (F s 0) < H 0 := H_mono (by rw [F_zero hs.ne']; exact div_neg_of_neg_of_pos (by norm_num) hs)
    unfold B
    linarith [H_zero]
  · exact lt_of_le_of_lt (H_mono.monotone (le_of_not_gt hs)) (by rw [H_zero]; exact Bp)

private theorem H_add_aux {s t : ℝ} (h : 0 < s+t) (ht : 0 < t) :
    H (F s t) = H s + H t - B := by
  have h1 := H_translate (z := 0) h (by simpa)
  rw [F_sym (show 0+t ≠ 0 by simpa using ht.ne'), H_zero] at h1
  have h2 := H_translate (s := t) (t := 0) (z := 1) (by simpa) (by norm_num)
  unfold B
  linarith

private theorem H_add {s t : ℝ} (h : 0 < s+t) :
    H (F s t) = H s + H t - B := by
  rcases lt_or_ge 0 t with ht | ht
  · exact H_add_aux h ht
  · rw [F_sym h.ne', add_comm (H s)]
    exact H_add_aux (by linarith) (by linarith)

private abbrev T := AddCircle (1:ℝ)
private def angle (s : ℝ) := (H s + B) / (2*B)
private def ang (s : ℝ) : T := (angle s : ℝ)

private theorem angle_pos (s : ℝ) : 0 < angle s := by
  have h := H_lt (-s)
  rw [H_neg] at h
  exact div_pos (by linarith) (by have := Bp; positivity)

private theorem angle_lt (s : ℝ) : angle s < 1 :=
  (div_lt_one (by have := Bp; positivity : 0 < 2*B)).mpr (by linarith [H_lt s])

private theorem angle_mono : StrictMono angle :=
  fun _ _ h => div_lt_div_of_pos_right (add_lt_add_left (H_mono h) B)
    (by have := Bp; positivity)

private theorem angle_open : IsOpenMap angle := by
  have hc : Continuous angle := by
    have : Continuous H := continuous_iff_continuousAt.mpr (fun x => (dH x).continuousAt)
    unfold angle
    fun_prop
  intro S hS
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds hs)
  exact mem_of_superset (Ioo_mem_nhds (angle_mono hl) (angle_mono hu))
    ((intermediate_value_Ioo (hl.trans hu).le hc.continuousOn).trans (image_mono hlu))

private theorem angle_range (s : ℝ) : angle s ∈ Ico 0 (0+(1:ℝ)) :=
  ⟨(angle_pos s).le, by simpa using angle_lt s⟩

private theorem ang_ne (s : ℝ) : ang s ≠ 0 := by
  intro h
  have h0 : (0:ℝ) ∈ Ico 0 (0+(1:ℝ)) := by simp
  exact (angle_pos s).ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (angle_range s) h0).mp h)

private theorem ang_inj : Function.Injective ang := fun s t h =>
  angle_mono.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico (angle_range s) (angle_range t)).mp h)

private theorem ang_neg (s : ℝ) : ang (-s) = -ang s := by
  have he : angle (-s) = 1-angle s := by
    unfold angle
    rw [H_neg]
    have := Bp.ne'
    field_simp
    ring
  rw [ang, he, AddCircle.coe_sub, AddCircle.coe_period, zero_sub, ang]

private theorem ang_add {s t : ℝ} (h : s+t ≠ 0) : ang (F s t) = ang s + ang t := by
  have hp : ∀ u v : ℝ, 0 < u + v → ang (F u v) = ang u + ang v := by
    intro u v huv
    have he : angle (F u v) = angle u + angle v - 1 := by
      unfold angle
      rw [H_add huv]
      have := Bp.ne'
      field_simp
      ring
    rw [ang, he, AddCircle.coe_sub, AddCircle.coe_period, sub_zero, AddCircle.coe_add, ang, ang]
  rcases h.lt_or_gt with h | h
  · have he := hp (-s) (-t) (by linarith)
    rw [F_neg, ang_neg, ang_neg, ang_neg, ← neg_add] at he
    exact neg_injective he
  · exact hp _ _ h

/- The subgroup argument is independent of the equation of the curve. -/

private abbrev Plane := ℝ × ℝ

private theorem floor_scaling {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr0 : Tendsto r atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => (⌊t / r n⌋ : ℝ) * r n) atTop (𝓝 t) := by
  have hl : Tendsto (fun n => t - r n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub hr0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    have h := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor (t/r n)) (hr n)
    rw [sub_mul, div_mul_cancel₀ _ (hr n).ne', one_mul] at h
    exact h.le
  · intro n
    exact (le_div_iff₀ (hr n)).mp (Int.floor_le _)

private theorem exit_line (G : AddSubgroup Plane)
    {d : ℕ → Plane} (hd : ∀ n, d n ∈ G) (hne : ∀ n, d n ≠ 0)
    (h0 : Tendsto d atTop (𝓝 0)) :
    ∃ v : Plane, v ≠ 0 ∧ ∀ t : ℝ, t • v ∈ G.topologicalClosure := by
  let f (n : ℕ) := ‖d n‖⁻¹ • d n
  have hf (n : ℕ) : f n ∈ Metric.sphere (0:Plane) 1 := by
    unfold f
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hne n))), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne n))]
  obtain ⟨v,hv,k,hkmono,hk⟩ := (isCompact_sphere (0:Plane) 1).tendsto_subseq hf
  rw [Metric.mem_sphere, dist_zero_right] at hv
  refine ⟨v, norm_ne_zero_iff.mp (by rw [hv]; norm_num), ?_⟩
  intro t
  have hh : Tendsto (fun n => ‖d n‖) atTop (𝓝 0) := by simpa using h0.norm
  have hm := floor_scaling (fun n => norm_pos_iff.mpr (hne n)) hh t
  have hkt : Tendsto k atTop atTop := by
    exact hkmono.tendsto_atTop
  apply G.isClosed_topologicalClosure.mem_of_tendsto ((hm.comp hkt).smul hk)
  filter_upwards with n
  change ((⌊t / ‖d (k n)‖⌋ : ℝ) * ‖d (k n)‖) • (‖d (k n)‖⁻¹ • d (k n)) ∈ G.topologicalClosure
  rw [← mul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne _)), mul_one,
    Int.cast_smul_eq_zsmul]
  exact G.le_topologicalClosure (G.zsmul_mem (hd _) _)

private theorem int_vanish {r : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    (hr0 : Tendsto r atTop (𝓝 0)) {m : ℤ}
    (h : ∀ n, ∃ k : ℤ, (k : ℝ) = m * r n) : m = 0 := by
  have ht : Tendsto (fun n => (m:ℝ)*r n) atTop (𝓝 0) := by simpa using hr0.const_mul (m:ℝ)
  obtain ⟨n, hn⟩ := (ht.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1))).exists
  have hz : (m:ℝ) * r n = 0 := by
    obtain ⟨k,hk⟩ := h n
    · rw [← hk] at hn ⊢
      have hl : (-1:ℤ) < k := by exact_mod_cast hn.1
      have hu : k < (1:ℤ) := by exact_mod_cast hn.2
      exact_mod_cast (by omega : k = 0)
  exact_mod_cast (mul_eq_zero.mp hz).resolve_right (hr n)

private theorem circ_int {r : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    (hr0 : Tendsto r atTop (𝓝 0)) {m : ℤ}
    (h : ∀ n, (↑((m:ℝ)*r n) : T) = 0) : m = 0 := by
  apply int_vanish hr hr0
  intro n
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp (h n)
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨k,hk⟩

private def Separate (G : AddSubgroup Plane) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, (↑x.1 : T) = ↑y.2 → (↑x.1 : T) + ↑x.1 = 0

private theorem no_relation (G : AddSubgroup Plane) (hs : Separate G)
    {d : ℕ → Plane} (hd : ∀ n, d n ∈ G)
    (h1 : ∀ n, (d n).1 ≠ 0) (h2 : ∀ n, (d n).2 ≠ 0)
    (h0 : Tendsto d atTop (𝓝 0)) {m n : ℤ}
    (h : ∀ z ∈ G, ∃ k : ℤ, (m:ℝ) * z.1 + (n:ℝ) * z.2 = k) :
    m = 0 ∧ n = 0 := by
  have he (i : ℕ) : (↑((m:ℝ)*(d i).1) : T) = ↑(((-n:ℤ):ℝ)*(d i).2) := by
    obtain ⟨k,hk⟩ := h _ (hd i)
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by rw [zsmul_eq_mul, mul_one, Int.cast_neg, neg_mul, sub_neg_eq_add, hk]⟩
  have he' (i : ℕ) : (↑((m:ℝ)*(d i).1) : T) + ↑((m:ℝ)*(d i).1) = 0 := by
    have hh := hs _ (G.zsmul_mem (hd i) m) _ (G.zsmul_mem (hd i) (-n))
    simp only [zsmul_eq_mul] at hh
    exact hh (he i)
  have hm : m + m = 0 := by
    apply circ_int h1 h0.fst_nhds
    intro i
    rw [Int.cast_add, add_mul, AddCircle.coe_add, he']
  have hn : -n + -n = 0 := by
    apply circ_int h2 h0.snd_nhds
    intro i
    rw [Int.cast_add, add_mul, AddCircle.coe_add, ← he, he']
  omega

private theorem projection_dense (G : AddSubgroup Plane) (hs : Separate G)
    (he : ((1,0):Plane) ∈ G) (he' : ((0,1):Plane) ∈ G)
    {d : ℕ → Plane} (hd : ∀ n, d n ∈ G)
    (h1 : ∀ n, (d n).1 ≠ 0) (h2 : ∀ n, (d n).2 ≠ 0)
    (h0 : Tendsto d atTop (𝓝 0)) (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :
    Dense {t : ℝ | ∃ z ∈ G, u*z.1 + v*z.2 = t} := by
  let L : Plane →+ ℝ :=
    { toFun := fun z => u*z.1 + v*z.2
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring }
  rcases (G.map L).dense_or_isCyclic with h | h
  · exact h
  obtain ⟨r,hr⟩ := (G.map L).isAddCyclic_iff_exists_zmultiples_eq.mp h
  have hc (z : Plane) (hz : z ∈ G) : ∃ m : ℤ, (m:ℝ)*r = u*z.1 + v*z.2 := by
    have hh : L z ∈ AddSubgroup.zmultiples r := by rw [hr]; exact ⟨z,hz,rfl⟩
    simpa only [zsmul_eq_mul] using! AddSubgroup.mem_zmultiples_iff.mp hh
  obtain ⟨m, hm⟩ := hc _ he
  obtain ⟨n, hn'⟩ := hc _ he'
  simp only [mul_zero, mul_one, add_zero, zero_add] at hm hn'
  have hr0 : r ≠ 0 := by
    intro h0'
    rw [h0', mul_zero] at hm hn'
    exact hn.elim (fun h => h hm.symm) (fun h => h hn'.symm)
  have hmn : m = 0 ∧ n = 0 := by
    refine no_relation G hs hd h1 h2 h0 ?_
    intro z hz
    obtain ⟨k,hk⟩ := hc _ hz
    refine ⟨k, mul_right_cancel₀ hr0 ?_⟩
    rw [← hm, ← hn'] at hk
    linear_combination -hk
  rw [hmn.1, Int.cast_zero, zero_mul] at hm
  rw [hmn.2, Int.cast_zero, zero_mul] at hn'
  exact False.elim (hn.elim (fun h => h hm.symm) (fun h => h hn'.symm))

private theorem plane_dense (G : AddSubgroup Plane) (hs : Separate G)
    (he : ((1,0):Plane) ∈ G) (he' : ((0,1):Plane) ∈ G)
    {p : ℕ → Plane} (hp : ∀ n, p n ∈ G) (hb : ∀ n, ‖p n‖ ≤ 1)
    (hi : Function.Injective (fun n => (p n).1)) (hi' : Function.Injective (fun n => (p n).2)) :
    Dense (G : Set Plane) := by
  have hh (n : ℕ) : p n ∈ Metric.closedBall (0:Plane) 1 := by
    simpa [Metric.mem_closedBall] using hb n
  obtain ⟨x,_,k,hk,hkp⟩ := (isCompact_closedBall (0:Plane) 1).tendsto_subseq hh
  let d := fun n => p (k (n+1)) - p (k n)
  have hd (n : ℕ) : d n ∈ G := G.sub_mem (hp _) (hp _)
  have h1 (n : ℕ) : (d n).1 ≠ 0 := sub_ne_zero.mpr (hi.ne (hk (Nat.lt_succ_self n)).ne')
  have h2 (n : ℕ) : (d n).2 ≠ 0 := sub_ne_zero.mpr (hi'.ne (hk (Nat.lt_succ_self n)).ne')
  have h0 : Tendsto d atTop (𝓝 0) := by
    simpa only [sub_self] using! (hkp.comp (tendsto_add_atTop_nat 1)).sub hkp
  obtain ⟨⟨v,w⟩,hn,hline⟩ := exit_line G hd (fun n h => h1 n (h ▸ rfl)) h0
  have hn' : -w ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    exact hn (Prod.ext h.2 (neg_eq_zero.mp h.1))
  obtain ⟨r,s,hrs⟩ : ∃ r s : ℝ, -w*r+v*s = 1 := by
    rcases hn' with h | h
    · exact ⟨(-w)⁻¹,0,by rw [mul_inv_cancel₀ h, mul_zero, add_zero]⟩
    · exact ⟨0,v⁻¹,by rw [mul_inv_cancel₀ h, mul_zero, zero_add]⟩
  have dec (z : Plane) : z - (-w*z.1 + v*z.2) • (r,s) = (s*z.1-r*z.2) • (v,w) := by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination -z.1 * hrs
    · linear_combination -z.2 * hrs
  have hR (t : ℝ) : t • (r,s) ∈ G.topologicalClosure := by
    have hc : IsClosed {y : ℝ | y • (r,s) ∈ G.topologicalClosure} :=
      G.isClosed_topologicalClosure.preimage (continuous_id.smul continuous_const)
    apply closure_minimal _ hc (projection_dense G hs he he' hd h1 h2 h0 _ _ hn' t)
    rintro _ ⟨z,hz,rfl⟩
    have h' := hline (s*z.1-r*z.2)
    rw [← dec] at h'
    have hh := G.topologicalClosure.sub_mem (G.le_topologicalClosure hz) h'
    rwa [sub_sub_cancel] at hh
  intro z
  change z ∈ G.topologicalClosure
  have hz := hline (s*z.1-r*z.2)
  rw [← dec] at hz
  simpa only [sub_add_cancel] using G.topologicalClosure.add_mem hz (hR (-w*z.1 + v*z.2))

/- Coordinates in the real quadratic field. -/

local instance : Fact (¬ IsSquare (13 : ℚ)) := ⟨by rw [Rat.isSquare_ofNat_iff]; norm_num⟩
private abbrev K := QuadraticAlgebra ℚ 13 0
private abbrev Emb := K →ₐ[ℚ] ℝ
private def d : K := ⟨1/2,1/2⟩
private theorem d_rel : d^2 = d+3 := by
  ext <;> norm_num [d, pow_two, show (3 : K).re = 3 from rfl, show (3 : K).im = 0 from rfl]

private theorem d_ne : d ≠ 0 := by
  intro h
  have he := d_rel
  rw [h] at he
  norm_num at he

private theorem K_irrat (x : K) : x^2 ≠ 3 := by
  intro h
  rw [sq] at h
  have he := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [show (3 : K).re = 3 from rfl, show (3 : K).im = 0 from rfl] at he hi
  have h0 : x.re * x.im = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h
  · have : IsSquare (39 : ℚ) := ⟨13*x.im, by rw [h] at he; nlinarith⟩
    exact (by rw [Rat.isSquare_ofNat_iff]; norm_num : ¬IsSquare (39:ℚ)) this
  · have : IsSquare (3 : ℚ) := ⟨x.re, by rw [h] at he; nlinarith⟩
    exact (by rw [Rat.isSquare_ofNat_iff]; norm_num : ¬IsSquare (3:ℚ)) this

private def L : Emb :=
  QuadraticAlgebra.lift ⟨Real.sqrt 13, by
    norm_num [Algebra.smul_def, ← pow_two, Real.sq_sqrt]⟩
private def R : Emb :=
  QuadraticAlgebra.lift ⟨-Real.sqrt 13, by
    norm_num [Algebra.smul_def, ← pow_two, Real.sq_sqrt]⟩
private theorem L_eq (x : K) : L x = (x.re : ℝ) + x.im * Real.sqrt 13 := by
  change x.re • (1:ℝ) + x.im • Real.sqrt 13 = _
  simp [Algebra.smul_def]
private theorem R_eq (x : K) : R x = (x.re : ℝ) - x.im * Real.sqrt 13 := by
  change x.re • (1:ℝ) + x.im • (-Real.sqrt 13) = _
  simp [Algebra.smul_def, sub_eq_add_neg]
private theorem L_star (x : K) : L (star x) = R x := by
  simp [L_eq, R_eq, sub_eq_add_neg]
private theorem Ld : L d = (1 + Real.sqrt 13) / 2 := by
  rw [L_eq]
  norm_num [d]
  ring
private theorem Rd : R d = (1 - Real.sqrt 13) / 2 := by
  rw [R_eq]
  norm_num [d]
  ring
private theorem Ld_pos : 0 < L d := by rw [Ld]; positivity
private theorem Rd_neg : R d < 0 := by
  rw [Rd]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13), Real.sqrt_nonneg (13:ℝ)]
private theorem dprod : L d * R d = -3 := by
  rw [Ld,Rd]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]

private def D (σ : Emb) := Real.sqrt |σ d|
private theorem Dp (σ : Emb) : 0 < D σ := Real.sqrt_pos.mpr (abs_pos.mpr ((map_ne_zero_iff σ σ.injective).mpr d_ne))
private theorem D2 (σ : Emb) : D σ^2 = |σ d| := Real.sq_sqrt (abs_nonneg _)
private theorem D4 (σ : Emb) : D σ^4 = (σ d)^2 := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, D2, sq_abs]

private theorem disjoint (x y : K) (h : L x / D L = R y / D R) : x = 0 := by
  by_contra hn
  have hx : L x ≠ 0 := (map_ne_zero_iff L L.injective).mpr hn
  have he := (div_eq_div_iff (Dp _).ne' (Dp _).ne').mp h
  have he2 := congrArg (fun u : ℝ => u^2) he
  simp only [mul_pow, D2, abs_of_pos Ld_pos, abs_of_neg Rd_neg] at he2
  apply K_irrat (d * star y / x)
  apply (show Function.Injective L from L.injective)
  rw [map_pow, map_div₀, map_mul, L_star, map_ofNat]
  field_simp
  linear_combination -(L d) * he2 - (L x)^2 * dprod

private structure Pt where
  x : K
  y : K
  eq : y^2 = x^3 - d^2*x
  left : 0 < L x
  right : 0 < R x

private theorem Pt.xne (P : Pt) : P.x ≠ 0 := fun h => P.left.ne (by rw [h, map_zero])
private theorem Pt.yne (P : Pt) : P.y ≠ 0 := by
  intro h
  have he := P.eq
  rw [h] at he
  have h1 : (P.x - d)*(P.x+d) * P.x = 0 := by linear_combination -he
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right P.xne) with hx | hx
  · exact (lt_asymm P.right (by rw [sub_eq_zero.mp hx]; exact Rd_neg))
  · exact (lt_asymm P.left (by rw [eq_neg_of_add_eq_zero_left hx, map_neg]; exact neg_neg_of_pos Ld_pos))

private def Pt.z (P : Pt) := P.y / P.x
private def par (σ : Emb) (P : Pt) := σ P.z / D σ
private theorem Pt.zne (P : Pt) : P.z ≠ 0 := div_ne_zero P.yne P.xne

private theorem coord (σ : Emb) (P : Pt) (hp : 0 < σ P.x) :
    σ P.x = D σ^2 * a (par σ P) ∧ σ P.y = D σ^3 * (par σ P * a (par σ P)) := by
  have hd := Dp σ
  have ha : a (par σ P) = σ P.x / D σ ^ 2 := by
    apply a_eq (by positivity)
    have he := congrArg σ P.eq
    simp only [map_pow, map_sub, map_mul] at he
    rw [← D4] at he
    rw [par, Pt.z, map_div₀]
    field_simp
    linear_combination -he
  rw [ha, par, Pt.z, map_div₀]
  constructor <;> field_simp

private theorem par_ne (σ : Emb) (P : Pt) : par σ P ≠ 0 :=
  div_ne_zero ((map_ne_zero_iff σ σ.injective).mpr P.zne) (Dp σ).ne'

private theorem par_add_ne (σ : Emb) {P Q : Pt} (h : P.z + Q.z ≠ 0) :
    par σ P + par σ Q ≠ 0 := by
  rw [par, par, ← add_div, ← map_add]
  exact div_ne_zero ((map_ne_zero_iff σ σ.injective).mpr h) (Dp σ).ne'

private def Pt.flip (P : Pt) : Pt :=
  ⟨P.x, -P.y, by rw [neg_sq, P.eq], P.left, P.right⟩

private theorem par_flip (σ : Emb) (P : Pt) : par σ P.flip = -par σ P := by
  simp [par, Pt.z, Pt.flip, neg_div]

private def slope (P Q : Pt) := P.z + (Q.x + (P.x-P.z^2))/(P.z+Q.z)
private def sx (P Q : Pt) := slope P Q ^ 2 - P.x - Q.x
private def sy (P Q : Pt) := slope P Q * (P.x - sx P Q) - P.y

private theorem mapped_sum (σ : Emb) {P Q : Pt}
    (hp : 0 < σ P.x) (hq : 0 < σ Q.x) (h : P.z+Q.z ≠ 0) :
    σ (sx P Q) = D σ^2 * X (par σ P) (par σ Q) ∧
    σ (sy P Q) = D σ^3 * Y (par σ P) (par σ Q) := by
  have hn := par_add_ne σ h
  have ht := (Dp σ).ne'
  have hz (U : Pt) : σ U.z = D σ * par σ U := by rw [par]; field_simp
  have hs : σ (slope P Q) = D σ * lam (par σ P) (par σ Q) := by
    simp only [slope, map_add, map_sub, map_div₀, map_pow, (coord σ P hp).1, (coord σ Q hq).1,
      hz, lam, q]
    rw [← mul_add (D σ) (par σ P) (par σ Q)]
    field_simp
  have hx : σ (sx P Q) = D σ^2 * X (par σ P) (par σ Q) := by
    rw [sx, map_sub, map_sub, map_pow, hs, (coord σ P hp).1, (coord σ Q hq).1, X]
    ring
  refine ⟨hx, ?_⟩
  rw [sy, map_sub, map_mul, map_sub, hs, hx, (coord σ P hp).1, (coord σ P hp).2, Y]
  ring

private def plus (P Q : Pt) (h : P.z + Q.z ≠ 0) : Pt where
  x := sx P Q
  y := sy P Q
  eq := by
    apply (show Function.Injective L from L.injective)
    have h0 := mapped_sum L P.left Q.left h
    rw [map_pow, map_sub, map_pow, map_mul, map_pow, ← D4, h0.1, h0.2]
    linear_combination D L ^ 6 * Y_eq (par_add_ne L h)
  left := by
    rw [(mapped_sum L P.left Q.left h).1]
    exact mul_pos (sq_pos_of_pos (Dp _)) (Xp (par_add_ne _ h))
  right := by
    rw [(mapped_sum R P.right Q.right h).1]
    exact mul_pos (sq_pos_of_pos (Dp _)) (Xp (par_add_ne _ h))

private theorem par_plus (σ : Emb) {P Q : Pt}
    (hp : 0 < σ P.x) (hq : 0 < σ Q.x) (h : P.z+Q.z ≠ 0) :
    par σ (plus P Q h) = F (par σ P) (par σ Q) := by
  obtain ⟨hx,hy⟩ := mapped_sum σ hp hq h
  change σ (sy P Q / sx P Q) / D σ = _
  rw [map_div₀, hx, hy, F]
  have := (Dp σ).ne'
  have := (Xp (par_add_ne σ h)).ne'
  field_simp

private def G : AddSubgroup Plane := by
  refine ⟨⟨⟨{z | ((↑z.1 : T) = 0 ∧ (↑z.2 : T) = 0) ∨
    ∃ P : Pt, (↑z.1 : T) = ang (par L P) ∧ (↑z.2 : T) = ang (par R P)}, ?_⟩, .inl ⟨rfl,rfl⟩⟩, ?_⟩
  · rintro x y hx hy
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, AddCircle.coe_add] at hx hy ⊢
    rcases hx with ⟨h,k⟩ | ⟨P,h,k⟩
    · rw [h,k,zero_add,zero_add]
      exact hy
    rcases hy with ⟨h',k'⟩ | ⟨Q,h',k'⟩
    · rw [h',k',add_zero,add_zero]
      exact .inr ⟨P,h,k⟩
    rw [h,k,h',k']
    by_cases hn : P.z + Q.z = 0
    · have he (σ : Emb) : par σ P = -par σ Q := by
        rw [par, par, eq_neg_of_add_eq_zero_left hn, map_neg, neg_div]
      left
      rw [he L, he R, ang_neg, ang_neg, neg_add_cancel, neg_add_cancel]
      exact ⟨rfl,rfl⟩
    right
    refine ⟨plus P Q hn, ?_⟩
    rw [par_plus _ P.left Q.left, par_plus _ P.right Q.right, ang_add (par_add_ne L hn),
      ang_add (par_add_ne R hn)]
    exact ⟨rfl,rfl⟩
  · rintro z (⟨h,k⟩ | ⟨P,h,k⟩)
    · left
      rw [Prod.fst_neg,Prod.snd_neg,AddCircle.coe_neg,AddCircle.coe_neg,h,k,neg_zero]
      exact ⟨rfl,rfl⟩
    · right
      refine ⟨P.flip, ?_⟩
      rw [Prod.fst_neg,Prod.snd_neg,AddCircle.coe_neg,AddCircle.coe_neg,h,k,par_flip,par_flip,
        ang_neg,ang_neg]
      exact ⟨rfl,rfl⟩

private theorem separated : Separate G := by
  rintro x (⟨hx,_⟩ | ⟨P,hx,_⟩) y hy h
  · rw [hx,add_zero]
  · rcases hy with ⟨_,hy⟩ | ⟨Q,_,hy⟩
    · rw [h,hy,add_zero]
    · rw [hx,hy] at h
      exact False.elim (P.zne (disjoint _ _ (ang_inj h)))

private theorem par_eq {P Q : Pt} {σ : Emb} (hp : 0 < σ P.x) (hq : 0 < σ Q.x)
    (h : angle (par σ P) = angle (par σ Q)) : P.x = Q.x := by
  apply (show Function.Injective σ from σ.injective)
  rw [(coord σ P hp).1, (coord σ Q hq).1, angle_mono.injective h]

private theorem dense_G (P : ℕ → Pt) (hp : Function.Injective (fun n => (P n).x)) :
    Dense (G : Set Plane) := by
  let p := fun n => (angle (par L (P n)), angle (par R (P n)))
  refine plane_dense G separated (.inl ⟨AddCircle.coe_period _,rfl⟩)
    (.inl ⟨rfl,AddCircle.coe_period _⟩) (p := p) (fun n => .inr ⟨P n,rfl,rfl⟩) ?_ ?_ ?_
  · intro n
    rw [Prod.norm_def]
    exact max_le (by rw [Real.norm_eq_abs,abs_of_pos (angle_pos _)]; exact (angle_lt _).le)
      (by rw [Real.norm_eq_abs,abs_of_pos (angle_pos _)]; exact (angle_lt _).le)
  · intro i j h
    exact hp (par_eq (P i).left (P j).left h)
  · intro i j h
    exact hp (par_eq (P i).right (P j).right h)

/- Tangent doubles, also for initial points outside the identity components. -/

private def tangentSlope (x y : K) := (3*x^2-d^2)/(2*y)
private def tx (x y : K) := tangentSlope x y ^ 2 - 2*x
private def ty (x y : K) := tangentSlope x y * (x - tx x y) - y

private theorem tx_eq {x y : K} (h : y^2 = x^3-d^2*x) (hy : y ≠ 0) :
    tx x y = ((x^2+d^2)/(2*y))^2 := by
  unfold tx tangentSlope
  field_simp
  linear_combination -8 * x * h

private theorem tx_pos (σ : Emb) {x y : K} (h : y^2 = x^3-d^2*x) (hy : y ≠ 0) :
    0 < σ (tx x y) := by
  rw [tx_eq h hy, map_pow, map_div₀, map_add, map_pow, map_pow, map_mul, map_ofNat]
  have hd := (map_ne_zero_iff σ σ.injective).mpr d_ne
  have hn := (map_ne_zero_iff σ σ.injective).mpr hy
  exact sq_pos_of_ne_zero (div_ne_zero (by positivity) (by positivity))

private def twice (x y : K) (h : y^2 = x^3-d^2*x) (hy : y ≠ 0) : Pt where
  x := tx x y
  y := ty x y
  eq := by
    have hl : 2 * tangentSlope x y * y = 3*x^2-d^2 := by unfold tangentSlope; field_simp
    have hx : tangentSlope x y ^ 2 = tx x y + 2*x := by unfold tx; ring
    unfold ty
    linear_combination h - (x - tx x y) * hl + (x - tx x y)^2 * hx
  left := tx_pos _ h hy
  right := tx_pos _ h hy

private def Pt.tw (P : Pt) := twice P.x P.y P.eq P.yne

private theorem Pt.tw_eq (P : Pt) : P.tw.x = ((P.x^2 + d^2)/(2*P.y))^2 :=
  tx_eq P.eq P.yne
private theorem Pt.tw_rec (P : Pt) : P.tw.x =
    (P.x^2+d^2)^2/(4*P.x*(P.x^2-d^2)) := by
  rw [P.tw_eq, div_pow, mul_pow, P.eq]
  congr 1
  ring

private theorem Pt.tw_plus (P : Pt) : P.tw = plus P P (by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero P.zne) := by
  have hs : slope P P = tangentSlope P.x P.y := by
    have hx := P.xne
    have hy := P.yne
    unfold slope Pt.z tangentSlope
    rw [← two_mul]
    field_simp
    linear_combination P.eq
  have hx : sx P P = tx P.x P.y := by rw [sx, hs, tx]; ring
  have hy : sy P P = ty P.x P.y := by rw [sy, hs, hx, ty]
  cases P
  simp only [Pt.tw, twice, plus, Pt.mk.injEq]
  exact ⟨hx.symm,hy.symm⟩

private theorem twice_ang (σ : Emb) (P : Pt) (hp : 0 < σ P.x) :
    ang (par σ P.tw) = ang (par σ P) + ang (par σ P) := by
  have h : P.z + P.z ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero P.zne
  rw [P.tw_plus, par_plus σ hp hp, ang_add (par_add_ne σ h)]

private def dbl (a b c e : ℚ) :=
  ∃ i j k l : ℚ, let x : ℝ := i+j*Real.sqrt 13
                 let y : ℝ := k+l*Real.sqrt 13
                 let D := (1+Real.sqrt 13)/2
                 let r := (3*x^2-D^2)/(2*y)
                 let X := r^2-2*x
                 y ≠ 0 ∧ y^2=x^3-D^2*x ∧ X=(a:ℝ)+b*Real.sqrt 13 ∧ r*(x-X)-y=(c:ℝ)+e*Real.sqrt 13

private def U (u : ℚ) := ∃ a b c e : ℚ, dbl a b c e ∧ u*(a^2-13*b^2)=1

private theorem dbl_iff (a b c e : ℚ) :
    dbl a b c e ↔ ∃ x y : K, y ≠ 0 ∧ y^2 = x^3-d^2*x ∧
      tx x y = ⟨a,b⟩ ∧ ty x y = ⟨c,e⟩ := by
  have hin : Function.Injective L := L.injective
  have htx (x y : K) : L (tx x y) =
      ((3*(L x)^2-((1+Real.sqrt 13)/2)^2)/(2*L y))^2 - 2*L x := by
    simp only [tx, tangentSlope, map_sub, map_pow, map_mul, map_div₀, map_ofNat, Ld]
  have hty (x y : K) : L (ty x y) =
      ((3*(L x)^2-((1+Real.sqrt 13)/2)^2)/(2*L y)) * (L x - L (tx x y)) - L y := by
    simp only [ty, tangentSlope, map_sub, map_pow, map_mul, map_div₀, map_ofNat, Ld]
  constructor
  · rintro ⟨i,j,k,l,hn,he,hx,hy⟩
    refine ⟨⟨i,j⟩,⟨k,l⟩, (map_ne_zero_iff L hin).mp ?_, hin ?_, hin ?_, hin ?_⟩
    · rw [L_eq]; exact hn
    · rw [map_pow, map_sub, map_pow, map_mul, map_pow, Ld, L_eq, L_eq]; exact he
    · rw [htx, L_eq, L_eq, L_eq]; exact hx
    · rw [hty, htx, L_eq, L_eq, L_eq]; exact hy
  · rintro ⟨x,y,hn,he,hx,hy⟩
    have hm := congrArg L he
    rw [map_pow, map_sub, map_pow, map_mul, map_pow, Ld] at hm
    refine ⟨x.re,x.im,y.re,y.im,?_⟩
    dsimp only
    rw [← L_eq, ← L_eq, ← htx, ← hty, ← L_eq (⟨a,b⟩:K), ← L_eq (⟨c,e⟩:K)]
    exact ⟨(map_ne_zero_iff L hin).mpr hn, hm, congrArg L hx, congrArg L hy⟩

private theorem Pt.dbl (P : Pt) : dbl P.tw.x.re P.tw.x.im P.tw.y.re P.tw.y.im :=
  (dbl_iff _ _ _ _).mpr ⟨P.x,P.y,P.yne,P.eq,rfl,rfl⟩

private theorem Pt.bound (σ : Emb) (P : Pt) (hp : 0 < σ P.x) : |σ d| < σ P.x := by
  have he := congrArg σ P.eq
  rw [map_pow, map_sub, map_pow, map_mul, map_pow] at he
  have hy := sq_pos_of_ne_zero ((map_ne_zero_iff σ σ.injective).mpr P.yne)
  have hg : (σ d)^2 < (σ P.x)^2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    nlinarith
  exact (sq_lt_sq₀ (abs_nonneg _) hp.le).mp (by rw [sq_abs]; exact hg)

private theorem prod_x (x : K) : L x * R x = ((x.re^2 - 13*x.im^2 : ℚ):ℝ) := by
  rw [L_eq, R_eq]
  push_cast
  linear_combination - (x.im : ℝ)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)

private theorem U_bound (u : ℚ) (hu : U u) : 0 < u ∧ u < 1/3 := by
  obtain ⟨a,b,c,e,h,he⟩ := hu
  obtain ⟨x,y,hy,hxy,hx,_⟩ := (dbl_iff _ _ _ _).mp h
  let P := twice x y hxy hy
  have hp : (3:ℝ) < L P.x * R P.x := by
    have h0 := mul_lt_mul (P.bound L P.left) (P.bound R P.right).le
      (abs_pos.mpr Rd_neg.ne) P.left.le
    rw [← abs_mul, dprod] at h0
    norm_num at h0
    exact h0
  rw [prod_x, show P.x = ⟨a,b⟩ from hx] at hp
  have hq : (3:ℚ) < a^2 - 13*b^2 := by exact_mod_cast hp
  have hn : a^2 - 13*b^2 ≠ 0 := by linarith
  rw [(eq_div_iff hn).mpr he]
  exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) hq⟩

private def ordinate (σ : Emb) (s : ℝ) := D σ ^ 3 * (s * a s)
private theorem ordinate_cont (σ : Emb) : Continuous (ordinate σ) := by
  have : Continuous a := continuous_iff_continuousAt.mpr (fun s => (da s).continuousAt)
  unfold ordinate
  fun_prop
private theorem ordinate_onto (σ : Emb) : Function.Surjective (ordinate σ) := by
  intro y
  have hd := Dp σ
  let t := |y| / D σ ^ 3
  have ht : 0 ≤ t := by unfold t; positivity
  have ha : 1 ≤ a t := by
    have he := aq t
    unfold q at he
    nlinarith [ap t, mul_nonneg (ap t).le (sq_nonneg t)]
  have h1 : |y| ≤ ordinate σ t := by
    rw [ordinate, ← mul_assoc, show D σ ^ 3 * t = |y| by unfold t; field_simp]
    exact le_mul_of_one_le_right (abs_nonneg _) ha
  have h2 : ordinate σ (-t) = -ordinate σ t := by rw [ordinate, ordinate, a_neg]; ring
  obtain ⟨s,_,he⟩ := intermediate_value_Icc (neg_le_self ht) (ordinate_cont σ).continuousOn
    (show y ∈ Icc _ _ from ⟨by linarith [neg_abs_le y], (le_abs_self y).trans h1⟩)
  exact ⟨s,he⟩

private def chart (z : Plane) : Plane :=
  ((ordinate L z.1 + ordinate R z.2)/2, (ordinate L z.1 - ordinate R z.2)/(2*Real.sqrt 13))

private theorem chart_cont : Continuous chart := by
  have hL := ordinate_cont L
  have hR := ordinate_cont R
  unfold chart
  fun_prop

private theorem chart_onto : Function.Surjective chart := by
  rintro ⟨x,y⟩
  obtain ⟨s,hs⟩ := ordinate_onto L (x + y*Real.sqrt 13)
  obtain ⟨t,ht⟩ := ordinate_onto R (x - y*Real.sqrt 13)
  refine ⟨(s,t), ?_⟩
  simp only [chart, hs, ht, Prod.mk.injEq]
  have hn : Real.sqrt 13 ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

private theorem chart_pt (P : Pt) :
    chart (par L P, par R P) = ((P.y.re:ℝ), (P.y.im:ℝ)) := by
  have hL : ordinate L (par L P) = L P.y := (coord L P P.left).2.symm
  have hR : ordinate R (par R P) = R P.y := (coord R P P.right).2.symm
  simp only [chart, hL, hR, L_eq, R_eq, Prod.mk.injEq]
  have hn : Real.sqrt 13 ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

private theorem Y_dense (P : ℕ → Pt) (hp : Function.Injective (fun n => (P n).x)) :
    Dense {p : Plane | ∃ c e : ℚ, (∃ a b : ℚ, dbl a b c e) ∧ p = ((c:ℝ),(e:ℝ))} := by
  let half := fun s : ℝ => (2:ℝ)⁻¹ * angle s
  have ho : IsOpenMap half :=
    (Homeomorph.smulOfNeZero (α := ℝ) (2:ℝ)⁻¹ (by norm_num)).isOpenMap.comp angle_open
  have hd := (dense_G P hp).preimage (ho.prodMap ho)
  intro z
  obtain ⟨s,rfl⟩ := chart_onto z
  apply map_mem_closure chart_cont (hd s)
  intro t ht
  have he (u : ℝ) : ang u = (↑(half u) : T) + ↑(half u) := by
    rw [← AddCircle.coe_add, ang, show half u + half u = angle u by unfold half; ring]
  change ((↑(half t.1) : T) = 0 ∧ (↑(half t.2) : T) = 0) ∨
    ∃ P : Pt, (↑(half t.1) : T) = ang (par L P) ∧ (↑(half t.2) : T) = ang (par R P) at ht
  rcases ht with ⟨h,_⟩ | ⟨Q,h,k⟩
  · exact False.elim (ang_ne t.1 (by rw [he, h, add_zero]))
  · refine ⟨Q.tw.y.re,Q.tw.y.im,⟨_,_,Q.dbl⟩,?_⟩
    have e : t = (par L Q.tw, par R Q.tw) := by
      apply Prod.ext
      · exact ang_inj (by rw [he t.1, h]; exact (twice_ang L Q Q.left).symm)
      · exact ang_inj (by rw [he t.2, k]; exact (twice_ang R Q Q.right).symm)
    rw [e, chart_pt]

/- The point (d+1,d+2) gives an infinite sequence under doubling. -/

private theorem q0eq : (d+2)^2 = (d+1)^3 - d^2*(d+1) := by linear_combination -d_rel
private theorem q0ne : d+2 ≠ 0 := by
  apply (map_ne_zero_iff L L.injective).mp
  rw [map_add, map_ofNat]
  exact (by have := Ld_pos; positivity)
private def seed : Pt := twice (d+1) (d+2) q0eq q0ne
private theorem seed_x : seed.x = ((4*d+7)/(2*(d+2)))^2 := by
  have he : (d+1)^2 + d^2 = 4*d+7 := by linear_combination 2*d_rel
  exact (tx_eq q0eq q0ne).trans (by rw [he])

private def v2 : K →ₐ[ℚ] ℂ_[2] := IsAlgClosed.lift
private theorem n2 : ‖(2:ℂ_[2])‖ = 1/2 := by
  have := norm_algebraMap' ℂ_[2] (2:ℚ_[2])
  rw [map_ofNat] at this
  exact this.trans (by simpa only [Nat.cast_ofNat, one_div] using (Padic.norm_p (p := 2)))
private theorem n4 : ‖(4:ℂ_[2])‖ = 1/4 := by
  rw [show (4:ℂ_[2]) = 2^2 by norm_num, norm_pow, n2]
  norm_num

private theorem nd : ‖v2 d‖ ≤ 1 := by
  have he := congrArg v2 d_rel
  rw [map_pow, map_add, map_ofNat] at he
  have h3 : ‖(3:ℂ_[2])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ 3
  have h := IsUltrametricDist.norm_add_le_max (v2 d) 3
  rw [← he, norm_pow] at h
  by_contra! hc
  rw [max_eq_left (h3.trans hc.le)] at h
  nlinarith

private theorem seed_large : 1 < ‖v2 seed.x‖ := by
  have h7 : ‖(7:ℂ_[2])‖ = 1 := by
    have h : ‖(7:ℚ_[2])‖ = 1 := le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 7)
      (le_of_not_gt (fun h => (by norm_num : ¬2 ∣ 7) (Padic.norm_natCast_lt_one_iff.mp h)))
    simpa only [map_ofNat,h] using norm_algebraMap' ℂ_[2] (7:ℚ_[2])
  have h4 : ‖4*v2 d‖ < ‖(7:ℂ_[2])‖ := by rw [norm_mul,n4,h7]; linarith [nd]
  have h2 : ‖v2 d + 2‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le nd (by rw [n2]; norm_num))
  have hn : 0 < ‖v2 d + 2‖ := by
    rw [norm_pos_iff, ← map_ofNat v2 2, ← map_add]
    exact (map_ne_zero_iff v2 v2.injective).mpr q0ne
  rw [seed_x, map_pow, map_div₀, map_mul, map_add, map_add, map_mul,
    map_ofNat, map_ofNat, map_ofNat, norm_pow, norm_div, norm_mul, n2,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h4.ne, max_eq_right h4.le, h7]
  exact one_lt_pow₀ (by rw [one_lt_div (by positivity)]; linarith) (by norm_num)

private theorem tw_large (P : Pt) (hp : 1 < ‖v2 P.x‖) :
    ‖v2 P.x‖ < ‖v2 P.tw.x‖ := by
  have h : ‖(v2 d)^2‖ < ‖(v2 P.x)^2‖ := by
    rw [norm_pow,norm_pow]
    exact pow_lt_pow_left₀ (nd.trans_lt hp) (norm_nonneg _) (by norm_num)
  have h' : ‖-((v2 d)^2)‖ < ‖(v2 P.x)^2‖ := by rw [norm_neg]; exact h
  rw [P.tw_rec, map_div₀, map_pow, map_mul, map_mul, map_add, map_sub, map_pow, map_pow,
    map_ofNat, norm_div, norm_pow, norm_mul, norm_mul, n4, sub_eq_add_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne',
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h'.ne',
    max_eq_left h.le, max_eq_left h'.le, norm_pow]
  have h0 : 0 < ‖v2 P.x‖ := zero_lt_one.trans hp
  field_simp
  linarith

private def seq (n : ℕ) : Pt := Pt.tw^[n] seed

private theorem seq_inj : Function.Injective (fun n => (seq n).x) := by
  have hs (n : ℕ) : seq (n+1) = (seq n).tw := Function.iterate_succ_apply' _ _ _
  have hp (n : ℕ) : 1 < ‖v2 (seq n).x‖ := by
    induction n with
    | zero => exact seed_large
    | succ n ih => rw [hs]; exact ih.trans (tw_large _ ih)
  have hm : StrictMono (fun n => ‖v2 (seq n).x‖) :=
    strictMono_nat_of_lt_succ fun n => by rw [hs]; exact tw_large _ (hp n)
  exact fun i j h => hm.injective (by dsimp at *; rw [h])

/- The reciprocal of the abscissa of a difference extends by zero on the
diagonal. Two algebraically equivalent formulas cover all finite limits. -/

private def A (P Q : Pt) := (P.x+Q.x) * (P.x*Q.x-d^2)
private def C (P Q : Pt) := (P.x*Q.x+d^2)^2
private def zeta (P Q : Pt) := (A P Q - 2*P.y*Q.y)/C P Q
private def dupInv (z : K) := 4*z*(1-d^2*z^2)/(1+d^2*z^2)^2
private def val (P Q : Pt) : ℚ := QuadraticAlgebra.norm (dupInv (zeta P Q))

private theorem C_ne (P Q : Pt) : P.x*Q.x+d^2 ≠ 0 := by
  apply (map_ne_zero_iff L L.injective).mp
  rw [map_add, map_mul, map_pow]
  exact (add_pos_of_pos_of_nonneg (mul_pos P.left Q.left) (sq_nonneg _)).ne'

private theorem zeta_cross (P Q : Pt) :
    zeta P Q * (A P Q + 2*P.y*Q.y) = (P.x - Q.x)^2 := by
  have h : C P Q ≠ 0 := pow_ne_zero _ (C_ne P Q)
  rw [zeta, div_mul_eq_mul_div, div_eq_iff h]
  unfold A C
  linear_combination -(4*Q.y^2) * P.eq - 4*(P.x^3 - d^2*P.x)*Q.eq

private theorem zeta_infty (P Q : Pt) : zeta P Q =
    ((P.x⁻¹ + Q.x⁻¹) * (1-d^2*(P.x⁻¹*Q.x⁻¹)) -
      2*(P.y/P.x^2)*(Q.y/Q.x^2))/(1+d^2*(P.x⁻¹*Q.x⁻¹))^2 := by
  have hx := P.xne
  have hy := Q.xne
  have hc := C_ne P Q
  have hs : 1+d^2*(P.x⁻¹*Q.x⁻¹) = (P.x*Q.x+d^2)/(P.x*Q.x) := by
    field_simp
  rw [hs, zeta, C, A]
  field_simp
  ring

private theorem diff_condition {P Q : Pt} (h : P.x ≠ Q.x) :
    P.z + Q.flip.z ≠ 0 := by
  have hn : Q.flip.z = -Q.z := neg_div _ _
  rw [hn, ← sub_eq_add_neg]
  intro hz
  apply h
  apply par_eq P.left Q.left
  rw [par, par, sub_eq_zero.mp hz]

private theorem Pt.z_sq (P : Pt) : P.z^2 * P.x = P.x^2 - d^2 := by
  have hn := P.xne
  rw [Pt.z]
  field_simp
  linear_combination P.eq

private theorem diff_slope {P Q : Pt} (h : P.x ≠ Q.x) :
    slope P Q.flip = (P.y + Q.y)/(P.x - Q.x) := by
  have hd := diff_condition h
  have hf : Q.flip.z = -Q.z := neg_div _ _
  rw [hf] at hd
  rw [slope, hf, show Q.flip.x = Q.x from rfl]
  have hm (P : Pt) : P.y = P.z*P.x := (div_mul_cancel₀ _ P.xne).symm
  rw [hm P,hm Q]
  have h0 := sub_ne_zero.mpr h
  field_simp
  linear_combination -P.z_sq + Q.z_sq

private theorem diff_inv {P Q : Pt} (h : P.x ≠ Q.x) :
    zeta P Q = (plus P Q.flip (diff_condition h)).x⁻¹ := by
  have h0 : sx P Q.flip = (A P Q + 2*P.y*Q.y)/(P.x-Q.x)^2 := by
    rw [sx,diff_slope h,show Q.flip.x = Q.x from rfl,A]
    have hn := sub_ne_zero.mpr h
    field_simp
    linear_combination P.eq + Q.eq
  change zeta P Q = (sx P Q.flip)⁻¹
  apply eq_inv_of_mul_eq_one_left
  rw [h0, ← mul_div_assoc, zeta_cross, div_self (pow_ne_zero _ (sub_ne_zero.mpr h))]

private theorem Pt.dupInv_tw (P : Pt) : dupInv (P.x⁻¹) = P.tw.x⁻¹ := by
  have hn := P.xne
  have hc : P.x^2+d^2 ≠ 0 := by rw [sq]; exact C_ne P P
  have hs : 1+d^2*(P.x⁻¹)^2 = (P.x^2+d^2)/P.x^2 := by field_simp
  rw [P.tw_rec, dupInv, inv_div, hs]
  field_simp

private theorem val_mem {P Q : Pt} (h : P.x ≠ Q.x) : U (val P Q) := by
  let T := plus P Q.flip (diff_condition h)
  have he : dupInv (zeta P Q) = T.tw.x⁻¹ := by rw [diff_inv h]; exact T.dupInv_tw
  refine ⟨_,_,_,_,T.dbl,?_⟩
  have hm := congrArg (QuadraticAlgebra.norm (a := 13) (b := 0))
    (inv_mul_cancel₀ T.tw.xne)
  rw [map_mul, map_one] at hm
  have hq : QuadraticAlgebra.norm T.tw.x = T.tw.x.re^2 - 13*T.tw.x.im^2 := by
    rw [QuadraticAlgebra.norm_def]
    ring
  rw [val, he, ← hq]
  exact hm

/- Local limits. Use the same nonprincipal ultrafilter at every place. -/

private abbrev free := Ultrafilter.of (atTop : Filter ℕ)
private abbrev f0 : Filter ℕ := (free : Filter ℕ)
private abbrev f2 : Filter (ℕ × ℕ) := f0 ×ˢ f0

section LocalLimits

variable {p : ℕ} [Fact p.Prime]

private theorem lim_bounded (σ : K →ₐ[ℚ] ℂ_[p]) (x : ℕ → K) {b : ℝ}
    (h : ∀ᶠ n in f0, ‖σ (x n)‖ ≤ b) :
    ∃ t, Tendsto (fun n => σ (x n)) f0 (𝓝 t) := by
  let e := σ (QuadraticAlgebra.omega : K)
  let V := Submodule.span ℚ_[p] ({1,e} : Set ℂ_[p])
  have : FiniteDimensional ℚ_[p] V := FiniteDimensional.span_of_finite _ (by simp)
  have : ProperSpace V := FiniteDimensional.proper ℚ_[p] V
  have h1 : (1:ℂ_[p]) ∈ V := Submodule.subset_span (by simp)
  have he : e ∈ V := Submodule.subset_span (by simp)
  have hv (z : K) : σ z ∈ V := by
    obtain ⟨a,b⟩ := z
    have hz : σ (⟨a,b⟩ : K) = (a:ℚ_[p]) • (1:ℂ_[p]) + (b:ℚ_[p]) • e := by
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def b (QuadraticAlgebra.omega : K),
        map_add, map_mul, σ.commutes, σ.commutes]
      simp [Algebra.smul_def, e]
    rw [hz]
    exact V.add_mem (V.smul_mem _ h1) (V.smul_mem _ he)
  let y : ℕ → V := fun n => ⟨σ (x n),hv (x n)⟩
  have hy : ((Ultrafilter.map y free) : Filter V) ≤ 𝓟 (Metric.closedBall 0 b) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [h] with n hn
    rw [mem_preimage,Metric.mem_closedBall,dist_zero_right]
    exact hn
  obtain ⟨t,_,ht⟩ := (isCompact_closedBall (0:V) b).ultrafilter_le_nhds _ hy
  rw [Ultrafilter.coe_map] at ht
  exact ⟨t.val, (continuous_subtype_val.tendsto t).comp (show Tendsto y f0 (𝓝 t) from ht)⟩

private theorem coord_limits (σ : K →ₐ[ℚ] ℂ_[p]) :
    (∃ x y : ℂ_[p], Tendsto (fun n => σ (seq n).x) f0 (𝓝 x) ∧
      Tendsto (fun n => σ (seq n).y) f0 (𝓝 y) ∧ y^2 = x^3-(σ d)^2*x) ∨
    (Tendsto (fun n => (σ (seq n).x)⁻¹) f0 (𝓝 0) ∧
      Tendsto (fun n => σ (seq n).y / (σ (seq n).x)^2) f0 (𝓝 0)) := by
  have he (n : ℕ) : (σ (seq n).y)^2 = (σ (seq n).x)^3 - (σ d)^2 * σ (seq n).x := by
    rw [← map_pow, (seq n).eq, map_sub, map_mul, map_pow, map_pow]
  by_cases hb : ∃ b : ℝ, ∀ᶠ n in f0, ‖σ (seq n).x‖ ≤ b
  · left
    obtain ⟨b,hb⟩ := hb
    obtain ⟨x,hx⟩ := lim_bounded σ (fun n => (seq n).x) hb
    have hy2 : Tendsto (fun n => (σ (seq n).y)^2) f0 (𝓝 (x^3 - (σ d)^2*x)) := by
      simp only [he]
      exact (hx.pow 3).sub (hx.const_mul _)
    have hy' : Tendsto (fun n => ‖σ (seq n).y‖) f0 (𝓝 (Real.sqrt ‖x^3 - (σ d)^2*x‖)) := by
      simpa only [norm_pow,Real.sqrt_sq (norm_nonneg _)] using hy2.norm.sqrt
    obtain ⟨y,hy⟩ := lim_bounded σ (fun n => (seq n).y)
      ((hy'.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le)
    exact ⟨x,y,hx,hy,tendsto_nhds_unique (hy.pow 2) hy2⟩
  · right
    have ha : Tendsto (fun n => ‖σ (seq n).x‖) f0 atTop := by
      rw [tendsto_atTop]
      intro b
      apply Ultrafilter.frequently_iff_eventually.mp
      by_contra! hn
      exact hb ⟨b,hn.mono (fun _ h => h.le)⟩
    have hx : Tendsto (fun n => (σ (seq n).x)⁻¹) f0 (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_inv] using! ha.inv_tendsto_atTop
    refine ⟨hx,?_⟩
    have hy2 : Tendsto (fun n => (σ (seq n).y/(σ (seq n).x)^2)^2) f0 (𝓝 0) := by
      have hz : Tendsto (fun n => (σ (seq n).x)⁻¹ - (σ d)^2*((σ (seq n).x)⁻¹)^3) f0
          (𝓝 0) := by simpa using hx.sub ((hx.pow 3).const_mul ((σ d)^2))
      apply hz.congr'
      filter_upwards with n
      have hn := (map_ne_zero_iff σ σ.injective).mpr (seq n).xne
      rw [div_pow,he]
      field_simp
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_zero,Real.sqrt_zero,norm_pow,Real.sqrt_sq (norm_nonneg _)] using hy2.norm.sqrt

private theorem fstlim {α : Type} [TopologicalSpace α] {x : ℕ → α} {a : α}
    (h : Tendsto x f0 (𝓝 a)) : Tendsto (fun n : ℕ × ℕ => x n.1) f2 (𝓝 a) :=
  h.comp tendsto_fst

private theorem sndlim {α : Type} [TopologicalSpace α] {x : ℕ → α} {a : α}
    (h : Tendsto x f0 (𝓝 a)) : Tendsto (fun n : ℕ × ℕ => x n.2) f2 (𝓝 a) :=
  h.comp tendsto_snd

private theorem zeta_lim_affine (σ : K →ₐ[ℚ] ℂ_[p]) {x y : ℂ_[p]}
    (hx : Tendsto (fun n => σ (seq n).x) f0 (𝓝 x))
    (hy : Tendsto (fun n => σ (seq n).y) f0 (𝓝 y)) (he : y^2 = x^3-(σ d)^2*x) :
    Tendsto (fun i : ℕ × ℕ => σ (zeta (seq i.1) (seq i.2))) f2 (𝓝 0) := by
  have hu : Tendsto (fun i : ℕ × ℕ => σ (A (seq i.1) (seq i.2))) f2 (𝓝 (2*y*y)) := by
    have ha : 2*y*y = (x+x)*(x*x-(σ d)^2) := by linear_combination 2*he
    rw [ha]
    simp only [A, map_mul, map_add, map_sub, map_pow]
    exact ((fstlim hx).add (sndlim hx)).mul (((fstlim hx).mul (sndlim hx)).sub_const _)
  have hv : Tendsto (fun i : ℕ × ℕ => σ (2*(seq i.1).y*(seq i.2).y)) f2 (𝓝 (2*y*y)) := by
    simp only [map_mul,map_ofNat]
    exact ((fstlim hy).const_mul _).mul (sndlim hy)
  by_cases hc : x*x+(σ d)^2 ≠ 0
  · have hw : Tendsto (fun i : ℕ × ℕ => σ (C (seq i.1) (seq i.2))) f2
        (𝓝 ((x*x+(σ d)^2)^2)) := by
      simp only [C,map_pow,map_add,map_mul]
      exact (((fstlim hx).mul (sndlim hx)).add_const _).pow _
    simp only [zeta,map_div₀,map_sub]
    simpa only [sub_self,zero_div] using! (hu.sub hv).div hw (pow_ne_zero _ hc)
  · have hdn : σ d ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr d_ne
    have h0 := not_ne_iff.mp hc
    have hyn : y ≠ 0 := by
      intro hh
      have h1 : x*(x^2-(σ d)^2) = 0 := by rw [hh] at he; linear_combination -he
      rcases mul_eq_zero.mp h1 with h | h
      · rw [h,zero_mul,zero_add] at h0
        exact (pow_ne_zero _ hdn) h0
      · have h2 : 2 * (σ d)^2 = 0 := by linear_combination h0 - h
        exact (mul_ne_zero two_ne_zero (pow_ne_zero _ hdn)) h2
    have hb : 2*y*y + 2*y*y ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hyn) hyn)
    have hm := hu.add hv
    have ht := (((fstlim hx).sub (sndlim hx)).pow 2).div hm hb
    rw [sub_self,zero_pow (by norm_num : 2 ≠ 0),zero_div] at ht
    apply ht.congr'
    filter_upwards [hm.eventually_ne hb] with i hi
    have hh := congrArg σ (zeta_cross (seq i.1) (seq i.2))
    rw [map_mul,map_add,map_pow,map_sub] at hh
    exact (div_eq_iff hi).mpr hh.symm

private theorem zeta_lim_infty (σ : K →ₐ[ℚ] ℂ_[p])
    (hx : Tendsto (fun n => (σ (seq n).x)⁻¹) f0 (𝓝 0))
    (hy : Tendsto (fun n => σ (seq n).y / (σ (seq n).x)^2) f0 (𝓝 0)) :
    Tendsto (fun i : ℕ × ℕ => σ (zeta (seq i.1) (seq i.2))) f2 (𝓝 0) := by
  simp only [zeta_infty,map_div₀,map_pow,map_mul,map_sub,map_add,map_inv₀,map_ofNat,map_one]
  have h0 := ((fstlim hx).mul (sndlim hx)).const_mul ((σ d)^2)
  have h1 := ((fstlim hx).add (sndlim hx)).mul (h0.const_sub 1)
  have h2 := ((fstlim hy).const_mul 2).mul (sndlim hy)
  have h3 := (h0.const_add 1).pow 2
  simpa only [mul_zero,zero_mul,add_zero,sub_zero,one_pow,zero_div] using!
    (h1.sub h2).div h3 (by simp)

private theorem dout_lim (σ : K →ₐ[ℚ] ℂ_[p]) :
    Tendsto (fun i : ℕ × ℕ => σ (dupInv (zeta (seq i.1) (seq i.2)))) f2 (𝓝 0) := by
  have hz : Tendsto (fun i : ℕ × ℕ => σ (zeta (seq i.1) (seq i.2))) f2 (𝓝 0) := by
    rcases coord_limits σ with ⟨_,_,hx,hy,he⟩ | ⟨hx,hy⟩
    · exact zeta_lim_affine σ hx hy he
    · exact zeta_lim_infty σ hx hy
  have h := (hz.pow 2).const_mul ((σ d)^2)
  have ht := ((hz.const_mul 4).mul (h.const_sub 1)).div ((h.const_add 1).pow 2) (by simp)
  simp only [dupInv,map_div₀,map_pow,map_mul,map_sub,map_add,map_ofNat,map_one]
  simpa using! ht

private theorem val_lim :
    Tendsto (fun i : ℕ × ℕ => ‖(val (seq i.1) (seq i.2) : ℚ_[p])‖) f2 (𝓝 0) := by
  let σ : K →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  let τ := σ.comp (QuadraticAlgebra.starAlgEquiv (a := (13:ℚ)) (b := 0)).toAlgHom
  have he (z : K) : ‖((QuadraticAlgebra.norm z : ℚ) : ℚ_[p])‖ = ‖σ z * τ z‖ := by
    change _ = ‖σ z * σ (star z)‖
    rw [← map_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, σ.commutes,
      ← norm_algebraMap' ℂ_[p] ((QuadraticAlgebra.norm z : ℚ) : ℚ_[p])]
    simp
  simp only [val, he]
  simpa using ((dout_lim σ).mul (dout_lim τ)).norm

private theorem div_int_pow (k : ℕ) (z : ℤ)
    (h : ‖(z : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖^k) : (p:ℤ)^k ∣ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have ht : ‖(z : ℚ_[p])‖ < 1 :=
      h.trans_lt (pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (Nat.succ_ne_zero _))
    obtain ⟨w,rfl⟩ := Padic.norm_intCast_lt_one_iff.mp ht
    rw [Int.cast_mul,Int.cast_natCast,norm_mul,pow_succ'] at h
    have hp : 0 < ‖(p:ℚ_[p])‖ := by
      rw [norm_pos_iff]
      exact_mod_cast (Fact.out (p := Nat.Prime p)).ne_zero
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih w (le_of_mul_le_mul_left h hp))

private theorem num_pow (u : ℚ) (k : ℕ) (h : ‖(u : ℚ_[p])‖ ≤ ‖(p:ℚ_[p])‖^k) :
    p^k ∣ u.num.natAbs := by
  have he : (u.num : ℚ) = u*u.den := (div_eq_iff (by exact_mod_cast u.den_ne_zero)).mp
    u.num_div_den
  have hq : (u.num : ℚ_[p]) = (u : ℚ_[p])*u.den := by exact_mod_cast he
  have hn : ‖(u.num : ℚ_[p])‖ ≤ ‖(p:ℚ_[p])‖^k := by
    rw [hq,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one _ _)).trans h
  simpa [Int.natAbs_pow] using (Int.natAbs_dvd_natAbs.mpr (div_int_pow k _ hn))

private theorem local_dvd (k : ℕ) :
    ∀ᶠ i : ℕ × ℕ in f2, p^k ∣ (val (seq i.1) (seq i.2)).num.natAbs := by
  have hp : 0 < ‖(p:ℚ_[p])‖ := by
    rw [norm_pos_iff]
    exact_mod_cast (Fact.out (p := Nat.Prime p)).ne_zero
  filter_upwards [(val_lim (p := p)).eventually_lt_const (pow_pos hp k)] with i hi
  exact num_pow _ _ hi.le

end LocalLimits

private theorem simultaneous (N : ℕ) (hN : 0 < N) :
    ∃ u : ℚ, U u ∧ N ∣ u.num.natAbs := by
  have h0 : ∀ᶠ i : ℕ × ℕ in f2, ∀ p ∈ N.primeFactors,
      p ^ (N.factorization p) ∣ (val (seq i.1) (seq i.2)).num.natAbs := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    exact local_dvd _
  obtain ⟨S,hS,T,hT,h⟩ := eventually_prod_iff.mp h0
  obtain ⟨i,hi⟩ := hS.exists
  have hgt : ∀ᶠ j in f0, i < j := (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le _)
  obtain ⟨j,hj,hij⟩ := (hT.and hgt).exists
  have hd := h hi hj
  let u := val (seq i) (seq j)
  refine ⟨u,val_mem (seq_inj.ne hij.ne),?_⟩
  by_cases hu : u.num.natAbs = 0
  · rw [hu]; exact dvd_zero _
  apply (Nat.factorization_prime_le_iff_dvd hN.ne' hu).mp
  intro p hp
  by_cases hpn : p ∣ N
  · exact (hp.pow_dvd_iff_le_factorization hu).mp (hd p
      (Nat.mem_primeFactors.mpr ⟨hp,hpn,hN.ne'⟩))
  · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
    exact Nat.zero_le _

end Conjectures.CenterManuscripts.DoubleDensity
end

open Conjectures.CenterManuscripts.DoubleDensity in
theorem Conjectures.CenterManuscripts.HqqDoubleDensity : (by
  classical
  exact let d : ℝ := (1+Real.sqrt 13)/2; let dbl := fun (a b c e : ℚ) => ∃ i j k l : ℚ, let x : ℝ := i+j*Real.sqrt 13; let y : ℝ := k+l*Real.sqrt 13; let r := (3*x^2-d^2)/(2*y); let X := r^2-2*x; y ≠ 0 ∧ y^2=x^3-d^2*x ∧ X=(a:ℝ)+b*Real.sqrt 13 ∧ r*(x-X)-y=(c:ℝ)+e*Real.sqrt 13; let U := fun u : ℚ => ∃ a b c e : ℚ, dbl a b c e ∧ u*(a^2-13*b^2)=1; let Y := fun c e : ℚ => ∃ a b : ℚ, dbl a b c e; Dense {p : ℝ × ℝ | ∃ a b : ℚ, Y a b ∧ p = ((a:ℝ),(b:ℝ))} ∧ (∀ u : ℚ, U u → 0 < u ∧ u < 1/3) ∧ ∀ N : ℕ, 0 < N → ∃ u : ℚ, U u ∧ N ∣ u.num.natAbs) := by
  exact ⟨Y_dense seq seq_inj, U_bound, simultaneous⟩
