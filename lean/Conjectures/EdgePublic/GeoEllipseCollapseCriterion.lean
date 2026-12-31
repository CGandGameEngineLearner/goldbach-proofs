import Mathlib

namespace X479

theorem series (q a y : ℝ) (hq : 0 < q) (hq' : q < 1) :
    HasSum (fun j : ℕ => q^(j+1) / ((j:ℝ)+1) *
      ((1+a*((j:ℝ)+1))*Real.cos (((j:ℝ)+1)*y)))
      (-Real.log (Real.sqrt (1-2*q*Real.cos y+q^2)) +
        a * ((q*Real.cos y-q^2)/(1-2*q*Real.cos y+q^2))) := by
  let z : ℂ := q * Complex.exp (y * Complex.I)
  have hn : ‖z‖ = q := by
    simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_pos hq]
  have hz : ‖z‖ < 1 := hn.trans_lt hq'
  have hr : z.re = q * Real.cos y := by
    simp [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  have hp (n : ℕ) : (z ^ n).re = q ^ n * Real.cos (n * y) := by
    have he : (n : ℂ) * ((y : ℂ) * Complex.I) = ((n * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    unfold z
    rw [mul_pow, ← Complex.exp_nat_mul, he, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hs : Complex.normSq (1-z) = 1 - 2*q*Real.cos y + q^2 := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq z, hn, one_mul,
      Complex.conj_re, hr, Complex.normSq_one]
    ring
  have hl : (-Complex.log (1-z)).re =
      -Real.log (Real.sqrt (1-2*q*Real.cos y+q^2)) := by
    rw [Complex.neg_re, Complex.log_re, ← hs, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hg : (z * (1-z)⁻¹).re = (q*Real.cos y-q^2)/(1-2*q*Real.cos y+q^2) := by
    rw [← div_eq_mul_inv, Complex.div_re, hs, ← add_div, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    congr 1
    have him := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hn] at him
    linarith
  have h1 := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hz)
  have h2 := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hz).mul_left z)
  rw [hl] at h1
  rw [hg] at h2
  convert h1.add (h2.mul_left a) using 1
  funext j
  rw [← pow_succ', hp, ← Complex.ofReal_natCast j, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.div_ofReal_re, hp]
  push_cast
  field_simp

end X479

namespace X479

open MeasureTheory

lemma cosMode (u : ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..(2*Real.pi), Real.cos (u+(n:ℝ)*t)) =
      if n = 0 then 2*Real.pi*Real.cos u else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [intervalIntegral.integral_const]
  rw [ite_eq_right hn, intervalIntegral.integral_comp_mul_left
    (fun s => Real.cos (u+s)) (Nat.cast_ne_zero.mpr hn),
    intervalIntegral.integral_comp_add_left, integral_cos, Real.sin_add_nat_mul_two_pi]
  simp

lemma sinMode (θ : ℝ) (j : ℕ) :
    (∫ t in (0:ℝ)..(2*Real.pi), Real.sin t ^ 2 * Real.cos (((j:ℝ)+1)*(θ+t*2))) =
      if j = 0 then -Real.pi/2 * Real.cos θ else 0 := by
  let u : ℝ := ((j:ℝ)+1)*θ
  have iden (t : ℝ) :
      Real.sin t ^ 2 * Real.cos (((j:ℝ)+1)*(θ+t*2)) =
      Real.cos (u + ((2*(j+1):ℕ):ℝ)*t)/2 -
        (Real.cos (u + ((2*(j+2):ℕ):ℝ)*t) + Real.cos (u + ((2*j:ℕ):ℝ)*t))/4 := by
    rw [Real.cos_add_cos]
    push_cast
    have h : 2 * Real.sin t ^ 2 = 1 - Real.cos (2*t) := by
      rw [Real.cos_two_mul', Real.sin_sq]
      ring
    rw [show (u + 2*((j:ℝ)+2)*t + (u + 2*j*t))/2 = ((j:ℝ)+1)*(θ+t*2) by unfold u; ring,
      show (u + 2*((j:ℝ)+2)*t - (u + 2*j*t))/2 = 2*t by ring,
      show u + 2*((j:ℝ)+1)*t = ((j:ℝ)+1)*(θ+t*2) by unfold u; ring]
    linear_combination Real.cos (((j:ℝ)+1)*(θ+t*2))/2 * h
  simp_rw [iden]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      cosMode, cosMode, cosMode]
  by_cases hj : j = 0
  · subst j
    simp [u]
    ring
  · simp [hj]

theorem inner (r θ : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∫ t in (0:ℝ)..(2*Real.pi), Real.sin t ^ 2 *
      (-Real.log (Real.sqrt (1-2*r*Real.cos (θ+t*2)+r^2)))) =
      -Real.pi/2 * (r*Real.cos θ) := by
  let F (j : ℕ) (t : ℝ) := r^(j+1)/((j:ℝ)+1) *
    (Real.sin t ^ 2 * Real.cos (((j:ℝ)+1)*(θ+t*2)))
  have hs (t : ℝ) : HasSum (fun j => F j t)
      (Real.sin t ^ 2 * (-Real.log (Real.sqrt (1-2*r*Real.cos (θ+t*2)+r^2)))) := by
    have h0 := X479.series r 0 (θ+t*2) hr hr1
    simp only [zero_mul, add_zero, one_mul] at h0
    convert h0.mul_left (Real.sin t ^ 2) using 1
    funext j
    unfold F
    rw [mul_left_comm]
  have hb (j : ℕ) (t : ℝ) : ‖F j t‖ ≤ r^(j+1) := by
    have h1 : 0 ≤ r^(j+1)/((j:ℝ)+1) := by positivity
    have h2 : r^(j+1)/((j:ℝ)+1) ≤ r^(j+1) := by
      exact div_le_self (by positivity) (by simp)
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right h1
      ((mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)).trans
        (Real.sin_sq_le_one t))).trans h2
  have hg : Summable (fun j : ℕ => r^(j+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hr.le hr1).mul_right r
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := 2*Real.pi) (μ := volume) (F := F)
    (fun j _ => r^(j+1))
    (fun j => Continuous.aestronglyMeasurable (by unfold F; fun_prop))
    (fun j => Filter.Eventually.of_forall fun t _ => hb j t)
    (Filter.Eventually.of_forall fun _ _ => hg)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ => hs t)
  rw [← h.tsum_eq, tsum_eq_single 0]
  · unfold F
    rw [intervalIntegral.integral_const_mul, sinMode]
    simp
    ring
  · intro j hj
    unfold F
    rw [intervalIntegral.integral_const_mul, sinMode]
    simp [hj]

end X479

namespace X479
open MeasureTheory Filter Topology

theorem boundedMono {μ : Measure ℝ} (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (L : ℝ)
    (hi : ∀ n, Integrable (F n) μ) (hm : ∀ x, Monotone fun n => F n x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hl : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 L)) :
    Integrable f μ ∧ L = ∫ x, f x ∂μ := by
  let G := fun n => F n - F 0
  have hg (n : ℕ) : Integrable (G n) μ := (hi n).sub (hi 0)
  have he (n : ℕ) : (∫⁻ x, ‖G n x‖ₑ ∂μ) =
      ENNReal.ofReal ((∫ x, F n x ∂μ) - (∫ x, F 0 x ∂μ)) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg n), ← integral_sub (hi n) (hi 0)]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [G,Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hm x (Nat.zero_le n)))]
  have hfin : Integrable (f - F 0) μ := by
    apply integrable_of_tendsto (G := G) _ (fun n => (hg n).aestronglyMeasurable)
    · simp_rw [he]
      have hc := (ENNReal.continuous_ofReal.tendsto (L - ∫ x, F 0 x ∂μ)).comp
        (hl.sub (tendsto_const_nhds (x := ∫ x, F 0 x ∂μ)))
      exact hc.liminf_eq ▸ ENNReal.ofReal_ne_top
    · filter_upwards [ht] with x hx
      exact hx.sub tendsto_const_nhds
  have hf : Integrable f μ := by simpa using hfin.add (hi 0)
  exact ⟨hf, tendsto_nhds_unique hl
    (integral_tendsto_of_tendsto_of_monotone hi hf (Eventually.of_forall hm) ht)⟩

theorem boundary (θ : ℝ) :
    let H := fun (r t : ℝ) =>
      Real.sin t ^ 2 * (-Real.log (Real.sqrt (1-2*r*Real.cos (θ+t*2)+r^2)))
    (∀ r : ℝ, 0 < r → r < 1 → (∫ t in (0:ℝ)..(2*Real.pi), H r t) =
        -Real.pi/2 * (r*Real.cos θ)) →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      IntervalIntegrable (H r) MeasureTheory.volume 0 (2*Real.pi) ∧
      (∫ t in (0:ℝ)..(2*Real.pi), H r t) = -Real.pi/2 * (r*Real.cos θ) := by
  intro H ha r hr hr'
  let D := fun (s t : ℝ) => 1-2*s*Real.cos (θ+t*2)+s^2
  have hd (s : ℝ) (hs : 0 ≤ s) (hu : s < 1) (t : ℝ) : 0 < D s t := by
    unfold D
    have hp := mul_nonneg hs (sub_nonneg.mpr (Real.cos_le_one (θ+t*2)))
    nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]
  have hc (s : ℝ) (hs : 0 ≤ s) (hu : s < 1) : Continuous (H s) := by
    have hD : Continuous (D s) := by unfold D; fun_prop
    exact (Real.continuous_sin.pow 2).mul
      ((hD.sqrt.log (fun t => (Real.sqrt_pos.mpr (hd s hs hu t)).ne')).neg)
  rcases hr'.lt_or_eq with hlt | rfl
  · refine ⟨(hc r hr hlt).intervalIntegrable _ _,?_⟩
    rcases hr.lt_or_eq with hpos | rfl
    · exact ha r hpos hlt
    · simp [H]
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hπ, intervalIntegral.integral_of_le hπ]
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let ρ := fun t : ℝ => Real.sin t ^ 2
  have hi : Integrable ρ μ := (Real.continuous_sin.pow 2).integrableOn_Ioc
  obtain ⟨q,hq,hqI,hqt⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 by norm_num)
  let F := fun (n : ℕ) (t : ℝ) => H (q n) t + (Real.log (q n)/2)*ρ t
  have hqn (n : ℕ) := hd (q n) (hqI n).1.le (hqI n).2
  have hiH (n : ℕ) : Integrable (H (q n)) μ :=
    (hc _ (hqI n).1.le (hqI n).2).integrableOn_Ioc
  have hiF (n : ℕ) : Integrable (F n) μ := (hiH n).add (hi.const_mul _)
  have hm (t : ℝ) : Monotone fun n => F n t := by
    intro n m hnm
    have h1 := (hqI n).1
    have h2 := (hqI m).1
    have hprod : q n * q m ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hqI n).2.le h2.le).trans (by simpa using (hqI m).2.le)
    have hu : D (q m) t / q m ≤ D (q n) t / q n := by
      apply (div_le_div_iff₀ h2 h1).mpr
      unfold D
      nlinarith [mul_nonneg (sub_nonneg.mpr (hq.monotone hnm)) (sub_nonneg.mpr hprod)]
    have hg := Real.log_le_log (div_pos (hqn m t) h2) hu
    rw [Real.log_div (hqn m t).ne' h2.ne', Real.log_div (hqn n t).ne' h1.ne'] at hg
    change ρ t * (-Real.log (Real.sqrt (D (q n) t))) + (Real.log (q n)/2)*ρ t ≤
      ρ t * (-Real.log (Real.sqrt (D (q m) t))) + (Real.log (q m)/2)*ρ t
    rw [Real.log_sqrt (hqn n t).le, Real.log_sqrt (hqn m t).le,
      mul_comm (ρ t), mul_comm (ρ t), ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hae : ∀ᵐ t : ℝ ∂μ, Real.cos (θ+t*2) ≠ 1 := by
    rw [ae_iff]
    apply Set.Countable.measure_zero
    apply (Set.countable_range (fun k : ℤ => ((k : ℝ) * (2*Real.pi) - θ) / 2)).mono
    intro t ht
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (not_not.mp ht)
    exact ⟨k,by linarith⟩
  have ht : ∀ᵐ t ∂μ, Tendsto (fun n => F n t) atTop (𝓝 (H 1 t)) := by
    filter_upwards [hae] with t ht
    have hd' : 0 < D 1 t := by
      unfold D
      linarith [(Real.cos_le_one (θ+t*2)).lt_of_ne ht]
    have hdt : Tendsto (fun n => D (q n) t) atTop (𝓝 (D 1 t)) := by
      have hct : Continuous (fun r => D r t) := by unfold D; fun_prop
      exact (hct.tendsto 1).comp hqt
    have h1 := ((hdt.sqrt.log (Real.sqrt_pos.mpr hd').ne').neg.const_mul (ρ t))
    have h2 := ((hqt.log one_ne_zero).div_const 2).mul_const (ρ t)
    simpa only [F,H,D,ρ,Real.log_one,zero_div,zero_mul,add_zero] using h1.add h2
  have htL : Tendsto (fun n => ∫ t, F n t ∂μ) atTop
      (𝓝 (-Real.pi/2 * (1*Real.cos θ))) := by
    have h1 := (hqt.mul_const (Real.cos θ)).const_mul (-Real.pi/2)
    have h2 := ((hqt.log one_ne_zero).div_const 2).mul_const (∫ t, ρ t ∂μ)
    have h3 := h1.add h2
    simp only [Real.log_one,zero_div,zero_mul,add_zero] at h3
    apply h3.congr'
    refine Eventually.of_forall fun n => ?_
    have hval : (∫ t, H (q n) t ∂μ) = -Real.pi/2 * (q n*Real.cos θ) := by
      rw [← ha (q n) (hqI n).1 (hqI n).2,intervalIntegral.integral_of_le hπ]
    dsimp only [F]
    rw [integral_add (hiH n) (hi.const_mul _),integral_const_mul,hval]
  have result := boundedMono F (H 1) _ hiF hm ht htL
  exact ⟨result.1,result.2.symm⟩

end X479

namespace X479

theorem sliceMin (α β r : ℝ) (hr : 0 ≤ r) (hr2 : r^2 = α^2+β^2) :
    let p := -α-1+r
    let f := fun u : ℝ => Real.exp u * (1 + u^2 + 2*α*u - β^2)
    ∀ u : ℝ, -1 ≤ u → f p ≤ f u ∧ (f p = f u → p = u) := by
  intro p f
  have hl : -r ≤ α := by nlinarith [sq_nonneg (r+α), sq_nonneg β]
  have hh : α ≤ r := by nlinarith [sq_nonneg (r-α), sq_nonneg β]
  have hp : -1 ≤ p := by dsimp [p]; linarith
  have hc : Continuous f := by unfold f; fun_prop
  have hd (u : ℝ) : deriv f u = Real.exp u * (u - p) * (u + α + 1 + r) := by
    have hu := hasDerivAt_id' u
    have hd1 := ((((hu.pow 2).const_add 1).add (hu.const_mul (2*α))).sub_const (β^2))
    have hd2 := (Real.hasDerivAt_exp u).mul hd1
    change deriv (fun x => Real.exp x * (1 + x^2 + 2*α*x - β^2)) u = _
    refine hd2.deriv.trans ?_
    simp only [p, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linear_combination Real.exp u * hr2
  have hanti : StrictAntiOn f (Set.Icc (-1) p) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro u hu
    rw [interior_Icc] at hu
    rw [hd]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hu.2)) (by linarith [hu.1])
  have hmono : StrictMonoOn f (Set.Ici p) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    rw [hd]
    exact mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hu)) (by linarith)
  intro u hu
  rcases lt_trichotomy u p with h | h | h
  · have lt := hanti ⟨hu, h.le⟩ ⟨hp, le_rfl⟩ h
    exact ⟨lt.le, fun e => (lt.ne e).elim⟩
  · subst u
    exact ⟨le_rfl, fun _ => rfl⟩
  · have lt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h
    exact ⟨lt.le, fun e => (lt.ne e).elim⟩

theorem disk (a b c : ℝ) (ha : 0 < a) (hac : b^2 < a*c) :
    let V := fun p q : ℝ => (a+c)*(1+p^2+q^2)+2*(a-c)*p+4*b*q
    (∀ p q, 0 < V p q) ∧ ∃ p q : ℝ,
    (if b = 0 ∧ c ≤ a then p = -1 ∧ q = 0 else p^2+q^2 < 1) ∧
      ∀ u v : ℝ, u^2+v^2 ≤ 1 →
        Real.exp p * V p q ≤ Real.exp u * V u v ∧
        (Real.exp p * V p q = Real.exp u * V u v → p = u ∧ q = v) := by
  intro V
  have hc : 0 < c := pos_of_mul_pos_right ((sq_nonneg b).trans_lt hac) ha.le
  let A := a+c
  have hA : 0 < A := add_pos ha hc
  let α := (a-c)/A
  let β := 2*b/A
  let r := Real.sqrt (α^2+β^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = α^2+β^2 := Real.sq_sqrt (by positivity)
  have hra : α ≤ r := by nlinarith [sq_nonneg (r-α), sq_nonneg β]
  have hrlt : r^2 < 1 := by
    rw [hr2]
    unfold α β
    field_simp
    dsimp [A]
    nlinarith
  have hr1 : r < 1 := by nlinarith
  have hα : α * A = a-c := div_mul_cancel₀ _ hA.ne'
  have hβ : β * A = 2*b := div_mul_cancel₀ _ hA.ne'
  have heq (u v : ℝ) :
      V u v = A * (1 + u^2 + 2*α*u - β^2 + (v+β)^2) := by
    change A*(1+u^2+v^2)+2*(a-c)*u+4*b*v = _
    linear_combination -2 * u * hα - 2 * v * hβ
  constructor
  · intro u v
    rw [heq]
    exact mul_pos hA (by nlinarith [sq_nonneg (u + α), sq_nonneg (v + β)])
  let p := -α-1+r
  refine ⟨p, -β, ?_, ?_⟩
  · split
    · next h =>
        have hb : β = 0 := by simp [β, h.1]
        have hn : 0 ≤ α := div_nonneg (sub_nonneg.mpr h.2) hA.le
        have he : r = α := (sq_eq_sq₀ hr hn).mp (by rw [hr2, hb]; ring)
        exact ⟨by dsimp [p]; linarith, by simp [hb]⟩
    · next h =>
        have hne : α < r := by
          refine hra.lt_of_ne ?_
          intro he
          have hb : β = 0 := by nlinarith
          have hn : 0 ≤ α := he.symm ▸ hr
          exact h ⟨by rw [hb, zero_mul] at hβ; linarith,
            by linarith [mul_nonneg hn hA.le]⟩
        have hsq : p^2 + (-β)^2 = 1 + 2 * (1-r) * (α-r) := by
          dsimp [p]
          linear_combination -hr2
        rw [hsq]
        nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hr1) (sub_neg.mpr hne)]
  · intro u v huv
    have hu : -1 ≤ u := by nlinarith [sq_nonneg v, sq_nonneg (u + 1)]
    let f := fun t : ℝ => Real.exp t * (1 + t^2 + 2*α*t - β^2)
    have hmin : f p ≤ f u ∧ (f p = f u → p = u) := sliceMin α β r hr hr2 u hu
    have hp : Real.exp p * V p (-β) = A * f p := by rw [heq]; unfold f; ring
    have he : Real.exp u * V u v = A * f u + A * Real.exp u * (v+β)^2 := by
      rw [heq]
      unfold f
      ring
    rw [hp, he]
    have hle := mul_le_mul_of_nonneg_left hmin.1 hA.le
    have hpos : 0 < A * Real.exp u := mul_pos hA (Real.exp_pos _)
    have hn := mul_nonneg hpos.le (sq_nonneg (v+β))
    refine ⟨hle.trans (le_add_of_nonneg_right hn), ?_⟩
    intro hh
    have hp' : f p = f u := mul_left_cancel₀ hA.ne' (by linarith)
    have hv : (v + β)^2 = 0 := (mul_eq_zero.mp (by linarith :
      A * Real.exp u * (v+β)^2 = 0)).resolve_left hpos.ne'
    exact ⟨hmin.2 hp', by linarith [sq_eq_zero_iff.mp hv]⟩

end X479

namespace X479

theorem chart (x y z : ℝ) (h : 0 ≤ x ∧ 0 ≤ z ∧ 0 < x+z ∧ y^2 ≤ x*z) :
    ∃ U p q : ℝ, 0 < U ∧ p^2+q^2 ≤ 1 ∧ x = U*((1+p)^2+q^2) ∧
      y = 2*U*q ∧ z = U*((1-p)^2+q^2) := by
  let D := Real.sqrt (x*z-y^2)
  let U := (x+z+2*D)/4
  let p := (x-z)/(4*U)
  let q := y/(2*U)
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  have hd2 : D^2 = x*z-y^2 := Real.sq_sqrt (sub_nonneg.mpr h.2.2.2)
  have hu : 0 < U := by unfold U; linarith [h.2.2.1]
  have hp : 4*U*p = x-z := by unfold p; field_simp
  have hq : 2*U*q = y := by unfold q; field_simp
  have hs : U*(p^2+q^2) = U-D := by
    apply mul_left_cancel₀ (show 16*U ≠ 0 by positivity)
    calc
      _ = (4*U*p)^2 + 4*(2*U*q)^2 := by ring
      _ = 16*U*(U-D) := by
        rw [hp,hq]
        unfold U
        linear_combination 4 * hd2
  refine ⟨U,p,q,hu,?_,?_,hq.symm,?_⟩
  · apply le_of_mul_le_mul_left _ hu
    rw [hs,mul_one]
    linarith
  · have hu' : 4*U = x+z+2*D := by unfold U; ring
    linarith only [hu',hs,hp]
  · have hu' : 4*U = x+z+2*D := by unfold U; ring
    linarith only [hu',hs,hp]

end X479

namespace X479

open MeasureTheory Filter Topology

theorem area (U p q : ℝ) (hU : 0 < U) (hpq : p^2 + q^2 ≤ 1) :
    let x := U*((1+p)^2+q^2)
    let y := 2*U*q
    let z := U*((1-p)^2+q^2)
    (∫ t in (0:ℝ)..(2*Real.pi), (Real.sin t)^2*Real.log
      (x*Real.cos t^2+2*y*Real.cos t*Real.sin t+z*Real.sin t^2))/(2*Real.pi) =
      (Real.log U-p)/2 := by
  intro x y z
  let w : ℂ := ⟨-p,q⟩
  let r := ‖w‖
  let θ := w.arg
  have hr : 0 ≤ r := norm_nonneg _
  have hr2 : r^2 = p^2+q^2 := by
    dsimp only [r,w]
    rw [Complex.sq_norm,Complex.normSq_mk]
    ring
  have hrc : r * Real.cos θ = -p := Complex.norm_mul_cos_arg w
  have hrs : r * Real.sin θ = q := Complex.norm_mul_sin_arg w
  have hr1 : r ≤ 1 := by nlinarith
  let A := fun t => 1-2*r*Real.cos (θ+t*2)+r^2
  let H := fun t => Real.sin t ^ 2 * (-Real.log (Real.sqrt (A t)))
  have hb : IntervalIntegrable H volume 0 (2*Real.pi) ∧
      (∫ t in (0:ℝ)..(2*Real.pi), H t) = -Real.pi/2 * (r*Real.cos θ) :=
    boundary θ (fun s hs hs1 => inner s θ hs hs1) r hr hr1
  have he (t) : x*Real.cos t^2+2*y*Real.cos t*Real.sin t+z*Real.sin t^2 = U*A t := by
    dsimp only [A,x,y,z]
    rw [Real.cos_add, mul_comm t (2:ℝ), Real.sin_two_mul, Real.cos_two_mul',hr2]
    linear_combination U*(1+p^2+q^2)*(Real.sin_sq_add_cos_sq t) +
      2*U*(Real.cos t^2-Real.sin t^2)*hrc - 4*U*Real.cos t*Real.sin t*hrs
  have hae : ∀ᵐ t : ℝ, Real.cos (θ+t*2) ≠ 1 := by
    rw [ae_iff]
    apply Set.Countable.measure_zero
    apply (Set.countable_range (fun k : ℤ => ((k : ℝ)*(2*Real.pi)-θ)/2)).mono
    intro t ht
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (not_not.mp ht)
    exact ⟨k,by linarith⟩
  let L := fun t : ℝ => Real.sin t ^ 2 * Real.log U
  have hEq : (∫ t in (0:ℝ)..(2*Real.pi), Real.sin t ^ 2 * Real.log
      (x*Real.cos t^2+2*y*Real.cos t*Real.sin t+z*Real.sin t^2)) =
      ∫ t in (0:ℝ)..(2*Real.pi), L t - 2 * H t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with t ht
    intro _
    have ha : 0 < A t := by
      unfold A
      rcases hr.eq_or_lt with h|h
      · rw [← h]
        norm_num
      nlinarith [sq_nonneg (1-r), (Real.cos_le_one _).lt_of_ne ht]
    dsimp only [L,H]
    rw [he,Real.log_mul hU.ne' ha.ne', Real.log_sqrt ha.le]
    ring
  have hL : IntervalIntegrable L volume 0 (2*Real.pi) :=
    Continuous.intervalIntegrable (by unfold L; fun_prop) _ _
  have hL' : (∫ t in (0:ℝ)..(2*Real.pi), L t) = Real.pi*Real.log U := by
    unfold L
    rw [intervalIntegral.integral_mul_const,integral_sin_sq,Real.sin_zero,Real.sin_two_pi]
    ring
  rw [hEq, intervalIntegral.integral_sub hL (hb.1.const_mul 2), hL',
      intervalIntegral.integral_const_mul,hb.2,hrc]
  field_simp

end X479

namespace X479

theorem compare (p u A B R v : ℝ) (hA : 0 < A) (hB : 0 < B) (hv : 0 < v)
    (hR : R * A = 1/2) (h0 : 0 < R) (he : Real.exp p * A ≤ Real.exp u * B) :
    let X := R*A-(Real.log R-p)/2
    let Y := v*B-(Real.log v-u)/2
    X ≤ Y ∧ (X = Y → Real.exp p * A = Real.exp u * B ∧ (A = B → R = v)) := by
  intro X Y
  have A1 : 0 < Real.exp p * A := by positivity
  have h := Real.log_le_log A1 he
  rw [Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_mul (Real.exp_pos _).ne' hB.ne',
      Real.log_exp,Real.log_exp] at h
  have g : Real.log (2*R*A) = 0 := by
    rw [mul_assoc,hR,show 2*(1/2:ℝ)=1 by norm_num,Real.log_one]
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by norm_num) h0.ne'] at g
  have hs : 0 < 2*v*B := by positivity
  have hx : Real.log (2*v*B) = Real.log 2 + Real.log v + Real.log B := by
    rw [Real.log_mul (by positivity) hB.ne',Real.log_mul (by norm_num) hv.ne']
  have hy := Real.log_le_sub_one_of_pos hs
  unfold X Y
  refine ⟨by linarith, ?_⟩
  intro hxy
  constructor
  · apply le_antisymm he
    by_contra! hh
    have lt := Real.log_lt_log A1 hh
    rw [Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_mul (Real.exp_pos _).ne' hB.ne',
        Real.log_exp,Real.log_exp] at lt
    linarith
  · rintro rfl
    have ht : 2*v*A = 1 := by
      by_contra hn
      linarith [Real.log_lt_sub_one_of_pos hs hn]
    apply mul_right_cancel₀ hA.ne'
    linarith

end X479


theorem Conjectures.EdgePublic.GeoEllipseCollapseCriterion : (by
  classical
  exact (∀ a b c : ℝ, 0 < a → b^2 < a*c →
let ok := fun x y z : ℝ => 0 ≤ x ∧ 0 ≤ z ∧ 0 < x+z ∧ y^2 ≤ x*z
let F := fun x y z : ℝ => a*x+2*b*y+c*z-
 (∫ t in (0:ℝ)..(2*Real.pi), (Real.sin t)^2*Real.log
  (x*Real.cos t^2+2*y*Real.cos t*Real.sin t+z*Real.sin t^2))/(2*Real.pi)
∃ x y z : ℝ, ok x y z ∧ a*x+2*b*y+c*z = 1/2 ∧
 (if b = 0 ∧ c ≤ a then x = 0 ∧ y = 0 ∧ z = 1/(2*c) else y^2 < x*z) ∧
 ∀ u v w : ℝ, ok u v w → F x y z ≤ F u v w ∧ (F x y z = F u v w → x = u ∧ y = v ∧ z = w))) := by
  classical
  intro a b c ha hac ok F
  let V := fun p q : ℝ => (a+c)*(1+p^2+q^2)+2*(a-c)*p+4*b*q
  let X := fun U p q : ℝ => U*((1+p)^2+q^2)
  let Y := fun U q : ℝ => 2*U*q
  let Z := fun U p q : ℝ => U*((1-p)^2+q^2)
  have linear (U p q : ℝ) : a*X U p q + 2*b*Y U q + c*Z U p q = U*V p q := by
    dsimp only [X,Y,Z,V]
    ring
  have energy (U p q : ℝ) (h : 0 < U) (hd : p^2+q^2 ≤ 1) :
      F (X U p q) (Y U q) (Z U p q) = U*V p q - (Real.log U-p)/2 := by
    unfold F
    rw [linear]
    exact congrArg (fun t => U*V p q - t) (X479.area U p q h hd)
  obtain ⟨hV,p,q,hp,hm⟩ := X479.disk a b c ha hac
  change ∀ p q, 0 < V p q at hV
  let R := 1/(2*V p q)
  have hv := hV p q
  have hR : 0 < R := by unfold R; positivity
  have hRV : R*V p q = 1/2 := by unfold R; field_simp
  have hd : p^2+q^2 ≤ 1 := by
    split at hp
    · rw [hp.1,hp.2]
      norm_num
    · exact hp.le
  have det : X R p q * Z R p q - (Y R q)^2 = R^2*(1-(p^2+q^2))^2 := by
    dsimp only [X,Y,Z]
    ring
  have tr := (linear R p q).trans hRV
  refine ⟨X R p q,Y R q,Z R p q,?_,tr,?_,?_⟩
  · refine ⟨by unfold X; positivity,by unfold Z; positivity,?_,?_⟩
    · rw [show X R p q + Z R p q = 2*R*(1+p^2+q^2) by dsimp [X,Z]; ring]
      positivity
    · exact sub_nonneg.mp (det.symm ▸ (by positivity : 0 ≤ R^2*(1-(p^2+q^2))^2))
  · split
    · next h =>
        rw [ite_eq_left h] at hp
        have hx : X R p q = 0 := by simp [X,hp.1,hp.2]
        have hy : Y R q = 0 := by simp [Y,hp.2]
        refine ⟨hx,hy,?_⟩
        rw [hx,hy] at tr
        have hc := pos_of_mul_pos_right ((sq_nonneg b).trans_lt hac) ha.le
        apply (eq_div_iff (by positivity : 2*c ≠ 0)).mpr
        linarith
    · next h =>
        rw [ite_eq_right h] at hp
        have hs := sub_pos.mpr hp
        apply sub_pos.mp
        rw [det]
        positivity
  · intro x y z h
    obtain ⟨U,u,v,hU,hu,hx,hy,hz⟩ := X479.chart x y z h
    rw [hx,hy,hz]
    change F (X R p q) (Y R q) (Z R p q) ≤ F (X U u v) (Y U v) (Z U u v) ∧
      (F (X R p q) (Y R q) (Z R p q) = F (X U u v) (Y U v) (Z U u v) →
        X R p q = X U u v ∧ Y R q = Y U v ∧ Z R p q = Z U u v)
    rw [energy R p q hR hd,energy U u v hU hu]
    obtain ⟨hle,he⟩ := hm u v hu
    obtain ⟨h1,h2⟩ := X479.compare p u (V p q) (V u v) R U hv (hV _ _) hU hRV hR hle
    refine ⟨h1,fun eq => ?_⟩
    obtain ⟨h3,h4⟩ := h2 eq
    obtain ⟨rfl,rfl⟩ := he h3
    rw [h4 rfl]
    exact ⟨rfl,rfl,rfl⟩
