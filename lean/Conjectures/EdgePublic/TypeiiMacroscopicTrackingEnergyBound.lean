import Mathlib

open MeasureTheory Set

theorem Conjectures.EdgePublic.TypeiiMacroscopicTrackingEnergyBound : (by
  classical
  exact (∀ (κ h C T δ : ℝ) (E D : ℝ → ℝ),
  0 < κ → 0 < h → 0 < C → 0 < T → 0 < δ →
  h^2 * (Real.exp (C * T) - 1) < δ →
  let I := Set.Icc (0 : ℝ) (T / (κ * h^2))
  E 0 = 0 → ContinuousOn D I →
  (∀ t ∈ I, DifferentiableAt ℝ E t ∧ 0 ≤ E t ∧ 0 ≤ D t) →
  (∀ t ∈ I, E t ≤ δ →
    deriv E t + D t ≤ C * κ * h^2 * (E t + h^2)) →
  ∀ t ∈ I, E t + (∫ s in (0 : ℝ)..t, D s) ≤
    h^2 * (Real.exp (C * κ * h^2 * t) - 1))) := by
  classical
  intro κ h C T δ E D hκ hh hC hT hδ hgap I hE0 hD hreg hineq
  let a := C * κ * h^2
  let b := h^2
  let L := T / (κ * h^2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have haL : a * L = C * T := by
    dsimp [a, L]
    field_simp
  have hcont : ContinuousOn E I := fun t ht => (hreg t ht).1.continuousAt.continuousWithinAt
  let Q := b * (Real.exp (C * T) - 1)
  let ε := (δ - Q) / (2 * Real.exp ((a + 1) * L))
  have hε : 0 < ε := by dsimp [ε, Q, b]; positivity
  have hεid : ε * Real.exp ((a + 1) * L) = (δ - Q) / 2 := by
    dsimp [ε]
    field_simp
  let B : ℝ → ℝ := fun t => b * (Real.exp (a * t) - 1) + ε * Real.exp ((a + 1) * t)
  let B' : ℝ → ℝ := fun t => a * b * Real.exp (a * t) + ε * (a + 1) * Real.exp ((a + 1) * t)
  have hBder (t : ℝ) : HasDerivAt B (B' t) t := by
    convert ((((hasDerivAt_id t).const_mul a).exp.sub_const 1).const_mul b).add
      ((((hasDerivAt_id t).const_mul (a + 1)).exp).const_mul ε) using 1
    · rfl
    · dsimp [B']; ring
  have hBsmall (t : ℝ) (ht : t ∈ I) : B t < δ := by
    have htL : t ≤ L := ht.2
    have he1 : b * (Real.exp (a * t) - 1) ≤ Q := by
      dsimp [Q]
      rw [← haL]
      gcongr
    have he2 : ε * Real.exp ((a + 1) * t) ≤ ε * Real.exp ((a + 1) * L) := by
      gcongr
    dsimp [B]
    have hQ : Q < δ := hgap
    linarith
  have hsmall (t : ℝ) (ht : t ∈ I) : E t < δ := by
    have hEb : E t ≤ B t := by
      apply image_le_of_deriv_right_lt_deriv_boundary hcont
        (fun x hx => (hreg x ⟨hx.1, hx.2.le⟩).1.hasDerivAt.hasDerivWithinAt)
        (show E 0 ≤ B 0 by simp [hE0, B]; positivity) hBder ?_ ht
      intro x hx heq
      have hxI : x ∈ I := ⟨hx.1, hx.2.le⟩
      have hxδ : E x ≤ δ := heq ▸ (hBsmall x hxI).le
      have hi := hineq x hxI hxδ
      have hd := (hreg x hxI).2.2
      change deriv E x + D x ≤ a * (E x + b) at hi
      have hp := mul_pos hε (Real.exp_pos ((a + 1) * x))
      dsimp [B']
      rw [heq] at hi
      dsimp [B] at hi
      nlinarith
    exact hEb.trans_lt (hBsmall t ht)
  let J : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D s
  have hDI : IntegrableOn D I := hD.integrableOn_Icc
  have hJcont : ContinuousOn J I := by
    have hu : IntegrableOn D (uIcc 0 L) := by
      simpa only [uIcc_of_le hL.le] using hDI
    simpa only [uIcc_of_le hL.le] using intervalIntegral.continuousOn_primitive_interval hu
  have hJnonneg (t : ℝ) (ht : t ∈ I) : 0 ≤ J t := by
    apply intervalIntegral.integral_nonneg ht.1
    intro s hs
    exact (hreg s ⟨hs.1, hs.2.trans ht.2⟩).2.2
  have hJder (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt J (D t) t := by
    have hti : t ∈ I := ⟨ht.1.le, ht.2.le⟩
    have hdcont : ContinuousAt D t := (hD t hti).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hint : IntervalIntegrable D volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1.le
        (hD.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2.le⟩))
    have hmeas : StronglyMeasurableAtFilter D (nhds t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hD.mono Ioo_subset_Icc_self) t ht
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hdcont
  let W : ℝ → ℝ := fun t => (E t + J t + b) * Real.exp (-a * t)
  have hWcont : ContinuousOn W I :=
    ((hcont.add hJcont).add continuousOn_const).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hWder (t : ℝ) (ht : t ∈ Ioo 0 L) :
      HasDerivAt W ((deriv E t + D t - a * (E t + J t + b)) * Real.exp (-a * t)) t := by
    have he := (hreg t ⟨ht.1.le, ht.2.le⟩).1.hasDerivAt
    convert (((he.add (hJder t ht)).add_const b).mul
      (((hasDerivAt_id t).const_mul (-a)).exp)) using 1
    · rfl
    · dsimp only [Pi.add_apply, id_eq]; ring
  have hanti : AntitoneOn W I := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 L) hWcont
    · intro t ht
      have hti : t ∈ Ioo 0 L := by simpa only [interior_Icc] using ht
      exact (hWder t hti).differentiableAt.differentiableWithinAt
    · intro t ht
      have hti : t ∈ Ioo 0 L := by simpa only [interior_Icc] using ht
      have htI : t ∈ I := ⟨hti.1.le, hti.2.le⟩
      rw [(hWder t hti).deriv]
      apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
      have hi := hineq t htI (hsmall t htI).le
      change deriv E t + D t ≤ a * (E t + b) at hi
      nlinarith [mul_nonneg ha.le (hJnonneg t htI)]
  intro t ht
  have hw := hanti (show (0 : ℝ) ∈ I from ⟨le_rfl, hL.le⟩) ht ht.1
  change (E t + J t + b) * Real.exp (-a * t) ≤ (E 0 + J 0 + b) * Real.exp (-a * 0) at hw
  simp only [hE0, J, intervalIntegral.integral_same, add_zero, zero_add, mul_zero,
    Real.exp_zero, mul_one] at hw
  have hm := mul_le_mul_of_nonneg_right hw (Real.exp_pos (a * t)).le
  have he : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add, show -a * t + a * t = 0 by ring, Real.exp_zero]
  rw [mul_assoc, he, mul_one] at hm
  change E t + J t ≤ b * (Real.exp (a * t) - 1)
  nlinarith
