import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.RadialSolution
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.GaussMollify

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Complex directional derivative in x. -/
noncomputable def dxC (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => f (z + (t : ℂ))) 0

/-- Complex directional derivative in y. -/
noncomputable def dyC (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0

/-- Covariant x-derivative with respect to the gauge field of U. -/
noncomputable def covXC (U : Field) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dxC f z - Complex.I * (U.2.1 z : ℂ) * f z

/-- Covariant y-derivative with respect to the gauge field of U. -/
noncomputable def covYC (U : Field) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dyC f z - Complex.I * (U.2.2 z : ℂ) * f z

/-- Linearized covariant x-derivative. -/
noncomputable def dCovX (U Φ : Field) (z : ℂ) : ℂ :=
  dxC Φ.1 z - Complex.I * (U.2.1 z : ℂ) * Φ.1 z - Complex.I * (Φ.2.1 z : ℂ) * U.1 z

/-- Linearized covariant y-derivative. -/
noncomputable def dCovY (U Φ : Field) (z : ℂ) : ℂ :=
  dyC Φ.1 z - Complex.I * (U.2.2 z : ℂ) * Φ.1 z - Complex.I * (Φ.2.2 z : ℂ) * U.1 z

/-- Clean first variation integrand. -/
noncomputable def firstVarIntegrand (K h : ℝ) (U Φ : Field) (z : ℂ) : ℝ :=
  (covX U z * starRingEnd ℂ (dCovX U Φ z)).re +
  (covY U z * starRingEnd ℂ (dCovY U Φ z)).re +
  (magB U z - h) * magB Φ z +
  K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * (U.1 z * starRingEnd ℂ (Φ.1 z)).re

/-- Clean first variation of glE K h at U in direction Φ. -/
noncomputable def firstVarG (K h : ℝ) (U Φ : Field) : ℝ :=
  ∫ z in unitDisk, firstVarIntegrand K h U Φ z

/-- Smooth compactly supported cutoff on ℝ: 1 on (-∞, 1], 0 on [2, ∞). -/
noncomputable def cutR (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else if 2 ≤ t then 0 else (2 - t) ^ 2 * (2 * t - 1)

lemma cutR_eq_one {t : ℝ} (ht : t ≤ 1) : cutR t = 1 := ite_eq_left ht

lemma cutR_eq_zero {t : ℝ} (ht : 2 ≤ t) : cutR t = 0 := by
  unfold cutR; split_ifs with h1
  · linarith
  · rfl

lemma cutR_hasDerivAt (t : ℝ) :
    HasDerivAt cutR (if t ≤ 1 ∨ 2 ≤ t then 0 else -6 * (t - 1) * (2 - t)) t := by
  by_cases h1 : t < 1
  · have heq : cutR =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds h1] with s hs; exact cutR_eq_one hs.le
    rw [ite_eq_left (Or.inl h1.le)]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq
  · by_cases h2 : 2 < t
    · have heq : cutR =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h2] with s hs; exact cutR_eq_zero hs.le
      rw [ite_eq_left (Or.inr h2.le)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    · by_cases h1e : t = 1
      · subst h1e
        rw [ite_eq_left (Or.inl (le_refl 1))]
        refine hasDerivAt_iff_tendsto_slope.2 ?_
        have hbd : ∀ s : ℝ, |slope cutR 1 s| ≤ 12 * |s - 1| := fun s => by
          unfold slope
          by_cases hsl : s ≤ 1
          · simp [cutR_eq_one hsl, cutR_eq_one (le_refl 1)]
          · by_cases hsg : 2 ≤ s
            · rw [cutR_eq_zero hsg, cutR_eq_one (le_refl 1), smul_eq_mul, abs_mul, abs_inv]
              have hs1 : 1 ≤ s - 1 := by linarith
              rw [abs_of_pos (by linarith : 0 < s - 1)]
              have : (s - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
              rw [vsub_eq_sub, zero_sub, abs_neg, abs_one, mul_one]; linarith
            · have hc : cutR s = (2 - s) ^ 2 * (2 * s - 1) := by unfold cutR; rw [ite_eq_right hsl, ite_eq_right hsg]
              rw [hc, cutR_eq_one (le_refl 1), smul_eq_mul, vsub_eq_sub]
              have hfac : (s - 1)⁻¹ * ((2 - s) ^ 2 * (2 * s - 1) - 1) = (s - 1) * (2 * s - 5) := by
                field_simp [show s - 1 ≠ 0 by linarith]; ring
              rw [hfac, abs_mul, abs_of_pos (by linarith : 0 < s - 1)]
              have : |2 * s - 5| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
              nlinarith
        exact squeeze_zero_norm hbd (by
          have hc : Continuous (fun s : ℝ => 12 * |s - 1|) :=
            continuous_const.mul ((continuous_id.sub continuous_const).abs)
          have ht : Tendsto (fun s : ℝ => 12 * |s - 1|) (𝓝 (1 : ℝ)) (𝓝 0) := by
            simpa using hc.continuousAt.tendsto (x := (1 : ℝ))
          exact ht.mono_left nhdsWithin_le_nhds)
      · by_cases h2e : t = 2
        · subst h2e
          rw [ite_eq_left (Or.inr (le_refl 2))]
          refine hasDerivAt_iff_tendsto_slope.2 ?_
          have hbd : ∀ s : ℝ, |slope cutR 2 s| ≤ 12 * |s - 2| := fun s => by
            unfold slope
            by_cases hsg : 2 ≤ s
            · simp [cutR_eq_zero hsg, cutR_eq_zero (le_refl 2)]
            · by_cases hsl : s ≤ 1
              · rw [cutR_eq_one hsl, cutR_eq_zero (le_refl 2), smul_eq_mul, abs_mul, abs_inv]
                have : 1 ≤ |s - 2| := by rw [abs_of_neg (by linarith)]; linarith
                rw [vsub_eq_sub, sub_zero, abs_one, mul_one]
                have : |s - 2|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
                linarith
              · have hc : cutR s = (2 - s) ^ 2 * (2 * s - 1) := by unfold cutR; rw [ite_eq_right hsl, ite_eq_right hsg]
                rw [hc, cutR_eq_zero (le_refl 2), smul_eq_mul, vsub_eq_sub, sub_zero]
                have hfac : (s - 2)⁻¹ * ((2 - s) ^ 2 * (2 * s - 1)) = (s - 2) * (2 * s - 1) := by
                  field_simp [show s - 2 ≠ 0 by linarith]; ring
                rw [hfac, abs_mul]
                have : |2 * s - 1| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
                nlinarith [abs_nonneg (s - 2)]
          exact squeeze_zero_norm hbd (by
            have hc : Continuous (fun s : ℝ => 12 * |s - 2|) :=
              continuous_const.mul ((continuous_id.sub continuous_const).abs)
            have ht : Tendsto (fun s : ℝ => 12 * |s - 2|) (𝓝 (2 : ℝ)) (𝓝 0) := by
              simpa using hc.continuousAt.tendsto (x := (2 : ℝ))
            exact ht.mono_left nhdsWithin_le_nhds)
        · have hmid : 1 < t ∧ t < 2 := ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h1e),
            lt_of_le_of_ne (not_lt.1 h2) h2e⟩
          rw [ite_eq_right (by push Not; exact ⟨hmid.1, hmid.2⟩)]
          have heq : cutR =ᶠ[𝓝 t] fun s => (2 - s) ^ 2 * (2 * s - 1) := by
            filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with s hs
            unfold cutR; split_ifs <;> first | rfl | linarith [hs.1, hs.2]
          have hd : HasDerivAt (fun s : ℝ => (2 - s) ^ 2 * (2 * s - 1)) (-6 * (t - 1) * (2 - t)) t := by
            have hA := ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).pow 2
            have hB := ((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t (1 : ℝ))
            exact (hA.mul hB).congr_deriv (by simp; ring)
          exact hd.congr_of_eventuallyEq heq

lemma cutR_contDiff : ContDiff ℝ 1 cutR := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (cutR_hasDerivAt t).differentiableAt, ?_⟩
  have heq : deriv cutR = fun t => if t ≤ 1 ∨ 2 ≤ t then 0 else -6 * (t - 1) * (2 - t) :=
    funext fun t => (cutR_hasDerivAt t).deriv
  rw [heq]
  have h1 : deriv cutR = fun t => if t ≤ 1 then 0 else if 2 ≤ t then 0 else -6 * (t - 1) * (2 - t) := by
    rw [heq]; funext t; split_ifs <;> first | rfl | tauto
  rw [← heq, h1]
  refine Continuous.if_le continuous_const
    (Continuous.if_le continuous_const
      ((continuous_const.mul (continuous_id.sub continuous_const)).mul (continuous_const.sub continuous_id))
      continuous_const continuous_id fun t ht => by subst ht; ring)
    continuous_id continuous_const fun t ht => by subst ht; split_ifs <;> ring

/-- C^1 compactly supported extension of a C^1 function on [0, 1] to ℝ. -/
noncomputable def extC1 (f f' : ℝ → ℝ) (t : ℝ) : ℝ :=
  cutR t * (if t < 0 then f 0 + f' 0 * t else if 1 < t then f 1 + f' 1 * (t - 1) else f t)

lemma extC1_eq_on {f f' : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : extC1 f f' t = f t := by
  unfold extC1; rw [cutR_eq_one ht.2, one_mul]
  split_ifs <;> first | rfl | linarith [ht.1, ht.2]

lemma extC1_eq_zero {f f' : ℝ → ℝ} {t : ℝ} (ht : 2 ≤ t) : extC1 f f' t = 0 := by
  unfold extC1; rw [cutR_eq_zero ht, zero_mul]

lemma extC1_contDiff {f f' : ℝ → ℝ} (_hf_c : Continuous f) (hf'_c : Continuous f')
    (hfd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t) :
    ContDiff ℝ 1 (extC1 f f') := by
  set g : ℝ → ℝ := fun t => if t < 0 then f 0 + f' 0 * t else if 1 < t then f 1 + f' 1 * (t - 1) else f t
  set g' : ℝ → ℝ := fun t => if t < 0 then f' 0 else if 1 < t then f' 1 else f' t
  have hgd : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    by_cases h0 : t < 0
    · unfold g'
      rw [ite_eq_left h0]
      have heq : g =ᶠ[𝓝 t] fun s => f 0 + f' 0 * s := by
        filter_upwards [Iio_mem_nhds h0] with s hs
        have hs0 : s < 0 := hs; unfold g; exact ite_eq_left hs0
      have hd : HasDerivAt (fun s => f 0 + f' 0 * s) (f' 0) t :=
        ((hasDerivAt_const t (f 0)).add ((hasDerivAt_id t).const_mul (f' 0))).congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq heq
    · by_cases h1 : 1 < t
      · unfold g'
        rw [ite_eq_right h0, ite_eq_left h1]
        have heq : g =ᶠ[𝓝 t] fun s => f 1 + f' 1 * (s - 1) := by
          filter_upwards [Ioi_mem_nhds h1] with s hs
          have hs1 : 1 < s := hs
          unfold g; rw [ite_eq_right (by linarith), ite_eq_left hs1]
        have hd : HasDerivAt (fun s => f 1 + f' 1 * (s - 1)) (f' 1) t :=
          ((hasDerivAt_const t (f 1)).add (((hasDerivAt_id t).sub (hasDerivAt_const t 1)).const_mul (f' 1))).congr_deriv (by ring)
        exact hd.congr_of_eventuallyEq heq
      · have ht : t ∈ Icc (0 : ℝ) 1 := ⟨not_lt.1 h0, not_lt.1 h1⟩
        unfold g'
        rw [ite_eq_right h0, ite_eq_right h1]
        have hright : HasDerivWithinAt g (f' t) (Ici t) t := by
          by_cases h1e : t = 1
          · subst h1e
            have heq : EqOn g (fun s => f 1 + f' 1 * (s - 1)) (Ici 1) := fun s hs => by
              by_cases hse : s = 1
              · subst hse; simp [g]
              · have hs1 : 1 < s := lt_of_le_of_ne hs (Ne.symm hse)
                unfold g; rw [ite_eq_right (by linarith), ite_eq_left hs1]
            have hd : HasDerivAt (fun s => f 1 + f' 1 * (s - 1)) (f' 1) 1 :=
              ((hasDerivAt_const (1 : ℝ) (f 1)).add (((hasDerivAt_id (1 : ℝ)).sub (hasDerivAt_const (1 : ℝ) 1)).const_mul (f' 1))).congr_deriv (by ring)
            exact hd.hasDerivWithinAt.congr heq (by simp [g])
          · have hlt : t < 1 := lt_of_le_of_ne ht.2 h1e
            have hIcc := (hfd t ht).mono (show Icc t 1 ⊆ Icc 0 1 from fun s hs => ⟨ht.1.trans hs.1, hs.2⟩)
            have heq : EqOn g f (Icc t 1) := fun s hs => by
              unfold g; split_ifs <;> first | rfl | linarith [ht.1, hs.1, hs.2]
            have hd1 := hIcc.congr heq (by unfold g; rw [ite_eq_right (by linarith [ht.1]), ite_eq_right (by linarith [ht.2])])
            exact hd1.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ico_mem_nhdsGE hlt) fun s hs => ⟨hs.1, hs.2.le⟩)
        have hleft : HasDerivWithinAt g (f' t) (Iic t) t := by
          by_cases h0e : t = 0
          · subst h0e
            have heq : EqOn g (fun s => f 0 + f' 0 * s) (Iic 0) := fun s hs => by
              by_cases hse : s = 0
              · subst hse; simp [g]
              · have hs0 : s < 0 := lt_of_le_of_ne hs hse
                unfold g; exact ite_eq_left hs0
            have hd : HasDerivAt (fun s => f 0 + f' 0 * s) (f' 0) 0 :=
              ((hasDerivAt_const (0 : ℝ) (f 0)).add ((hasDerivAt_id (0 : ℝ)).const_mul (f' 0))).congr_deriv (by ring)
            exact hd.hasDerivWithinAt.congr heq (by simp [g])
          · have hgt : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0e)
            have hIcc := (hfd t ht).mono (show Icc 0 t ⊆ Icc 0 1 from fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
            have heq : EqOn g f (Icc 0 t) := fun s hs => by
              unfold g; split_ifs <;> first | rfl | linarith [ht.2, hs.1, hs.2]
            have hd1 := hIcc.congr heq (by unfold g; rw [ite_eq_right (by linarith [ht.1]), ite_eq_right (by linarith [ht.2])])
            exact hd1.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ioc_mem_nhdsLE hgt) fun s hs => ⟨hs.1.le, hs.2⟩)
        have hu := hleft.union hright
        rw [Iic_union_Ici] at hu
        exact hasDerivWithinAt_univ.1 hu
  have hg'_c : Continuous g' := by
    have heq : g' = fun t => if t ≤ 0 then f' 0 else if 1 ≤ t then f' 1 else f' t := by
      funext t; unfold g'
      by_cases h0 : t < 0
      · rw [ite_eq_left h0, ite_eq_left h0.le]
      · by_cases h0e : t = 0
        · subst h0e; simp
        · rw [ite_eq_right h0, ite_eq_right (show ¬ t ≤ 0 by linarith [lt_of_le_of_ne (not_lt.1 h0) (Ne.symm h0e)])]
          by_cases h1 : 1 < t
          · rw [ite_eq_left h1, ite_eq_left h1.le]
          · by_cases h1e : t = 1
            · subst h1e; simp
            · rw [ite_eq_right h1, ite_eq_right (show ¬ 1 ≤ t by linarith [lt_of_le_of_ne (not_lt.1 h1) h1e])]
    rw [heq]
    refine Continuous.if_le continuous_const
      (Continuous.if_le continuous_const hf'_c continuous_const continuous_id fun t ht => by subst ht; rfl)
      continuous_id continuous_const fun t ht => by subst ht; simp
  have hg_cd : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hgd t).differentiableAt, by rwa [show deriv g = g' from funext fun t => (hgd t).deriv]⟩
  exact cutR_contDiff.mul hg_cd

/-- Radial Meissner comparison field constructed from a RadialSol K h. -/
noncomputable def radialField {K h : ℝ} (sol : RadialSol K h) : Field :=
  (fun z => (sol.F (projI (z.re ^ 2 + z.im ^ 2)) : ℂ),
   fun z => -z.im * sol.C (projI (z.re ^ 2 + z.im ^ 2)),
   fun z => z.re * sol.C (projI (z.re ^ 2 + z.im ^ 2)))

/-- Derivative of C on [0, 1] obtained from C(t) = (1/2) ∫_0^1 G(tu) du. -/
noncomputable def radialC' {K h : ℝ} (sol : RadialSol K h) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, u * (sol.F (projI (t * u)) ^ 2 * sol.C (projI (t * u)))

/-- Derivative of F on [0, 1]. -/
noncomputable def radialF' {K h : ℝ} (sol : RadialSol K h) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1,
    ((t * u) * sol.C (projI (t * u)) ^ 2 + K ^ 2 / 2 * (sol.F (projI (t * u)) ^ 2 - 1)) *
      sol.F (projI (t * u))

lemma radialSol_F_hasDerivWithinAt {K h : ℝ} (sol : RadialSol K h) :
    Continuous (radialF' sol) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x => sol.F (projI x)) (radialF' sol t) (Icc 0 1) t := by
  have hinner_c : Continuous (fun p : ℝ × ℝ =>
      ((p.1 * p.2) * sol.C (projI (p.1 * p.2)) ^ 2 + K ^ 2 / 2 * (sol.F (projI (p.1 * p.2)) ^ 2 - 1)) *
        sol.F (projI (p.1 * p.2))) :=
    (((continuous_fst.mul continuous_snd).mul ((sol.C.continuous.comp (projI_cont.comp (continuous_fst.mul continuous_snd))).pow 2)).add
      (continuous_const.mul (((sol.F.continuous.comp (projI_cont.comp (continuous_fst.mul continuous_snd))).pow 2).sub continuous_const))).mul
      (sol.F.continuous.comp (projI_cont.comp (continuous_fst.mul continuous_snd)))
  have hF'_c : Continuous (radialF' sol) :=
    continuous_const.mul (cont_param_int (f := fun s u =>
      ((s * u) * sol.C (projI (s * u)) ^ 2 + K ^ 2 / 2 * (sol.F (projI (s * u)) ^ 2 - 1)) *
        sol.F (projI (s * u))) hinner_c)
  refine ⟨hF'_c, fun t ht => ?_⟩
  set E : ℝ → ℝ := fun x => sol.F ⟨0, ⟨le_refl _, by norm_num⟩⟩ + ∫ s in (0 : ℝ)..x, radialF' sol s
  have hEd : HasDerivAt E (radialF' sol t) t := by
    have hd := intervalIntegral.integral_hasDerivAt_right (hF'_c.intervalIntegrable 0 t)
      (hF'_c.stronglyMeasurableAtFilter _ _) hF'_c.continuousAt
    simpa [E] using hd.const_add (sol.F ⟨0, ⟨le_refl _, by norm_num⟩⟩)
  have heq : EqOn (fun x => sol.F (projI x)) E (Icc 0 1) := fun x hx => by
    dsimp only
    have h1 := sol.F_eq (projI x)
    rw [projI_coe hx] at h1
    rw [h1]; unfold E; congr 1
    rw [← intervalIntegral.integral_const_mul]; rfl
  exact hEd.hasDerivWithinAt.congr heq (heq ht)

lemma radialSol_C_hasDerivWithinAt {K h : ℝ} (sol : RadialSol K h) :
    Continuous (radialC' sol) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x => sol.C (projI x)) (radialC' sol t) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 2 * sol.C (projI t) + 2 * t * radialC' sol t = sol.G (projI t)) := by
  have hf_c : Continuous (fun s : ℝ => sol.F (projI s) ^ 2 * sol.C (projI s)) :=
    ((sol.F.continuous.comp projI_cont).pow 2).mul (sol.C.continuous.comp projI_cont)
  have hG_ext_d : ∀ s : ℝ, HasDerivAt
      (fun x => h - (1 / 2 : ℝ) * ∫ r in x..(1 : ℝ), sol.F (projI r) ^ 2 * sol.C (projI r))
      ((1 / 2 : ℝ) * (sol.F (projI s) ^ 2 * sol.C (projI s))) s := fun s => by
    have hswap : (fun x : ℝ => h - (1 / 2 : ℝ) * ∫ r in x..(1 : ℝ), sol.F (projI r) ^ 2 * sol.C (projI r)) =
        fun x => h + (1 / 2 : ℝ) * ∫ r in (1 : ℝ)..x, sol.F (projI r) ^ 2 * sol.C (projI r) := by
      funext x; rw [intervalIntegral.integral_symm 1 x]; ring
    rw [hswap]
    have hd := intervalIntegral.integral_hasDerivAt_right (hf_c.intervalIntegrable 1 s)
      (hf_c.stronglyMeasurableAtFilter _ _) hf_c.continuousAt
    exact ((hasDerivAt_const s h).add (hd.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  set Ge : ℝ → ℝ := fun x => h - (1 / 2 : ℝ) * ∫ r in x..(1 : ℝ), sol.F (projI r) ^ 2 * sol.C (projI r)
  have hGe_eq : ∀ x ∈ Icc (0 : ℝ) 1, Ge x = sol.G (projI x) := fun x hx => by
    have h1 := sol.G_eq (projI x)
    rw [projI_coe hx] at h1
    exact h1.symm
  have hC'_c : Continuous (radialC' sol) :=
    continuous_const.mul (cont_param_int (f := fun t u =>
      u * (sol.F (projI (t * u)) ^ 2 * sol.C (projI (t * u))))
      (continuous_snd.mul (hf_c.comp (continuous_fst.mul continuous_snd))))
  have hC_ext_d : ∀ t : ℝ, HasDerivAt
      (fun x => (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, Ge (x * u)) (radialC' sol t) t := fun t => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-(|t| + 1))) (b := |t| + 1)).exists_bound_of_continuousOn hf_c.continuousOn
    set M0 : ℝ := max M 0
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := ball t 1) (ball_mem_nhds t (by norm_num : (0 : ℝ) < 1))
      (F := fun x u => Ge (x * u))
      (F' := fun x u => u * ((1 / 2 : ℝ) * (sol.F (projI (x * u)) ^ 2 * sol.C (projI (x * u)))))
      (bound := fun _ => (1 / 2 : ℝ) * M0)
      (μ := volume.restrict (uIoc (0 : ℝ) 1))
      (Eventually.of_forall fun x =>
        ((continuous_iff_continuousAt.2 fun r => (hG_ext_d r).continuousAt).comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (((continuous_iff_continuousAt.2 fun r => (hG_ext_d r).continuousAt).comp
        (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact isCompact_uIcc |>.mono_set Ioc_subset_Icc_self)
      ((continuous_id.mul (continuous_const.mul (hf_c.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (by
        refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu x hx => ?_
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have hxu : x * u ∈ Icc (-(|t| + 1)) (|t| + 1) := by
          have hx_bd : |x| ≤ |t| + 1 := by
            have := abs_sub_abs_le_abs_sub x t
            have hd : |x - t| < 1 := by simpa [Real.dist_eq] using hx
            linarith
          have h1 : |x * u| ≤ |t| + 1 := by
            rw [abs_mul, abs_of_pos hu.1]
            exact (mul_le_of_le_one_right (abs_nonneg x) hu.2).trans hx_bd
          exact abs_le.1 h1
        have hfbd : |sol.F (projI (x * u)) ^ 2 * sol.C (projI (x * u))| ≤ M0 :=
          (show |sol.F (projI (x * u)) ^ 2 * sol.C (projI (x * u))| ≤ M by
            simpa [Real.norm_eq_abs] using hM (x * u) hxu).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have : u * ((1 / 2 : ℝ) * |sol.F (projI (x * u)) ^ 2 * sol.C (projI (x * u))|) ≤
            1 * ((1 / 2 : ℝ) * M0) := mul_le_mul hu.2 (mul_le_mul_of_nonneg_left hfbd (by norm_num)) (by positivity) (by norm_num)
        linarith)
      (by
        have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; simp⟩
        exact integrable_const _)
      (Eventually.of_forall fun u x _ => by
        have hlin : HasDerivAt (fun s : ℝ => s * u) u x := by simpa using (hasDerivAt_id x).mul_const u
        have hc := (hG_ext_d (x * u)).comp x hlin
        exact hc.congr_deriv (by ring) : ∀ᵐ u ∂volume.restrict (uIoc (0 : ℝ) 1), ∀ x ∈ ball t 1,
          HasDerivAt (fun s => Ge (s * u)) (u * ((1 / 2 : ℝ) * (sol.F (projI (x * u)) ^ 2 * sol.C (projI (x * u))))) x)
    have hfin := hres.2.const_mul (1 / 2 : ℝ)
    have hfn_eq : (fun x => (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, Ge (x * u)) =
        fun x => (1 / 2 : ℝ) * ∫ u in uIoc (0 : ℝ) 1, Ge (x * u) := by
      funext x; rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hfn_eq]
    refine hfin.congr_deriv ?_
    unfold radialC'
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have heq_int : ∫ u in Ioc (0 : ℝ) 1,
          u * ((1 / 2 : ℝ) * (sol.F (projI (t * u)) ^ 2 * sol.C (projI (t * u)))) =
        (1 / 2 : ℝ) * ∫ u in Ioc (0 : ℝ) 1, u * (sol.F (projI (t * u)) ^ 2 * sol.C (projI (t * u))) := by
      rw [← integral_const_mul]; congr 1; funext u; ring
    rw [heq_int]; ring
  have hC_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x => sol.C (projI x)) (radialC' sol t) (Icc 0 1) t := fun t ht => by
    have heq : EqOn (fun x => sol.C (projI x)) (fun x => (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, Ge (x * u)) (Icc 0 1) := by
      intro x hx; dsimp only
      rw [sol.C_eq (projI x), projI_coe hx]
      congr 1; apply intervalIntegral.integral_congr; intro u hu
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact (hGe_eq (x * u) (prod_mem_Icc hx hu)).symm
    exact (hC_ext_d t).hasDerivWithinAt.congr heq (heq ht)
  refine ⟨hC'_c, hC_d, fun t ht => ?_⟩
  have hGe_c : Continuous Ge := continuous_iff_continuousAt.2 fun r => (hG_ext_d r).continuousAt
  have hprod_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..x, Ge s = x * ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, Ge (x * u)) := fun x _ => by
    have hs : x * ∫ u in (0 : ℝ)..1, Ge (x * u) = ∫ s in (0 : ℝ)..x, Ge s := by
      simp [intervalIntegral.mul_integral_comp_mul_left]
    linarith
  have hd_lhs : HasDerivWithinAt (fun x => x * ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, Ge (x * u)))
      (1 * ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, Ge (t * u)) + t * radialC' sol t) (Icc 0 1) t :=
    ((hasDerivAt_id t).mul (hC_ext_d t)).hasDerivWithinAt
  have hd_rhs : HasDerivWithinAt (fun x => (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..x, Ge s)
      ((1 / 2 : ℝ) * Ge t) (Icc 0 1) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hGe_c.intervalIntegrable 0 t)
      (hGe_c.stronglyMeasurableAtFilter _ _) hGe_c.continuousAt).const_mul (1 / 2 : ℝ)).hasDerivWithinAt
  have hd_eq : 1 * ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, Ge (t * u)) + t * radialC' sol t = (1 / 2 : ℝ) * Ge t := by
    have h1 := (hd_lhs.congr hprod_eq (hprod_eq t ht)).derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)
    have h2 := hd_rhs.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)
    exact h1.symm.trans h2
  have hCt : (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, Ge (t * u) = sol.C (projI t) := by
    rw [sol.C_eq (projI t), projI_coe ht]
    congr 1; apply intervalIntegral.integral_congr; intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    exact hGe_eq (t * u) (prod_mem_Icc ht hu)
  rw [hCt, hGe_eq t ht] at hd_eq
  linarith

private lemma deriv_ofReal_dx {g : ℂ → ℝ} {z : ℂ} (hd : DifferentiableAt ℝ g z) :
    deriv (fun t : ℝ => (g (z + (t : ℂ)) : ℂ)) 0 = (dx g z : ℂ) := by
  have h1 : HasDerivAt (fun t : ℝ => g (z + (t : ℂ))) (dx g z) 0 := by
    have hfd : HasFDerivAt g (fderiv ℝ g z) (z + Complex.ofRealCLM 0) := by simpa using hd.hasFDerivAt
    have hc := hfd.comp_hasDerivAt (0 : ℝ) ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add z)
    simpa [Function.comp_def, dx_eq_fderiv hd] using hc
  exact h1.ofReal_comp.deriv

private lemma deriv_ofReal_dy {g : ℂ → ℝ} {z : ℂ} (hd : DifferentiableAt ℝ g z) :
    deriv (fun t : ℝ => (g (z + Complex.I * (t : ℂ)) : ℂ)) 0 = (dy g z : ℂ) := by
  have h1 : HasDerivAt (fun t : ℝ => g (z + Complex.I * (t : ℂ))) (dy g z) 0 := by
    have hfd : HasFDerivAt g (fderiv ℝ g z) (z + Complex.I * Complex.ofRealCLM 0) := by simpa using hd.hasFDerivAt
    have hc := hfd.comp_hasDerivAt (0 : ℝ) (((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul Complex.I).const_add z)
    simpa [Function.comp_def, dy_eq_fderiv hd] using hc
  exact h1.ofReal_comp.deriv

private lemma integrableOn_glG_real {K h : ℝ} {g1 g2 g3 : ℂ → ℝ}
    (hg1 : ContDiff ℝ 1 g1) (hg2 : ContDiff ℝ 1 g2) (hg3 : ContDiff ℝ 1 g3) :
    IntegrableOn (glG K h (fun z => (g1 z : ℂ), g2, g3)) unitDisk volume := by
  have hdx_c : ∀ {g : ℂ → ℝ}, ContDiff ℝ 1 g → Continuous (dx g) := fun {g} hg => by
    rw [show dx g = fun z => (fderiv ℝ g z) 1 from funext fun z =>
      dx_eq_fderiv ((hg.differentiable (by norm_num)).differentiableAt)]
    exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdy_c : ∀ {g : ℂ → ℝ}, ContDiff ℝ 1 g → Continuous (dy g) := fun {g} hg => by
    rw [show dy g = fun z => (fderiv ℝ g z) Complex.I from funext fun z =>
      dy_eq_fderiv ((hg.differentiable (by norm_num)).differentiableAt)]
    exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcx : Continuous (covX (fun z => (g1 z : ℂ), g2, g3)) := by
    have heq : covX (fun z => (g1 z : ℂ), g2, g3) = fun z => (dx g1 z : ℂ) - Complex.I * (g2 z : ℂ) * (g1 z : ℂ) := by
      funext z; unfold covX
      exact congrArg (· - Complex.I * (g2 z : ℂ) * (g1 z : ℂ)) (deriv_ofReal_dx ((hg1.differentiable (by norm_num)).differentiableAt))
    rw [heq]; exact (Complex.continuous_ofReal.comp (hdx_c hg1)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp hg2.continuous)).mul (Complex.continuous_ofReal.comp hg1.continuous))
  have hcy : Continuous (covY (fun z => (g1 z : ℂ), g2, g3)) := by
    have heq : covY (fun z => (g1 z : ℂ), g2, g3) = fun z => (dy g1 z : ℂ) - Complex.I * (g3 z : ℂ) * (g1 z : ℂ) := by
      funext z; unfold covY
      exact congrArg (· - Complex.I * (g3 z : ℂ) * (g1 z : ℂ)) (deriv_ofReal_dy ((hg1.differentiable (by norm_num)).differentiableAt))
    rw [heq]; exact (Complex.continuous_ofReal.comp (hdy_c hg1)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp hg3.continuous)).mul (Complex.continuous_ofReal.comp hg1.continuous))
  have hb : Continuous (magB (fun z => (g1 z : ℂ), g2, g3)) := (hdx_c hg3).sub (hdy_c hg2)
  have hc : Continuous (glG K h (fun z => (g1 z : ℂ), g2, g3)) :=
    ((((hcx.norm.pow 2).add (hcy.norm.pow 2)).add ((hb.sub continuous_const).pow 2)).add
      ((continuous_const.mul ((continuous_const.sub ((Complex.continuous_ofReal.comp hg1.continuous).norm.pow 2)).pow 2)).div_const 4)).div_const 2
  exact (hc.continuousOn.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure

private lemma glG_perturb_le {K h Bmax δ η : ℝ} {f1 f2 f3 g1 g2 g3 : ℂ → ℝ} {z : ℂ}
    (hB1 : 1 ≤ Bmax) (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1) (hδ_eq : δ ≤ η / (64 * Bmax ^ 5))
    (hf1_d : DifferentiableAt ℝ f1 z) (hg1_d : DifferentiableAt ℝ g1 z)
    (hM1 : |f1 z| ≤ Bmax) (hM2 : |f2 z| ≤ Bmax) (hM3 : |f3 z| ≤ Bmax)
    (hD1x : |dx f1 z| ≤ Bmax) (hD1y : |dy f1 z| ≤ Bmax)
    (hB0 : |dx f3 z - dy f2 z| ≤ Bmax) (hh : |h| ≤ Bmax) (hK : |K| ≤ Bmax)
    (h1 : |g1 z - f1 z| ≤ δ) (h1x : |dx g1 z - dx f1 z| ≤ δ) (h1y : |dy g1 z - dy f1 z| ≤ δ)
    (h2 : |g2 z - f2 z| ≤ δ) (h2y : |dy g2 z - dy f2 z| ≤ δ)
    (h3 : |g3 z - f3 z| ≤ δ) (h3x : |dx g3 z - dx f3 z| ≤ δ) :
    glG K h (fun w => (g1 w : ℂ), g2, g3) z ≤ glG K h (fun w => (f1 w : ℂ), f2, f3) z + η := by
  have hB_pos : 0 < Bmax := by linarith
  have hB2_ge : Bmax ≤ Bmax ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hB_pos.le hB1
  have hg1_bd : |g1 z| ≤ 2 * Bmax := by linarith [(abs_sub_abs_le_abs_sub (g1 z) (f1 z)).trans h1]
  have hX_d : ‖covX (fun w => (g1 w : ℂ), g2, g3) z - covX (fun w => (f1 w : ℂ), f2, f3) z‖ ≤ 4 * Bmax * δ := by
    unfold covX; rw [deriv_ofReal_dx hg1_d, deriv_ofReal_dx hf1_d]
    rw [show ((dx g1 z : ℂ) - Complex.I * (g2 z : ℂ) * (g1 z : ℂ)) - ((dx f1 z : ℂ) - Complex.I * (f2 z : ℂ) * (f1 z : ℂ)) =
      ((dx g1 z - dx f1 z : ℝ) : ℂ) - Complex.I * (((g2 z - f2 z) * g1 z + f2 z * (g1 z - f1 z) : ℝ) : ℂ) by push_cast; ring]
    have htr := norm_sub_le ((dx g1 z - dx f1 z : ℝ) : ℂ)
      (Complex.I * (((g2 z - f2 z) * g1 z + f2 z * (g1 z - f1 z) : ℝ) : ℂ))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at htr
    have htri2 := (abs_add_le ((g2 z - f2 z) * g1 z) (f2 z * (g1 z - f1 z))).trans_eq (by rw [abs_mul, abs_mul])
    linarith [mul_le_mul h2 hg1_bd (abs_nonneg _) hδ_pos.le, mul_le_mul hM2 h1 (abs_nonneg _) hB_pos.le,
      le_mul_of_one_le_left hδ_pos.le hB1]
  have hY_d : ‖covY (fun w => (g1 w : ℂ), g2, g3) z - covY (fun w => (f1 w : ℂ), f2, f3) z‖ ≤ 4 * Bmax * δ := by
    unfold covY; rw [deriv_ofReal_dy hg1_d, deriv_ofReal_dy hf1_d]
    rw [show ((dy g1 z : ℂ) - Complex.I * (g3 z : ℂ) * (g1 z : ℂ)) - ((dy f1 z : ℂ) - Complex.I * (f3 z : ℂ) * (f1 z : ℂ)) =
      ((dy g1 z - dy f1 z : ℝ) : ℂ) - Complex.I * (((g3 z - f3 z) * g1 z + f3 z * (g1 z - f1 z) : ℝ) : ℂ) by push_cast; ring]
    have htr := norm_sub_le ((dy g1 z - dy f1 z : ℝ) : ℂ)
      (Complex.I * (((g3 z - f3 z) * g1 z + f3 z * (g1 z - f1 z) : ℝ) : ℂ))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at htr
    have htri2 := (abs_add_le ((g3 z - f3 z) * g1 z) (f3 z * (g1 z - f1 z))).trans_eq (by rw [abs_mul, abs_mul])
    linarith [mul_le_mul h3 hg1_bd (abs_nonneg _) hδ_pos.le, mul_le_mul hM3 h1 (abs_nonneg _) hB_pos.le,
      le_mul_of_one_le_left hδ_pos.le hB1]
  have hsq4 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 2 * Bmax ^ 2 → |b - a| ≤ 4 * Bmax * δ →
      b ^ 2 - a ^ 2 ≤ 32 * Bmax ^ 3 * δ := fun a b ha hb hba hd => by
    have hdiff : b - a ≤ 4 * Bmax * δ := (abs_le.1 hd).2
    by_cases hneg : b - a ≤ 0
    · linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ b + a) hneg, show 0 ≤ 32 * Bmax ^ 3 * δ by positivity]
    · push Not at hneg
      have h1' : 4 * Bmax * δ ≤ 4 * Bmax := mul_le_of_le_one_right (by positivity) hδ1
      have hp := mul_le_mul (show b + a ≤ 8 * Bmax ^ 2 by linarith) hdiff hneg.le (by positivity)
      linarith [show (8 * Bmax ^ 2) * (4 * Bmax * δ) = 32 * Bmax ^ 3 * δ by ring]
  have hX_bd : ‖covX (fun w => (f1 w : ℂ), f2, f3) z‖ ≤ 2 * Bmax ^ 2 := by
    unfold covX; rw [deriv_ofReal_dx hf1_d]
    have htr := norm_sub_le ((dx f1 z : ℝ) : ℂ) (Complex.I * (f2 z : ℂ) * (f1 z : ℂ))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at htr
    have hm := mul_le_mul hM2 hM1 (abs_nonneg _) hB_pos.le
    rw [sq] at hB2_ge ⊢; linarith
  have hY_bd : ‖covY (fun w => (f1 w : ℂ), f2, f3) z‖ ≤ 2 * Bmax ^ 2 := by
    unfold covY; rw [deriv_ofReal_dy hf1_d]
    have htr := norm_sub_le ((dy f1 z : ℝ) : ℂ) (Complex.I * (f3 z : ℂ) * (f1 z : ℂ))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at htr
    have hm := mul_le_mul hM3 hM1 (abs_nonneg _) hB_pos.le
    rw [sq] at hB2_ge ⊢; linarith
  have ht1 := hsq4 _ _ (norm_nonneg _) (norm_nonneg _) hX_bd ((abs_norm_sub_norm_le _ _).trans hX_d)
  have ht2 := hsq4 _ _ (norm_nonneg _) (norm_nonneg _) hY_bd ((abs_norm_sub_norm_le _ _).trans hY_d)
  have ht3 : (magB (fun w => (g1 w : ℂ), g2, g3) z - h) ^ 2 - (magB (fun w => (f1 w : ℂ), f2, f3) z - h) ^ 2 ≤ 32 * Bmax ^ 3 * δ := by
    have hB_d : |magB (fun w => (g1 w : ℂ), g2, g3) z - magB (fun w => (f1 w : ℂ), f2, f3) z| ≤ 2 * δ := by
      unfold magB; rw [show (dx g3 z - dy g2 z) - (dx f3 z - dy f2 z) = (dx g3 z - dx f3 z) - (dy g2 z - dy f2 z) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have hba : |magB (fun w => (f1 w : ℂ), f2, f3) z - h| ≤ 2 * Bmax ^ 2 := by
      have := abs_sub (dx f3 z - dy f2 z) h; change |dx f3 z - dy f2 z - h| ≤ 2 * Bmax ^ 2; linarith
    have hb' : |(|magB (fun w => (g1 w : ℂ), g2, g3) z - h|) - (|magB (fun w => (f1 w : ℂ), f2, f3) z - h|)| ≤ 4 * Bmax * δ := by
      have h0 := abs_abs_sub_abs_le_abs_sub (magB (fun w => (g1 w : ℂ), g2, g3) z - h) (magB (fun w => (f1 w : ℂ), f2, f3) z - h)
      rw [show (magB (fun w => (g1 w : ℂ), g2, g3) z - h) - (magB (fun w => (f1 w : ℂ), f2, f3) z - h) =
        magB (fun w => (g1 w : ℂ), g2, g3) z - magB (fun w => (f1 w : ℂ), f2, f3) z by ring] at h0
      linarith [le_mul_of_one_le_left hδ_pos.le hB1]
    have hsq := hsq4 _ _ (abs_nonneg _) (abs_nonneg _) hba hb'
    rwa [sq_abs, sq_abs] at hsq
  have ht4 : K ^ 2 * (1 - ‖(g1 z : ℂ)‖ ^ 2) ^ 2 / 4 - K ^ 2 * (1 - ‖(f1 z : ℂ)‖ ^ 2) ^ 2 / 4 ≤ 8 * Bmax ^ 5 * δ := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hwa : |1 - |f1 z| ^ 2| ≤ 2 * Bmax ^ 2 := by
      have h1' := abs_sub (1 : ℝ) (|f1 z| ^ 2); rw [abs_of_nonneg (sq_nonneg |f1 z|), abs_one] at h1'
      have hsq : |f1 z| ^ 2 ≤ Bmax ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hM1 2
      have h1B : 1 ≤ Bmax ^ 2 := by nlinarith
      linarith
    have hwd : |(|g1 z| ^ 2) - (|f1 z| ^ 2)| ≤ 4 * Bmax * δ := by
      rw [show |g1 z| ^ 2 - |f1 z| ^ 2 = (|g1 z| + |f1 z|) * (|g1 z| - |f1 z|) by ring, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (show |g1 z| + |f1 z| ≤ 4 * Bmax by linarith) ((abs_abs_sub_abs_le_abs_sub _ _).trans h1) (abs_nonneg _) (by positivity)
    have hdiff : |(1 - |g1 z| ^ 2) - (1 - |f1 z| ^ 2)| ≤ 4 * Bmax * δ := by
      rw [show (1 - |g1 z| ^ 2) - (1 - |f1 z| ^ 2) = -(|g1 z| ^ 2 - |f1 z| ^ 2) by ring, abs_neg]; exact hwd
    have hsq := hsq4 _ _ (abs_nonneg _) (abs_nonneg _) hwa ((abs_abs_sub_abs_le_abs_sub _ _).trans hdiff)
    simp only [sq_abs] at hsq ⊢
    have hK2 : K ^ 2 ≤ Bmax ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg K) hK 2; rwa [sq_abs] at this
    have hstep1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ K ^ 2 / 4)
    have hmul := mul_le_mul_of_nonneg_right (show K ^ 2 / 4 ≤ (1 / 4 : ℝ) * Bmax ^ 2 by linarith) (by positivity : 0 ≤ 32 * Bmax ^ 3 * δ)
    linarith [show (1 / 4 : ℝ) * Bmax ^ 2 * (32 * Bmax ^ 3 * δ) = 8 * Bmax ^ 5 * δ by ring]
  have hB35 : Bmax ^ 3 * δ ≤ Bmax ^ 5 * δ := mul_le_mul_of_nonneg_right (by
    calc Bmax ^ 3 = Bmax ^ 3 * 1 := (mul_one _).symm
      _ ≤ Bmax ^ 3 * Bmax ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = Bmax ^ 5 := by ring) hδ_pos.le
  have hδ_bd : 104 * Bmax ^ 5 * δ ≤ 2 * η := by
    have h1' := mul_le_mul_of_nonneg_left hδ_eq (by positivity : (0 : ℝ) ≤ 64 * Bmax ^ 5)
    have hcancel : 64 * Bmax ^ 5 * (η / (64 * Bmax ^ 5)) = η := by field_simp
    linarith [show 0 ≤ Bmax ^ 5 * δ by positivity]
  unfold glG; linarith

/-- For any compactly supported C^1 real field W = (f1, f2, f3) supported in closedBall 0 2,
a minimizer U satisfies glE K h U ≤ glE K h W + η * |unitDisk| via Gaussian mollification. -/
private lemma minim_le_c1_compact_add {K h : ℝ} {U : Field} (hmin : minimF K h U)
    {f1 f2 f3 : ℂ → ℝ} (hcd1 : ContDiff ℝ 1 f1) (hcd2 : ContDiff ℝ 1 f2) (hcd3 : ContDiff ℝ 1 f3)
    (hs1 : ∀ z : ℂ, 2 < ‖z‖ → f1 z = 0)
    (hs2 : ∀ z : ℂ, 2 < ‖z‖ → f2 z = 0)
    (hs3 : ∀ z : ℂ, 2 < ‖z‖ → f3 z = 0)
    {η : ℝ} (hη : 0 < η) :
    glE K h U ≤ glE K h (fun z => (f1 z : ℂ), f2, f3) + η * volume.real unitDisk := by
  have hbd_fn : ∀ (g : ℂ → ℝ), Continuous g → ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closure unitDisk, |g z| ≤ M := fun g hg => by
    obtain ⟨M, hM⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun z hz => (show |g z| ≤ M by simpa [Real.norm_eq_abs] using hM z hz).trans (le_max_left _ _)⟩
  have hdx_c : ∀ {g : ℂ → ℝ}, ContDiff ℝ 1 g → Continuous (dx g) := fun {g} hg => by
    rw [show dx g = fun z => (fderiv ℝ g z) 1 from funext fun z => dx_eq_fderiv ((hg.differentiable (by norm_num)).differentiableAt)]
    exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdy_c : ∀ {g : ℂ → ℝ}, ContDiff ℝ 1 g → Continuous (dy g) := fun {g} hg => by
    rw [show dy g = fun z => (fderiv ℝ g z) Complex.I from funext fun z => dy_eq_fderiv ((hg.differentiable (by norm_num)).differentiableAt)]
    exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨M1, _, hM1⟩ := hbd_fn _ hcd1.continuous
  obtain ⟨M2, _, hM2⟩ := hbd_fn _ hcd2.continuous
  obtain ⟨M3, _, hM3⟩ := hbd_fn _ hcd3.continuous
  obtain ⟨D1x, _, hD1x⟩ := hbd_fn _ (hdx_c hcd1)
  obtain ⟨D1y, _, hD1y⟩ := hbd_fn _ (hdy_c hcd1)
  obtain ⟨B0, _, hB0⟩ := hbd_fn _ ((hdx_c hcd3).sub (hdy_c hcd2))
  set Bmax : ℝ := 1 + M1 + M2 + M3 + D1x + D1y + B0 + |h| + |K|
  have hB1 : 1 ≤ Bmax := by change 1 ≤ 1 + M1 + M2 + M3 + D1x + D1y + B0 + |h| + |K|; linarith [abs_nonneg h, abs_nonneg K]
  have hB_pos : 0 < Bmax := by linarith
  set δ : ℝ := min 1 (η / (64 * Bmax ^ 5))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨ε₁, hε₁, ha₁⟩ := gaussMollify_c1_approx (by norm_num : (0 : ℝ) ≤ 2) hδ_pos hcd1 hs1
  obtain ⟨ε₂, hε₂, ha₂⟩ := gaussMollify_c1_approx (by norm_num : (0 : ℝ) ≤ 2) hδ_pos hcd2 hs2
  obtain ⟨ε₃, hε₃, ha₃⟩ := gaussMollify_c1_approx (by norm_num : (0 : ℝ) ≤ 2) hδ_pos hcd3 hs3
  set ε := min ε₁ (min ε₂ ε₃) / 2
  have hε_pos : 0 < ε := by positivity
  have hg1_top := gaussMollify_contDiff_top hε_pos (by norm_num) hcd1.continuous hs1
  have hg2_top := gaussMollify_contDiff_top hε_pos (by norm_num) hcd2.continuous hs2
  have hg3_top := gaussMollify_contDiff_top hε_pos (by norm_num) hcd3.continuous hs3
  set Wε : Field := (fun z => (gaussMollify ε f1 z : ℂ), gaussMollify ε f2, gaussMollify ε f3)
  have hmin_le : glE K h U ≤ glE K h Wε := hmin.2 Wε ⟨Complex.ofRealCLM.contDiff.comp hg1_top, hg2_top, hg3_top⟩
  have hpt : ∀ z ∈ unitDisk, glG K h Wε z ≤ glG K h (fun w => (f1 w : ℂ), f2, f3) z + η := fun z hz => by
    have hzc : z ∈ closure unitDisk := subset_closure hz
    have ⟨h1, h1x, h1y⟩ := ha₁ ε hε_pos (by change min ε₁ (min ε₂ ε₃) / 2 < ε₁; linarith [min_le_left ε₁ (min ε₂ ε₃)]) z
    have ⟨h2, _, h2y⟩ := ha₂ ε hε_pos (by change min ε₁ (min ε₂ ε₃) / 2 < ε₂; linarith [(min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_left _ _)]) z
    have ⟨h3, h3x, _⟩ := ha₃ ε hε_pos (by change min ε₁ (min ε₂ ε₃) / 2 < ε₃; linarith [(min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_right _ _)]) z
    have hB_def : Bmax = 1 + M1 + M2 + M3 + D1x + D1y + B0 + |h| + |K| := rfl
    exact glG_perturb_le hB1 hδ_pos (min_le_left _ _) (min_le_right _ _)
      ((hcd1.differentiable (by norm_num)).differentiableAt) ((hg1_top.differentiable (by simp)).differentiableAt)
      (by linarith [hM1 z hzc, abs_nonneg h, abs_nonneg K])
      (by linarith [hM2 z hzc, abs_nonneg h, abs_nonneg K])
      (by linarith [hM3 z hzc, abs_nonneg h, abs_nonneg K])
      (by linarith [hD1x z hzc, abs_nonneg h, abs_nonneg K])
      (by linarith [hD1y z hzc, abs_nonneg h, abs_nonneg K])
      (by have h0 := hB0 z hzc; change |dx f3 z - dy f2 z| ≤ B0 at h0; linarith [abs_nonneg h, abs_nonneg K])
      (by linarith [abs_nonneg K]) (by linarith [abs_nonneg h])
      h1 h1x h1y h2 h2y h3 h3x
  have hint_Wε := integrableOn_glG_real (K := K) (h := h) (hg1_top.of_le (by simp)) (hg2_top.of_le (by simp)) (hg3_top.of_le (by simp))
  have hint_W := integrableOn_glG_real (K := K) (h := h) hcd1 hcd2 hcd3
  have : IsFiniteMeasure (volume.restrict unitDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact unitDisk_isCompact_closure.measure_lt_top.trans_le' (measure_mono subset_closure)⟩
  have hmono := setIntegral_mono_on hint_Wε (hint_W.add (integrable_const η)) unitDisk_isOpen.measurableSet hpt
  have hadd : ∫ z in unitDisk, (glG K h (fun w => (f1 w : ℂ), f2, f3) z + η) =
      glE K h (fun w => (f1 w : ℂ), f2, f3) + η * volume.real unitDisk := by
    rw [integral_add hint_W (integrable_const η), setIntegral_const, smul_eq_mul, mul_comm]; rfl
  exact hmin_le.trans (hmono.trans_eq hadd)

/-- Any minimizer U has energy at most the energy of radialField sol. -/
lemma minim_le_radialField {K h : ℝ} {U : Field} (sol : RadialSol K h)
    (hmin : minimF K h U) :
    glE K h U ≤ glE K h (radialField sol) := by
  obtain ⟨hF'_c, hFd⟩ := radialSol_F_hasDerivWithinAt sol
  obtain ⟨hC'_c, hCd, _⟩ := radialSol_C_hasDerivWithinAt sol
  set Fe : ℝ → ℝ := extC1 (fun x => sol.F (projI x)) (radialF' sol)
  set Ce : ℝ → ℝ := extC1 (fun x => sol.C (projI x)) (radialC' sol)
  have hFe_cd : ContDiff ℝ 1 Fe := extC1_contDiff (sol.F.continuous.comp projI_cont) hF'_c hFd
  have hCe_cd : ContDiff ℝ 1 Ce := extC1_contDiff (sol.C.continuous.comp projI_cont) hC'_c hCd
  set W : Field := (fun z => (Fe (z.re ^ 2 + z.im ^ 2) : ℂ),
    fun z => -z.im * Ce (z.re ^ 2 + z.im ^ 2),
    fun z => z.re * Ce (z.re ^ 2 + z.im ^ 2))
  have hr2_cd : ContDiff ℝ 1 (fun z : ℂ => z.re ^ 2 + z.im ^ 2) :=
    (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hW1_re_cd : ContDiff ℝ 1 (fun z : ℂ => Fe (z.re ^ 2 + z.im ^ 2)) := hFe_cd.comp hr2_cd
  have hW2_cd : ContDiff ℝ 1 W.2.1 := Complex.imCLM.contDiff.neg.mul (hCe_cd.comp hr2_cd)
  have hW3_cd : ContDiff ℝ 1 W.2.2 := Complex.reCLM.contDiff.mul (hCe_cd.comp hr2_cd)
  have hsupp : ∀ (f : ℝ → ℝ) (g : ℂ → ℝ), (∀ t, 2 ≤ t → f t = 0) →
      ∀ z : ℂ, 2 < ‖z‖ → g z * f (z.re ^ 2 + z.im ^ 2) = 0 := fun f g hf z hz => by
    rw [← norm_sq_eq_re_im, hf _ (by nlinarith [norm_nonneg z]), mul_zero]
  have hW1_supp : ∀ z : ℂ, 2 < ‖z‖ → Fe (z.re ^ 2 + z.im ^ 2) = 0 := fun z hz => by
    rw [← norm_sq_eq_re_im]; exact extC1_eq_zero (by nlinarith [norm_nonneg z])
  have hW2_supp : ∀ z : ℂ, 2 < ‖z‖ → W.2.1 z = 0 := hsupp Ce _ (fun _ ht => extC1_eq_zero ht)
  have hW3_supp : ∀ z : ℂ, 2 < ‖z‖ → W.2.2 z = 0 := hsupp Ce _ (fun _ ht => extC1_eq_zero ht)
  have hle_W : glE K h U ≤ glE K h W := by
    by_contra hgt; push Not at hgt
    have hpos_v : 0 < volume.real unitDisk := by
      rw [measureReal_def]; exact ENNReal.toReal_pos (unitDisk_isOpen.measure_pos volume ⟨0, mem_ball_self (by norm_num)⟩).ne'
        (lt_of_le_of_lt (measure_mono subset_closure) unitDisk_isCompact_closure.measure_lt_top).ne
    have h1 := minim_le_c1_compact_add hmin hW1_re_cd hW2_cd hW3_cd hW1_supp hW2_supp hW3_supp
      (η := (glE K h U - glE K h W) / (2 * volume.real unitDisk)) (by positivity)
    have h2 : (glE K h U - glE K h W) / (2 * volume.real unitDisk) * volume.real unitDisk =
        (glE K h U - glE K h W) / 2 := by field_simp [hpos_v.ne']
    linarith
  have heq_W : glE K h W = glE K h (radialField sol) := by
    unfold glE
    refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z hz => ?_
    have hz_mem : ∀ w ∈ unitDisk, W.1 w = (radialField sol).1 w ∧ W.2.1 w = (radialField sol).2.1 w ∧
        W.2.2 w = (radialField sol).2.2 w := fun w hw => by
      have hr : w.re ^ 2 + w.im ^ 2 ∈ Icc (0 : ℝ) 1 := by
        rw [← norm_sq_eq_re_im]
        have hlt : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
        exact ⟨sq_nonneg _, by nlinarith [norm_nonneg w]⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [W, radialField, Fe, extC1_eq_on hr]
      · simp [W, radialField, Ce, extC1_eq_on hr]
      · simp [W, radialField, Ce, extC1_eq_on hr]
    have hnb : unitDisk ∈ 𝓝 z := unitDisk_isOpen.mem_nhds hz
    have h1e : W.1 =ᶠ[𝓝 z] (radialField sol).1 := Filter.eventually_of_mem hnb fun w hw => (hz_mem w hw).1
    have h2e : W.2.1 =ᶠ[𝓝 z] (radialField sol).2.1 := Filter.eventually_of_mem hnb fun w hw => (hz_mem w hw).2.1
    have h3e : W.2.2 =ᶠ[𝓝 z] (radialField sol).2.2 := Filter.eventually_of_mem hnb fun w hw => (hz_mem w hw).2.2
    have hdx_eq : ∀ {f g : ℂ → ℝ}, f =ᶠ[𝓝 z] g → dx f z = dx g z := fun hfg => by
      unfold dx; refine Filter.EventuallyEq.deriv_eq ?_
      have hc : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
      exact hc.eventually hfg
    have hdy_eq : ∀ {f g : ℂ → ℝ}, f =ᶠ[𝓝 z] g → dy f z = dy g z := fun hfg => by
      unfold dy; refine Filter.EventuallyEq.deriv_eq ?_
      have hc : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
        simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
      exact hc.eventually hfg
    have hdx_eqC : ∀ {f g : ℂ → ℂ}, f =ᶠ[𝓝 z] g → deriv (fun t : ℝ => f (z + (t : ℂ))) 0 = deriv (fun t : ℝ => g (z + (t : ℂ))) 0 := fun hfg => by
      refine Filter.EventuallyEq.deriv_eq ?_
      have hc : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
      exact hc.eventually hfg
    have hdy_eqC : ∀ {f g : ℂ → ℂ}, f =ᶠ[𝓝 z] g → deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 = deriv (fun t : ℝ => g (z + Complex.I * (t : ℂ))) 0 := fun hfg => by
      refine Filter.EventuallyEq.deriv_eq ?_
      have hc : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
        simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
      exact hc.eventually hfg
    unfold glG covX covY magB
    rw [hdx_eqC h1e, hdy_eqC h1e, hdx_eq h3e, hdy_eq h2e, (hz_mem z hz).1, (hz_mem z hz).2.1, (hz_mem z hz).2.2]
  exact hle_W.trans_eq heq_W

end SingleWellRefute
