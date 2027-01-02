import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Sobolev

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

/-- Cantor diagonal subsequence extraction for a family of sequences in `ℝ` indexed by `ℕ`. -/
theorem exists_diag_subseq (a : ℕ → ℕ → ℝ) (hbd : ∀ m : ℕ, ∃ B : ℝ, ∀ n : ℕ, |a m n| ≤ B) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun n => a m (φ n)) atTop (𝓝 L) := by
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (ψ' : ℕ → ℕ) (L : ℝ), StrictMono ψ' ∧ (∀ n, ∃ j, ψ' n = ψ j) ∧
        (∀ n ≤ k, ψ' n = ψ n) ∧
        Tendsto (fun n => a k (ψ' n)) atTop (𝓝 L) := fun k ψ hψ => by
    obtain ⟨B, hB⟩ := hbd k
    have hcomp : IsCompact (Set.Icc (-B) B) := isCompact_Icc
    obtain ⟨L, _, σ, hσ, hL⟩ := hcomp.tendsto_subseq
      (x := fun n => a k (ψ (n + (k + 1)))) (fun n => abs_le.mp (hB _))
    let ψ' : ℕ → ℕ := fun n => if n ≤ k then ψ n else ψ (σ (n - (k + 1)) + (k + 1))
    have hσ_mono : StrictMono ψ' := by
      intro i j hij; dsimp [ψ']
      by_cases hi : i ≤ k <;> by_cases hj : j ≤ k
      · rw [ite_eq_left hi, ite_eq_left hj]; exact hψ hij
      · rw [ite_eq_left hi, ite_eq_right hj]; exact hψ (by omega)
      · omega
      · rw [ite_eq_right hi, ite_eq_right hj]; exact hψ (by have := hσ (show i - (k + 1) < j - (k + 1) by omega); omega)
    have hsub : ∀ n, ∃ j, ψ' n = ψ j := fun n => by
      dsimp [ψ']; split_ifs
      · exact ⟨n, rfl⟩
      · exact ⟨σ (n - (k + 1)) + (k + 1), rfl⟩
    have hfix : ∀ n ≤ k, ψ' n = ψ n := fun n hn => by dsimp [ψ']; rw [ite_eq_left hn]
    have ht : Tendsto (fun n => a k (ψ' n)) atTop (𝓝 L) := by
      refine (tendsto_add_atTop_iff_nat (k + 1)).mp ?_
      have : (fun n => a k (ψ' (n + (k + 1)))) = fun n => a k (ψ (σ n + (k + 1))) := funext fun n => by
        dsimp [ψ']; rw [ite_eq_right (by omega : ¬(n + (k + 1) ≤ k)), Nat.add_sub_cancel]
      rw [this]; exact hL
    exact ⟨ψ', L, hσ_mono, hsub, hfix, ht⟩
  let next_ψ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun k p => ⟨(hstep k p.1 p.2).choose, (hstep k p.1 p.2).choose_spec.choose_spec.1⟩
  let next_L : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → ℝ :=
    fun k p => (hstep k p.1 p.2).choose_spec.choose
  have hnext_sub : ∀ k p n, ∃ j, (next_ψ k p).1 n = p.1 j :=
    fun k p => (hstep k p.1 p.2).choose_spec.choose_spec.2.1
  have hnext_fix : ∀ k p n, n ≤ k → (next_ψ k p).1 n = p.1 n :=
    fun k p => (hstep k p.1 p.2).choose_spec.choose_spec.2.2.1
  have hnext_tend : ∀ k p, Tendsto (fun n => a k ((next_ψ k p).1 n)) atTop (𝓝 (next_L k p)) :=
    fun k p => (hstep k p.1 p.2).choose_spec.choose_spec.2.2.2
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ (fun k p => next_ψ k p)
  have hmono_diag : StrictMono (fun n => (seq n).1 n) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hfix : (seq (n + 1)).1 n = (seq n).1 n := hnext_fix n (seq n) n le_rfl
    rw [← hfix]; exact (seq (n + 1)).2 (Nat.lt_succ_self n)
  have htail_sub : ∀ (m : ℕ) (k : ℕ), m + 1 ≤ k → ∃ j : ℕ, j ≥ k ∧ (seq k).1 k = (seq (m + 1)).1 j := by
    intro m k hk
    have h1 : ∀ r : ℕ, m + 1 ≤ r →
        ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∀ n, (seq r).1 n = (seq (m + 1)).1 (σ n) := by
      intro r hr; induction hr with
      | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
      | @step r _ ih =>
        obtain ⟨σ, hσ, heq⟩ := ih
        have hex : ∀ n, ∃ j, (seq (r + 1)).1 n = (seq r).1 j := fun n => hnext_sub r (seq r) n
        choose τ hτ using hex
        have hτ_mono : StrictMono τ := fun i j hij => by
          by_contra hle; push Not at hle
          have := (seq r).2.monotone hle
          have := (seq (r + 1)).2 hij
          rw [hτ i, hτ j] at this; omega
        exact ⟨σ ∘ τ, hσ.comp hτ_mono, fun n => by rw [hτ n, heq (τ n)]; rfl⟩
    obtain ⟨σ, hσ, heq⟩ := h1 k hk
    exact ⟨σ k, hσ.id_le k, heq k⟩
  refine ⟨fun n => (seq n).1 n, hmono_diag, fun m => ?_⟩
  refine ⟨next_L m (seq m), Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hnext_tend m (seq m)) ε hε
  refine ⟨max N (m + 1), fun n hn => ?_⟩
  obtain ⟨j, hj_ge, hj_eq⟩ := htail_sub m n (le_trans (le_max_right _ _) hn)
  dsimp only; rw [hj_eq]
  exact hN j (le_trans (le_trans (le_max_left _ _) hn) hj_ge)

/-- Uniform `C¹` Lipschitz bound on a convex ball `closedBall 0 R`. -/
lemma abs_sub_le_of_grad_bound {R M : ℝ} (_hM : 0 ≤ M) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (hdx : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |dx f z| ≤ M)
    (hdy : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |dy f z| ≤ M)
    {z w : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) (hw : w ∈ Metric.closedBall (0 : ℂ) R) :
    |f w - f z| ≤ 2 * M * ‖w - z‖ := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z + (t : ℂ) * (w - z) ∈ Metric.closedBall (0 : ℂ) R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right] at hz hw ⊢
    have hrew : z + (t : ℂ) * (w - z) = ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w := by push_cast; ring
    rw [hrew]
    calc ‖((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w‖
        ≤ ‖((1 - t : ℝ) : ℂ) * z‖ + ‖(t : ℂ) * w‖ := norm_add_le _ _
      _ = (1 - t) * ‖z‖ + t * ‖w‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * R + t * R := by nlinarith [ht.1, ht.2]
      _ = R := by ring
  let g : ℝ → ℝ := fun t => f (z + (t : ℂ) * (w - z))
  have hg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((w - z).re * dx f (z + (t : ℂ) * (w - z)) +
        (w - z).im * dy f (z + (t : ℂ) * (w - z))) t := fun t _ => by
    have hlin : HasDerivAt (fun s : ℝ => z + (s : ℂ) * (w - z)) (w - z) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z)).const_add z
    have hfd := HasFDerivAt.comp_hasDerivAt t (diff_of_sm hf _).hasFDerivAt hlin
    have hdecomp : w - z = ((w - z).re : ℝ) • (1 : ℂ) + ((w - z).im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    have hval : fderiv ℝ f (z + (t : ℂ) * (w - z)) (w - z) =
        (w - z).re * dx f (z + (t : ℂ) * (w - z)) +
        (w - z).im * dy f (z + (t : ℂ) * (w - z)) := by
      conv_lhs => arg 2; rw [hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          dx_eq_fderiv (diff_of_sm hf _), dy_eq_fderiv (diff_of_sm hf _)]
    rwa [hval] at hfd
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(w - z).re * dx f (z + (t : ℂ) * (w - z)) +
       (w - z).im * dy f (z + (t : ℂ) * (w - z))| ≤ 2 * M * ‖w - z‖ := fun t ht => by
    have hmem := hseg t ht
    calc _ ≤ |(w - z).re * dx f (z + (t : ℂ) * (w - z))| +
            |(w - z).im * dy f (z + (t : ℂ) * (w - z))| := abs_add_le _ _
      _ = |(w - z).re| * |dx f (z + (t : ℂ) * (w - z))| +
          |(w - z).im| * |dy f (z + (t : ℂ) * (w - z))| := by rw [abs_mul, abs_mul]
      _ ≤ ‖w - z‖ * M + ‖w - z‖ * M := add_le_add
          (mul_le_mul (Complex.abs_re_le_norm _) (hdx _ hmem) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul (Complex.abs_im_le_norm _) (hdy _ hmem) (abs_nonneg _) (norm_nonneg _))
      _ = 2 * M * ‖w - z‖ := by ring
  have hcont : Continuous (fun t : ℝ => (w - z).re * dx f (z + (t : ℂ) * (w - z)) +
      (w - z).im * dy f (z + (t : ℂ) * (w - z))) :=
    (continuous_const.mul ((cont_of_sm (contDiff_dx hf)).comp (by fun_prop))).add
      (continuous_const.mul ((cont_of_sm (contDiff_dy hf)).comp (by fun_prop)))
  have hftc : g 1 - g 0 = ∫ t in (0 : ℝ)..1,
      ((w - z).re * dx f (z + (t : ℂ) * (w - z)) + (w - z).im * dy f (z + (t : ℂ) * (w - z))) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; exact hg_d t ht)
      (hcont.intervalIntegrable 0 1)).symm
  have h01 : |g 1 - g 0| ≤ 2 * M * ‖w - z‖ := by
    rw [hftc]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t : ℝ => (w - z).re * dx f (z + (t : ℂ) * (w - z)) + (w - z).im * dy f (z + (t : ℂ) * (w - z)))
      (C := 2 * M * ‖w - z‖) (fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        simpa [Real.norm_eq_abs] using hbd t ⟨ht.1.le, ht.2⟩)
    simpa [Real.norm_eq_abs] using this
  simpa [g] using h01

private lemma mv1_fderiv_of_coord {G : ℕ → ℕ → ℂ → ℝ}
    (hG_cont : ∀ p q : ℕ, Continuous (G p q))
    (hG_hasDx : ∀ (p q : ℕ) (z : ℂ), HasDerivAt (fun t : ℝ => G p q (z + (t : ℂ))) (G (p + 1) q z) 0)
    (hG_hasDy : ∀ (p q : ℕ) (z : ℂ), HasDerivAt (fun t : ℝ => G p q (z + Complex.I * (t : ℂ))) (G p (q + 1) z) 0)
    (p q : ℕ) (z : ℂ) :
    HasFDerivAt (G p q)
      (G (p + 1) q z • Complex.reCLM + G p (q + 1) z • Complex.imCLM) z := by
  let L : ℂ →L[ℝ] ℝ := G (p + 1) q z • Complex.reCLM + G p (q + 1) z • Complex.imCLM
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp ((hG_cont (p + 1) q).continuousAt (x := z))
    (ε / 4) (by linarith)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp ((hG_cont p (q + 1)).continuousAt (x := z))
    (ε / 4) (by linarith)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (lt_min hδ1 hδ2)) fun h hh => ?_
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hdx_h : G p q (z + (h.re : ℂ)) - G p q z =
      ∫ s in (0 : ℝ)..h.re, G (p + 1) q (z + (s : ℂ)) := by
    have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => G p q (z + (t : ℂ))) (G (p + 1) q (z + (s : ℂ))) s :=
      fun s => by
        have h1' : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
        have h0 : HasDerivAt (fun t : ℝ => G p q (z + (s : ℂ) + (t : ℂ))) (G (p + 1) q (z + (s : ℂ))) (s - s) := by
          rw [sub_self]; exact hG_hasDx p q (z + (s : ℂ))
        have h2' := (HasDerivAt.comp (h := fun t : ℝ => t - s) s h0 h1').congr_deriv (mul_one _)
        exact (h2'.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp only [Function.comp_apply]; congr 1; push_cast; ring))
    have := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (((hG_cont (p + 1) q).comp (by fun_prop)).intervalIntegrable 0 h.re)).symm
    rwa [Complex.ofReal_zero, add_zero] at this
  have hdy_h : G p q (z + h) - G p q (z + (h.re : ℂ)) =
      ∫ s in (0 : ℝ)..h.im, G p (q + 1) (z + (h.re : ℂ) + Complex.I * (s : ℂ)) := by
    have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => G p q (z + (h.re : ℂ) + Complex.I * (t : ℂ)))
        (G p (q + 1) (z + (h.re : ℂ) + Complex.I * (s : ℂ))) s := fun s => by
      have h1' : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
      have h0 : HasDerivAt (fun t : ℝ => G p q (z + (h.re : ℂ) + Complex.I * (s : ℂ) + Complex.I * (t : ℂ)))
          (G p (q + 1) (z + (h.re : ℂ) + Complex.I * (s : ℂ))) (s - s) := by
        rw [sub_self]; exact hG_hasDy p q (z + (h.re : ℂ) + Complex.I * (s : ℂ))
      have h2' := (HasDerivAt.comp (h := fun t : ℝ => t - s) s h0 h1').congr_deriv (mul_one _)
      exact (h2'.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp only [Function.comp_apply]; congr 1; push_cast; ring))
    have heq : z + (h.re : ℂ) + Complex.I * (h.im : ℂ) = z + h := by
      apply Complex.ext <;> simp
    have := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (((hG_cont p (q + 1)).comp (by fun_prop)).intervalIntegrable 0 h.im)).symm
    rwa [heq, Complex.ofReal_zero, mul_zero, add_zero] at this
  have hval : G p q (z + h) - G p q z - L h =
      (∫ s in (0 : ℝ)..h.re, (G (p + 1) q (z + (s : ℂ)) - G (p + 1) q z)) +
      (∫ s in (0 : ℝ)..h.im, (G p (q + 1) (z + (h.re : ℂ) + Complex.I * (s : ℂ)) - G p (q + 1) z)) := by
    have hLh : L h = h.re * G (p + 1) q z + h.im * G p (q + 1) z := by
      dsimp [L]; simp [mul_comm]
    have hi_x : IntervalIntegrable (fun s : ℝ => G (p + 1) q (z + (s : ℂ))) volume 0 h.re :=
      ((hG_cont (p + 1) q).comp (by fun_prop)).intervalIntegrable 0 h.re
    have hi_y : IntervalIntegrable (fun s : ℝ => G p (q + 1) (z + (h.re : ℂ) + Complex.I * (s : ℂ))) volume 0 h.im :=
      ((hG_cont p (q + 1)).comp (by fun_prop)).intervalIntegrable 0 h.im
    rw [hLh, show G p q (z + h) - G p q z = (G p q (z + (h.re : ℂ)) - G p q z) +
        (G p q (z + h) - G p q (z + (h.re : ℂ))) by ring, hdx_h, hdy_h,
        intervalIntegral.integral_sub hi_x intervalIntegrable_const,
        intervalIntegral.integral_sub hi_y intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, sub_zero, sub_zero]
    ring
  have hb1 : |∫ s in (0 : ℝ)..h.re, (G (p + 1) q (z + (s : ℂ)) - G (p + 1) q z)| ≤ (ε / 4) * |h.re| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h.re)
      (f := fun s : ℝ => G (p + 1) q (z + (s : ℂ)) - G (p + 1) q z) (C := ε / 4)
      (fun s hs => by
        have hs_le : |s| ≤ |h.re| := by
          have hu := Set.uIoc_subset_uIcc hs
          rcases le_or_gt 0 h.re with hp | hn
          · rw [Set.uIcc_of_le hp] at hu; rw [abs_of_nonneg hu.1, abs_of_nonneg hp]; exact hu.2
          · rw [Set.uIcc_of_ge hn.le] at hu; rw [abs_of_nonpos hu.2, abs_of_neg hn]; linarith [hu.1]
        have hd : dist (z + (s : ℂ)) z < δ1 := by
          rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
          exact hs_le.trans_lt ((Complex.abs_re_le_norm h).trans_lt (hh.trans_le (min_le_left _ _)))
        simpa [Real.norm_eq_abs, Real.dist_eq] using (h1 hd).le)
    simpa [Real.norm_eq_abs, sub_zero] using this
  have hb2 : |∫ s in (0 : ℝ)..h.im, (G p (q + 1) (z + (h.re : ℂ) + Complex.I * (s : ℂ)) - G p (q + 1) z)| ≤
      (ε / 4) * |h.im| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h.im)
      (f := fun s : ℝ => G p (q + 1) (z + (h.re : ℂ) + Complex.I * (s : ℂ)) - G p (q + 1) z) (C := ε / 4)
      (fun s hs => by
        have hs_le : |s| ≤ |h.im| := by
          have hu := Set.uIoc_subset_uIcc hs
          rcases le_or_gt 0 h.im with hp | hn
          · rw [Set.uIcc_of_le hp] at hu; rw [abs_of_nonneg hu.1, abs_of_nonneg hp]; exact hu.2
          · rw [Set.uIcc_of_ge hn.le] at hu; rw [abs_of_nonpos hu.2, abs_of_neg hn]; linarith [hu.1]
        have hd : dist (z + (h.re : ℂ) + Complex.I * (s : ℂ)) z < δ2 := by
          rw [dist_eq_norm, show z + (h.re : ℂ) + Complex.I * (s : ℂ) - z =
              (h.re : ℂ) + Complex.I * (s : ℂ) by ring]
          have hns : ‖(h.re : ℂ) + Complex.I * (s : ℂ)‖ ^ 2 ≤ ‖h‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                Complex.normSq_apply, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
            nlinarith [sq_abs s, sq_abs h.im, abs_nonneg s]
          have hle : ‖(h.re : ℂ) + Complex.I * (s : ℂ)‖ ≤ ‖h‖ := by
            nlinarith [norm_nonneg ((h.re : ℂ) + Complex.I * (s : ℂ)), norm_nonneg h]
          exact hle.trans_lt (hh.trans_le (min_le_right _ _))
        simpa [Real.norm_eq_abs, Real.dist_eq] using (h2 hd).le)
    simpa [Real.norm_eq_abs, sub_zero] using this
  rw [Real.norm_eq_abs, hval]
  calc _ ≤ (ε / 4) * |h.re| + (ε / 4) * |h.im| := (abs_add_le _ _).trans (add_le_add hb1 hb2)
    _ ≤ (ε / 4) * ‖h‖ + (ε / 4) * ‖h‖ := add_le_add
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm h) (by linarith))
        (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm h) (by linarith))
    _ ≤ ε * ‖h‖ := by nlinarith [norm_nonneg h]

/-- Uniform `C^∞` Arzelà–Ascoli diagonal extraction on `ℂ`:
    any sequence of smooth functions with locally uniform bounds on all `iterD p q`
    has a subsequence converging uniformly with all coordinate derivatives on every `closedBall 0 R`. -/
theorem exists_subseq_tendsto_Cinf {f : ℕ → ℂ → ℝ}
    (hcd : ∀ n, ContDiff ℝ sm (f n))
    (hbd : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (f n) z| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℝ), StrictMono φ ∧ ContDiff ℝ sm g ∧
      ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (f (φ n)) z - iterD p q g z| ≤ ε := by
  obtain ⟨pts, hdense⟩ := TopologicalSpace.exists_dense_seq ℂ
  obtain ⟨enc, henc⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  let a : ℕ → ℕ → ℝ := fun m n =>
    let t := enc m
    iterD t.1 t.2.1 (f n) (pts t.2.2)
  have ha_bd : ∀ m : ℕ, ∃ B : ℝ, ∀ n : ℕ, |a m n| ≤ B := fun m => by
    let t := enc m
    obtain ⟨M, _, hM⟩ := hbd t.1 t.2.1 (‖pts t.2.2‖ + 1) (by positivity)
    exact ⟨M, fun n => hM n (pts t.2.2) (by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith)⟩
  obtain ⟨φ, hφ_mono, hφ_conv⟩ := exists_diag_subseq a ha_bd
  -- Every `(p, q)` sequence is uniformly Cauchy on every `closedBall 0 R`.
  have hunif_cauchy : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ,
      ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        |iterD p q (f (φ m)) z - iterD p q (f (φ n)) z| ≤ ε := by
    intro p q R hR ε hε
    obtain ⟨M1, hM1_nn, hM1⟩ := hbd (p + 1) q (R + 1) (by linarith)
    obtain ⟨M2, hM2_nn, hM2⟩ := hbd p (q + 1) (R + 1) (by linarith)
    set M := max M1 M2 + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hlip : ∀ (k : ℕ) (z w : ℂ),
        z ∈ Metric.closedBall (0 : ℂ) (R + 1) → w ∈ Metric.closedBall (0 : ℂ) (R + 1) →
        |iterD p q (f k) w - iterD p q (f k) z| ≤ 2 * M * ‖w - z‖ := fun k z w hz hw =>
      abs_sub_le_of_grad_bound hM_pos.le (contDiff_iterD p q (hcd k))
        (fun y hy => (by rw [iterD_dx p q (hcd k)]; exact (hM1 k y hy).trans (by dsimp [M]; linarith [le_max_left M1 M2])))
        (fun y hy => (by rw [iterD_dy_comm p q (hcd k)]; exact (hM2 k y hy).trans (by dsimp [M]; linarith [le_max_right M1 M2])))
        hz hw
    set δ := min (1 : ℝ) (ε / (6 * M))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    -- Cover compact `closedBall 0 R` by finitely many balls of radius `δ` centered at points of `pts`.
    have hcov : Metric.closedBall (0 : ℂ) R ⊆ ⋃ i : ℕ, Metric.ball (pts i) δ := fun z _ => by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hdense z) δ hδ_pos
      exact Set.mem_iUnion.mpr ⟨i, by simpa [Metric.mem_ball, dist_comm] using hi⟩
    obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : ℂ) R).elim_finite_subcover
      (fun i : ℕ => Metric.ball (pts i) δ) (fun _ => Metric.isOpen_ball) hcov
    -- For each `i ∈ S`, pick `N_i` making `a(code(p,q,i))(φ n)` Cauchy with tolerance `ε / 3`.
    have hpt_cauchy : ∀ i : ℕ, ∃ Ni : ℕ, ∀ m ≥ Ni, ∀ n ≥ Ni,
        |iterD p q (f (φ m)) (pts i) - iterD p q (f (φ n)) (pts i)| ≤ ε / 3 := fun i => by
      obtain ⟨code, hcode⟩ := henc (p, q, i)
      obtain ⟨L, hL⟩ := hφ_conv code
      obtain ⟨Ni, hNi⟩ := Metric.tendsto_atTop.mp hL (ε / 6) (by linarith)
      refine ⟨Ni, fun m hm n hn => ?_⟩
      have h1 := hNi m hm; have h2 := hNi n hn
      simp only [a, hcode, Real.dist_eq] at h1 h2
      have htri := abs_sub_le (iterD p q (f (φ m)) (pts i)) L (iterD p q (f (φ n)) (pts i))
      rw [abs_sub_comm L] at htri; linarith
    choose Ni hNi using hpt_cauchy
    refine ⟨S.sup Ni, fun m hm n hn z hz => ?_⟩
    obtain ⟨i, hiS, hzi⟩ := Set.mem_iUnion₂.mp (hS hz)
    have hpts_in : pts i ∈ Metric.closedBall (0 : ℂ) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
      rw [Metric.mem_ball] at hzi
      have htri := dist_triangle (pts i) z 0
      rw [dist_zero_right, dist_zero_right, dist_comm (pts i) z] at htri
      linarith [min_le_left (1 : ℝ) (ε / (6 * M))]
    have hz_in : z ∈ Metric.closedBall (0 : ℂ) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢; linarith
    have hdm : |iterD p q (f (φ m)) z - iterD p q (f (φ m)) (pts i)| ≤ ε / 3 := by
      have h1 := hlip (φ m) (pts i) z hpts_in hz_in
      rw [Metric.mem_ball, dist_eq_norm] at hzi
      have h2 : 2 * M * ‖z - pts i‖ ≤ 2 * M * (ε / (6 * M)) :=
        mul_le_mul_of_nonneg_left (hzi.le.trans (min_le_right _ _)) (by positivity)
      have h3 : 2 * M * (ε / (6 * M)) = ε / 3 := by field_simp [hM_pos.ne']; ring
      linarith
    have hdn : |iterD p q (f (φ n)) (pts i) - iterD p q (f (φ n)) z| ≤ ε / 3 := by
      have h1 := hlip (φ n) z (pts i) hz_in hpts_in
      rw [Metric.mem_ball, dist_eq_norm] at hzi
      rw [norm_sub_rev] at h1
      have h2 : 2 * M * ‖z - pts i‖ ≤ 2 * M * (ε / (6 * M)) :=
        mul_le_mul_of_nonneg_left (hzi.le.trans (min_le_right _ _)) (by positivity)
      have h3 : 2 * M * (ε / (6 * M)) = ε / 3 := by field_simp [hM_pos.ne']; ring
      linarith
    have hmid := hNi i m (le_trans (Finset.le_sup hiS) hm) n (le_trans (Finset.le_sup hiS) hn)
    have htri1 := abs_sub_le (iterD p q (f (φ m)) z) (iterD p q (f (φ m)) (pts i)) (iterD p q (f (φ n)) z)
    have htri2 := abs_sub_le (iterD p q (f (φ m)) (pts i)) (iterD p q (f (φ n)) (pts i)) (iterD p q (f (φ n)) z)
    linarith
  -- Pointwise limits `G p q z`.
  have hpt_lim : ∀ (p q : ℕ) (z : ℂ), ∃ L : ℝ,
      Tendsto (fun n => iterD p q (f (φ n)) z) atTop (𝓝 L) := fun p q z => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hunif_cauchy p q (‖z‖ + 1) (by positivity) (ε / 2) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have := hN m hm n hn z (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
    linarith
  choose G hG using hpt_lim
  -- Uniform convergence to `G p q` on every `closedBall 0 R`.
  have hG_unif : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (f (φ n)) z - G p q z| ≤ ε := by
    intro p q R hR ε hε
    obtain ⟨N, hN⟩ := hunif_cauchy p q R hR ε hε
    refine ⟨N, fun n hn z hz => ?_⟩
    refine le_of_tendsto (f := fun m => |iterD p q (f (φ n)) z - iterD p q (f (φ m)) z|)
      (((continuous_const.sub continuous_id).abs.tendsto (G p q z)).comp (hG p q z)) ?_
    exact eventually_atTop.mpr ⟨N, fun m hm => hN n hn m hm z hz⟩
  -- Continuity of every `G p q`.
  have hG_cont : ∀ p q : ℕ, Continuous (G p q) := fun p q => by
    rw [continuous_iff_continuousAt]; intro z
    rw [Metric.continuousAt_iff]; intro ε hε
    set R := ‖z‖ + 2
    obtain ⟨N, hN⟩ := hG_unif p q R (by dsimp [R]; positivity) (ε / 3) (by linarith)
    obtain ⟨δ, hδ, hδ_c⟩ := Metric.continuousAt_iff.mp
      ((cont_of_sm (contDiff_iterD p q (hcd (φ N)))).continuousAt (x := z)) (ε / 3) (by linarith)
    refine ⟨min 1 δ, by positivity, fun w hw => ?_⟩
    have hzR : z ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R]; linarith
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri := dist_triangle w z 0
      rw [dist_zero_right, dist_zero_right] at htri
      dsimp [R]; linarith [hw.trans_le (min_le_left 1 δ)]
    have h1 := hN N le_rfl w hwR
    have h2 := hN N le_rfl z hzR
    have h3 := hδ_c (hw.trans_le (min_le_right 1 δ))
    rw [Real.dist_eq] at h3 ⊢
    linarith [abs_sub_le (G p q w) (iterD p q (f (φ N)) w) (G p q z),
      abs_sub_le (iterD p q (f (φ N)) w) (iterD p q (f (φ N)) z) (G p q z),
      abs_sub_comm (iterD p q (f (φ N)) w) (G p q w)]
  -- FTC gives `HasDerivAt` in `x` and `y` directions for every `G p q`.
  have hG_hasDx : ∀ (p q : ℕ) (z : ℂ),
      HasDerivAt (fun t : ℝ => G p q (z + (t : ℂ))) (G (p + 1) q z) 0 := fun p q z => by
    have hftc : ∀ t : ℝ, G p q (z + (t : ℂ)) - G p q z =
        ∫ s in (0 : ℝ)..t, G (p + 1) q (z + (s : ℂ)) := fun t => by
      set R := ‖z‖ + |t| + 1
      have hR : 0 < R := by dsimp [R]; positivity
      have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) t, z + (s : ℂ) ∈ Metric.closedBall (0 : ℂ) R := fun s hs => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have habs : |s| ≤ |t| := by
          rcases le_or_gt 0 t with ht | ht
          · rw [Set.uIcc_of_le ht] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg ht]; exact hs.2
          · rw [Set.uIcc_of_ge ht.le] at hs; rw [abs_of_nonpos hs.2, abs_of_neg ht]; linarith [hs.1]
        have : ‖z + (s : ℂ)‖ ≤ ‖z‖ + |s| := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using norm_add_le z (s : ℂ)
        dsimp [R]; linarith
      have hlhs : Tendsto (fun n => iterD p q (f (φ n)) (z + (t : ℂ)) - iterD p q (f (φ n)) z)
          atTop (𝓝 (G p q (z + (t : ℂ)) - G p q z)) :=
        (hG p q (z + (t : ℂ))).sub (hG p q z)
      have hrhs : Tendsto (fun n => ∫ s in (0 : ℝ)..t, iterD (p + 1) q (f (φ n)) (z + (s : ℂ)))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, G (p + 1) q (z + (s : ℂ)))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := hG_unif (p + 1) q R hR (ε / (|t| + 1)) (by positivity)
        refine ⟨N, fun n hn => ?_⟩
        have hi1 : IntervalIntegrable (fun s : ℝ => iterD (p + 1) q (f (φ n)) (z + (s : ℂ))) volume 0 t :=
          ((cont_of_sm (contDiff_iterD (p + 1) q (hcd (φ n)))).comp (by fun_prop)).intervalIntegrable 0 t
        have hi2 : IntervalIntegrable (fun s : ℝ => G (p + 1) q (z + (s : ℂ))) volume 0 t :=
          ((hG_cont (p + 1) q).comp (by fun_prop)).intervalIntegrable 0 t
        rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
        have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (f := fun s : ℝ => iterD (p + 1) q (f (φ n)) (z + (s : ℂ)) - G (p + 1) q (z + (s : ℂ)))
          (C := ε / (|t| + 1)) (fun s hs => by
            rw [Real.norm_eq_abs]
            exact hN n hn (z + (s : ℂ)) (hseg s (Set.uIoc_subset_uIcc hs)))
        rw [Real.norm_eq_abs, sub_zero] at hbd_int
        have hlt : ε / (|t| + 1) * |t| < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      have heq : (fun n => iterD p q (f (φ n)) (z + (t : ℂ)) - iterD p q (f (φ n)) z) =
          fun n => ∫ s in (0 : ℝ)..t, iterD (p + 1) q (f (φ n)) (z + (s : ℂ)) := funext fun n => by
        have hftc_n := (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => iterD p q (f (φ n)) (z + (s : ℂ)))
          (fun s _ => by
            have := hasDerivAt_x (contDiff_iterD p q (hcd (φ n))) z s
            rwa [iterD_dx p q (hcd (φ n))] at this)
          (((cont_of_sm (contDiff_iterD (p + 1) q (hcd (φ n)))).comp (by fun_prop)).intervalIntegrable 0 t)).symm
        simpa only [Complex.ofReal_zero, add_zero, Function.comp_apply] using hftc_n
      rw [heq] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
    have hd := intervalIntegral.integral_hasDerivAt_right
      (a := (0 : ℝ)) (b := (0 : ℝ))
      (f := fun s : ℝ => G (p + 1) q (z + (s : ℂ)))
      (((hG_cont (p + 1) q).comp (by fun_prop)).intervalIntegrable 0 0)
      (((hG_cont (p + 1) q).comp (by fun_prop)).stronglyMeasurableAtFilter volume (𝓝 0))
      ((hG_cont (p + 1) q).comp (by fun_prop)).continuousAt
    simpa only [Complex.ofReal_zero, add_zero] using
      (hd.add_const (G p q z)).congr_of_eventuallyEq (Eventually.of_forall fun t => by linarith [hftc t])
  have hG_hasDy : ∀ (p q : ℕ) (z : ℂ),
      HasDerivAt (fun t : ℝ => G p q (z + Complex.I * (t : ℂ))) (G p (q + 1) z) 0 := fun p q z => by
    have hftc : ∀ t : ℝ, G p q (z + Complex.I * (t : ℂ)) - G p q z =
        ∫ s in (0 : ℝ)..t, G p (q + 1) (z + Complex.I * (s : ℂ)) := fun t => by
      set R := ‖z‖ + |t| + 1
      have hR : 0 < R := by dsimp [R]; positivity
      have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) t, z + Complex.I * (s : ℂ) ∈ Metric.closedBall (0 : ℂ) R := fun s hs => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have habs : |s| ≤ |t| := by
          rcases le_or_gt 0 t with ht | ht
          · rw [Set.uIcc_of_le ht] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg ht]; exact hs.2
          · rw [Set.uIcc_of_ge ht.le] at hs; rw [abs_of_nonpos hs.2, abs_of_neg ht]; linarith [hs.1]
        have : ‖z + Complex.I * (s : ℂ)‖ ≤ ‖z‖ + |s| := by
          simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using
            norm_add_le z (Complex.I * (s : ℂ))
        dsimp [R]; linarith
      have hlhs : Tendsto (fun n => iterD p q (f (φ n)) (z + Complex.I * (t : ℂ)) - iterD p q (f (φ n)) z)
          atTop (𝓝 (G p q (z + Complex.I * (t : ℂ)) - G p q z)) :=
        (hG p q (z + Complex.I * (t : ℂ))).sub (hG p q z)
      have hrhs : Tendsto (fun n => ∫ s in (0 : ℝ)..t, iterD p (q + 1) (f (φ n)) (z + Complex.I * (s : ℂ)))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, G p (q + 1) (z + Complex.I * (s : ℂ)))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := hG_unif p (q + 1) R hR (ε / (|t| + 1)) (by positivity)
        refine ⟨N, fun n hn => ?_⟩
        have hi1 : IntervalIntegrable (fun s : ℝ => iterD p (q + 1) (f (φ n)) (z + Complex.I * (s : ℂ))) volume 0 t :=
          ((cont_of_sm (contDiff_iterD p (q + 1) (hcd (φ n)))).comp (by fun_prop)).intervalIntegrable 0 t
        have hi2 : IntervalIntegrable (fun s : ℝ => G p (q + 1) (z + Complex.I * (s : ℂ))) volume 0 t :=
          ((hG_cont p (q + 1)).comp (by fun_prop)).intervalIntegrable 0 t
        rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
        have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (f := fun s : ℝ => iterD p (q + 1) (f (φ n)) (z + Complex.I * (s : ℂ)) - G p (q + 1) (z + Complex.I * (s : ℂ)))
          (C := ε / (|t| + 1)) (fun s hs => by
            rw [Real.norm_eq_abs]
            exact hN n hn (z + Complex.I * (s : ℂ)) (hseg s (Set.uIoc_subset_uIcc hs)))
        rw [Real.norm_eq_abs, sub_zero] at hbd_int
        have hlt : ε / (|t| + 1) * |t| < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      have heq : (fun n => iterD p q (f (φ n)) (z + Complex.I * (t : ℂ)) - iterD p q (f (φ n)) z) =
          fun n => ∫ s in (0 : ℝ)..t, iterD p (q + 1) (f (φ n)) (z + Complex.I * (s : ℂ)) := funext fun n => by
        have hftc_n := (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => iterD p q (f (φ n)) (z + Complex.I * (s : ℂ)))
          (fun s _ => by
            have := hasDerivAt_y (contDiff_iterD p q (hcd (φ n))) z s
            rwa [iterD_dy_comm p q (hcd (φ n))] at this)
          (((cont_of_sm (contDiff_iterD p (q + 1) (hcd (φ n)))).comp (by fun_prop)).intervalIntegrable 0 t)).symm
        simpa only [Complex.ofReal_zero, mul_zero, add_zero, Function.comp_apply] using hftc_n
      rw [heq] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
    have hd := intervalIntegral.integral_hasDerivAt_right
      (a := (0 : ℝ)) (b := (0 : ℝ))
      (f := fun s : ℝ => G p (q + 1) (z + Complex.I * (s : ℂ)))
      (((hG_cont p (q + 1)).comp (by fun_prop)).intervalIntegrable 0 0)
      (((hG_cont p (q + 1)).comp (by fun_prop)).stronglyMeasurableAtFilter volume (𝓝 0))
      ((hG_cont p (q + 1)).comp (by fun_prop)).continuousAt
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
      (hd.add_const (G p q z)).congr_of_eventuallyEq (Eventually.of_forall fun t => by linarith [hftc t])
  -- Prove `HasFDerivAt` for every `G p q` from continuous coordinate derivatives!
  have hG_fderiv := mv1_fderiv_of_coord hG_cont hG_hasDx hG_hasDy
  -- By induction on `k`, every `G p q` is `ContDiff ℝ k`!
  have hG_cd_k : ∀ (k : ℕ) (p q : ℕ), ContDiff ℝ (k : WithTop ℕ∞) (G p q) := fun k => by
    induction k with
    | zero => intro p q; exact contDiff_zero.mpr (hG_cont p q)
    | succ k ih =>
      intro p q
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
      rw [contDiff_succ_iff_fderiv]
      refine ⟨fun z => (hG_fderiv p q z).differentiableAt, by simp, ?_⟩
      have hf_eq : fderiv ℝ (G p q) =
          fun z => G (p + 1) q z • Complex.reCLM + G p (q + 1) z • Complex.imCLM :=
        funext fun z => (hG_fderiv p q z).fderiv
      rw [hf_eq]
      exact ((ih (p + 1) q).smul contDiff_const).add ((ih p (q + 1)).smul contDiff_const)
  have hG_sm : ∀ p q : ℕ, ContDiff ℝ sm (G p q) := fun p q =>
    contDiff_infty.mpr fun k => by
      simpa using hG_cd_k k p q
  have hG_iter : ∀ p q : ℕ, iterD p q (G 0 0) = G p q := fun p => by
    induction p with
    | zero =>
      intro q; induction q with
      | zero => rfl
      | succ q ih =>
        funext z
        change dy (iterD 0 q (G 0 0)) z = G 0 (q + 1) z
        rw [ih]; exact (hG_hasDy 0 q z).deriv
    | succ p ih =>
      intro q; funext z
      change dx (iterD p q (G 0 0)) z = G (p + 1) q z
      rw [ih q]; exact (hG_hasDx p q z).deriv
  refine ⟨φ, G 0 0, hφ_mono, hG_sm 0 0, fun p q R hR ε hε => ?_⟩
  rw [hG_iter p q]
  exact hG_unif p q R hR ε hε

end GeoMV1
