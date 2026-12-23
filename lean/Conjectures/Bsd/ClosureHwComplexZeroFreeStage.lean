import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsComplexAnalysisBorelCaratheodory
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsComplexAnalysisJensen

/- Reuses verified community modules by @lfalive, commit
   63694cc026ee238db56b4cfa543456bc7f453380, CI job_76a2ce82200826692c692933:
   ANTAnalyticToolsComplexAnalysisBorelCaratheodory (Landau) and Jensen.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/63694cc026ee238db56b4cfa543456bc7f453380 -/
noncomputable section
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis MeromorphicOn
open scoped BigOperators

private theorem divisorTermNonneg (n : ℤ) (hn : 0 ≤ n) {z ρ : ℂ} (h : ρ.re ≤ z.re) :
    0 ≤ ((n : ℂ) / (z-ρ)).re := by
  rw [div_eq_mul_inv,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,
    Complex.inv_re,Complex.sub_re]
  exact mul_nonneg (by exact_mod_cast hn)
    (div_nonneg (sub_nonneg.mpr h) (Complex.normSq_nonneg _))

private theorem divisorTermLower (n : ℤ) (hn : 1 ≤ n) {z ρ : ℂ} (he : ρ.im = z.im)
    (h : ρ.re ≤ z.re) : (z.re-ρ.re)⁻¹ ≤ ((n : ℂ)/(z-ρ)).re := by
  have eq : z-ρ = ((z.re-ρ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [he]
  rw [eq,div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.intCast_re,
    Complex.intCast_im,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
  exact le_mul_of_one_le_left (inv_nonneg.mpr (sub_nonneg.mpr h)) (by exact_mod_cast hn)

private theorem localBounds (f : ℂ → ℂ) (c : ℂ) (R M : ℝ)
    (hR : 0 < R) (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hc : f c ≠ 0) (hb : ∀ w ∈ Metric.sphere c R, ‖f w‖ ≤ M * ‖f c‖) :
    let D := MeromorphicOn.divisor f (Metric.closedBall c (R/2));
    (∑ᶠ ρ : ℂ, (D ρ : ℝ)) ≤ Real.log M / Real.log 2 ∧
    (∀ z : ℂ, ‖z-c‖ ≤ R/4 → f z ≠ 0 →
      ‖logDeriv f z - ∑ᶠ ρ : ℂ, (D ρ : ℂ)/(z-ρ)‖ ≤ 48/R * Real.log M) ∧
    (∀ z : ℂ, ‖z-c‖ ≤ R/4 → f z ≠ 0 →
      (∀ ρ ∈ Metric.closedBall c (R/2), f ρ = 0 → ρ.re ≤ z.re) →
      -(logDeriv f z).re ≤ 48/R * Real.log M ∧
      ∀ ρ ∈ Metric.closedBall c (R/2), f ρ = 0 → ρ.im = z.im →
        -(logDeriv f z).re + (z.re-ρ.re)⁻¹ ≤ 48/R * Real.log M) := by
  classical
  intro D
  have hfsmall := hf.mono (Metric.closedBall_subset_closedBall (by linarith : R/2 ≤ R))
  have hfc : 0 < ‖f c‖ := norm_pos_iff.mpr hc
  have hm0 : 0 < M := zero_lt_one.trans_le hM
  have hb' (w) (hw : w ∈ Metric.sphere c R) : ‖f w / f c‖ ≤ M := by
    rw [norm_div]
    exact (div_le_iff₀ hfc).mpr (hb w hw)
  have count := zeroCount_half_le hR (mul_pos hm0 hfc) hf hc hb
  rw [zeroCount_coe_real hfsmall, Real.log_mul hm0.ne' hfc.ne',add_sub_cancel_right] at count
  have err (z) (hz : ‖z-c‖ ≤ R/4) (hn : f z ≠ 0) :
      ‖logDeriv f z - ∑ᶠ ρ : ℂ, (D ρ : ℂ)/(z-ρ)‖ ≤ 48/R * Real.log M := by
    have h := landau_logDeriv_le hR hf hc hb' (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz) hn
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) hR.le) (Real.log_nonneg hM))
  refine ⟨count,err,?_⟩
  intro z hz hn hleft
  let S := (D.finiteSupport (isCompact_closedBall c (R/2))).toFinset
  have hsupp : D.support = zeroSet f c (R/2) :=
    divisor_support_eq_zeroSet (by linarith) hfsmall hc
  have hs (ρ) (hρ : ρ ∈ S) : ρ ∈ Metric.closedBall c (R/2) ∧ f ρ = 0 := by
    have h : ρ ∈ D.support := (Set.Finite.mem_toFinset _).mp hρ
    rwa [hsupp] at h
  have hnD (ρ) : 0 ≤ D ρ := AnalyticOnNhd.divisor_nonneg hfsmall ρ
  have hsum : (∑ᶠ ρ : ℂ, (D ρ : ℂ)/(z-ρ)) = ∑ ρ ∈ S, (D ρ : ℂ)/(z-ρ) := by
    apply finsum_eq_sum_of_support_subset
    intro ρ hρ
    change ρ ∈ S
    apply (Set.Finite.mem_toFinset _).mpr
    change D ρ ≠ 0
    intro h0
    exact hρ (by simp [h0])
  have hre (ρ) (hρ : ρ ∈ S) : 0 ≤ ((D ρ : ℂ)/(z-ρ)).re :=
    divisorTermNonneg _ (hnD _) (hleft _ (hs _ hρ).1 (hs _ hρ).2)
  have herr := err z hz hn
  rw [hsum] at herr
  have hneg := Complex.re_le_norm (-(logDeriv f z - ∑ ρ ∈ S, (D ρ : ℂ)/(z-ρ)))
  rw [norm_neg,Complex.neg_re,Complex.sub_re,Complex.re_sum] at hneg
  have hbound := hneg.trans herr
  refine ⟨?_,?_⟩
  · have h0 := Finset.sum_nonneg hre
    linarith
  · intro ρ hρ hzero him
    have hmem : ρ ∈ S := (Set.Finite.mem_toFinset _).mpr (by rw [hsupp]; exact ⟨hρ,hzero⟩)
    have hpos : 1 ≤ D ρ := by
      have hne : D ρ ≠ 0 := (Set.Finite.mem_toFinset _).mp hmem
      have := hnD ρ
      omega
    have hlower := divisorTermLower _ hpos him (hleft _ hρ hzero)
    have hsingle := Finset.single_le_sum hre hmem
    linarith

private abbrev zz (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ)*Complex.I
private abbrev tsize (t : ℝ) : ℝ := 3 + |t|
private abbrev logT (t : ℝ) : ℝ := Real.log (tsize t)
private abbrev lfun (W : ℂ → ℂ) (s : ℂ) : ℝ := ((s-1)⁻¹).re - (logDeriv W s).re
private abbrev divAt (W : ℂ → ℂ) (t : ℝ) :=
  MeromorphicOn.divisor W (Metric.closedBall (zz (9/8) t) (3/8))

@[simp] private theorem zzre (σ t : ℝ) : (zz σ t).re = σ := by simp [zz,Complex.mul_re]
@[simp] private theorem zzim (σ t : ℝ) : (zz σ t).im = t := by simp [zz,Complex.mul_im]
private theorem zzself (s : ℂ) : zz s.re s.im = s := by apply Complex.ext <;> simp
private theorem zzdist (σ a t : ℝ) : ‖zz σ t - zz a t‖ = |σ-a| := by
  have h : zz σ t - zz a t = ((σ-a : ℝ):ℂ) := by apply Complex.ext <;> simp
  rw [h,Complex.norm_real,Real.norm_eq_abs]
private theorem zznorm (σ t : ℝ) : ‖zz σ t‖ ≤ |σ|+|t| := by
  calc
    _ ≤ ‖(σ:ℂ)‖ + ‖(t:ℂ)*Complex.I‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
private theorem tsize_ge (t : ℝ) : 3 ≤ tsize t := by change 3 ≤ 3+|t|; linarith [abs_nonneg t]
private theorem tsize_pos (t : ℝ) : 0 < tsize t := by linarith [tsize_ge t]
private theorem logT_ge (t : ℝ) : Real.log 3 ≤ logT t :=
  Real.log_le_log (by norm_num) (tsize_ge t)
private theorem logT_pos (t : ℝ) : 0 < logT t :=
  (Real.log_pos (by norm_num : (1:ℝ)<3)).trans_le (logT_ge t)
private theorem logT_double (t : ℝ) : logT (2*t) ≤ 2*logT t := by
  have h : tsize (2*t) ≤ tsize t ^ 2 := by
    simp only [tsize,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    nlinarith [abs_nonneg t,sq_nonneg (|t|)]
  exact (Real.log_le_log (tsize_pos _) h).trans_eq (by rw [Real.log_pow]; norm_num)
private theorem logT_near {t q : ℝ} (h : |q-t| ≤ 3/8) : logT q ≤ 2*logT t := by
  have he : |q| ≤ |t|+3/8 := calc
    |q| = |(q-t)+t| := by rw [sub_add_cancel]
    _ ≤ |q-t|+|t| := abs_add_le .. 
    _ ≤ _ := by linarith
  have ht : tsize q ≤ tsize t ^ 2 := by
    simp only [tsize]
    nlinarith [abs_nonneg t,sq_nonneg (|t|)]
  exact (Real.log_le_log (tsize_pos _) ht).trans_eq (by rw [Real.log_pow]; norm_num)
private theorem pole0 (σ : ℝ) : ((zz σ 0 - 1)⁻¹).re = (σ-1)⁻¹ := by
  have h : zz σ 0 - 1 = ((σ-1 : ℝ):ℂ) := by
    apply Complex.ext <;> simp
  rw [h,←Complex.ofReal_inv,Complex.ofReal_re]
private theorem poleBound {τ σ t : ℝ} (hτ : 0 < τ) (ht : τ ≤ |t|) :
    ((zz σ t - 1)⁻¹).re ≤ τ⁻¹ := by
  have h : |t| ≤ ‖zz σ t - 1‖ := by simpa using Complex.abs_im_le_norm (zz σ t - 1)
  have hp : 0 < ‖zz σ t - 1‖ := hτ.trans_le (ht.trans h)
  calc
    _ ≤ ‖(zz σ t - 1)⁻¹‖ := Complex.re_le_norm _
    _ = _ := norm_inv _
    _ ≤ _ := (inv_le_inv₀ hp hτ).mpr (ht.trans h)

private theorem uniformLocal (W : ℂ → ℂ) (hW : Differentiable ℂ W)
    (hn : ∀ s : ℂ, 1 < s.re → W s ≠ 0)
    (hg : ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ s : ℂ, -2 ≤ s.re →
      s.re ≤ 2 → ‖W s‖ ≤ B * (1+‖s‖)^N)
    (hc : ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, b ≤ ‖W (zz (9/8) t)‖) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
       ((∑ᶠ ρ : ℂ, (divAt W t ρ : ℝ)) ≤ A * logT t) ∧
       (∀ s : ℂ, ‖s-zz (9/8) t‖ ≤ 3/16 → W s ≠ 0 →
         ‖logDeriv W s - ∑ᶠ ρ : ℂ, (divAt W t ρ : ℂ)/(s-ρ)‖ ≤ A*logT t) ∧
       (∀ σ : ℝ, 1 < σ → σ ≤ 5/4 →
         -(logDeriv W (zz σ t)).re ≤ A*logT t ∧
         ∀ β : ℝ, ‖zz β t - zz (9/8) t‖ ≤ 3/8 → W (zz β t) = 0 →
           -(logDeriv W (zz σ t)).re + (σ-β)⁻¹ ≤ A*logT t) := by
  obtain ⟨B,hB,N,hN⟩ := hg
  obtain ⟨b,hb,hb'⟩ := hc
  let M₀ := max 1 (B/b)
  let C := 1 + Real.log M₀ / Real.log 3 + (N:ℝ)
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  have hM₀p : 0 < M₀ := zero_lt_one.trans_le hM₀
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by
    dsimp [C]
    have := div_nonneg (Real.log_nonneg hM₀) hlog3.le
    positivity
  let A : ℝ := max (C/Real.log 2) (64*C) + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hA₁ : C/Real.log 2 ≤ A := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hA₂ : 64*C ≤ A := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨A,hA,fun t => ?_⟩
  let M := M₀ * tsize t ^ N
  have ht1 : 1 ≤ tsize t := (by norm_num : (1:ℝ)≤3).trans (tsize_ge t)
  have hM : 1 ≤ M := by
    exact one_le_mul_of_one_le_of_one_le hM₀ (one_le_pow₀ ht1)
  have hLM : Real.log M ≤ C*logT t := by
    have aux : Real.log M₀ ≤ (Real.log M₀ / Real.log 3)*logT t := calc
      _ = (Real.log M₀ / Real.log 3)*Real.log 3 := by field_simp [hlog3.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (logT_ge t) (div_nonneg (Real.log_nonneg hM₀) hlog3.le)
    rw [show M = M₀ * tsize t^N from rfl,Real.log_mul hM₀p.ne' (pow_ne_zero _ (tsize_pos t).ne'),
      Real.log_pow]
    change _ ≤ C*logT t
    dsimp [C]
    nlinarith [aux,logT_pos t]
  have hcount : Real.log M / Real.log 2 ≤ A*logT t := calc
    _ ≤ (C*logT t)/Real.log 2 := div_le_div_of_nonneg_right hLM hlog2.le
    _ = (C/Real.log 2)*logT t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hA₁ (logT_pos t).le
  have herr : 48 / (3/4:ℝ) * Real.log M ≤ A*logT t := by
    calc
      _ = 64*Real.log M := by ring
      _ ≤ 64*(C*logT t) := mul_le_mul_of_nonneg_left hLM (by norm_num)
      _ = (64*C)*logT t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA₂ (logT_pos t).le
  have han : AnalyticOnNhd ℂ W (Metric.closedBall (zz (9/8) t) (3/4)) :=
    (hW.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hcz : W (zz (9/8) t) ≠ 0 := norm_pos_iff.mp (hb.trans_le (hb' t))
  have hbound (s) (hs : s ∈ Metric.sphere (zz (9/8) t) (3/4)) :
      ‖W s‖ ≤ M*‖W (zz (9/8) t)‖ := by
    have hd : ‖s-zz (9/8) t‖ ≤ 3/4 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using Metric.sphere_subset_closedBall hs
    have dre := (Complex.abs_re_le_norm (s-zz (9/8) t)).trans hd
    rw [Complex.sub_re,zzre] at dre
    have dre' := abs_le.mp dre
    have hlo : -2 ≤ s.re := by linarith [dre'.1]
    have hhi : s.re ≤ 2 := by linarith [dre'.2]
    have hnorm : 1+‖s‖ ≤ tsize t := by
      have hx : ‖s‖ ≤ ‖s-zz (9/8) t‖ + ‖zz (9/8) t‖ := by
        simpa [sub_add_cancel] using norm_add_le (s-zz (9/8) t) (zz (9/8) t)
      have hy := zznorm (9/8) t
      norm_num at hy
      dsimp [tsize]
      linarith
    have hBB : B ≤ M₀*b := (div_le_iff₀ hb).mp (le_max_right _ _)
    calc
      _ ≤ B*(1+‖s‖)^N := hN s hlo hhi
      _ ≤ B*tsize t^N := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hnorm _) hB.le
      _ ≤ (M₀*b)*tsize t^N := mul_le_mul_of_nonneg_right hBB (by positivity)
      _ = M*b := by dsimp [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb' t) (by positivity)
  obtain ⟨hcnt,herr',hreal⟩ := localBounds W (zz (9/8) t) (3/4) M (by norm_num) hM han hcz hbound
  rw [show (3:ℝ)/4/2 = 3/8 by norm_num] at hcnt herr' hreal
  rw [show (3:ℝ)/4/4 = 3/16 by norm_num, show (48:ℝ)/(3/4) = 64 by norm_num] at herr' hreal
  rw [show (48:ℝ)/(3/4) = 64 by norm_num] at herr
  refine ⟨hcnt.trans hcount,fun s hs hsn => ?_,fun σ hσ hσ' => ?_⟩
  · exact (herr' s hs hsn).trans herr
  · have hs : ‖zz σ t - zz (9/8) t‖ ≤ (3/16:ℝ) := by
      rw [zzdist,abs_le]
      constructor <;> linarith
    have hnz := hn (zz σ t) (by simpa using hσ)
    have hl (ρ : ℂ) (_ : ρ ∈ Metric.closedBall (zz (9/8) t) (3/8)) (hz : W ρ = 0) :
        ρ.re ≤ (zz σ t).re := by
      have hρ : ρ.re ≤ 1 := le_of_not_gt (fun hh => hn ρ hh hz)
      simpa using hρ.trans hσ.le
    obtain ⟨h₁,h₂⟩ := hreal (zz σ t) hs hnz hl
    refine ⟨h₁.trans herr,fun β hβ hzero => ?_⟩
    have hβ' : zz β t ∈ Metric.closedBall (zz (9/8) t) (3/8) := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hβ
    have h := h₂ (zz β t) hβ' hzero (by simp)
    simpa only [zzre] using h.trans herr

private theorem zeroStrip (W : ℂ → ℂ) (hW : Differentiable ℂ W) (hW1 : W 1 ≠ 0)
    (hn : ∀ s : ℂ, 1<s.re → W s ≠ 0) (A : ℝ) (hA : 0 < A)
    (hreal : ∀ t σ : ℝ, 1 < σ → σ ≤ 5/4 →
       -(logDeriv W (zz σ t)).re ≤ A*logT t ∧
       ∀ β : ℝ, ‖zz β t - zz (9/8) t‖ ≤ 3/8 → W (zz β t) = 0 →
         -(logDeriv W (zz σ t)).re + (σ-β)⁻¹ ≤ A*logT t)
    (h341 : ∀ σ t : ℝ, 1 < σ →
       0 ≤ 3 * lfun W (zz σ 0) + 4 * lfun W (zz σ t) + lfun W (zz σ (2*t))) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/16 ∧ η / Real.log 3 ≤ 1/16 ∧
      ∀ s : ℂ, 1 - η / logT s.im ≤ s.re → W s ≠ 0 := by
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff.mp
    (hW.continuous.continuousAt.eventually_ne hW1)
  let τ := r/2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let K := 9*A + 5/(τ*Real.log 3) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := min (Real.log 3/16) (1/(4*K))
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have hd1 : δ ≤ Real.log 3/16 := min_le_left _ _
  have hd2 : δ ≤ 1/(4*K) := min_le_right _ _
  let η := min (1/16:ℝ) (min (δ/8) (τ*Real.log 3/2))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1/16 := min_le_left _ _
  have hηd : η ≤ δ/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hηr : η ≤ τ*Real.log 3/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hηd' : η ≤ δ := hηd.trans (by linarith)
  have hηl : η/Real.log 3 ≤ 1/16 := (div_le_iff₀ hl3).mpr (by
    linarith [hηd'.trans hd1])
  refine ⟨η,hη,hη1,hηl,?_⟩
  have hzz (β t : ℝ) (hb : 1-η/logT t ≤ β) : W (zz β t) ≠ 0 := by
    intro hzero
    let l := logT t
    have hl : 0 < l := logT_pos _
    have hβ : β ≤ 1 := le_of_not_gt (fun h => hn (zz β t) (by simpa using h) hzero)
    have hdfrac : δ/l ≤ 1/16 := (div_le_iff₀ hl).mpr (by
      have h := logT_ge t
      linarith [hd1])
    have hηfrac : η/l ≤ 1/16 := (div_le_div_of_nonneg_right hηd' hl.le).trans hdfrac
    by_cases hsmall : |t| < τ
    · have hfrac : η/l ≤ τ/2 := (div_le_iff₀ hl).mpr (by
        have h := mul_le_mul_of_nonneg_left (logT_ge t) hτ.le
        linarith [hηr])
      have hx : |β-1| ≤ η/l := by
        rw [abs_of_nonpos (sub_nonpos.mpr hβ)]
        linarith
      have he : zz β t - 1 = zz (β-1) t := by apply Complex.ext <;> simp
      have hdist : dist (zz β t) 1 < r := by
        rw [dist_eq_norm,he]
        have h := zznorm (β-1) t
        dsimp [τ] at hfrac hsmall
        linarith
      exact hnear hdist hzero
    · have ht : τ ≤ |t| := le_of_not_gt hsmall
      let σ := 1+δ/l
      have hσ : 1 < σ := by dsimp [σ]; linarith [div_pos hd hl]
      have hσ' : σ ≤ 5/4 := by dsimp [σ]; linarith
      have hβnear : ‖zz β t - zz (9/8) t‖ ≤ 3/8 := by
        rw [zzdist,abs_le]
        constructor <;> linarith
      have h0 := (hreal 0 σ hσ hσ').1
      have h2 := (hreal (2*t) σ hσ hσ').1
      have ht' := (hreal t σ hσ hσ').2 β hβnear hzero
      have hLp0 : ((zz σ 0 - 1)⁻¹).re = l/δ := by
        rw [pole0,show σ-1 = δ/l by dsimp [σ]; ring,inv_div]
      have hpt := poleBound (σ := σ) hτ ht
      have ht2 : τ ≤ |2*t| := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith [abs_nonneg t]
      have hp2 := poleBound (σ := σ) hτ ht2
      have hlog0 : logT 0 ≤ l := by
        change Real.log (3+|(0:ℝ)|) ≤ l
        rw [abs_zero,add_zero]
        exact logT_ge t
      have h0A := mul_le_mul_of_nonneg_left hlog0 hA.le
      have h2A := mul_le_mul_of_nonneg_left (logT_double t) hA.le
      have hconst : 5*τ⁻¹ ≤ (5/(τ*Real.log 3))*l := calc
        _ = (5/(τ*Real.log 3))*Real.log 3 := by field_simp [hτ.ne',hl3.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (logT_ge t) (by positivity)
      have hKl : 9*A*l+5*τ⁻¹ ≤ K*l := by
        dsimp [K]
        nlinarith only [hconst,hl]
      have hσβ : 0 < σ-β := by linarith
      have hσβ' : σ-β ≤ (δ+η)/l := by dsimp [σ]; rw [add_div]; linarith
      have hi : l/(δ+η) ≤ (σ-β)⁻¹ := by
        have h := (inv_le_inv₀ (div_pos (add_pos hd hη) hl) hσβ).mpr hσβ'
        rwa [inv_div] at h
      have hc : (7/2:ℝ)/δ ≤ 4/(δ+η) :=
        (div_le_div_iff₀ hd (add_pos hd hη)).mpr (by linarith)
      have hi' : (7/2)*(l/δ) ≤ 4*(σ-β)⁻¹ := calc
        _ = ((7/2:ℝ)/δ)*l := by ring
        _ ≤ (4/(δ+η))*l := mul_le_mul_of_nonneg_right hc hl.le
        _ = 4*(l/(δ+η)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)
      have hKd : K ≤ (1/4:ℝ)/δ := (le_div_iff₀ hd).mpr (by
        have h := (le_div_iff₀ (by positivity : 0<4*K)).mp hd2
        nlinarith only [h])
      have hK' : K*l ≤ (l/δ)/4 := calc
        _ ≤ ((1/4:ℝ)/δ)*l := mul_le_mul_of_nonneg_right hKd hl.le
        _ = _ := by ring
      have hcomb := h341 σ t hσ
      dsimp only [lfun] at hcomb
      rw [hLp0] at hcomb
      have hh : 0 ≤ 3*(l/δ)-4*(σ-β)⁻¹+K*l := by
        have h2A' : A*logT (2*t) ≤ 2*(A*l) := by simpa [l,mul_assoc,mul_left_comm,mul_comm] using h2A
        linarith only [hcomb,h0,ht',h2,hpt,hp2,h0A,h2A',hKl]
      linarith only [hh,hi',hK',div_pos hl hd]
  intro s hs
  simpa only [zzself] using hzz s.re s.im hs

private theorem derivativeStrip (W : ℂ → ℂ) (hW : Differentiable ℂ W)
    (hn : ∀ s : ℂ, 1<s.re → W s ≠ 0)
    (A : ℝ) (hA : 0 < A)
    (hcount : ∀ t : ℝ, (∑ᶠ ρ : ℂ, (divAt W t ρ : ℝ)) ≤ A*logT t)
    (herr : ∀ (t : ℝ) (s : ℂ), ‖s-zz (9/8) t‖ ≤ 3/16 → W s ≠ 0 →
      ‖logDeriv W s - ∑ᶠ ρ : ℂ, (divAt W t ρ : ℂ)/(s-ρ)‖ ≤ A*logT t)
    (η : ℝ) (hη : 0 < η) (hηl : η / Real.log 3 ≤ 1/16)
    (hzero : ∀ s : ℂ, 1-η/logT s.im ≤ s.re → W s ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 1-η/(4*logT s.im) ≤ s.re →
      s.re ≤ 5/4 → ‖logDeriv W s‖ ≤ B*(logT s.im)^2 := by
  classical
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let B := A/Real.log 3 + 4*A/η
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,fun s hlo hhi => ?_⟩
  let c := zz (9/8) s.im
  let l := logT s.im
  let δ := η/(4*l)
  have hl : 0 < l := logT_pos _
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ ≤ 1/64 := by
    have h := (div_le_div_of_nonneg_left hη.le hl3 (logT_ge s.im)).trans hηl
    change η/l ≤ 1/16 at h
    have e : δ = (η/l)/4 := by dsimp [δ]; ring
    rw [e]
    linarith
  have hdist : ‖s-c‖ ≤ 3/16 := by
    have e : ‖s-c‖ = |s.re-(9/8:ℝ)| := calc
      _ = ‖zz s.re s.im - zz (9/8) s.im‖ := by rw [zzself]
      _ = _ := zzdist ..
    rw [e,abs_le]
    change 1-δ ≤ s.re at hlo
    constructor <;> linarith
  have hsn : W s ≠ 0 := by
    apply hzero
    have h := div_le_div_of_nonneg_left hη.le hl (by linarith : l ≤ 4*l)
    linarith
  have hf : AnalyticOnNhd ℂ W (Metric.closedBall c (3/8)) :=
    (hW.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hcn : W c ≠ 0 := hn c (by simp [c]; norm_num)
  let D := divAt W s.im
  let F := (D.finiteSupport (isCompact_closedBall c (3/8))).toFinset
  have hSupp : D.support = zeroSet W c (3/8) :=
    divisor_support_eq_zeroSet (by norm_num) hf hcn
  have hD (ρ : ℂ) : 0 ≤ D ρ := AnalyticOnNhd.divisor_nonneg hf ρ
  have hsep (ρ : ℂ) (hρ : ρ ∈ F) : δ ≤ ‖s-ρ‖ := by
    have hh : ρ ∈ D.support := (Set.Finite.mem_toFinset _).mp hρ
    rw [hSupp] at hh
    obtain ⟨hb,hz⟩ := hh
    rw [Metric.mem_closedBall,dist_eq_norm] at hb
    have hnear : |ρ.im-s.im| ≤ 3/8 := by
      have e := (Complex.abs_im_le_norm (ρ-c)).trans hb
      simpa [c] using e
    have hlog := logT_near hnear
    have hρre : ρ.re < 1-η/logT ρ.im := lt_of_not_ge (fun h => hzero ρ h hz)
    have hfr : η/(2*l) ≤ η/logT ρ.im :=
      div_le_div_of_nonneg_left hη.le (logT_pos _) hlog
    have he : η/(2*l) = 2*δ := by dsimp [δ]; ring
    rw [he] at hfr
    have hδr : δ ≤ s.re-ρ.re := by change 1-δ ≤ s.re at hlo; linarith
    exact hδr.trans (by simpa only [Complex.sub_re] using Complex.re_le_norm (s-ρ))
  have hs1 : (∑ᶠ ρ : ℂ, (D ρ : ℂ)/(s-ρ)) = ∑ ρ ∈ F, (D ρ : ℂ)/(s-ρ) := by
    apply finsum_eq_sum_of_support_subset
    intro ρ hρ
    change ρ ∈ F
    apply (Set.Finite.mem_toFinset _).mpr
    change D ρ ≠ 0
    intro h0
    exact hρ (by simp [h0])
  have hs2 : (∑ᶠ ρ : ℂ, (D ρ : ℝ)) = ∑ ρ ∈ F, (D ρ : ℝ) := by
    apply finsum_eq_sum_of_support_subset
    intro ρ hρ
    change ρ ∈ F
    apply (Set.Finite.mem_toFinset _).mpr
    change D ρ ≠ 0
    intro h0
    exact hρ (by simp [h0])
  have hsb : ‖∑ᶠ ρ : ℂ, (D ρ : ℂ)/(s-ρ)‖ ≤
      (∑ᶠ ρ : ℂ, (D ρ : ℝ))*δ⁻¹ := by
    rw [hs1,hs2,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
    rw [norm_div,Complex.norm_intCast,abs_of_nonneg (by exact_mod_cast hD ρ),
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (hd.trans_le (hsep ρ hρ)) hd).mpr (hsep ρ hρ))
      (by exact_mod_cast hD ρ)
  let S := ∑ᶠ ρ : ℂ, (D ρ : ℂ)/(s-ρ)
  have hsup : ‖S‖ ≤ A*l*δ⁻¹ := hsb.trans
    (mul_le_mul_of_nonneg_right (hcount s.im) (inv_nonneg.mpr hd.le))
  have hh := herr s.im s hdist hsn
  have hTri : ‖logDeriv W s‖ ≤ ‖logDeriv W s-S‖ + ‖S‖ := by
    simpa [sub_add_cancel] using norm_add_le (logDeriv W s-S) S
  have hL : A*l ≤ (A/Real.log 3)*l^2 := calc
    _ = (A/Real.log 3)*(Real.log 3*l) := by field_simp [hl3.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa [pow_two] using mul_le_mul_of_nonneg_right (logT_ge s.im) hl.le)
      (div_nonneg hA.le hl3.le)
  have he : δ⁻¹ = 4*l/η := by dsimp [δ]; rw [inv_div]
  calc
    _ ≤ A*l + A*l*δ⁻¹ := hTri.trans (add_le_add hh hsup)
    _ ≤ (A/Real.log 3)*l^2 + A*l*δ⁻¹ := add_le_add hL le_rfl
    _ = B*l^2 := by rw [he]; dsimp [B]; ring

theorem Conjectures.Bsd.ClosureHwComplexZeroFreeStage : (∀ θ : ℝ,
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ)^2 ∧
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)) ∧
  (∀ (f : ℂ → ℂ) (c : ℂ) (R M : ℝ),
    0 < R → 1 ≤ M → AnalyticOnNhd ℂ f (Metric.closedBall c R) →
    f c ≠ 0 →
    (∀ w ∈ Metric.sphere c R, ‖f w‖ ≤ M * ‖f c‖) →
    let D := MeromorphicOn.divisor f (Metric.closedBall c (R / 2));
    (∑ᶠ ρ : ℂ, (D ρ : ℝ)) ≤ Real.log M / Real.log 2 ∧
    (∀ z : ℂ, ‖z-c‖ ≤ R / 4 → f z ≠ 0 →
      ‖logDeriv f z - ∑ᶠ ρ : ℂ, (D ρ : ℂ) / (z-ρ)‖ ≤
        48 / R * Real.log M) ∧
    (∀ z : ℂ, ‖z-c‖ ≤ R / 4 → f z ≠ 0 →
      (∀ ρ ∈ Metric.closedBall c (R / 2), f ρ = 0 → ρ.re ≤ z.re) →
      -(logDeriv f z).re ≤ 48 / R * Real.log M ∧
      (∀ ρ ∈ Metric.closedBall c (R / 2), f ρ = 0 → ρ.im = z.im →
        -(logDeriv f z).re + (z.re-ρ.re)⁻¹ ≤ 48 / R * Real.log M))) ∧
  (∀ W : ℂ → ℂ,
    Differentiable ℂ W → W 1 ≠ 0 →
    (∀ s : ℂ, 1 < s.re → W s ≠ 0) →
    (∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ s : ℂ, -2 ≤ s.re →
      s.re ≤ 2 → ‖W s‖ ≤ B * (1+‖s‖)^N) →
    let z : ℝ → ℝ → ℂ := fun σ t => (σ : ℂ) + (t : ℂ) * Complex.I;
    let T : ℝ → ℝ := fun t => 3 + |t|;
    let L : ℂ → ℝ := fun s => ((s-1)⁻¹).re - (logDeriv W s).re;
    (∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, b ≤ ‖W (z (9/8) t)‖) →
    (∀ σ t : ℝ, 1 < σ →
      0 ≤ 3 * L (z σ 0) + 4 * L (z σ t) + L (z σ (2*t))) →
    (∀ t : ℝ, W (z 1 t) ≠ 0) ∧
    (∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      let D := MeromorphicOn.divisor W (Metric.closedBall (z (9/8) t) (3/8));
      (∑ᶠ ρ : ℂ, (D ρ : ℝ)) ≤ A * Real.log (T t) ∧
      ∀ s : ℂ, ‖s-z (9/8) t‖ ≤ 3/16 → W s ≠ 0 →
        ‖logDeriv W s - ∑ᶠ ρ : ℂ, (D ρ : ℂ) / (s-ρ)‖ ≤
          A * Real.log (T t)) ∧
    (∃ η A : ℝ, 0 < η ∧ η ≤ 1/16 ∧ 0 < A ∧
      (∀ s : ℂ, 1 - η / Real.log (T s.im) ≤ s.re → W s ≠ 0) ∧
      ∀ s : ℂ, 1 - η / (4 * Real.log (T s.im)) ≤ s.re →
        s.re ≤ 5/4 → ‖logDeriv W s‖ ≤ A * (Real.log (T s.im))^2)) := by
  refine ⟨?_,localBounds,?_⟩
  · intro θ
    rw [Real.cos_two_mul]
    constructor <;> nlinarith [sq_nonneg (1+Real.cos θ)]
  · intro W hW hW1 hn hg z T L hc h341
    obtain ⟨A,hA,H⟩ := uniformLocal W hW hn hg hc
    obtain ⟨η,hη,hη1,hηl,hzero⟩ := zeroStrip W hW hW1 hn A hA
      (fun t σ hs hs' => (H t).2.2 σ hs hs') h341
    obtain ⟨B,hB,hder⟩ := derivativeStrip W hW hn A hA
      (fun t => (H t).1) (fun t => (H t).2.1) η hη hηl hzero
    refine ⟨?_,⟨A,hA,fun t => ⟨(H t).1,(H t).2.1⟩⟩,
      ⟨η,B,hη,hη1,hB,hzero,hder⟩⟩
    intro t
    apply hzero
    change 1-η/logT (zz 1 t).im ≤ (zz 1 t).re
    rw [zzre,zzim]
    linarith [div_nonneg hη.le (logT_pos t).le]
