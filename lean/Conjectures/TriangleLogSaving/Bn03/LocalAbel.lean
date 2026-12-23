import Conjectures.TriangleLogSaving.Bn03.Prelude

/-!
# Growth of the regularized Dirichlet series, uniformly over the counting law

Adapted from zzgtzsgm's Bi02.Growth in goldbach-proofs (407c43093832a8a1d052ca35fd3a8e9657fd5125,
Apache-2.0), based on P052V2 by carl-joseph-lee.  We majorize all nonconstant
Dirichlet coefficients at once to select a single right-hand line before any
choice of generating set.  The polynomial growth constant is likewise uniform.
-/

noncomputable section
namespace WindowBN
open VariationBI MeasureTheory Filter Topology Set Metric Asymptotics
open scoped Classical

private def partialCount (f : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
private def errorKernel (A : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  ((A x - x : ℝ) : ℂ) * (x : ℂ)^(-s-1)
private def regular (A : ℝ → ℝ) (s : ℂ) : ℂ :=
  s + s * (s-1) * (∫ x in Ici (1:ℝ), errorKernel A s x)
private def major (θ C : ℝ) (A : ℝ → ℝ) := ∀ x : ℝ, 1 ≤ x → |A x-x| ≤ C*x^θ
private def field (θ : ℝ) := {s : ℂ | θ < s.re}

private theorem sumO {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
  refine isBigO_iff.mpr ⟨C+1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p := (abs_le.mp (h n hn')).2
  simp only [partialCount, Nat.floor_natCast] at p
  have hle := Real.rpow_le_rpow_of_exponent_le hn' hθ
  rw [Real.rpow_one] at hle
  rw [Real.rpow_one,Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hf i),
    Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- The fixed linear majorant for the tail of every one of our series. -/
private theorem line_lower (C : ℝ) (hC : 0 < C) :
    ∀ᶠ r : ℝ in atTop, ∀ f : ℕ → ℝ, f 1 = 1 → (∀ n, 0 ≤ f n) →
      (∀ n, 2 ≤ n → f n ≤ (1+C)*(n:ℝ)) →
      ∀ s : ℂ, s.re = r → 1 ≤ ‖(s-1) * LSeries (fun n => (f n : ℂ)) s‖ := by
  let v (n : ℕ) : ℝ := if n = 1 then 1 else (1+C)*(n:ℝ)
  let w (n : ℕ) : ℂ := (v n : ℂ)
  have hv (n : ℕ) : 0 ≤ v n := by unfold v; split <;> positivity
  have hbound (f : ℕ → ℝ) (h1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
      (h : ∀ n, 2 ≤ n → f n ≤ (1+C)*(n:ℝ)) (s : ℂ) (hs : 2 < s.re) :
      LSeriesSummable (fun n => (f n : ℂ)) s := by
    refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1+C,fun n hn => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (hf n), show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one]
    rcases eq_or_ne n 1 with rfl|h'
    · simp [h1,hC.le]
    · exact h _ (by omega)
  have hw (s : ℂ) (hs : 2 < s.re) : LSeriesSummable w s :=
    hbound v (by simp [v]) hv (fun n hn => by simp [v,show n ≠ 1 by omega]) s hs
  have ha := LSeries.tendsto_atTop (f := w)
    (lt_of_le_of_lt (hw 3 (by norm_num)).abscissaOfAbsConv_le (by simp))
  have hl := (Complex.continuous_re.tendsto _).comp ha
  have hlt : (w 1).re < 3/2 := by norm_num [w,v]
  filter_upwards [hl.eventually (gt_mem_nhds hlt), eventually_ge_atTop (3:ℝ)] with r hr h3
  intro f h1 hf h s sr
  let u (n : ℕ) : ℂ := (f n : ℂ)
  have hr' : LSeriesSummable w (r:ℂ) := hw _ (by simpa using show 2 < r by linarith)
  have hs' : LSeriesSummable u s := hbound f h1 hf h _ (by linarith)
  have tail (p : ℕ → ℂ) (z : ℂ) (hp : p 1 = 1) (hz : LSeriesSummable p z) :
      1 + (∑' n : ℕ, LSeries.term p z (n+2)) = LSeries p z := by
    have hs : Summable (LSeries.term p z) := hz
    simpa [Finset.sum_range_succ, LSeries, LSeries.term, hp] using hs.sum_add_tsum_nat_add 2
  have hsr : Summable (fun n : ℕ => LSeries.term w (r:ℂ) (n+2)) :=
    (summable_nat_add_iff 2).mpr hr'
  have hss : Summable (fun n : ℕ => LSeries.term u s (n+2)) :=
    (summable_nat_add_iff 2).mpr hs'
  have hn (n : ℕ) : ‖LSeries.term w (r:ℂ) (n+2)‖ = (LSeries.term w (r:ℂ) (n+2)).re := by
    rw [LSeries.norm_term_eq, Complex.ofReal_re]
    have hn : n + 2 ≠ 0 := by omega
    simp only [LSeries.term, hn, ↓reduceIte, w, Complex.norm_real, Real.norm_of_nonneg (hv _)]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_div,
      Complex.ofReal_re]
  have hdom (n : ℕ) : ‖LSeries.term u s (n+2)‖ ≤ ‖LSeries.term w (r:ℂ) (n+2)‖ := by
    rw [LSeries.norm_term_eq,LSeries.norm_term_eq,sr,Complex.ofReal_re]
    have hn : n + 2 ≠ 0 := by omega
    simp only [hn, ↓reduceIte, u,w,Complex.norm_real,Real.norm_of_nonneg (hf _),
      Real.norm_of_nonneg (hv _)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simpa only [v, ite_eq_right (show n+2 ≠ 1 by omega)] using h (n+2) (by omega)
  change (LSeries w (r:ℂ)).re < 3/2 at hr
  rw [← tail w _ (by simp [w,v]) hr', Complex.add_re, Complex.one_re, Complex.re_tsum hsr,
    ← funext hn] at hr
  have hu := (norm_tsum_le_tsum_norm hss.norm).trans (hss.norm.tsum_le_tsum hdom hsr.norm)
  have hw' : 1/2 ≤ ‖LSeries u s‖ := by
    rw [← tail u _ (by simp [u,h1]) hs']
    linarith [norm_sub_le (1 + (∑' n : ℕ, LSeries.term u s (n+2))) (∑' n : ℕ, LSeries.term u s (n+2)),
      show ‖1 + (∑' n : ℕ, LSeries.term u s (n+2)) - (∑' n : ℕ, LSeries.term u s (n+2))‖ = 1 by simp]
  have hu' : 2 ≤ ‖s - 1‖ := by
    have ht := Complex.re_le_norm (s-1)
    simp only [Complex.sub_re,Complex.one_re] at ht
    linarith
  rw [norm_mul]
  exact le_trans (by norm_num : (1:ℝ) ≤ 2*(1/2)) (mul_le_mul hu' hw' (by norm_num) (norm_nonneg _))

private theorem measurable_acc (f : ℕ → ℝ) : Measurable (partialCount f) :=
  (measurable_of_countable (f := fun n => ∑ k ∈ Finset.Icc 1 n, f k)).comp
    (measurable_id'.nat_floor : Measurable fun x : ℝ => ⌊x⌋₊)

private theorem err_bound {A : ℝ → ℝ} {C θ δ : ℝ}
    (hC : 0 < C) (h : major θ C A) (_hd : θ < δ) (s : ℂ) (hs : δ ≤ s.re) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioi 1), ‖errorKernel A s x‖ ≤ C*x^(θ + (-δ-1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx : 1 < x := hx
  have hx0 : 0 < x := by linarith
  rw [errorKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, Real.rpow_add hx0, ← mul_assoc]
  exact mul_le_mul (h x hx.le)
    (Real.rpow_le_rpow_of_exponent_le hx.le (by simp; linarith)) (by positivity) (by positivity)

private theorem growth {C θ δ : ℝ}
    (hC : 0 < C) (hd : θ < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ A : ℝ → ℝ, major θ C A → ∀ s : ℂ, δ ≤ s.re → ‖regular A s‖ ≤ M * (1 + ‖s‖)^2 := by
  let B : ℝ := ∫ x in Ioi (1:ℝ), C*x^(θ + (-δ - 1))
  have hB : IntegrableOn (fun x : ℝ => C*x^(θ + (-δ-1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
  refine ⟨1+|B|, by positivity, ?_⟩
  intro A h s hs
  have hle : ‖∫ x in Ioi (1:ℝ), errorKernel A s x‖ ≤ |B| :=
    (norm_integral_le_of_norm_le hB (err_bound hC h hd s hs)).trans (le_abs_self _)
  rw [regular, integral_Ici_eq_integral_Ioi]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h1 : ‖s-1‖ ≤ 1 + ‖s‖ := by simpa [add_comm] using norm_sub_le s 1
  have h2 : ‖s‖ * ‖s-1‖ ≤ (1+‖s‖)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
  nlinarith [mul_le_mul h2 hle (norm_nonneg _) (sq_nonneg (1+‖s‖)),norm_nonneg s]

private theorem reg_L {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) (s : ℂ) (hs : 1 < s.re) :
    regular (partialCount f) s = (s-1) * LSeries (fun n => (f n : ℂ)) s := by
  have hI : IntegrableOn (errorKernel (partialCount f) s) (Ioi 1) := by
    have hi : IntegrableOn (fun x : ℝ => C*x^(θ + (-s.re-1))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
    exact hi.mono' (by
      have hm := measurable_acc f
      unfold errorKernel
      fun_prop) (err_bound hC h (by linarith : θ < s.re) s le_rfl)
  have hz : (-s).re < -1 := by simp; linarith
  have hi : IntegrableOn (fun t : ℝ => (t:ℂ)^(-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hz (by norm_num)
  have he : ∀ᵐ x : ℝ ∂volume.restrict (Ioi (1:ℝ)),
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (f k : ℂ)) * (x:ℂ)^(-(s+1)) =
      errorKernel (partialCount f) s x + (x:ℂ)^(-s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 1 < x := hx
    have h0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
    have ht : (x:ℂ)^(-s) = (x:ℂ)^(-s-1)*(x:ℂ) := by
      simpa [Complex.cpow_one] using Complex.cpow_add (-s-1) 1 h0
    rw [ht, errorKernel, partialCount, Complex.ofReal_sub, Complex.ofReal_sum, neg_add, ← sub_eq_add_neg]
    ring
  rw [regular, integral_Ici_eq_integral_Ioi, LSeries_eq_mul_integral_of_nonneg f
    (by norm_num : (0:ℝ) ≤ 1) hs (sumO hC hθ h hf) hf, integral_congr_ae he,
    integral_add hI hi, integral_Ioi_cpow_of_lt hz (by norm_num)]
  have hz' : -s + 1 ≠ 0 := by
    intro hz'
    have := congrArg Complex.re hz'
    simp at this
    linarith
  rw [Complex.ofReal_one, Complex.one_cpow]
  field_simp
  ring

private theorem fieldOpen (θ : ℝ) : IsOpen (field θ) :=
  isOpen_lt continuous_const Complex.continuous_re
private theorem fieldConv (θ : ℝ) : Convex ℝ (field θ) :=
  convex_halfSpace_gt (Complex.reCLM.isLinear) θ

private theorem onesMajor : major 0 1 (partialCount fun _ => 1) := by
  intro x hx
  have ha : (partialCount (fun _ => 1) x) = (⌊x⌋₊ : ℝ) := by simp [partialCount]
  rw [ha,Real.rpow_zero,one_mul]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x],
    by linarith [Nat.floor_le (show 0 ≤ x by linarith)]⟩

private theorem regDiff {θ : ℝ} (hθ : 0 < θ) :
    AnalyticOnNhd ℂ (regular (partialCount fun _ => 1)) (field θ) := by
  let A := partialCount (fun _ => 1)
  let g : ℝ → ℂ := (Ioi (1:ℝ)).indicator (fun x => ((A x - x : ℝ) : ℂ))
  have gm : Measurable g := by
    have hA : Measurable A := measurable_acc _
    unfold g
    apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  have gb (x : ℝ) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ Ioi (1:ℝ)
    · rw [show g x = _ from indicator_of_mem hx _, Complex.norm_real, Real.norm_eq_abs]
      simpa [A] using onesMajor x (le_of_lt hx)
    · simp [g,hx]
  have gi : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1:ℝ)).mono gm.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using gb x)
  have eq : regular A = fun s => s + s*(s-1)*mellin g (-s) := by
    ext1 s
    rw [regular, integral_Ici_eq_integral_Ioi,mellin]
    have he : (fun x : ℝ => (x:ℂ)^(-s-1) • g x) =
        (Ioi (1:ℝ)).indicator (errorKernel A s) := by
      ext1 x
      by_cases h : x ∈ Ioi (1:ℝ) <;> simp [g,errorKernel,h,mul_comm]
    rw [he,setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  rw [show regular (partialCount fun _ => 1) = _ from eq]
  apply DifferentiableOn.analyticOnNhd _ (fieldOpen _)
  intro z hz
  change θ < z.re at hz
  have d : DifferentiableAt ℂ (mellin g) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=(-z).re-1)
      (gi.locallyIntegrableOn _) ?_ (by simp; linarith) ?_ (by linarith)
    · exact IsBigO.of_bound 1 (Eventually.of_forall fun x => by simpa using gb x)
    · apply IsBigO.of_bound 1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx
      have h : x ∉ Ioi (1:ℝ) := not_lt.mpr (le_of_lt (show x < 1 from hx))
      simp [g,h]
  have hi : DifferentiableAt ℂ (fun t : ℂ => t) z := differentiableAt_id
  exact (hi.add ((hi.mul (hi.sub_const 1)).mul (d.comp z hi.neg))).differentiableWithinAt

private theorem identify {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hZ : AnalyticOnNhd ℂ zreg (field θ)) :
    EqOn (regular (partialCount fun _ => 1)) zreg (field θ) := by
  apply (regDiff hθ).eqOn_of_preconnected_of_eventuallyEq hZ (fieldConv θ).isPreconnected
    (show (2:ℂ) ∈ field θ by change θ < (2:ℂ).re; norm_num; linarith)
  filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds
    (show (1:ℝ) < (2:ℂ).re by norm_num))] with s hs
  change 1 < s.re at hs
  rw [reg_L zero_lt_one zero_le_one onesMajor (fun _ => zero_le_one) s hs]
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  simpa [zreg,hne,show (fun _ : ℕ => (1:ℂ)) = (1 : ℕ → ℂ) from rfl] using
    congrArg (fun a => (s-1)*a) (LSeries_one_eq_riemannZeta hs)

/-- Compatibility with the unregularized Dirichlet series on its half-plane
of absolute convergence. -/
theorem countSeries (P : ℕ → Bool) {θ C : ℝ} (hθ : θ < 1) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |acc P x-x| ≤ C*x^θ) :
    (∀ s : ℂ, 1 < s.re → reg P s = (s-1) * LSeries (fun n => (counts P n : ℂ)) s) ∧
    ((fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(counts P k : ℂ)‖)
      =O[atTop] (fun n => (n:ℝ)^(1:ℝ))) := by
  let f := fun n => (counts P n : ℝ)
  have hf : ∀ n, 0 ≤ f n := fun _ => Nat.cast_nonneg _
  have h : major θ C (partialCount f) := hA
  constructor
  · intro s hs
    change regular (partialCount f) s = _
    simpa only [f,Complex.ofReal_natCast] using reg_L hC hθ.le h hf s hs
  · simpa only [Complex.norm_natCast] using sumO hC hθ.le h hf

/-- The same line works for all admissible counting functions. -/
theorem anchor {θ C : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hC : 0 < C) :
    ∃ r : ℝ, 5 ≤ r ∧ ∀ (P : ℕ → Bool), (∀ x : ℝ, 1 ≤ x → |acc P x-x| ≤ C*x^θ) →
      AnalyticOnNhd ℂ zreg {s : ℂ | θ < s.re} →
      ∀ s : ℂ, s.re = r → 1 ≤ ‖reg P s‖ ∧ 1 ≤ ‖zreg s‖ := by
  obtain ⟨r,hline,hr⟩ := ((line_lower C hC).and (eventually_ge_atTop 5)).exists
  refine ⟨r,hr,fun P hA hZ s hs => ?_⟩
  have h1 : 1 < s.re := by linarith
  have hc (n : ℕ) (hn : 2 ≤ n) : (counts P n : ℝ) ≤ (1+C)*(n:ℝ) := by
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hsum : (counts P n : ℝ) ≤ acc P n := by
      rw [acc, Nat.floor_natCast]
      apply Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _)
      exact Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
    have hp := Real.rpow_le_rpow_of_exponent_le hn' hθ'.le
    rw [Real.rpow_one] at hp
    linarith [mul_le_mul_of_nonneg_left hp hC.le,(abs_le.mp (hA n hn')).2]
  constructor
  · rw [(countSeries P hθ' hC hA).1 s h1]
    simpa only [Complex.ofReal_natCast] using hline _ (by simp [counts]) (fun _ => Nat.cast_nonneg _) hc _ hs
  · rw [← identify hθ hθ' hZ (show s ∈ field θ from hθ'.trans h1),
      reg_L zero_lt_one zero_le_one onesMajor (fun _ => zero_le_one) s h1]
    apply hline _ rfl (fun _ => zero_le_one) _ _ hs
    intro n hn
    exact one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1+C)
      (by exact_mod_cast (show 1 ≤ n by omega))

theorem coarse {θ C δ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hC : 0 < C) (hd : θ < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : ℕ → Bool, (∀ x : ℝ, 1 ≤ x → |acc P x-x| ≤ C*x^θ) →
      AnalyticOnNhd ℂ zreg {s : ℂ | θ < s.re} → ∀ s : ℂ, δ ≤ s.re →
      ‖reg P s‖ ≤ M * (1 + ‖s‖)^2 ∧ ‖zreg s‖ ≤ M * (1 + ‖s‖)^2 := by
  obtain ⟨M,hm,hM⟩ := growth hC hd
  obtain ⟨N,hn,hN⟩ := growth (show 0 < (1:ℝ) from zero_lt_one) (hθ.trans hd)
  refine ⟨M+N,by positivity,fun P hA hZ s hs => ?_⟩
  rw [← identify hθ hθ' hZ (show s ∈ field θ from hd.trans_le hs), add_mul]
  exact ⟨(hM (acc P) hA s hs).trans (le_add_of_nonneg_right (by positivity)),
    (hN _ onesMajor s hs).trans (le_add_of_nonneg_left (by positivity))⟩

end WindowBN
end
