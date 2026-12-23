import Conjectures.TriangleLogSaving.Bn03.Prelude

/-!
# Local cancellation and logarithmic derivative estimates in a finite window

Adapted from zzgtzsgm's Bi02.Growth in goldbach-proofs (407c43093832a8a1d052ca35fd3a8e9657fd5125,
Apache-2.0), based on P052V2 by carl-joseph-lee.  The local lemmas of the
earlier proof are private.  Here the logarithm exists only in the disks we
need, and the right anchor and growth majorant are chosen independently of
the pair of functions.
-/

noncomputable section
namespace WindowBN
open VariationBI MeasureTheory Filter Topology Set Metric Asymptotics
open scoped Classical

private def field (θ : ℝ) := {s : ℂ | θ < s.re}

private theorem fieldConv (θ : ℝ) : Convex ℝ (field θ) :=
  convex_halfSpace_gt (Complex.reCLM.isLinear) θ

/-- Use the punctured limit for the quotient. Equal orders are required only
inside the prescribed window, though analyticity of both inputs holds on the
whole half-plane. -/
theorem quotient {F Z : ℂ → ℂ} {θ : ℝ} {N : ℕ}
    (hθ : θ < 1) (h1 : Z 1 = 1)
    (hF : AnalyticOnNhd ℂ F {s : ℂ | θ < s.re}) (hZ : AnalyticOnNhd ℂ Z {s : ℂ | θ < s.re})
    (ho : ∀ s : ℂ, θ < s.re → |s.im| ≤ (N:ℝ) → analyticOrderAt F s = analyticOrderAt Z s) :
    ∃ H : ℂ → ℂ, ∀ s : ℂ, θ < s.re → |s.im| ≤ (N:ℝ) →
      AnalyticAt ℂ H s ∧ H s ≠ 0 ∧ F s = H s * Z s := by
  have hmem : (1:ℂ) ∈ field θ := by simpa [field] using hθ
  have hnt : ∀ u : field θ, analyticOrderAt Z u ≠ ⊤ := by
    apply (hZ.exists_analyticOrderAt_ne_top_iff_forall
      ⟨⟨1,hmem⟩,(fieldConv _).isPreconnected⟩).mp
    refine ⟨⟨1,hmem⟩,?_⟩
    change analyticOrderAt Z 1 ≠ ⊤
    rw [(hZ _ hmem).analyticOrderAt_eq_zero.mpr (by simp [h1])]
    simp
  let H := fun s : ℂ => limUnder (𝓝[≠] s) (fun z => F z / Z z)
  refine ⟨H, fun s hs him => ?_⟩
  have hnat : analyticOrderAt Z s = ↑(analyticOrderAt Z s).toNat :=
    (ENat.natCast_toNat (hnt ⟨s,hs⟩)).symm
  obtain ⟨g,hg,gnz,hg'⟩ := (hZ s hs).analyticOrderAt_eq_natCast.mp hnat
  obtain ⟨f,hf,fnz,hf'⟩ := (hF s hs).analyticOrderAt_eq_natCast.mp ((ho s hs him).trans hnat)
  have hl : H =ᶠ[𝓝 s] fun z => f z / g z := by
    filter_upwards [hg'.eventually_nhds, hf'.eventually_nhds,
      hf.eventually_analyticAt, hg.eventually_analyticAt, hg.continuousAt.eventually_ne gnz]
      with y hy hy' hfa hga hy0
    apply Tendsto.limUnder_eq
    apply ((hfa.continuousAt.div hga.continuousAt hy0).continuousWithinAt
      (s := {y}ᶜ)).tendsto.congr'
    have hneq : ∀ᶠ z in 𝓝[≠] y, z ≠ s := by
      by_cases hys : y = s
      · subst y; exact self_mem_nhdsWithin
      · exact (eventually_ne_nhds hys).filter_mono nhdsWithin_le_nhds
    filter_upwards [hneq, hy.filter_mono nhdsWithin_le_nhds,
      hy'.filter_mono nhdsWithin_le_nhds] with z hzs hz hz'
    rw [hz, hz', smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hzs))]
    rfl
  refine ⟨(hf.div hg gnz).congr hl.symm, hl.eq_of_nhds ▸ ?_, ?_⟩
  · exact div_ne_zero fnz gnz
  · rw [hl.eq_of_nhds, hf'.self_of_nhds, hg'.self_of_nhds, smul_eq_mul, smul_eq_mul]
    field_simp

private theorem logarithm {H : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : ∀ z ∈ ball c r, AnalyticAt ℂ H z ∧ H z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ AnalyticOnNhd ℂ L (ball c r) ∧
      ∀ z ∈ ball c r, deriv L z = deriv H z / H z ∧ H z = H c * Complex.exp (L z) := by
  have hd : DifferentiableOn ℂ (fun z => deriv H z / H z) (ball c r) :=
    fun z hz => (((hh z hz).1.deriv.div (hh z hz).1 (hh z hz).2).differentiableAt).differentiableWithinAt
  obtain ⟨L,hl,hl'⟩ := hd.isExactOn_ball.with_val_at c 0
  let f := fun z => H z / Complex.exp (L z)
  have hf : ∀ z ∈ ball c r, HasDerivAt f 0 z := by
    intro z hz
    have h := (hh z hz).1.differentiableAt.hasDerivAt.div (hl' z hz).cexp (Complex.exp_ne_zero _)
    convert h using 1
    have h0 := (hh z hz).2
    field_simp
    ring
  have hL : DifferentiableOn ℂ L (ball c r) :=
    fun z hz => (hl' z hz).differentiableAt.differentiableWithinAt
  refine ⟨L,hl,hL.analyticOnNhd isOpen_ball,fun z hz => ⟨(hl' z hz).deriv,?_⟩⟩
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (f:=f) (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hf w hw).deriv) hz (mem_ball_self hr)
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp (by simpa [f,hl] using he)

open MeromorphicOn InnerProductSpace

private theorem jensen_lower {c : ℂ} {R : ℝ} {Z : ℂ → ℂ}
    (hR : 0 < R) (hZ : AnalyticOnNhd ℂ Z (closedBall c |R|)) (hc : 1 ≤ ‖Z c‖) :
    0 ≤ Real.circleAverage (fun z => Real.log ‖Z z‖) c R := by
  have hz : Z c ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [hZ.circleAverage_log_norm hz]
  refine add_nonneg (finsum_nonneg fun u => ?_) (Real.log_nonneg hc)
  by_cases hu : u ∈ closedBall c |R|
  · by_cases he : u = c
    · subst u
      simp [AnalyticOnNhd.divisor_apply,hZ,(hZ c hu).analyticOrderAt_eq_zero.mpr hz]
    have hp : 0 < ‖c-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    have hd : ‖c-u‖ ≤ R := by rwa [mem_closedBall,abs_of_pos hR,dist_eq_norm'] at hu
    exact mul_nonneg (mod_cast hZ.divisor_nonneg ..)
      (Real.log_nonneg (by rw [← div_eq_mul_inv,le_div_iff₀ hp,one_mul]; exact hd))
  · simp [hu]

private theorem pk {w z c : ℂ} {R d : ℝ} (hd : 0 < d)
    (hw : ‖w-c‖ ≤ R-d) (hz : z ∈ sphere c R) :
    0 ≤ poissonKernel c w z ∧ poissonKernel c w z ≤ R^2/d^2 := by
  rw [poissonKernel]
  rw [mem_sphere,dist_eq_norm] at hz
  have hh : d ≤ ‖z-c-(w-c)‖ :=
    (show d ≤ ‖z-c‖ - ‖w-c‖ by linarith).trans (norm_sub_norm_le _ _)
  constructor
  · exact div_nonneg (sub_nonneg.mpr (by gcongr; linarith)) (sq_nonneg _)
  · rw [hz]
    exact div_le_div₀ (sq_nonneg _) (by nlinarith) (by positivity) (by gcongr)

private theorem real_est {F Z H L : ℂ → ℂ} {c z : ℂ} {M : ℝ}
    (_hm : 0 < M) (hf : ‖F z‖ ≤ M) (hc : ‖Z c‖ ≤ M)
    (hfc : 1 ≤ ‖F c‖) (hzc : 1 ≤ ‖Z c‖)
    (he : F c = H c * Z c) (hx : F z = H z * Z z)
    (hL : H z = H c * Complex.exp (L z)) (hz : Z z ≠ 0) :
    (L z).re ≤ 2 * Real.log M - Real.log ‖Z z‖ := by
  have hf0 : F c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hh0 : H c ≠ 0 := left_ne_zero_of_mul (he ▸ hf0)
  have hz0 : Z c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hfz : F z ≠ 0 := by rw [hx,hL]; exact mul_ne_zero (mul_ne_zero hh0 (Complex.exp_ne_zero _)) hz
  have ha := Real.log_le_log (norm_pos_iff.mpr hfz) hf
  have hb := Real.log_le_log (norm_pos_iff.mpr hz0) hc
  have hc' := Real.log_nonneg hfc
  rw [he,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hh0) (norm_ne_zero_iff.mpr hz0)] at hc'
  rw [hx,hL,norm_mul,norm_mul,Complex.norm_exp,Real.log_mul
    (mul_ne_zero (norm_ne_zero_iff.mpr hh0) (Real.exp_pos _).ne')
    (norm_ne_zero_iff.mpr hz), Real.log_mul (norm_ne_zero_iff.mpr hh0) (Real.exp_pos _).ne',
    Real.log_exp] at ha
  linarith

open MeromorphicOn InnerProductSpace

private theorem boundary_log {F Z H L : ℂ → ℂ} {c w : ℂ} {M R d : ℝ}
    (hR : 0 < R) (hd : 0 < d) (hw : ‖w-c‖ ≤ R-d)
    (hZ : AnalyticOnNhd ℂ Z (closedBall c R))
    (hl : AnalyticOnNhd ℂ L (closedBall c R))
    (hf : ∀ z ∈ closedBall c R, F z = H z * Z z ∧ H z = H c * Complex.exp (L z))
    (hfc : 1 ≤ ‖F c‖) (hzc : 1 ≤ ‖Z c‖)
    (hb : ∀ z ∈ closedBall c R, ‖F z‖ ≤ M ∧ ‖Z z‖ ≤ M) :
    (L w).re ≤ R^2/d^2 * (2 * Real.log M) := by
  let K := R^2/d^2
  let U := fun z => (L z).re
  let W := fun z => Real.log ‖Z z‖
  let A := poissonKernel c w • U + K • W
  have hmc : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hm : 1 ≤ M := hfc.trans (hb c hmc).1
  have hK : 0 ≤ K := by unfold K; positivity
  have hwa : w ∈ ball c R := by rw [mem_ball,dist_eq_norm];linarith
  have hn : HarmonicOnNhd U (closedBall c R) := fun z hz => (hl z hz).harmonicAt_re
  have hz : AnalyticOnNhd ℂ Z (closedBall c |R|) := by rwa [abs_of_pos hR]
  have hiW : CircleIntegrable W c R :=
    (hz.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hiP : CircleIntegrable (poissonKernel c w • U) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    intro z h
    have hne : z-c-(w-c) ≠ 0 := sub_ne_zero.mpr (by
      rw [mem_sphere,dist_eq_norm] at h
      intro h'
      rw [h'] at h
      linarith)
    have hq : ContinuousAt (poissonKernel c w) z := by
      unfold poissonKernel
      have ha : ContinuousAt (fun x : ℂ => ‖x-c‖ ^ 2 - ‖w-c‖ ^ 2) z := by fun_prop
      have hb : ContinuousAt (fun x : ℂ => ‖x-c-(w-c)‖ ^ 2) z := by fun_prop
      exact ha.div hb (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
    exact (hq.smul (Complex.continuous_re.continuousAt.comp (hl z (sphere_subset_closedBall h)).continuousAt)).continuousWithinAt
  have hi : CircleIntegrable A c R := hiP.add hiW.const_smul
  let B := fun z => if Z z = 0 then 0 else A z
  have he : A =ᶠ[codiscreteWithin (sphere c |R|)] B := by
    have hgood := hz.preimage_zero_mem_codiscreteWithin
      (norm_pos_iff.mp (by linarith : 0 < ‖Z c‖)) (mem_closedBall_self (abs_nonneg _))
      ((convex_closedBall _ _).isConnected ⟨_,mem_closedBall_self (abs_nonneg _)⟩)
    filter_upwards [codiscreteWithin_mono sphere_subset_closedBall hgood] with z h
    change Z z ≠ 0 at h
    simp [B,h]
  have he' : Real.circleAverage A c R ≤ K * (2 * Real.log M) := by
    rw [Real.circleAverage_congr_codiscreteWithin he hR.ne']
    apply Real.circleAverage_mono_on_of_le_circle (hi.congr_codiscreteWithin he)
    rw [abs_of_pos hR]
    intro z h
    have h' := sphere_subset_closedBall h
    have hv := pk hd hw h
    have hnM := Real.log_nonneg hm
    by_cases hwz : Z z = 0
    · simp [B,hwz]; positivity
    have hq := real_est (by linarith) (hb z h').1 (hb c hmc).2 hfc hzc
      (hf c hmc).1 (hf z h').1 (hf z h').2 hwz
    have hzz := Real.log_le_log (norm_pos_iff.mpr hwz) (hb z h').2
    simp only [B,hwz,ite_false,A, Pi.add_apply,Pi.smul_apply, smul_eq_mul,U,W,Pi.mul_apply]
    have hmul := mul_le_mul_of_nonneg_left hq hv.1
    have hmul' := mul_le_mul_of_nonneg_right (show poissonKernel c w z ≤ K from hv.2)
      (show 0 ≤ 2 * Real.log M - Real.log ‖Z z‖ by linarith)
    linarith
  change Real.circleAverage (poissonKernel c w • U + K • W) c R ≤ _ at he'
  rw [Real.circleAverage_add hiP hiW.const_smul, hn.circleAverage_poissonKernel_smul hwa,
    Real.circleAverage_smul, smul_eq_mul] at he'
  exact (le_add_of_nonneg_right (mul_nonneg hK (jensen_lower hR hz hzc))).trans he'

private theorem local_deriv {F Z H : ℂ → ℂ} {c s : ℂ} {M R d : ℝ}
    (hd : 0 < d) (hs : ‖s-c‖ ≤ R-4*d)
    (hZ : AnalyticOnNhd ℂ Z (closedBall c R))
    (hh : ∀ z ∈ ball c (R+d), AnalyticAt ℂ H z ∧ H z ≠ 0 ∧ F z = H z * Z z)
    (hfc : 1 ≤ ‖F c‖) (hzc : 1 ≤ ‖Z c‖)
    (hb : ∀ z ∈ closedBall c R, ‖F z‖ ≤ M ∧ ‖Z z‖ ≤ M) :
    ‖deriv H s / H s‖ ≤ 2 * (R^2/d^2 * (2*(1 + Real.log M))) * R / d / d := by
  have hR : 0 < R := by linarith [norm_nonneg (s-c)]
  have hi : closedBall c R ⊆ ball c (R+d) :=
    closedBall_subset_ball (by linarith)
  have hM : 1 ≤ M := hfc.trans (hb c (mem_closedBall_self hR.le)).1
  have hlog := Real.log_nonneg hM
  have hm : s ∈ ball c (R+d) := by rw [mem_ball,dist_eq_norm]; linarith
  obtain ⟨L,h0,hL,hLe⟩ := logarithm (show 0 < R+d by linarith)
    (H:=H) (fun z hz => ⟨(hh z hz).1,(hh z hz).2.1⟩)
  let B := R^2/d^2 * (2*(1 + Real.log M))
  have hB : 0 < B := by unfold B; positivity
  have upper (w : ℂ) (hw : ‖w-c‖ ≤ R-d) : (L w).re ≤ B := by
    refine le_trans (boundary_log hR hd hw hZ (hL.mono hi) (H:=H)
      (fun z hz => ⟨(hh z (hi hz)).2.2,(hLe z (hi hz)).2⟩) hfc hzc hb) ?_
    unfold B
    gcongr
    linarith
  let f := fun z => L (z+c)
  have hf : DifferentiableOn ℂ f (ball 0 (R-d)) := by
    intro z hz
    have hh' : z+c ∈ ball c (R+d) := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
      rw [mem_ball,dist_zero_right] at hz
      linarith
    have hi' : DifferentiableAt ℂ (fun z => z+c) z := by fun_prop
    exact ((hL _ hh').differentiableAt.comp z hi').differentiableWithinAt
  have hf' : MapsTo f (ball 0 (R-d)) {z | z.re ≤ B} := by
    intro z hz
    apply upper
    rw [mem_ball,dist_zero_right] at hz
    simpa using hz.le
  have hs' : closedBall s d ⊆ ball c (R+d) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz
    rw [mem_ball,dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub z s c]
  rw [← (hLe s hm).1]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    (hL.differentiableOn.diffContOnCl_ball hs')
  intro w hw
  have hw' : ‖w-c‖ ≤ R-3*d := by
    rw [mem_sphere,dist_eq_norm] at hw
    linarith [norm_sub_le_norm_sub_add_norm_sub w s c]
  have hw0 : w-c ∈ ball (0:ℂ) (R-d) := by rw [mem_ball,dist_zero_right];linarith
  have he := Complex.borelCaratheodory_zero hB hf hf' (by linarith [norm_nonneg (w-c)]) hw0
    (by simpa [f] using h0)
  simp only [f,sub_add_cancel] at he
  exact he.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (show ‖w-c‖ ≤ R by linarith) (by positivity)) hd (by linarith))

private theorem geom {r R d θ σ : ℝ} (hr : 5 ≤ r) (_hσ : σ < 1/2)
    (hd : d = (σ-θ)/6) (hR : R = r-θ-2*d)
    (s : ℂ) (hs : σ ≤ s.re) (hs' : s.re ≤ 4) :
    ∃ c : ℂ, c.re = r ∧ c.im = s.im ∧ ‖s-c‖ ≤ R-4*d ∧ ‖c‖ ≤ r + |s.im| := by
  let c : ℂ := ⟨r,s.im⟩
  refine ⟨c,rfl,rfl,?_,?_⟩
  · have e : s-c = ((s.re - r : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  · simpa [c,abs_of_nonneg (show 0 ≤ r by linarith)] using Complex.norm_le_abs_re_add_abs_im c

set_option maxHeartbeats 1000000 in
/-- The fixed-radius disks centered on the common anchor line fit inside the
window as soon as its height exceeds ten times the outer radius. -/
theorem diskBound {θ σ r M : ℝ} (hr : 5 ≤ r) (hM : 0 < M)
    (hσ : θ < σ) (hσ' : σ < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) (F Z H : ℂ → ℂ), N₀ ≤ N →
      AnalyticOnNhd ℂ Z {s : ℂ | θ < s.re} →
      (∀ z : ℂ, θ < z.re → |z.im| ≤ (N:ℝ) → AnalyticAt ℂ H z ∧ H z ≠ 0 ∧ F z = H z * Z z) →
      (∀ s : ℂ, s.re = r → 1 ≤ ‖F s‖ ∧ 1 ≤ ‖Z s‖) →
      (∀ s : ℂ, θ+(σ-θ)/6 ≤ s.re →
        ‖F s‖ ≤ M * (1 + ‖s‖)^2 ∧ ‖Z s‖ ≤ M * (1 + ‖s‖)^2) →
      ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → |s.im| ≤ 9/10*(N:ℝ) →
        ‖deriv H s / H s‖ ≤ K * height |s.im| := by
  let d := (σ-θ)/6
  let R := r-θ-2*d
  have hd : 0 < d := by unfold d; linarith
  have hR : 0 < R := by unfold R d; linarith
  let T := M*(1+R+r)^2
  have ht : 0 < T := by
    have : 0 < r := by linarith
    unfold T
    positivity
  let W := 3 + |Real.log T|
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (10 * (R+d))
  have hp : 0 < N₀ := by exact_mod_cast (show 0 < (N₀:ℝ) by linarith)
  refine ⟨2 * (R^2/d^2 * (2*W)) * R / d / d, by positivity, N₀, hp, ?_⟩
  intro N F Z H hN hZ hh hA' hb s hs hs' hsIm
  have hN' : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨c,hcr,hci,hsc,hcn⟩ := geom hr hσ' (r:=r) (R:=R) (d:=d) (θ:=θ) rfl rfl s hs hs'
  have hi : ball c (R+d) ⊆ field θ := by
    intro z hz
    change θ < z.re
    rw [mem_ball, dist_eq_norm'] at hz
    have hh' := Complex.re_le_norm (c-z)
    rw [Complex.sub_re] at hh'
    unfold R at hz
    linarith
  have hIm (z : ℂ) (hz : z ∈ ball c (R+d)) : |z.im| ≤ (N:ℝ) := by
    rw [mem_ball, dist_eq_norm] at hz
    have hdiff := Complex.abs_im_le_norm (z-c)
    rw [Complex.sub_im,hci] at hdiff
    linarith [abs_sub_abs_le_abs_sub z.im s.im]
  have hi' : closedBall c R ⊆ field θ := (closedBall_subset_ball (by linarith : R < R+d)).trans hi
  have hu (z : ℂ) (hz : z ∈ closedBall c R) :
      ‖F z‖ ≤ T*(1+|s.im|)^2 ∧ ‖Z z‖ ≤ T*(1+|s.im|)^2 := by
    rw [mem_closedBall,dist_eq_norm'] at hz
    have hz' : θ+d ≤ z.re := by
      have hh' := Complex.re_le_norm (c-z)
      rw [Complex.sub_re] at hh'
      unfold R at hz
      linarith
    have h1 : 1+‖z‖ ≤ (1+R+r)*(1+|s.im|) := by
      have hz'' := norm_sub_norm_le z c
      rw [norm_sub_rev] at hz''
      nlinarith [abs_nonneg s.im,mul_nonneg hR.le (abs_nonneg s.im),
        mul_nonneg (show 0 ≤ r by linarith) (abs_nonneg s.im)]
    have h2 : M*(1+‖z‖)^2 ≤ T*(1+|s.im|)^2 := by
      rw [show T = M*(1+R+r)^2 from rfl, mul_assoc, ← mul_pow]
      gcongr
    exact ⟨(hb z hz').1.trans h2,(hb z hz').2.trans h2⟩
  refine (local_deriv hd hsc (hZ.mono hi') (fun z hz => hh z (hi hz) (hIm z hz))
    (hA' c hcr).1 (hA' c hcr).2 hu).trans ?_
  have hlog : 0 ≤ Real.log (1 + |s.im|) := Real.log_nonneg (by simp)
  have hsize : 1 + Real.log (T*(1+|s.im|)^2) ≤ W * (1 + Real.log (1+|s.im|)) := by
    rw [Real.log_mul ht.ne' (by positivity), Real.log_pow]
    unfold W
    norm_num
    linarith [le_abs_self (Real.log T), mul_nonneg (abs_nonneg (Real.log T)) hlog]
  calc
    _ ≤ 2 * (R^2/d^2 * (2 * (W * (1 + Real.log (1+|s.im|))))) * R / d / d := by
      gcongr
    _ = _ := by unfold height; ring

end WindowBN
end
