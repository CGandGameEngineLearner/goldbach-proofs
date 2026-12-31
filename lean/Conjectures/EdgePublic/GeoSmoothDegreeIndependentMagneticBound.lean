import Mathlib

open MeasureTheory Filter Set
open scoped ContDiff Topology ComplexConjugate
namespace MagneticBound
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def d (v : ℂ) (f : ℂ → E) (z : ℂ) := fderiv ℝ f z v

def Δ (f : ℂ → ℝ) (z : ℂ) := d 1 (d 1 f) z + d Complex.I (d Complex.I f) z

lemma smooth_d {f : ℂ → E} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ContDiff ℝ ∞ (d v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma d_line {f : ℂ → E} (hf : ContDiff ℝ ∞ f) (v z : ℂ) (a : ℝ) :
    HasDerivAt (fun t : ℝ => f (z + t • v)) (d v f (z + a • v)) a := by
  have h : HasDerivAt (fun t : ℝ => z + t • v) v a := by
    simpa using ((hasDerivAt_id' a).smul_const v).const_add z
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a h)

lemma d_one {f : ℂ → E} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    deriv (fun t : ℝ => f (z + (t:ℂ))) 0 = d 1 f z := by
  simpa [Complex.real_smul] using (d_line hf 1 z 0).deriv

lemma d_I {f : ℂ → E} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    deriv (fun t : ℝ => f (z + Complex.I*(t:ℂ))) 0 = d Complex.I f z := by
  simpa [Complex.real_smul, mul_comm] using (d_line hf Complex.I z 0).deriv

lemma d_symm {f : ℂ → E} (hf : ContDiff ℝ ∞ f) (v w z : ℂ) :
    d v (d w f) z = d w (d v f) z := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have ht := hf.contDiffAt (x := z) |>.isSymmSndFDerivAt (by simp)
  unfold d
  simp [fderiv_clm_apply h (differentiableAt_const _), ht.eq v w]

lemma d_sub {f g : ℂ → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : ℂ) :
    d v (fun z => f z - g z) = fun z => d v f z - d v g z := by
  ext z
  unfold d
  rw [fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

lemma d_add {f g : ℂ → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : ℂ) :
    d v (fun z => f z + g z) = fun z => d v f z + d v g z := by
  ext z
  unfold d
  rw [fderiv_fun_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

lemma d_const (v : ℂ) (a : E) : d v (fun _ => a) = fun _ => 0 := by
  ext z
  simp [d]

lemma d_mul {K : Type} [NormedCommRing K] [NormedAlgebra ℝ K]
    {f g : ℂ → K} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : ℂ) :
    d v (fun z => f z * g z) = fun z => d v f z * g z + f z * d v g z := by
  funext z
  have h := ((d_line hf v z 0).mul (d_line hg v z 0)).unique (d_line (hf.mul hg) v z 0)
  simpa using h.symm

lemma d_cmul {K : Type} [NormedCommRing K] [NormedAlgebra ℝ K]
    {f : ℂ → K} (hf : ContDiff ℝ ∞ f) (a : K) (v : ℂ) :
    d v (fun z => a * f z) = fun z => a * d v f z := by
  rw [d_mul contDiff_const hf, d_const]
  simp

lemma d_ofReal {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    d v (fun z => (f z : ℂ)) = fun z => ((d v f z : ℝ) : ℂ) := by
  have hfc : ContDiff ℝ ∞ (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  funext z
  simpa using ((d_line hfc v z 0).unique (d_line hf v z 0).ofReal_comp)

lemma d_re {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    d v (fun z => (f z).re) = fun z => (d v f z).re := by
  have hfc : ContDiff ℝ ∞ (fun z => (f z).re) := Complex.reCLM.contDiff.comp hf
  funext z
  simpa using ((d_line hfc v z 0).unique
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (d_line hf v z 0)))

lemma d_im {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    d v (fun z => (f z).im) = fun z => (d v f z).im := by
  have hfc : ContDiff ℝ ∞ (fun z => (f z).im) := Complex.imCLM.contDiff.comp hf
  funext z
  simpa using ((d_line hfc v z 0).unique
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (d_line hf v z 0)))

lemma lap_sub {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    Δ (fun x => f x - g x) z = Δ f z - Δ g z := by
  unfold Δ
  rw [d_sub hf hg, d_sub hf hg, d_sub (smooth_d hf _) (smooth_d hg _),
    d_sub (smooth_d hf _) (smooth_d hg _)]
  ring

lemma lap_cmul {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (z : ℂ) :
    Δ (fun x => a * f x) z = a * Δ f z := by
  unfold Δ
  rw [d_cmul hf, d_cmul hf, d_cmul (smooth_d hf _), d_cmul (smooth_d hf _)]
  ring

lemma second_nonneg {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : Continuous h) (hm : ∀ t, f 0 ≤ f t) :
    0 ≤ h 0 := by
  by_contra! hn
  have h0 : IsLocalMin f 0 := Filter.Eventually.of_forall hm
  have hg0 : g 0 = 0 := (hf 0).deriv.symm.trans h0.deriv_eq_zero
  obtain ⟨r,hr,hneg⟩ := Metric.eventually_nhds_iff.mp
    (hh.continuousAt.eventually (gt_mem_nhds hn))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hr
    (continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).continuousOn
    (fun x _ => hf x)
  obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_slope g h ht.1
    (continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)).continuousOn
    (fun x _ => hg x)
  have hu' : dist u 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2.trans ht.2
  have ht' : 0 ≤ g t := by
    rw [he, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hm r)) hr.le
  have hu'' : 0 ≤ h u := by
    rw [he', hg0, sub_zero, sub_zero]
    exact div_nonneg ht' ht.1.le
  exact (hneg hu').not_ge hu''

lemma lap_nonneg_at_min {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {z : ℂ} (hm : ∀ x, f z ≤ f x) :
    0 ≤ Δ f z := by
  have hp (v : ℂ) : 0 ≤ d v (d v f) z := by
    have hc : Continuous (fun t : ℝ => d v (d v f) (z + t • v)) :=
      (smooth_d (smooth_d hf v) v).continuous.comp (by fun_prop)
    have he := second_nonneg (d_line hf v z) (d_line (smooth_d hf v) v z) hc
      (by intro t; simpa using hm (z + t • v))
    simpa using he
  exact add_nonneg (hp _) (hp _)

def gauss (a : ℝ) (p z : ℂ) := Real.exp (-a*‖z-p‖^2)

lemma smooth_N {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => ‖f z‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  have hr : ContDiff ℝ ∞ (fun z => (f z).re) := Complex.reCLM.contDiff.comp hf
  have hi : ContDiff ℝ ∞ (fun z => (f z).im) := Complex.imCLM.contDiff.comp hf
  exact (hr.mul hr).add (hi.mul hi)

lemma d_N {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    d v (fun z => ‖f z‖^2) = fun z => 2 * ((f z).re * (d v f z).re +
      (f z).im * (d v f z).im) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  have hr : ContDiff ℝ ∞ (fun z => (f z).re) := Complex.reCLM.contDiff.comp hf
  have hi : ContDiff ℝ ∞ (fun z => (f z).im) := Complex.imCLM.contDiff.comp hf
  rw [d_add (hr.mul hr) (hi.mul hi), d_mul hr hr, d_mul hi hi, d_re hf, d_im hf]
  funext z
  ring

lemma smooth_gauss (a : ℝ) (p : ℂ) : ContDiff ℝ ∞ (gauss a p) := by
  exact (contDiff_const.mul (smooth_N (contDiff_id.sub contDiff_const))).exp

lemma d_gauss (a : ℝ) (p v : ℂ) :
    d v (gauss a p) = fun z => gauss a p z *
      (-a * (2*((z-p).re*v.re + (z-p).im*v.im))) := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ => z-p) := contDiff_id.sub contDiff_const
  have hsd : d v (fun z : ℂ => z-p) = fun _ => v := by
    rw [d_sub (f := fun z : ℂ => z) contDiff_id contDiff_const, d_const]
    funext z
    simp [d, fderiv_fun_id]
  have hq : ContDiff ℝ ∞ (fun z : ℂ => -a * ‖z-p‖^2) :=
    contDiff_const.mul (smooth_N hn)
  funext z
  have ht := (d_line (smooth_gauss a p) v z 0).unique (d_line hq v z 0).exp
  rw [d_cmul (smooth_N hn), d_N hn, hsd] at ht
  simpa [gauss, mul_comm] using ht

lemma lap_gauss (a : ℝ) (p z : ℂ) :
    Δ (gauss a p) z = (4*a^2*‖z-p‖^2-4*a)*gauss a p z := by
  have hn : ContDiff ℝ ∞ (fun w : ℂ => w-p) := contDiff_id.sub contDiff_const
  have hr : ContDiff ℝ ∞ (fun w : ℂ => (w-p).re) := Complex.reCLM.contDiff.comp hn
  have hi : ContDiff ℝ ∞ (fun w : ℂ => (w-p).im) := Complex.imCLM.contDiff.comp hn
  have hsd (v : ℂ) : d v (fun w : ℂ => w-p) = fun _ => v := by
    rw [d_sub (f := fun z : ℂ => z) contDiff_id contDiff_const, d_const]
    funext w
    simp [d, fderiv_fun_id]
  unfold Δ
  rw [d_gauss, d_gauss]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, zero_add, add_zero]
  rw [d_mul (smooth_gauss a p) (contDiff_const.mul (contDiff_const.mul hr)),
    d_mul (smooth_gauss a p) (contDiff_const.mul (contDiff_const.mul hi)),
    d_cmul (contDiff_const.mul hr), d_cmul (contDiff_const.mul hi), d_cmul hr, d_cmul hi,
    d_re hn, d_im hn, hsd, hsd, d_gauss, d_gauss]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

lemma exists_global_min {f : ℂ → ℝ} (hf : Continuous f) (p : ℂ)
    (he : ∀ᶠ z in cocompact ℂ, f p ≤ f z) : ∃ y, ∀ z, f y ≤ f z := by
  obtain ⟨K,hK,hs⟩ := mem_cocompact.mp he
  obtain ⟨y,_,hy⟩ := (hK.insert p).exists_isMinOn (insert_nonempty _ _) hf.continuousOn
  refine ⟨y,fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact hy (mem_insert_of_mem _ hz)
  · exact le_trans (hy (mem_insert _ _)) (hs hz)

lemma lap_sub_const {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (z : ℂ) :
    Δ (fun x => f x - c) z = Δ f z := by
  rw [lap_sub hf contDiff_const]
  simp [Δ, d_const]

lemma strong_pos {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (M : ℝ) (hM : 0 ≤ M)
    (hfn : ∀ z, 0 ≤ f z) (hineq : ∀ z, Δ f z ≤ M * f z) (hp : ∃ z, 0 < f z) :
    ∀ z, 0 < f z := by
  obtain ⟨p,hp⟩ := hp
  let c := f p / 2
  have hc : 0 < c := half_pos hp
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    (hf.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hp)))
  let a := (M+2) / r^2 + 1
  have ha : 1 < a := by
    unfold a
    have : 0 < (M+2) / r^2 := by positivity
    linarith
  have ha' : 0 < a := zero_lt_one.trans ha
  have har : M < 4*a^2*r^2-4*a := by
    have ht : a*r^2 = M+2+r^2 := by
      unfold a
      field_simp
    have haux : M+1 ≤ a*r^2-1 := by linarith [sq_nonneg r]
    have hu := mul_le_mul ha.le haux (by linarith) ha'.le
    nlinarith only [hu, hM]
  let g : ℂ → ℝ := fun z => c * gauss a p z
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (smooth_gauss a p)
  have hgp (z : ℂ) : 0 < g z := mul_pos hc (Real.exp_pos _)
  have hgl : Tendsto g (cocompact ℂ) (𝓝 0) := by
    have ht := ((tendsto_dist_right_cocompact_atTop p).atTop_pow₀ (n := 2)
      (by decide)).const_mul_atTop_of_neg (neg_neg_of_pos ha')
    simpa [g, gauss, Function.comp_def, dist_eq_norm] using
      (Real.tendsto_exp_atBot.comp ht).const_mul c
  intro z
  refine lt_of_lt_of_le (hgp z) ?_
  by_contra! hn
  let F : ℂ → ℝ := fun w => f w - g w
  have hF : ContDiff ℝ ∞ F := hf.sub hg
  have hneg : F z < 0 := sub_neg.mpr hn
  have he : ∀ᶠ w in cocompact ℂ, F z ≤ F w := by
    filter_upwards [hgl.eventually (gt_mem_nhds (neg_pos.mpr hneg))] with w hw
    exact le_sub_comm.mpr (by linarith [hfn w])
  obtain ⟨y,hy⟩ := exists_global_min hF.continuous z he
  have hfy : f y < g y := sub_neg.mp ((hy z).trans_lt hneg)
  have hdist : r ≤ ‖y - p‖ := by
    by_contra! hy'
    rw [← dist_eq_norm] at hy'
    have hsmall : c < f y := hball hy'
    have hgauss : gauss a p y ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha'.le) (sq_nonneg _))
    exact (hsmall.trans hfy).not_ge (mul_le_of_le_one_right hc.le hgauss)
  have hlg : M * g y < Δ g y := by
    unfold g
    rw [lap_cmul (smooth_gauss a p), lap_gauss]
    have hs : M < 4*a^2*‖y - p‖^2 - 4*a :=
      har.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hdist 2) (by positivity)) le_rfl)
    calc
      _ < (4*a^2*‖y - p‖^2 - 4*a) * (c * gauss a p y) :=
        mul_lt_mul_of_pos_right hs (hgp y)
      _ = _ := by ring
  have hmin := lap_nonneg_at_min hF hy
  change 0 ≤ Δ (fun w => f w - g w) y at hmin
  rw [lap_sub hf hg] at hmin
  exact (hlg.not_ge ((sub_nonneg.mp hmin).trans ((hineq y).trans
    (mul_le_mul_of_nonneg_left hfy.le hM))))

lemma strong_pos_tail {f ρ : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hρ : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1)
    (hl : Tendsto f (cocompact ℂ) (𝓝 0))
    (hineq : ∀ z, Δ f z ≤ ρ z * f z) (hs : ∃ z, Δ f z < ρ z * f z) :
    ∀ z, 0 < f z := by
  intro w
  by_contra! hw
  obtain ⟨y,hy⟩ : ∃ y, ∀ x, f y ≤ f x := by
    by_cases hn : ∃ y, f y < 0
    · obtain ⟨z,hz⟩ := hn
      exact exists_global_min hf.continuous z ((hl.eventually (lt_mem_nhds hz)).mono
        (fun _ h => le_of_lt h))
    push Not at hn
    exact ⟨w, fun x => hw.trans (hn x)⟩
  have hy' := (hy w).trans hw
  have hm (x : ℂ) : 0 ≤ f x - f y := sub_nonneg.mpr (hy x)
  have hx (x : ℂ) : Δ (fun z => f z - f y) x ≤ 1 * (f x - f y) := by
    rw [lap_sub_const hf]
    calc
      _ ≤ ρ x * f x := hineq x
      _ ≤ ρ x * (f x - f y) :=
        mul_le_mul_of_nonneg_left (by linarith only [hy']) (hρ x).1
      _ ≤ _ := mul_le_mul_of_nonneg_right (hρ x).2 (hm x)
  have hp : ∃ x, 0 < f x - f y := by
    by_contra! hn
    have he : f = fun _ => f y := funext fun x =>
      le_antisymm (sub_nonpos.mp (hn x)) (hy x)
    obtain ⟨z,hz⟩ := hs
    have hz' : 0 ≤ Δ f z := by rw [he]; simp [Δ, d_const]
    have hfy : f z = f y := congrFun he z
    exact (hz'.trans_lt hz).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (hρ z).1 (hfy.le.trans hy'))
  have hc := strong_pos (hf.sub (contDiff_const (c := f y))) 1 (by norm_num) hm hx hp y
  simp at hc

lemma d_pow {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ z, 0 < f z) (p : ℝ) (v : ℂ) :
    d v (fun z => f z ^ p) = fun z => d v f z * p * f z ^ (p-1) := by
  funext z
  have hp : ContDiff ℝ ∞ (fun z => f z ^ p) :=
    hf.rpow_const_of_ne (fun x => (hpos x).ne')
  simpa using (d_line hp v z 0).unique
    ((d_line hf v z 0).rpow_const (p := p) (Or.inl (hpos _).ne'))

lemma dd_pow {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ z, 0 < f z) (p : ℝ) (v z : ℂ) :
    d v (d v (fun w => f w ^ p)) z =
      d v (d v f) z * p * f z ^ (p-1) +
        p * (p-1) * f z ^ (p-1-1) * (d v f z)^2 := by
  have hp : ContDiff ℝ ∞ (fun z => f z ^ (p-1)) :=
    hf.rpow_const_of_ne (fun x => (hpos x).ne')
  rw [d_pow hf hpos, d_mul ((smooth_d hf v).mul contDiff_const) hp,
    d_mul (smooth_d hf v) contDiff_const, d_const, d_pow hf hpos]
  ring

def gradSq (f : ℂ → ℝ) (z : ℂ) := (d 1 f z)^2 + (d Complex.I f z)^2

lemma lap_pow {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ z, 0 < f z) (p : ℝ) (z : ℂ) :
    Δ (fun w => f w ^ p) z =
      Δ f z * p * f z ^ (p-1) +
        p * (p-1) * f z ^ (p-1-1) * gradSq f z := by
  unfold Δ gradSq
  rw [dd_pow hf hpos, dd_pow hf hpos]
  ring

lemma lap_zero_of_grad_zero {f : ℂ → ℝ} (h : ∀ z, gradSq f z = 0) :
    ∀ z, Δ f z = 0 := by
  have h1 : d 1 f = fun _ => 0 := by
    funext z
    have hx := h z
    unfold gradSq at hx
    nlinarith [sq_nonneg (d Complex.I f z)]
  have hI : d Complex.I f = fun _ => 0 := by
    funext z
    have hx := h z
    unfold gradSq at hx
    nlinarith [sq_nonneg (d 1 f z)]
  intro z
  simp [Δ, h1, hI, d_const]

lemma lap_potential {D : ℂ → ℝ} {s : ℝ} (hs : 1 < s) (hD : ContDiff ℝ ∞ D)
    (hpos : ∀ z, 0 < D z) (z : ℂ) (ρ E : ℝ) (he : Δ D z = s * ρ * D z - 2 * E) :
    Δ (fun w => s/2 * D w ^ (1/s)) z =
      ρ * (s/2 * D z ^ (1/s)) - D z ^ (1/s-1) * E -
        ((1-1/s)/2 * D z ^ (1/s-1-1)) * gradSq D z := by
  have hp : ContDiff ℝ ∞ (fun z => D z ^ (1/s)) :=
    hD.rpow_const_of_ne (fun x => (hpos x).ne')
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hd := hpos z
  rw [lap_cmul hp, lap_pow hD hpos, he, Real.rpow_sub_one hd.ne' (1/s)]
  field_simp
  ring

lemma upper_barrier {D B ρ E : ℂ → ℝ} {s : ℝ} (hs : 1 < s) (hD : ContDiff ℝ ∞ D)
    (hB : ContDiff ℝ ∞ B) (hpos : ∀ z, 0 < D z) (hρ : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1)
    (hDρ : ∀ z, D z = 1 - ρ z) (hE : ∀ z, 0 ≤ E z)
    (hlD : Tendsto D (cocompact ℂ) (𝓝 0)) (hlB : Tendsto B (cocompact ℂ) (𝓝 0))
    (hDE : ∀ z, Δ D z = s * ρ z * D z - 2 * E z)
    (hBE : ∀ z, ρ z * B z - Δ B z ≤ E z) :
    ∀ z, B z < s/2 * D z ^ (1/s) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hp : 0 < 1/s := one_div_pos.mpr hs0
  have hp1 : 1/s < 1 := (div_lt_one hs0).mpr hs
  let W := fun z => s/2 * D z ^ (1/s) - B z
  let C := fun z => (1-1/s)/2 * D z ^ (1/s-1-1)
  let T := fun z => (D z ^ (1/s-1)-1)*E z
  have hP : ContDiff ℝ ∞ (fun z => s/2 * D z ^ (1/s)) :=
    contDiff_const.mul (hD.rpow_const_of_ne (fun z => (hpos z).ne'))
  have hW : ContDiff ℝ ∞ W := hP.sub hB
  have hlim : Tendsto W (cocompact ℂ) (𝓝 0) := by
    have hp' : Tendsto (fun z => D z ^ (1/s)) (cocompact ℂ) (𝓝 (0 ^ (1/s))) :=
      hlD.rpow_const (Or.inr hp.le)
    simpa only [W, Real.zero_rpow hp.ne', mul_zero, sub_zero] using (hp'.const_mul (s/2)).sub hlB
  have hC (z : ℂ) : 0 < C z :=
    mul_pos (half_pos (sub_pos.mpr hp1)) (Real.rpow_pos_of_pos (hpos z) _)
  have hT (z : ℂ) : 0 ≤ T z := by
    have hDz : D z ≤ 1 := by linarith [hDρ z, (hρ z).1]
    have hc : (1:ℝ) ≤ D z ^ (1/s - 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (hpos z) hDz (sub_nonpos.mpr hp1.le)
    exact mul_nonneg (sub_nonneg.mpr hc) (hE z)
  have hG (z : ℂ) : 0 ≤ gradSq D z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hwb (z : ℂ) : Δ W z ≤ ρ z * W z - T z - C z * gradSq D z := by
    unfold W T C
    rw [lap_sub hP hB, lap_potential hs hD hpos z (ρ z) (E z) (hDE z)]
    linarith only [hBE z]
  have hineq (z : ℂ) : Δ W z ≤ ρ z * W z := by
    linarith only [hwb z, hT z, mul_nonneg (hC z).le (hG z)]
  have hstrict : ∃ z, Δ W z < ρ z * W z := by
    by_contra! hn
    have hgz (z : ℂ) : gradSq D z = 0 := by
      apply le_antisymm _ (hG z)
      apply nonpos_of_mul_nonpos_right _ (hC z)
      linarith only [hn z, hwb z, hT z]
    obtain ⟨z,hz⟩ := (hlD.eventually (gt_mem_nhds zero_lt_one)).exists
    have hρz : 0 < ρ z := by linarith [hDρ z]
    have hEz : 0 < E z := by
      linarith only [hDE z, lap_zero_of_grad_zero hgz z,
        mul_pos (mul_pos hs0 hρz) (hpos z)]
    have hpz : (1:ℝ) < D z ^ (1/s-1) := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (hpos z) hz (sub_neg.mpr hp1)
    have hTz : 0 < T z := mul_pos (sub_pos.mpr hpz) hEz
    linarith only [hwb z, hn z, hTz, mul_nonneg (hC z).le (hG z)]
  intro z
  exact sub_pos.mp (strong_pos_tail hW hρ hlim hineq hstrict z)

lemma barrier {D B ρ E : ℂ → ℝ} {s : ℝ} (hs : 1 < s) (hD : ContDiff ℝ ∞ D)
    (hB : ContDiff ℝ ∞ B) (hpos : ∀ z, 0 ≤ D z) (hρ : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1)
    (hDρ : ∀ z, D z = 1 - ρ z) (hE : ∀ z, 0 ≤ E z)
    (hlD : Tendsto D (cocompact ℂ) (𝓝 0)) (hlB : Tendsto B (cocompact ℂ) (𝓝 0))
    (hDE : ∀ z, Δ D z = s * ρ z * D z - 2 * E z)
    (hBE : ∀ z, |ρ z * B z - Δ B z| ≤ E z) (hne : ∃ z, 0 < D z) :
    ∀ z, |B z| < s/2 * D z ^ (1/s) := by
  have hs0 := zero_lt_one.trans hs
  have hineq (z : ℂ) : Δ D z ≤ s * D z := by
    rw [hDE]
    exact (sub_le_self _ (by linarith [hE z])).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs0.le (hρ z).2) (hpos z))
  have hpos' := strong_pos hD s hs0.le hpos hineq hne
  intro z
  have hupper := upper_barrier hs hD hB hpos' hρ hDρ hE hlD hlB hDE
    (fun x => (abs_le.mp (hBE x)).2) z
  have hlow : (-1) * B z < s/2 * D z ^ (1/s) := by
    apply upper_barrier hs hD (contDiff_const.mul hB) hpos' hρ hDρ hE hlD _ hDE _ z
    · simpa using hlB.const_mul (-1 : ℝ)
    · intro x
      rw [lap_cmul hB]
      linarith only [(abs_le.mp (hBE x)).1]
  exact abs_lt.mpr ⟨by linarith only [hlow], hupper⟩

lemma stationary (H : ℝ → ℂ → ℝ) (L : ℂ → ℝ)
    (hH : ContDiff ℝ ∞ H.uncurry) (h0 : Integrable (H 0))
    (hL : ∀ z, HasDerivAt (fun t => H t z) (L z) 0)
    {K : Set ℂ} (hK : IsCompact K)
    (hout : ∀ z ∉ K, ∀ t, H t z = H 0 z)
    (hmin : ∀ t, Integrable (H t) → (∫ z, H 0 z) ≤ ∫ z, H t z) :
    (∫ z, L z) = 0 := by
  have hcont (t : ℝ) : Continuous (H t) :=
    hH.continuous.comp (continuous_const.prodMk continuous_id)
  have hloc : IsLocalMin (fun t => ∫ z in K, H t z) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have hK' : HasCompactSupport (fun z => H t z - H 0 z) :=
      HasCompactSupport.intro hK (fun z hz => sub_eq_zero.mpr (hout z hz t))
    have hdiff := ((hcont t).sub (hcont 0)).integrable_of_hasCompactSupport (μ := volume) hK'
    have ht : Integrable (H t) := by
      simpa only [sub_add_cancel] using hdiff.add h0
    have he := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := K) (f := fun z => H t z - H 0 z) (fun z hz => sub_eq_zero.mpr (hout z hz t))
    rw [integral_sub ht.integrableOn h0.integrableOn, integral_sub ht h0] at he
    exact sub_nonneg.mp (he.symm ▸ sub_nonneg.mpr (hmin t ht))
  have he := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := H) (x₀ := 0)
    (u := Set.univ) Filter.univ_mem hK (hK.measure_lt_top (μ := volume)).ne
    (Subset.refl K) ((hH.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn)
  have iz := he.fderiv.symm.trans hloc.fderiv_eq_zero
  have hlz (z : ℂ) (hz : z ∉ K) : L z = 0 := by
    have h := hL z
    rw [show (fun t => H t z) = (fun _ => H 0 z) from funext (hout z hz)] at h
    exact h.unique (hasDerivAt_const _ _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hlz]
  let e := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry
  apply e.injective
  rw [map_zero, ← e.integral_comp_comm]
  have hfd (z : ℂ) : e (L z) = fderiv ℝ (fun t => H t z) 0 :=
    (hL z).hasFDerivAt.fderiv.symm
  simp_rw [hfd]
  exact iz

lemma d_cpt {φ : ℂ → ℝ} (hφ : HasCompactSupport φ) (v : ℂ) :
    HasCompactSupport (d v φ) :=
  (hφ.fderiv ℝ).comp_left (g := fun A : ℂ →L[ℝ] ℝ => A v) rfl

lemma test_zero {f : ℂ → ℝ} (hf : Continuous f)
    (h : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∫ z, φ z * f z) = 0) :
    ∀ z, f z = 0 := by
  have he : f = fun _ => 0 := (hf.ae_eq_iff_eq volume continuous_const).mp
    (ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable h)
  exact congrFun he

lemma test_int {φ f : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : Continuous f) : Integrable (fun z => φ z * f z) :=
  (hφ.continuous.mul hf).integrable_of_hasCompactSupport hc.mul_right

lemma ibp {φ f : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    (∫ z, φ z * d v f z) = -∫ z, d v φ z * f z :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (test_int (smooth_d hφ v) (d_cpt hc v) hf.continuous)
    (test_int hφ hc (smooth_d hf v).continuous)
    (test_int hφ hc hf.continuous) (fun z _ => hφ.differentiable (by simp) z)
    (fun z _ => hf.differentiable (by simp) z)

def mag (a b : ℂ → ℝ) (z : ℂ) := d 1 b z - d Complex.I a z

def cov (v : ℂ) (u : ℂ → ℂ) (a : ℂ → ℝ) (z : ℂ) :=
  d v u z - Complex.I * (a z : ℂ) * u z

def deficit (u : ℂ → ℂ) (z : ℂ) := 1 - ‖u z‖ ^ 2

def kinetic (u : ℂ → ℂ) (a b : ℂ → ℝ) (z : ℂ) :=
  ‖cov 1 u a z‖ ^ 2 + ‖cov Complex.I u b z‖ ^ 2

def density (s : ℝ) (u : ℂ → ℂ) (a b : ℂ → ℝ) (z : ℂ) :=
  (kinetic u a b z + mag a b z ^ 2 + s * deficit u z ^ 2 / 4) / 2

def current (v : ℂ) (u : ℂ → ℂ) (a : ℂ → ℝ) (z : ℂ) :=
  (conj (u z) * cov v u a z).im

def minimizing (s : ℝ) (u : ℂ → ℂ) (a b : ℂ → ℝ) :=
  ∀ (v : ℂ → ℂ) (p q : ℂ → ℝ), ContDiff ℝ ∞ v → ContDiff ℝ ∞ p →
    ContDiff ℝ ∞ q → Integrable (density s v p q) →
    (∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → u z = v z ∧ a z = p z ∧ b z = q z) →
    (∫ z, density s u a b z) ≤ ∫ z, density s v p q z

variable {u v : ℂ → ℂ} {a b p q : ℂ → ℝ} {s : ℝ}

lemma smooth_mag (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (mag a b) :=
  (smooth_d hb 1).sub (smooth_d ha Complex.I)

lemma smooth_cov (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (w : ℂ) :
    ContDiff ℝ ∞ (cov w u a) :=
  (smooth_d hu w).sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ha)).mul hu)

lemma smooth_deficit (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (deficit u) :=
  contDiff_const.sub (smooth_N hu)

lemma smooth_kinetic (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (kinetic u a b) :=
  (smooth_N (smooth_cov hu ha 1)).add (smooth_N (smooth_cov hu hb Complex.I))

lemma smooth_current (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (w : ℂ) :
    ContDiff ℝ ∞ (current w u a) :=
  Complex.imCLM.contDiff.comp
    ((Complex.conjCLE.contDiff.comp hu).mul (smooth_cov hu ha w))

def uc (u v : ℂ → ℂ) (t : ℝ) := fun z => u z + (t:ℂ) * v z
def ur (a p : ℂ → ℝ) (t : ℝ) := fun z => a z + t * p z

lemma smooth_uc (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (t : ℝ) :
    ContDiff ℝ ∞ (uc u v t) := hu.add (contDiff_const.mul hv)

lemma smooth_ur (ha : ContDiff ℝ ∞ a) (hp : ContDiff ℝ ∞ p) (t : ℝ) :
    ContDiff ℝ ∞ (ur a p t) := ha.add (contDiff_const.mul hp)

lemma d_uc (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (t : ℝ) (w : ℂ) :
    d w (uc u v t) = uc (d w u) (d w v) t := by
  unfold uc
  rw [d_add hu (contDiff_const.mul hv), d_cmul hv]

lemma d_ur (ha : ContDiff ℝ ∞ a) (hp : ContDiff ℝ ∞ p) (t : ℝ) (w : ℂ) :
    d w (ur a p t) = ur (d w a) (d w p) t := by
  unfold ur
  rw [d_add ha (contDiff_const.mul hp), d_cmul hp]

lemma joint_uc (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x : ℝ × ℂ => uc u v x.1 x.2) :=
  (hu.comp contDiff_snd).add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (hv.comp contDiff_snd))

lemma joint_ur (ha : ContDiff ℝ ∞ a) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (fun x : ℝ × ℂ => ur a p x.1 x.2) :=
  (ha.comp contDiff_snd).add (contDiff_fst.mul (hp.comp contDiff_snd))

lemma joint_cov (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p) (w : ℂ) :
    ContDiff ℝ ∞ (fun x : ℝ × ℂ => cov w (uc u v x.1) (ur a p x.1) x.2) := by
  simp only [cov, d_uc hu hv]
  exact (joint_uc (smooth_d hu w) (smooth_d hv w)).sub
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (joint_ur ha hp))).mul
       (joint_uc hu hv))

lemma joint_density (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (s : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => density s (uc u v t) (ur a p t) (ur b q t))) := by
  have hB : ContDiff ℝ ∞ (fun x : ℝ × ℂ => mag (ur a p x.1) (ur b q x.1) x.2) := by
    simp only [mag, d_ur ha hp, d_ur hb hq]
    exact (joint_ur (smooth_d hb 1) (smooth_d hq 1)).sub
      (joint_ur (smooth_d ha Complex.I) (smooth_d hp Complex.I))
  have hX := (joint_cov hu ha hv hp 1).norm_sq ℝ
  have hY := (joint_cov hu hb hv hq Complex.I).norm_sq ℝ
  have hD : ContDiff ℝ ∞ (fun x : ℝ × ℂ => deficit (uc u v x.1) x.2) :=
    contDiff_const.sub ((joint_uc hu hv).norm_sq ℝ)
  exact (((hX.add hY).add (hB.pow 2)).add
    ((contDiff_const.mul (hD.pow 2)).div_const 4)).div_const 2

lemma uc_zero (u v : ℂ → ℂ) : uc u v 0 = u := by
  funext z
  simp [uc]

lemma ur_zero (a p : ℂ → ℝ) : ur a p 0 = a := by
  funext z
  simp [ur]

lemma vary_uc (u v : ℂ → ℂ) (z : ℂ) :
    HasDerivAt (fun t => uc u v t z) (v z) 0 := by
  simpa only [uc, Complex.ofReal_one, one_mul] using! (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (v z)).const_add (u z))

lemma vary_ur (a p : ℂ → ℝ) (z : ℂ) :
    HasDerivAt (fun t => ur a p t z) (p z) 0 := by
  simpa only [ur, one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (p z)).const_add (a z))

lemma vary_cov (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (a p : ℂ → ℝ) (w z : ℂ) :
    HasDerivAt (fun t => cov w (uc u v t) (ur a p t) z)
      (cov w v a z - Complex.I*(p z:ℂ)*u z) 0 := by
  have h := (vary_uc (d w u) (d w v) z).sub
    (((vary_ur a p z).ofReal_comp.const_mul Complex.I).mul (vary_uc u v z))
  simp only [cov, d_uc hu hv, uc_zero, ur_zero] at h ⊢
  convert h using 1
  ring

lemma vary_mag (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (z : ℂ) :
    HasDerivAt (fun t => mag (ur a p t) (ur b q t) z) (mag p q z) 0 := by
  simp only [mag, d_ur ha hp, d_ur hb hq]
  exact (vary_ur (d 1 b) (d 1 q) z).sub (vary_ur (d Complex.I a) (d Complex.I p) z)

def variation (s : ℝ) (u : ℂ → ℂ) (a b : ℂ → ℝ)
    (v : ℂ → ℂ) (p q : ℂ → ℝ) (z : ℂ) :=
  ((cov 1 v a z - Complex.I*(p z:ℂ)*u z)*conj (cov 1 u a z)).re +
  ((cov Complex.I v b z - Complex.I*(q z:ℂ)*u z)*conj (cov Complex.I u b z)).re +
  mag a b z * mag p q z - s/2 * deficit u z * (v z * conj (u z)).re

lemma vary_density (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (s : ℝ) (z : ℂ) :
    HasDerivAt (fun t => density s (uc u v t) (ur a p t) (ur b q t) z)
      (variation s u a b v p q z) 0 := by
  have hX := (vary_cov hu hv a p 1 z).norm_sq
  have hY := (vary_cov hu hv b q Complex.I z).norm_sq
  have hB := (vary_mag ha hb hp hq z).pow 2
  have hD := ((vary_uc u v z).norm_sq.const_sub 1).pow 2
  have h := (((hX.add hY).add hB).add ((hD.const_mul s).div_const 4)).div_const 2
  simp only [uc_zero, ur_zero, Complex.inner, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  convert h using 1
  · rfl
  unfold variation deficit
  ring

lemma first_variation (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hI : Integrable (density s u a b)) (hm : minimizing s u a b)
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hvc : HasCompactSupport v) (hpc : HasCompactSupport p) (hqc : HasCompactSupport q) :
    (∫ z, variation s u a b v p q z) = 0 := by
  let K := tsupport v ∪ tsupport p ∪ tsupport q
  have hK : IsCompact K := (IsCompact.union hvc hpc).union hqc
  have hout (z : ℂ) (hz : z ∉ K) :
      v z = 0 ∧ p z = 0 ∧ q z = 0 ∧ (∀ w, d w v z = 0) ∧
      (∀ w, d w p z = 0) ∧ (∀ w, d w q z = 0) := by
    have hvz : z ∉ tsupport v := fun h => hz (.inl (.inl h))
    have hpz : z ∉ tsupport p := fun h => hz (.inl (.inr h))
    have hqz : z ∉ tsupport q := fun h => hz (.inr h)
    refine ⟨image_eq_zero_of_notMem_tsupport hvz, image_eq_zero_of_notMem_tsupport hpz,
      image_eq_zero_of_notMem_tsupport hqz, ?_, ?_, ?_⟩
    · simp [d, fderiv_of_notMem_tsupport ℝ hvz]
    · simp [d, fderiv_of_notMem_tsupport ℝ hpz]
    · simp [d, fderiv_of_notMem_tsupport ℝ hqz]
  refine stationary _ _ (joint_density hu ha hb hv hp hq s) ?_
    (vary_density hu ha hb hv hp hq s) hK ?_ ?_
  · simpa only [uc_zero, ur_zero] using hI
  · intro z hz t
    obtain ⟨hv0,hp0,hq0,hv',hp',hq'⟩ := hout z hz
    simp only [density, kinetic, mag, cov, deficit, d_uc hu hv, d_ur ha hp, d_ur hb hq]
    simp [uc, ur, hv0, hp0, hq0, hv', hp', hq']
  · intro t ht
    rw [uc_zero, ur_zero, ur_zero]
    apply hm _ _ _ (smooth_uc hu hv t) (smooth_ur ha hp t) (smooth_ur hb hq t) ht
    obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
    refine ⟨|R|+1, by positivity, fun z hz => ?_⟩
    have hz' : z ∉ K := by
      intro h
      linarith [hR z h, le_abs_self R]
    obtain ⟨hv0,hp0,hq0,_⟩ := hout z hz'
    simp [uc, ur, hv0, hp0, hq0]

lemma divergence_test {f g h : ℂ → ℝ} (hf : Continuous f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h)
    (ht : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, φ z * f z + d 1 φ z * g z + d Complex.I φ z * h z) = 0) :
    ∀ z, f z - d 1 g z - d Complex.I h z = 0 := by
  apply test_zero ((hf.sub (smooth_d hg 1).continuous).sub (smooth_d hh Complex.I).continuous)
  intro φ hφ hc
  have he := ht φ hφ hc
  have h0 := test_int hφ hc hf
  have h1 := test_int (smooth_d hφ 1) (d_cpt hc 1) hg.continuous
  have h2 := test_int (smooth_d hφ Complex.I) (d_cpt hc Complex.I) hh.continuous
  have h1' := test_int hφ hc (smooth_d hg 1).continuous
  have h2' := test_int hφ hc (smooth_d hh Complex.I).continuous
  have h01 : Integrable (fun z => φ z * f z + d 1 φ z * g z) := h0.add h1
  have h01' : Integrable (fun z => φ z * f z - φ z * d 1 g z) := h0.sub h1'
  rw [integral_add h01 h2, integral_add h0 h1] at he
  simp only [Pi.sub_apply, mul_sub]
  rw [integral_sub h01' h2', integral_sub h0 h1', ibp hφ hc hg, ibp hφ hc hh]
  simpa only [sub_neg_eq_add] using he

lemma mag_equations (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hI : Integrable (density s u a b)) (hm : minimizing s u a b) :
    d Complex.I (mag a b) = current 1 u a ∧
    d 1 (mag a b) = fun z => (-1) * current Complex.I u b z := by
  have hz : ContDiff ℝ ∞ (fun _ : ℂ => (0 : ℝ)) := contDiff_const
  have hzc : ContDiff ℝ ∞ (fun _ : ℂ => (0 : ℂ)) := contDiff_const
  have hc : HasCompactSupport (fun _ : ℂ => (0 : ℝ)) := HasCompactSupport.zero
  have hcc : HasCompactSupport (fun _ : ℂ => (0 : ℂ)) := HasCompactSupport.zero
  have hB := smooth_mag ha hb
  constructor
  · have h := divergence_test (f := fun z => (-1)*current 1 u a z)
        (h := fun z => (-1)*mag a b z)
        (continuous_const.mul (smooth_current hu ha 1).continuous) hz
        (contDiff_const.mul hB)
    have htest := h (by
      intro φ hφ hφc
      have he := first_variation hu ha hb hI hm hzc hφ hz hcc hφc hc
      refine Eq.trans ?_ he
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      simp [variation, current, cov, mag, d_const, Complex.mul_re, Complex.mul_im]
      ring)
    rw [d_cmul hB, d_const] at htest
    funext z
    linarith only [htest z]
  · have h := divergence_test (f := fun z => (-1)*current Complex.I u b z)
        (continuous_const.mul (smooth_current hu hb Complex.I).continuous) hB hz
    have htest := h (by
      intro φ hφ hφc
      have he := first_variation hu ha hb hI hm hzc hz hφ hcc hc hφc
      refine Eq.trans ?_ he
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      simp [variation, current, cov, mag, d_const, Complex.mul_re, Complex.mul_im]
      ring)
    rw [d_const] at htest
    funext z
    linarith only [htest z]

lemma d_deficit (hu : ContDiff ℝ ∞ u) (w : ℂ) :
    d w (deficit u) = fun z => -(2*((u z).re * (d w u z).re + (u z).im * (d w u z).im)) := by
  unfold deficit
  rw [d_sub contDiff_const (smooth_N hu), d_const, d_N hu]
  simp

lemma vary_amp (hu : ContDiff ℝ ∞ u) (a b : ℂ → ℝ) (s : ℝ)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : ℂ) :
    φ z * (kinetic u a b z - s/2 * deficit u z * ‖u z‖^2) +
      d 1 φ z * ((-1/2) * d 1 (deficit u) z) +
      d Complex.I φ z * ((-1/2) * d Complex.I (deficit u) z) =
    variation s u a b (fun x => (φ x : ℂ) * u x) (fun _ => 0) (fun _ => 0) z := by
  have hφ' : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  simp only [variation, kinetic, cov, mag, d_deficit hu, d_mul hφ' hu, d_ofReal hφ, d_const]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

lemma deficit_equation (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hI : Integrable (density s u a b)) (hm : minimizing s u a b) :
    ∀ z, Δ (deficit u) z = s * ‖u z‖^2 * deficit u z - 2 * kinetic u a b z := by
  have hD := smooth_deficit hu
  have hf : Continuous (fun z => kinetic u a b z - s/2 * deficit u z * ‖u z‖^2) :=
    (smooth_kinetic hu ha hb).continuous.sub
      ((continuous_const.mul hD.continuous).mul (smooth_N hu).continuous)
  have htest := divergence_test hf (g := fun z => (-1/2) * d 1 (deficit u) z)
    (h := fun z => (-1/2) * d Complex.I (deficit u) z)
    (contDiff_const.mul (smooth_d hD 1)) (contDiff_const.mul (smooth_d hD Complex.I)) (by
      intro φ hφ hc
      have hφ' : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
      have hc' : HasCompactSupport (fun x => (φ x : ℂ)) := hc.comp_left (g := Complex.ofReal) rfl
      simp_rw [vary_amp hu a b s hφ]
      exact first_variation hu ha hb hI hm (hφ'.mul hu) contDiff_const contDiff_const
        hc'.mul_right HasCompactSupport.zero HasCompactSupport.zero)
  rw [d_cmul (smooth_d hD 1), d_cmul (smooth_d hD Complex.I)] at htest
  intro z
  unfold Δ
  linarith only [htest z]

lemma d_conj (hu : ContDiff ℝ ∞ u) (w : ℂ) :
    d w (fun z => conj (u z)) = fun z => conj (d w u z) := by
  have hc : ContDiff ℝ ∞ (fun z => conj (u z)) := Complex.conjCLE.contDiff.comp hu
  funext z
  simpa using (d_line hc w z 0).unique
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (d_line hu w z 0))

lemma d_cov (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (w v : ℂ) :
    d w (cov v u a) = fun z => d w (d v u) z -
      (Complex.I * (d w a z : ℝ) * u z + Complex.I * (a z:ℂ) * d w u z) := by
  have ha' : ContDiff ℝ ∞ (fun z => (a z : ℂ)) := Complex.ofRealCLM.contDiff.comp ha
  unfold cov
  rw [d_sub (smooth_d hu v) ((contDiff_const.mul ha').mul hu),
    d_mul (contDiff_const.mul ha') hu, d_cmul ha', d_ofReal ha]

lemma d_current (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (w v : ℂ) :
    d w (current v u a) = fun z =>
      (conj (d w u z) * cov v u a z + conj (u z) * d w (cov v u a) z).im := by
  have hc : ContDiff ℝ ∞ (fun z => conj (u z)) := Complex.conjCLE.contDiff.comp hu
  unfold current
  rw [d_im (hc.mul (smooth_cov hu ha v)), d_mul hc (smooth_cov hu ha v), d_conj hu]

lemma mag_curl (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hI : Integrable (density s u a b)) (hm : minimizing s u a b)
    (z : ℂ) :
    ‖u z‖^2 * mag a b z - Δ (mag a b) z =
      2 * (conj (cov 1 u a z) * cov Complex.I u b z).im := by
  obtain ⟨h1,h2⟩ := mag_equations hu ha hb hI hm
  unfold Δ
  rw [h2, h1, d_cmul (smooth_current hu hb Complex.I), d_current hu hb,
    d_current hu ha, d_cov hu hb, d_cov hu ha]
  simp [d_symm hu 1 Complex.I z, cov, mag, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

lemma mag_estimate (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hI : Integrable (density s u a b)) (hm : minimizing s u a b)
    (z : ℂ) :
    |‖u z‖^2 * mag a b z - Δ (mag a b) z| ≤ kinetic u a b z := by
  rw [mag_curl hu ha hb hI hm z, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_mul, Complex.norm_conj]
  unfold kinetic
  nlinarith [sq_nonneg (‖cov 1 u a z‖ - ‖cov Complex.I u b z‖)]

lemma bound_of_minimizing (hs : 1 < s) (hu : ContDiff ℝ ∞ u)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hI : Integrable (density s u a b))
    (hm : minimizing s u a b) (hunit : ∀ z, ‖u z‖ ≤ 1)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      |‖u z‖-1| < ε ∧ |mag a b z| < ε)
    (hdeg : (∫ z, (mag a b z * (1-‖u z‖^2) +
      2 * (conj (cov 1 u a z) * cov Complex.I u b z).im) / (2*Real.pi)) ≠ 0) :
    ∀ z, |mag a b z| < s/2 * deficit u z ^ (1/s) := by
  have hρ (z : ℂ) : 0 ≤ ‖u z‖^2 ∧ ‖u z‖^2 ≤ 1 :=
    ⟨sq_nonneg _, by nlinarith [hunit z, norm_nonneg (u z)]⟩
  have hD (z : ℂ) : 0 ≤ deficit u z := sub_nonneg.mpr (hρ z).2
  have hE (z : ℂ) : 0 ≤ kinetic u a b z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hde := deficit_equation hu ha hb hI hm
  have hne : ∃ z, 0 < deficit u z := by
    by_contra! hn
    have hDz : deficit u = fun _ => 0 := funext (fun z => le_antisymm (hn z) (hD z))
    have hX (z : ℂ) : cov 1 u a z = 0 := by
      have ht' := hde z
      rw [hDz] at ht'
      simp [Δ, d_const, kinetic] at ht'
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg (‖cov Complex.I u b z‖)]
    apply hdeg
    have h1 (z : ℂ) : 1 - ‖u z‖^2 = 0 := congrFun hDz z
    simp [hX, h1]
  have hlimU : Tendsto (fun z => ‖u z‖) (cocompact ℂ) (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨R,_,hR⟩ := ht ε hε
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with z hz
    rw [Real.dist_eq]
    exact (hR z hz).1
  have hlimD : Tendsto (deficit u) (cocompact ℂ) (𝓝 0) := by
    change Tendsto (fun z => 1 - ‖u z‖^2) (cocompact ℂ) (𝓝 0)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hlimU.pow 2)
  have hlimB : Tendsto (mag a b) (cocompact ℂ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨R,_,hR⟩ := ht ε hε
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with z hz
    rw [Real.dist_eq, sub_zero]
    exact (hR z hz).2
  exact barrier hs (smooth_deficit hu) (smooth_mag ha hb) hD hρ (fun _ => rfl)
    hE hlimD hlimB hde (mag_estimate hu ha hb hI hm) hne

end
end MagneticBound

open MagneticBound

theorem Conjectures.EdgePublic.GeoSmoothDegreeIndependentMagneticBound : (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.1 ∧ ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.2.1 ∧ ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.2.2
let trunc := fun (U : Field) (z : ℂ) => if ‖U.1 z‖ ≤ 1 then U.1 z else U.1 z / (‖U.1 z‖:ℂ)
let dxT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*trunc U z
let dyT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*trunc U z
let dens := fun (ell : ℝ) (U : Field) (z : ℂ) => (‖X U z‖^2+‖Y U z‖^2+B U z^2+ell*(1-‖U.1 z‖^2)^2/4)/2
let en := fun ell U => ∫ z : ℂ, dens ell U z
let degreeDensity := fun (U : Field) (z : ℂ) => (B U z*(1-‖trunc U z‖^2)+2*Complex.im (starRingEnd ℂ (dxT U z)*dyT U z))/(2*Real.pi)
let deg := fun U => ∫ z : ℂ, degreeDensity U z

let tail := fun (U : Field) => ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → |‖U.1 z‖-1| < ε ∧ |B U z| < ε
let sameTail := fun (U V : Field) => ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → U.1 z = V.1 z ∧ U.2.1 z = V.2.1 z ∧ U.2.2 z = V.2.2 z
let localMin := fun (s : ℝ) (U : Field) => ∀ V : Field, ok V → MeasureTheory.Integrable (dens s V) → sameTail U V → en s U ≤ en s V
∀ (s : ℝ) (U : Field), 1 < s → ok U → MeasureTheory.Integrable (dens s U) → MeasureTheory.Integrable (degreeDensity U) → (∃ n : ℤ, n ≠ 0 ∧ deg U = (n:ℝ)) → (∀ z, ‖U.1 z‖ ≤ 1) → tail U → localMin s U → ∀ z : ℂ, |B U z| < s/2*Real.rpow (1-‖U.1 z‖^2) (1/s))) := by
  classical
  intro Field dx dy B X Y ok trunc dxT dyT dens en degreeDensity deg tail sameTail localMin
    s U hs hreg hI _ hdeg hunit ht hm
  obtain ⟨hu,ha,hb⟩ := hreg
  have hMag : B U = mag U.2.1 U.2.2 := by
    funext z
    simp only [B, dx, dy, mag, d_one hb, d_I ha]
  have hden (V : Field) (hV : ok V) : dens s V = density s V.1 V.2.1 V.2.2 := by
    obtain ⟨hV₁,hV₂,hV₃⟩ := hV
    funext z
    simp only [density, kinetic, cov, mag, deficit, dens, X, Y, B, dx, dy,
      d_one hV₁, d_I hV₁, d_one hV₃, d_I hV₂]
  have hdenU := hden U ⟨hu,ha,hb⟩
  rw [hdenU] at hI
  have hmin : minimizing s U.1 U.2.1 U.2.2 := by
    intro v p q hv hp hq hIv hsame
    let V : Field := (v,p,q)
    have hV : ok V := ⟨hv,hp,hq⟩
    have hIv' : Integrable (dens s V) := by rw [hden V hV]; exact hIv
    have h := hm V hV hIv' hsame
    unfold en at h
    rw [hdenU, hden V hV] at h
    exact h
  unfold tail at ht
  rw [hMag] at ht ⊢
  apply bound_of_minimizing hs hu ha hb hI hmin hunit ht
  obtain ⟨n,hn,he⟩ := hdeg
  have htr : trunc U = U.1 := by
    funext z
    simp [trunc, hunit z]
  have hdx : dxT U = cov 1 U.1 U.2.1 := by
    funext z
    simp only [dxT, htr, cov, d_one hu]
  have hdy : dyT U = cov Complex.I U.1 U.2.2 := by
    funext z
    simp only [dyT, htr, cov, d_I hu]
  unfold deg degreeDensity at he
  rw [htr, hdx, hdy, hMag] at he
  exact he.trans_ne (by exact_mod_cast hn)

