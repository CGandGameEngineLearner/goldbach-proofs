import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.Defs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.HomogDefs

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- Smooth local orthogonal Fermi chart near a point of `frontier Ω`. -/
structure FermiChart (Ω : Set ℂ) where
  p₀ : ℂ
  e_n : ℂ
  he_n : ‖e_n‖ = 1
  ρ : ℝ
  δ : ℝ
  hρ : 0 < ρ
  hδ : 0 < δ
  r_cov : ℝ
  hr_cov : 0 < r_cov
  g : ℝ → ℝ
  hg_cd : ContDiffOn ℝ smTop g (Set.Ioo (-2 * ρ) (2 * ρ))
  hg_slope : ∀ s ∈ Set.Icc (-ρ) ρ, |deriv g s| ≤ 1 / 100
  hM_α : ℝ
  hhM_α : 1 ≤ hM_α

namespace FermiChart

variable {Ω : Set ℂ} (c : FermiChart Ω)

/-- Unit tangent `e_t = i e_n`. -/
noncomputable def e_t : ℂ := Complex.I * c.e_n

/-- Curve speed `v(s) = √(1 + g'(s)²)`. -/
noncomputable def v (s : ℝ) : ℝ := Real.sqrt (1 + deriv c.g s ^ 2)

/-- Unit inward normal `ν(s) = (e_n - g'(s) e_t) / v(s)`. -/
noncomputable def nu (s : ℝ) : ℂ :=
  ((1 / c.v s : ℝ) : ℂ) * (c.e_n - ((deriv c.g s : ℝ) : ℂ) * c.e_t)

/-- Unit tangent `t̂(s) = i ν(s)`. -/
noncomputable def tauVec (s : ℝ) : ℂ := Complex.I * c.nu s

/-- Signed curvature `κ(s) = g''(s) / v(s)³`. -/
noncomputable def kappa (s : ℝ) : ℝ := deriv (deriv c.g) s / c.v s ^ 3

/-- Metric scale factor `α(s, τ) = (1 - τ κ(s)) v(s)`. -/
noncomputable def alpha (p : ℝ × ℝ) : ℝ := (1 - p.2 * c.kappa p.1) * c.v p.1

/-- Orthogonal Fermi map `Ψ(s, τ) = p₀ + g(s) e_n + s e_t + τ ν(s)`. -/
noncomputable def Psi (p : ℝ × ℝ) : ℂ :=
  c.p₀ + ((c.g p.1 : ℂ) * c.e_n + (p.1 : ℂ) * c.e_t) + (p.2 : ℂ) * c.nu p.1

lemma e_t_norm : ‖c.e_t‖ = 1 := by
  simp [e_t, c.he_n]

lemma v_ge_one (s : ℝ) : 1 ≤ c.v s :=
  Real.one_le_sqrt.mpr (by linarith only [sq_nonneg (deriv c.g s)])

lemma v_pos (s : ℝ) : 0 < c.v s := lt_of_lt_of_le one_pos (c.v_ge_one s)

lemma nu_norm (s : ℝ) : ‖c.nu s‖ = 1 := by
  have heq : c.e_n - ((deriv c.g s : ℝ) : ℂ) * c.e_t = (1 - Complex.I * ((deriv c.g s : ℝ) : ℂ)) * c.e_n := by
    dsimp [e_t]; ring
  rw [nu, norm_mul, heq, norm_mul, c.he_n, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr (c.v_pos s).le)]
  have h1 : ‖(1 : ℂ) - Complex.I * ((deriv c.g s : ℝ) : ℂ)‖ = c.v s := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [v, sq]
  rw [h1, one_div_mul_cancel (c.v_pos s).ne']

lemma tauVec_norm (s : ℝ) : ‖c.tauVec s‖ = 1 := by
  simp [tauVec, c.nu_norm s]

lemma tauVec_eq (s : ℝ) :
    c.tauVec s = ((1 / c.v s : ℝ) : ℂ) * (((deriv c.g s : ℝ) : ℂ) * c.e_n + c.e_t) := by
  dsimp [tauVec, nu, e_t]; ring_nf; rw [Complex.I_sq]; ring

lemma deriv_g_cd : ContDiffOn ℝ smTop (deriv c.g) (Set.Ioo (-2 * c.ρ) (2 * c.ρ)) := by
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  have h1 : ContDiffOn ℝ smTop (fun s => fderiv ℝ c.g s 1) (Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (c.hg_cd.fderiv_of_isOpen isOpen_Ioo (by rw [hsm]))
  refine h1.congr fun s hs => ?_
  have hd := (c.hg_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt smTop_ne_zero
  rw [← hd.hasFDerivAt.hasDerivAt.deriv]

lemma deriv2_g_cd : ContDiffOn ℝ smTop (deriv (deriv c.g)) (Set.Ioo (-2 * c.ρ) (2 * c.ρ)) := by
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  have h1 : ContDiffOn ℝ smTop (fun s => fderiv ℝ (deriv c.g) s 1) (Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (c.deriv_g_cd.fderiv_of_isOpen isOpen_Ioo (by rw [hsm]))
  refine h1.congr fun s hs => ?_
  have hd := (c.deriv_g_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt smTop_ne_zero
  rw [← hd.hasFDerivAt.hasDerivAt.deriv]

lemma v_cd : ContDiffOn ℝ smTop c.v (Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :=
  (contDiffOn_const.add (c.deriv_g_cd.pow 2)).sqrt fun s _ => by positivity

lemma kappa_cd : ContDiffOn ℝ smTop c.kappa (Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :=
  c.deriv2_g_cd.div (c.v_cd.pow 3) fun s _ => pow_ne_zero 3 (c.v_pos s).ne'

lemma nu_cd : ContDiffOn ℝ smTop c.nu (Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.div c.v_cd fun s _ => (c.v_pos s).ne')).mul
    (contDiffOn_const.sub ((Complex.ofRealCLM.contDiff.comp_contDiffOn c.deriv_g_cd).mul contDiffOn_const))

lemma alpha_cd : ContDiffOn ℝ smTop c.alpha (Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ) :=
  (contDiffOn_const.sub (contDiffOn_snd.mul (c.kappa_cd.comp (contDiffOn_fst (s := Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ)) fun _ hp => hp.1))).mul
    (c.v_cd.comp (contDiffOn_fst (s := Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ)) fun _ hp => hp.1)

lemma psi_cd : ContDiffOn ℝ smTop c.Psi (Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ) :=
  (contDiffOn_const.add
    (((Complex.ofRealCLM.contDiff.comp_contDiffOn (c.hg_cd.comp (contDiffOn_fst (s := Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ)) fun _ hp => hp.1)).mul contDiffOn_const).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_fst).mul contDiffOn_const))).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_snd).mul
      (c.nu_cd.comp (contDiffOn_fst (s := Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ)) fun _ hp => hp.1))

lemma hasDerivAt_nu {s : ℝ} (hs : s ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :
    HasDerivAt c.nu (-(c.kappa s * c.v s : ℂ) * c.tauVec s) s := by
  have hd_g' : HasDerivAt (deriv c.g) (deriv (deriv c.g) s) s :=
    ((c.deriv_g_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt smTop_ne_zero).hasDerivAt
  have hd_v : HasDerivAt c.v (deriv c.g s * deriv (deriv c.g) s / c.v s) s := by
    have h1 : HasDerivAt (fun r => 1 + deriv c.g r ^ 2) (2 * deriv c.g s * deriv (deriv c.g) s) s :=
      ((hd_g'.pow 2).const_add 1).congr_deriv (by ring)
    exact (h1.sqrt (by positivity)).congr_deriv (by dsimp [v]; field_simp [(c.v_pos s).ne'])
  have hd_inv : HasDerivAt (fun r => 1 / c.v r) (-(deriv c.g s * deriv (deriv c.g) s) / c.v s ^ 3) s := by
    have h1 : HasDerivAt (fun r => (c.v r)⁻¹) (-(c.v s ^ 2)⁻¹ * (deriv c.g s * deriv (deriv c.g) s / c.v s)) s :=
      (hasDerivAt_inv (c.v_pos s).ne').comp s hd_v
    have h2 : -(c.v s ^ 2)⁻¹ * (deriv c.g s * deriv (deriv c.g) s / c.v s) =
        -(deriv c.g s * deriv (deriv c.g) s) / c.v s ^ 3 := by
      field_simp [(c.v_pos s).ne']
    simpa only [one_div] using h1.congr_deriv h2
  have hd_vec : HasDerivAt (fun r => c.e_n - ((deriv c.g r : ℝ) : ℂ) * c.e_t)
      (-((deriv (deriv c.g) s : ℝ) : ℂ) * c.e_t) s := by
    have h1 := (hasDerivAt_const s c.e_n).sub ((hd_g'.ofReal_comp).mul_const c.e_t)
    exact h1.congr_deriv (by ring)
  have hm := (hd_inv.ofReal_comp).mul hd_vec
  refine hm.congr_deriv ?_
  rw [c.tauVec_eq s]; dsimp [kappa]
  have hv2 : c.v s ^ 2 = 1 + deriv c.g s ^ 2 := Real.sq_sqrt (by positivity)
  have hv2c : ((c.v s : ℂ)) ^ 2 = 1 + ((deriv c.g s : ℝ) : ℂ) ^ 2 := by exact_mod_cast hv2
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr (c.v_pos s).ne']
  linear_combination -((deriv (deriv c.g) s : ℝ) : ℂ) * c.e_t * hv2c

lemma hasDerivAt_psi_s {p : ℝ × ℝ} (hs : p.1 ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :
    HasDerivAt (fun s => c.Psi (s, p.2)) ((c.alpha p : ℂ) * c.tauVec p.1) p.1 := by
  have hd_g : HasDerivAt c.g (deriv c.g p.1) p.1 :=
    ((c.hg_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt smTop_ne_zero).hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => c.p₀ + ((c.g s : ℂ) * c.e_n + (s : ℂ) * c.e_t))
      (((deriv c.g p.1 : ℝ) : ℂ) * c.e_n + c.e_t) p.1 :=
    ((((hd_g.ofReal_comp).mul_const c.e_n).add ((Complex.ofRealCLM.hasDerivAt (x := p.1)).mul_const c.e_t)).const_add c.p₀).congr_deriv
      (by simp)
  have h2 := (c.hasDerivAt_nu hs).const_mul (p.2 : ℂ)
  refine (h1.add h2).congr_deriv ?_
  rw [c.tauVec_eq p.1]; dsimp [alpha]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr (c.v_pos p.1).ne']
  ring

lemma hasDerivAt_psi_tau (p : ℝ × ℝ) :
    HasDerivAt (fun τ => c.Psi (p.1, τ)) (c.nu p.1) p.2 := by
  have h1 := ((Complex.ofRealCLM.hasDerivAt (x := p.2)).mul_const (c.nu p.1)).const_add
    (c.p₀ + ((c.g p.1 : ℂ) * c.e_n + (p.1 : ℂ) * c.e_t))
  exact h1.congr_deriv (by simp)

/-- Tangent/normal derivative pullback of a `C^∞` complex field `P` along `Ψ`. -/
lemma hasDerivAt_pull_s {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) {p : ℝ × ℝ}
    (hs : p.1 ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :
    HasDerivAt (fun s => P (c.Psi (s, p.2)))
      ((c.alpha p : ℂ) * fderiv ℝ P (c.Psi p) (c.tauVec p.1)) p.1 := by
  have h1 := (hP.differentiable smTop_ne_zero (c.Psi p)).hasFDerivAt.comp_hasDerivAt p.1 (c.hasDerivAt_psi_s hs)
  refine h1.congr_deriv ?_
  rw [show (c.alpha p : ℂ) * c.tauVec p.1 = c.alpha p • c.tauVec p.1 from (Complex.real_smul ..).symm,
      map_smul, Complex.real_smul]

lemma hasDerivAt_pull_tau {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) (p : ℝ × ℝ) :
    HasDerivAt (fun τ => P (c.Psi (p.1, τ))) (fderiv ℝ P (c.Psi p) (c.nu p.1)) p.2 :=
  (hP.differentiable smTop_ne_zero (c.Psi p)).hasFDerivAt.comp_hasDerivAt p.2 (c.hasDerivAt_psi_tau p)

/-- Covariant derivative expressed in the orthonormal frame `(nu s, tauVec s)`. -/
lemma cov_dir_eq {U : Field} (hU : okS U) (z v : ℂ) :
    (v.re : ℂ) * covX U z + (v.im : ℂ) * covY U z =
      fderiv ℝ U.1 z v - Complex.I * ((v.re * U.2.1 z + v.im * U.2.2 z : ℝ) : ℂ) * U.1 z := by
  have hdv : fderiv ℝ U.1 z v = (v.re : ℂ) * fderiv ℝ U.1 z 1 + (v.im : ℂ) * fderiv ℝ U.1 z Complex.I := by
    have hv_eq : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp [Complex.real_smul]
    conv_lhs => rw [hv_eq]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  dsimp [covX, covY]
  rw [deriv_x_eq_fderiv (hU.1.differentiable smTop_ne_zero z),
      deriv_y_eq_fderiv (hU.1.differentiable smTop_ne_zero z), hdv]
  push_cast; ring

/-- Orthonormal frame Parseval identity for `covX` and `covY`. -/
lemma cov_norm_sq_frame {U : Field} (_hU : okS U) (z : ℂ) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖(v.re : ℂ) * covX U z + (v.im : ℂ) * covY U z‖ ^ 2 +
    ‖((Complex.I * v).re : ℂ) * covX U z + ((Complex.I * v).im : ℂ) * covY U z‖ ^ 2 =
      ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 := by
  have hns : v.re ^ 2 + v.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv]; norm_num
  have hre : (Complex.I * v).re = -v.im := by simp
  have him : (Complex.I * v).im = v.re := by simp
  rw [hre, him]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (covX U z).re ^ 2 * hns + (covX U z).im ^ 2 * hns +
    (covY U z).re ^ 2 * hns + (covY U z).im ^ 2 * hns

/-- Real curl of pullback 1-form `(A_t, A_n)` equals `α * B(U)(Ψ(s, τ))`. -/
lemma pull_curl_eq {U : Field} (hU : okS U) {p : ℝ × ℝ} (hs : p.1 ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :
    let At : ℝ × ℝ → ℝ := fun q => c.alpha q * ((c.tauVec q.1).re * U.2.1 (c.Psi q) + (c.tauVec q.1).im * U.2.2 (c.Psi q))
    let An : ℝ × ℝ → ℝ := fun q => (c.nu q.1).re * U.2.1 (c.Psi q) + (c.nu q.1).im * U.2.2 (c.Psi q)
    deriv (fun τ => At (p.1, τ)) p.2 - deriv (fun s => An (s, p.2)) p.1 = c.alpha p * B U (c.Psi p) := by
  intro At An
  set z := c.Psi p
  set ν := c.nu p.1
  set tv := c.tauVec p.1
  have htr : tv.re = -ν.im := by change (Complex.I * ν).re = -ν.im; simp
  have hti : tv.im = ν.re := by change (Complex.I * ν).im = ν.re; simp
  have hd_A1_s := (hU.2.1.differentiable smTop_ne_zero z).hasFDerivAt.comp_hasDerivAt p.1 (c.hasDerivAt_psi_s hs)
  have hd_A2_s := (hU.2.2.differentiable smTop_ne_zero z).hasFDerivAt.comp_hasDerivAt p.1 (c.hasDerivAt_psi_s hs)
  have hd_A1_t := (hU.2.1.differentiable smTop_ne_zero z).hasFDerivAt.comp_hasDerivAt p.2 (c.hasDerivAt_psi_tau p)
  have hd_A2_t := (hU.2.2.differentiable smTop_ne_zero z).hasFDerivAt.comp_hasDerivAt p.2 (c.hasDerivAt_psi_tau p)
  have hd_α_t : HasDerivAt (fun τ => c.alpha (p.1, τ)) (-(c.kappa p.1 * c.v p.1)) p.2 := by
    dsimp [alpha]
    exact (((hasDerivAt_const p.2 (1 : ℝ)).sub ((hasDerivAt_id p.2).mul_const (c.kappa p.1))).mul_const (c.v p.1)).congr_deriv (by ring)
  have hd_ν_s := c.hasDerivAt_nu hs
  have h_dt_At : HasDerivAt (fun τ => At (p.1, τ))
      (-(c.kappa p.1 * c.v p.1) * (tv.re * U.2.1 z + tv.im * U.2.2 z) +
       c.alpha p * (tv.re * fderiv ℝ U.2.1 z ν + tv.im * fderiv ℝ U.2.2 z ν)) p.2 :=
    hd_α_t.mul ((hd_A1_t.const_mul tv.re).add (hd_A2_t.const_mul tv.im))
  have h_ds_An : HasDerivAt (fun s => An (s, p.2))
      (-(c.kappa p.1 * c.v p.1) * (tv.re * U.2.1 z + tv.im * U.2.2 z) +
       c.alpha p * (ν.re * fderiv ℝ U.2.1 z tv + ν.im * fderiv ℝ U.2.2 z tv)) p.1 := by
    have hre_ν : HasDerivAt (fun s => (c.nu s).re) (-(c.kappa p.1 * c.v p.1) * tv.re) p.1 :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1 hd_ν_s).congr_deriv (by
        change (-(c.kappa p.1 * c.v p.1 : ℂ) * tv).re = _; rw [← Complex.ofReal_mul]; simp [Complex.mul_re])
    have him_ν : HasDerivAt (fun s => (c.nu s).im) (-(c.kappa p.1 * c.v p.1) * tv.im) p.1 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1 hd_ν_s).congr_deriv (by
        change (-(c.kappa p.1 * c.v p.1 : ℂ) * tv).im = _; rw [← Complex.ofReal_mul]; simp [Complex.mul_im])
    have hsm_a1 : fderiv ℝ U.2.1 z ((c.alpha p : ℂ) * tv) = c.alpha p * fderiv ℝ U.2.1 z tv := by
      rw [show (c.alpha p : ℂ) * tv = c.alpha p • tv from (Complex.real_smul ..).symm, map_smul, smul_eq_mul]
    have hsm_a2 : fderiv ℝ U.2.2 z ((c.alpha p : ℂ) * tv) = c.alpha p * fderiv ℝ U.2.2 z tv := by
      rw [show (c.alpha p : ℂ) * tv = c.alpha p • tv from (Complex.real_smul ..).symm, map_smul, smul_eq_mul]
    have hm := (hre_ν.mul hd_A1_s).add (him_ν.mul hd_A2_s)
    refine hm.congr_deriv ?_
    rw [hsm_a1, hsm_a2]; dsimp only [Function.comp_apply, z, ν]; ring
  rw [h_dt_At.deriv, h_ds_An.deriv]
  have h1 : fderiv ℝ U.2.1 z ν = ν.re * dx U.2.1 z + ν.im * dy U.2.1 z := by
    conv_lhs => rw [← Complex.re_add_im ν]
    rw [map_add, show (ν.re : ℂ) = ν.re • (1 : ℂ) by simp [Complex.real_smul],
        show (ν.im : ℂ) * Complex.I = ν.im • Complex.I by simp [Complex.real_smul],
        map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z)]
  have h2 : fderiv ℝ U.2.2 z ν = ν.re * dx U.2.2 z + ν.im * dy U.2.2 z := by
    conv_lhs => rw [← Complex.re_add_im ν]
    rw [map_add, show (ν.re : ℂ) = ν.re • (1 : ℂ) by simp [Complex.real_smul],
        show (ν.im : ℂ) * Complex.I = ν.im • Complex.I by simp [Complex.real_smul],
        map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z)]
  have h3 : fderiv ℝ U.2.1 z tv = tv.re * dx U.2.1 z + tv.im * dy U.2.1 z := by
    conv_lhs => rw [← Complex.re_add_im tv]
    rw [map_add, show (tv.re : ℂ) = tv.re • (1 : ℂ) by simp [Complex.real_smul],
        show (tv.im : ℂ) * Complex.I = tv.im • Complex.I by simp [Complex.real_smul],
        map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z)]
  have h4 : fderiv ℝ U.2.2 z tv = tv.re * dx U.2.2 z + tv.im * dy U.2.2 z := by
    conv_lhs => rw [← Complex.re_add_im tv]
    rw [map_add, show (tv.re : ℂ) = tv.re • (1 : ℂ) by simp [Complex.real_smul],
        show (tv.im : ℂ) * Complex.I = tv.im • Complex.I by simp [Complex.real_smul],
        map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z)]
  have hns : ν.re ^ 2 + ν.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, c.nu_norm p.1]; norm_num
  rw [h1, h2, h3, h4, htr, hti]; dsimp [B]
  linear_combination c.alpha p * (dx U.2.2 z - dy U.2.1 z) * hns

end FermiChart

end GeoMovingDisc
